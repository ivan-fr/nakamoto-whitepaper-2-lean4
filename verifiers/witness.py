"""Finite exact witnesses. A policy step includes the next mining event."""
from fractions import Fraction as Q
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O: verification needs assertions")


def step(state, action, alpha, gamma):
    a, h, f = state
    p = 1-alpha
    assert f in (0, 1, 2) and (f != 2 or a >= h >= 1)
    ra = rt = 0
    if action == 'A':
        rt = h
        a = h = f = 0
    elif action == 'O':
        assert a > h
        ra = rt = h+1
        a, h, f = a-h-1, 0, 0
    elif action == 'M':
        assert f == 1 and a >= h >= 1
        f = 2
    else:
        assert action == 'W'
    if f == 2:
        return [((a+1,h,2), alpha, 0, 0), ((a-h,1,1), p*gamma, h,h),
                ((a,h+1,1), p*(1-gamma), 0,0)]
    return [((a+1,h,0),alpha,ra,rt), ((a,h+1,1),p,ra,rt)]


def game_edges(state, x, y, g):
    """Joint SM1 model with lead cap five and three tie states."""
    i,j = state
    p = 1-x-y
    root = (0,0)
    if i == -1:
        # Tie mask 1,2,3. Aggregate the rewards conditional on honest mining.
        u,v = j & 1, j >> 1
        return [(root,x,1+u,0,2), (root,y,0,1+v,2),
                (root,p,g*u/(u+v),g*v/(u+v),2)]
    edges = [((i+1,j),x,0,0,0) if i<5 else ((5,0),x,1,0,1),
             ((i,j+1),y,0,0,0) if j<5 else ((0,5),y,0,1,1)]
    k = max(i,j)
    if k == 0:
        edges.append((root,p,0,0,1))
    elif k == 1:
        edges.append(((-1,i+2*j),p,0,0,0))
    elif i == j:
        edges.extend([(root,p/2,k,0,k), (root,p/2,0,k,k)])
    else:
        n = 2 if k == 2 else 1
        edges.append(((k-n,0),p,n,0,n) if i>j else ((0,k-n),p,0,n,n))
    return edges


def revenue(chain, weights):
    """Positive invariant weights plus two-way reachability certify one class."""
    assert set(chain) == set(weights) and min(weights.values()) > 0
    inflow = dict.fromkeys(chain, 0)
    reverse = {s: [] for s in chain}
    total = [0]*(len(next(iter(chain.values()))[0])-2)
    for s, edges in chain.items():
        assert sum(e[1] for e in edges) == 1
        for t,p,*r in edges:
            assert p >= 0 and min(r) >= 0 and sum(r[:-1]) <= r[-1]
            if p:
                reverse[t].append(s)
                inflow[t] += p*weights[s]
                for i,v in enumerate(r):
                    total[i] += v*p*weights[s]
    assert inflow == weights and total[-1] > 0
    start = next(iter(chain))
    for adj in (reverse, {s:[t for t,p,*_ in edges if p] for s,edges in chain.items()}):
        seen, stack = {start}, [start]
        while stack:
            for t in adj[stack.pop()]:
                if t not in seen:
                    stack.append(t)
                    seen.add(t)
        assert len(seen) == len(chain)
    return [Q(v,total[-1]) for v in total[:-1]]


def game(x,y,g):
    return {s:game_edges(s,x,y,g) for s in
            [*product(range(6),repeat=2),(-1,1),(-1,2),(-1,3)]}


def verify_game(row):
    x,y,g = map(Q,(row['alpha1'],row['alpha2'],row['gamma']))
    chain = game(x,y,g)
    weights = dict(zip(chain,map(Q,row['weights']),strict=True))
    assert row['lead_cap'] == 5 and weights[(0,0)] == 1
    assert list(map(Q,row['u_sm_sm'])) == revenue(chain,weights)


def verify_bounds(row):
    x,g,b,k = map(Q,(row['alpha'],row['gamma'],row['rho_hi'],row['offset']))
    m = row['m_core']
    p, r = 1-x, x/(1-x)
    assert 0 < x < Q(1,2) and 0 <= g <= 1 and x <= b <= r and k >= 0
    assert set(row) == set('alpha gamma rho_hi rho_lo gap honest_is_optimal m_core offset core policy'.split())
    chain, weights = {}, {}
    for a,h,f,act,w in row['policy']:
        assert 0 <= a <= m and 0 <= h <= m and (a,h,f) not in chain
        chain[a,h,f] = step((a,h,f),act,x,g)
        weights[a,h,f] = Q(w)
    assert weights[1,0,0] == 1 and (0,1,1) in chain
    lo, = revenue(chain,weights)
    assert x <= lo == Q(row['rho_lo']) <= b and b-lo == Q(row['gap'])
    assert row['honest_is_optimal'] is (lo == b == x)
    if g == 1:
        assert b == r and not row['core'] and k == 0
        return  # V=a-r*h; see nakamoto_gamma1_universal
    core = list(map(Q,row['core']))
    assert len(core) == 3*(m+1)**2 and x*r <= b and r**3 <= b
    def plane(a,h):
        return (1-b)*(p*a-x*(h+1))/(1-2*x)+k
    def tail(a,h):
        return -b*h+(h+1+k)*r**(h-a+1)
    def diag(h):
        return x*plane(h+1,h)+p*(g*((1-b)*h+core[4])+(1-g)*tail(h,h+1))
    @cache
    def v(a,h,f):
        if max(a,h) <= m:
            return core[3*((m+1)*a+h)+f]
        if a>h:
            return plane(a,h)
        return max(tail(a,h),diag(h)) if a==h and f else tail(a,h)
    assert v(0,0,0) == 0
    for d in range(1,m+1):
        assert v(d,0,0) <= plane(d,0) and v(d,1,1) <= plane(d,1)
    for fun in (lambda h:tail(h,h),diag):
        assert fun(m+1) <= plane(m+1,m+1) and fun(m+2)-fun(m+1) <= 1-b
    for a,h in product(range(m+3),repeat=2):
        for f in range(3 if a>=h>=1 else 2):
            cur = v(a,h,f)
            assert cur >= -b*h
            if a>h:
                assert cur >= (1-b)*(h+1)+v(a-h-1,0,0)
            if f==1 and a>=h>=1:
                assert cur >= v(a,h,2)
            assert cur >= sum(prob*(ra-b*rt+v(*t)) for t,prob,ra,rt in step((a,h,f),'W',x,g))
