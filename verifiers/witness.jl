# Exact rational verification. Only edges with positive probability count.
const BR = Rational{BigInt}

function check_flow(mu, edges)
    @assert all(>(0),mu) && mu[1]==1
    incoming = zeros(BR,length(mu))
    rewards = zeros(BR,3)
    graph = [Int[] for _ in mu]
    reverse_graph = deepcopy(graph)
    for (i,row) in enumerate(edges)
        @assert sum(e[2] for e in row)==1
        for (j,p,x,y,z) in row
            @assert p>=0 && min(x,y)>=0 && x+y<=z
            iszero(p) && continue
            push!(graph[i],j)
            push!(reverse_graph[j],i)
            incoming[j]+=p*mu[i]
            rewards .+= (p*mu[i]) .* (x,y,z)
        end
    end
    @assert incoming==mu && rewards[3]>0
    for adj in (graph,reverse_graph)
        seen=Set([1])
        todo=[1]
        while !isempty(todo)
            for j in adj[pop!(todo)]
                if !(j in seen)
                    push!(seen,j)
                    push!(todo,j)
                end
            end
        end
        @assert length(seen)==length(mu)
    end
    rewards[1:2] ./ rewards[3]
end

function check_game(row,x,y,g)
    @assert row["lead_cap"]==5
    p=1-x-y
    idx(i,j)=6*i+j+1
    edges=[Tuple[] for _ in 1:39]
    for i in 0:5, j in 0:5
        e=edges[idx(i,j)]
        push!(e,i==5 ? (idx(5,0),x,1,0,1) : (idx(i+1,j),x,0,0,0))
        push!(e,j==5 ? (idx(0,5),y,0,1,1) : (idx(i,j+1),y,0,0,0))
        k=max(i,j)
        if k==0
            push!(e,(1,p,0,0,1))
        elseif k==1
            push!(e,(36+i+2*j,p,0,0,0))
        elseif i==j
            push!(e,(1,p/2,k,0,k),(1,p/2,0,k,k))
        else
            n=k==2 ? 2 : 1
            push!(e,i>j ? (idx(i-n,0),p,n,0,n) : (idx(0,j-n),p,0,n,n))
        end
    end
    for mask in 1:3
        e=edges[36+mask]
        push!(e,(1,x,mask==2 ? 1 : 2,0,2),(1,y,0,mask==1 ? 1 : 2,2))
        push!(e,(1,p*(1-g),0,0,2))
        mask!=2 && push!(e,(1,p*g/(mask==3 ? 2 : 1),1,0,2))
        mask!=1 && push!(e,(1,p*g/(mask==3 ? 2 : 1),0,1,2))
    end
    mu=parse_rat.(row["weights"])
    @assert length(mu)==39 && check_flow(mu,edges)==parse_rat.(row["u_sm_sm"])
end

function check_bounds(row)
    @assert Set(keys(row))==Set(split("alpha gamma rho_hi rho_lo gap honest_is_optimal m_core offset core policy"))
    x,g,b,k=[parse_rat(row[s]) for s in ("alpha","gamma","rho_hi","offset")]
    m=Int(row["m_core"])
    p=1-x
    r=x/p
    @assert 0<x<1//2 && 0<=g<=1 && x<=b<=r && k>=0
    pol=row["policy"]
    ids=Dict((v[1],v[2],v[3])=>i for (i,v) in enumerate(pol))
    @assert length(ids)==length(pol) && ids[(1,0,0)]==1 && haskey(ids,(0,1,1))
    edges=[Tuple[] for _ in pol]
    for (i,v) in enumerate(pol)
        a,h,f,act,_=v
        @assert 0<=a<=m && 0<=h<=m && f in 0:2 && (f!=2 || a>=h>=1)
        ra=rt=0
        if act=="A"
            rt=h
            a=h=f=0
        elseif act=="O"
            @assert a>h
            ra=rt=h+1
            a,h,f=a-h-1,0,0
        elseif act=="M"
            @assert f==1 && a>=h>=1
            f=2
        else
            @assert act=="W"
        end
        if f==2
            push!(edges[i],(ids[(a+1,h,2)],x,0,0,0))
            g>0 && push!(edges[i],(ids[(a-h,1,1)],p*g,h,0,h))
            g<1 && push!(edges[i],(ids[(a,h+1,1)],p*(1-g),0,0,0))
        else
            push!(edges[i],(ids[(a+1,h,0)],x,ra,0,rt),(ids[(a,h+1,1)],p,ra,0,rt))
        end
    end
    lo=check_flow([parse_rat(v[5]) for v in pol],edges)[1]
    @assert x<=lo<=b && lo==parse_rat(row["rho_lo"]) && b-lo==parse_rat(row["gap"])
    @assert row["honest_is_optimal"] === (x==lo==b)
    if g==1
        @assert b==r && k==0 && isempty(row["core"])
        return
    end
    c=parse_rat.(row["core"])
    @assert length(c)==3*(m+1)^2 && c[1]==0 && x*r<=b && r^3<=b
    u(a,h)=(1-b)*(p*a-x*(h+1))/(p-x)+k
    t(a,h)=(h+1+k)*r^(h-a+1)-b*h
    d(h)=x*u(h+1,h)+g*p*((1-b)*h+c[5])+(1-g)*p*t(h,h+1)
    function value(a,h,f)
        max(a,h)<=m && return c[3*(a*(m+1)+h)+f+1]
        a>h && return u(a,h)
        a==h && f!=0 ? max(t(a,h),d(h)) : t(a,h)
    end
    for i in 1:m
        @assert value(i,0,0)<=u(i,0) && value(i,1,1)<=u(i,1)
    end
    for fun in (d,h->t(h,h))
        @assert fun(m+1)<=u(m+1,m+1) && fun(m+2)-fun(m+1)<=1-b
    end
    for a in 0:m+2, h in 0:m+2, f in 0:2
        f==2 && !(a>=h>=1) && continue
        v=value(a,h,f)
        @assert v>=-b*h
        a>h && @assert v>=(1-b)*(h+1)+value(a-h-1,0,0)
        f==1 && a>=h>=1 && @assert v>=value(a,h,2)
        if f==2
            @assert v>=x*value(a+1,h,2)+p*g*((1-b)*h+value(a-h,1,1))+p*(1-g)*value(a,h+1,1)
        else
            @assert v>=x*value(a+1,h,0)+p*value(a,h+1,1)
        end
    end
end
