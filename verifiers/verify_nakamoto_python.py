#!/usr/bin/env python3
"""
Independent Read-Only Python Verifier (Exact Fraction + 80-Digit mpmath.iv)
for Confirmation Probabilities and Mining Incentives in Nakamoto Consensus.

Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
License: MIT

Performs zero search and zero optimization. Independently verifies:
  1. SHA-256 checksums of data/SHA256SUMS (all 5 witness JSON files).
  2. Section 11 exact zero-delay audit (all 8 rows of Satoshi's page-8 table,
     exact Fraction NB_tie and Rosenfeld probabilities, 80-digit mpmath.iv
     Poisson approximation, and exact minimal confirmations for 1e-3, 1e-6, 1e-9).
  3. Section 11 non-asymptotic bounded-delay security (all 40 (delta, q) rows
     and all 240 certified confirmation counts in 80-digit outward-rounded mpmath.iv).
  4. Section 6 Bellman sandwiches (17 regimes), exact rational cross-verification
     of the 73-state stubborn-mining witness (rho > 1/3 at gamma = 0) and core
     Bellman dual at (1/4, 1/2) parsed directly from lean/Nakamoto2/Section6Bellman.lean,
     exact 2-miner normal-form Nash classifications (6 games), and Upgrades 6A/6B.
"""

from witness import verify_bounds, verify_game, revenue
import hashlib
import json
import math
import os
import re
import sys
import time
from fractions import Fraction

import mpmath

mpmath.mp.dps = 80
iv = mpmath.iv
iv.dps = 80


def iv_frac(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def parse_rel_match(computed_iv, archived_str: str, rel_tol: float = 1e-9, label: str = ""):
    ref = mpmath.mpf(archived_str)
    mid = computed_iv.mid
    if ref == 0:
        err = abs(mid)
    else:
        err = abs(mid - ref) / abs(ref)
    assert err < rel_tol, f"{label}: mismatch computed={mid} vs archived={archived_str} (rel_err={err})"


def verify_sha256sums(data_dir: str) -> int:
    sums_path = os.path.join(data_dir, "SHA256SUMS")
    assert os.path.isfile(sums_path), f"Missing {sums_path}"
    remaining = set(["section11_bounded_delay_table.json", "section11_zero_delay_audit.json", "section6_bellman_sandwiches.json", "section6_hardened_upgrades.json", "section6_two_miner_nash.json"])
    count = 0
    with open(sums_path, "r", encoding="ascii") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            expected, fname = s.split()
            remaining.remove(fname)
            fpath = os.path.join(data_dir, fname)
            h = hashlib.sha256(open(fpath, "rb").read()).hexdigest()
            assert h == expected, f"SHA-256 mismatch for {fname}: {h} != {expected}"
            count += 1
    assert count == 5, f"Expected 5 SHA256SUMS entries, found {count}"
    print(f"[SHA256] Verified {count}/5 files in data/SHA256SUMS: PASS")
    return count


def p_nb_tie_exact(q: Fraction, z: int) -> Fraction:
    """Exact O(z) Catalan/central-binomial formula: 1 - (p-q)*sum_{k=0}^{z-1} C(2k,k)*(pq)^k."""
    if z <= 0:
        return Fraction(1, 1)
    p = 1 - q
    pq = p * q
    c = 1
    pq_pow = Fraction(1, 1)
    s = Fraction(0, 1)
    for k in range(z):
        s += c * pq_pow
        c = c * (4 * k + 2) // (k + 1)
        pq_pow *= pq
    return 1 - (p - q) * s


def p_nb_tie_direct(q: Fraction, z: int) -> Fraction:
    p = 1 - q
    s = Fraction(0, 1)
    for k in range(z):
        s += math.comb(k + z - 1, k) * (p**z * q**k - p**k * q**z)
    return 1 - s


def p_rosenfeld_exact(q: Fraction, z: int) -> Fraction:
    return p_nb_tie_exact(q, z + 1) / (2 * (1 - q))


def p_rosenfeld_direct(q: Fraction, z: int) -> Fraction:
    p = 1 - q
    s = Fraction(0, 1)
    for k in range(z + 1):
        s += math.comb(k + z - 1, k) * p**z * q**k * (1 - (q / p) ** (z - k + 1))
    return 1 - s


def p_satoshi_iv(q_f: Fraction, z: int):
    q = iv_frac(q_f)
    p = iv.mpf(1) - q
    r = q / p
    lam = iv.mpf(z) * r
    term = iv.exp(-lam)
    s = iv.mpf(0)
    for k in range(z + 1):
        s += term * (iv.mpf(1) - r ** (z - k))
        term = term * lam / iv.mpf(k + 1)
    return iv.mpf(1) - s


def verify_section11_zero_delay(data_dir: str):
    # Cross-check O(z) formulas against direct NB sums on representative (q, z)
    for q in [Fraction(1, 10), Fraction(1, 4), Fraction(2, 5)]:
        for z in [1, 5, 11, 15]:
            assert p_nb_tie_exact(q, z) == p_nb_tie_direct(q, z)
            assert p_rosenfeld_exact(q, z) == p_rosenfeld_direct(q, z)

    doc = json.load(open(os.path.join(data_dir, "section11_zero_delay_audit.json"), encoding="ascii"))
    rows = doc["rows"]
    assert len(rows) == 8
    assert [Fraction(r["q"]) for r in rows] == [Fraction(i,20) for i in range(2,10)]
    assert [r["z_satoshi"] for r in rows] == [5,8,11,15,24,41,89,340]
    assert all(len(r[key]) == 3 and all(type(z) is int and z > 0 for z in r[key])
               for r in rows for key in ("z_star_nb_tie","z_star_rosenfeld"))

    eps_fracs = [Fraction(1, 10**3), Fraction(1, 10**6), Fraction(1, 10**9)]
    n_fail_tie = 0
    n_fail_ros = 0

    for row in rows:
        q = Fraction(row["q"])
        z_sat = int(row["z_satoshi"])
        p_sat = p_satoshi_iv(q, z_sat)
        p_tie = p_nb_tie_exact(q, z_sat)
        p_ros = p_rosenfeld_exact(q, z_sat)

        p_tie_iv = iv_frac(p_tie)
        p_ros_iv = iv_frac(p_ros)

        parse_rel_match(p_sat, row["p_satoshi_2048"], 1e-15, f"p_satoshi q={q}")
        parse_rel_match(p_tie_iv, row["p_nb_tie_2048"], 1e-15, f"p_nb_tie q={q}")
        parse_rel_match(p_ros_iv, row["p_rosenfeld_2048"], 1e-15, f"p_rosenfeld q={q}")

        # Rigorous strict comparisons
        assert p_sat.b < mpmath.mpf("0.001"), f"Satoshi row q={q} should satisfy P_sat < 0.001"
        assert p_tie_iv.a > p_sat.b, f"NB_tie must strictly exceed Satoshi Poisson at q={q}"
        assert row["satoshi_underestimates_nb_tie"] is True

        fail_tie = p_tie > Fraction(1, 1000)
        fail_ros = p_ros > Fraction(1, 1000)
        assert fail_tie == row["satoshi_z_fails_nb_tie"]
        assert fail_ros == row["satoshi_z_fails_rosenfeld"]
        if fail_tie:
            n_fail_tie += 1
        if fail_ros:
            n_fail_ros += 1

        # Exact minimal confirmations for 1e-3, 1e-6, 1e-9
        for i, eps in enumerate(eps_fracs):
            zt = int(row["z_star_nb_tie"][i])
            zr = int(row["z_star_rosenfeld"][i])
            assert p_nb_tie_exact(q, zt) < eps
            assert p_nb_tie_exact(q, zt - 1) >= eps
            assert p_rosenfeld_exact(q, zr) < eps
            assert p_rosenfeld_exact(q, zr - 1) >= eps

    assert n_fail_tie == 8, f"Expected 8/8 NB_tie failures, got {n_fail_tie}"
    assert n_fail_ros == 5, f"Expected 5/8 Rosenfeld failures, got {n_fail_ros}"
    print("[SEC11-ZERO] Verified 8/8 Satoshi rows (8/8 fail NB_tie, 5/8 fail Rosenfeld) + 48 exact z*: PASS")


def phi_iv(q, d, th):
    p = iv.mpf(1) - q
    et = iv.exp(th)
    return iv.exp(-th + q * d * (et - iv.mpf(1))) * p / (iv.mpf(1) - q * et)


def dlogphi_iv(q, d, s):
    es = iv.exp(s)
    return iv.mpf(-1) + q * d * es + (q * es) / (iv.mpf(1) - q * es)


def bracket_theta_star_iv(q_f: Fraction, d_f: Fraction):
    q = mpmath.mpf(q_f.numerator) / q_f.denominator
    d = mpmath.mpf(d_f.numerator) / d_f.denominator
    p = 1 - q

    def phi_mp(th):
        return mpmath.exp(-th + q * d * (mpmath.exp(th) - 1)) * p / (1 - q * mpmath.exp(th))

    lo = mpmath.mpf("1e-25")
    hi = -mpmath.log(q) - mpmath.mpf("1e-25")
    for _ in range(250):
        mid = (lo + hi) / 2
        if phi_mp(mid) < 1:
            lo = mid
        else:
            hi = mid

    q_iv = iv_frac(q_f)
    d_iv = iv_frac(d_f)
    th_lo = iv.mpf(lo)
    th_hi = iv.mpf(hi)
    assert phi_iv(q_iv, d_iv, th_lo).b < 1, f"Failed lower bracket at q={q_f}, d={d_f}"
    assert phi_iv(q_iv, d_iv, th_hi).a > 1, f"Failed upper bracket at q={q_f}, d={d_f}"
    # Verify strict convexity (log phi)'' > 0 on [0, th_hi]: trivial since q*d*e^th >= 0 and q*e^th/(1-q*e^th)^2 > 0
    assert (iv.mpf(1) - q_iv * iv.exp(th_hi)).a > 0
    return iv.mpf([lo, hi])


def bracket_chernoff_base_iv(q_f: Fraction, d_f: Fraction, th_hi_val):
    q = mpmath.mpf(q_f.numerator) / q_f.denominator
    d = mpmath.mpf(d_f.numerator) / d_f.denominator

    def dlog(s):
        es = mpmath.exp(s)
        return -1 + q * d * es + (q * es) / (1 - q * es)

    lo = mpmath.mpf("1e-25")
    hi = th_hi_val
    for _ in range(250):
        mid = (lo + hi) / 2
        if dlog(mid) < 0:
            lo = mid
        else:
            hi = mid

    q_iv = iv_frac(q_f)
    d_iv = iv_frac(d_f)
    assert dlogphi_iv(q_iv, d_iv, iv.mpf(lo)).b < 0
    assert dlogphi_iv(q_iv, d_iv, iv.mpf(hi)).a > 0
    s_iv = iv.mpf([lo, hi])
    return phi_iv(q_iv, d_iv, s_iv)


def eval_bounded_delay_oz_iv(q_iv, d_iv, th_iv, cstar_iv, z: int, mode: str):
    """Exact O(z) outward-rounded evaluation of B(z) = P(K > M) + C* sum_{k=0}^M P(K=k) e^{-theta*(M0 - k)}."""
    p_iv = iv.mpf(1) - q_iv
    M = z - 1 if mode == "tie" else z
    M0 = M
    if d_iv == 0:
        pois = [iv.mpf(1)]
    else:
        lam = q_iv * iv.mpf(z) * d_iv
        pois = [iv.exp(-lam)]
        for j in range(1, M + 1):
            pois.append(pois[-1] * lam / iv.mpf(j))

    nb = [p_iv**z]
    for m in range(1, M + 1):
        nb.append(nb[-1] * iv.mpf(z + m - 1) * q_iv / iv.mpf(m))

    B = [nb[0]]
    for m in range(1, M + 1):
        B.append(B[-1] + nb[m])

    eth = iv.exp(th_iv)
    em = iv.mpf(1)
    E = [nb[0]]
    for m in range(1, M + 1):
        em = em * eth
        E.append(E[-1] + nb[m] * em)

    em_step = iv.exp(-th_iv * iv.mpf(M0))
    s1 = iv.mpf(0)
    s2 = iv.mpf(0)
    j_max = 0 if d_iv == 0 else M
    for j in range(j_max + 1):
        s1 += pois[j] * B[M - j]
        s2 += pois[j] * em_step * E[M - j]
        em_step = em_step * eth

    return (iv.mpf(1) - s1) + cstar_iv * s2


def verify_section11_bounded_delay(data_dir: str):
    doc = json.load(open(os.path.join(data_dir, "section11_bounded_delay_table.json"), encoding="ascii"))
    rows = doc["rows"]
    assert len(rows) == 40
    assert {(Fraction(r["q"]),Fraction(r["delta"])) for r in rows} == {
        (Fraction(i,20),Fraction(d)) for i in range(2,10)
        for d in ("0","1/60","1/20","1/10","1/5")}
    assert all(len(r[key]) == 3 and all(type(z) is int and z > 0 for z in r[key])
               for r in rows for key in ("z_tie","z_strict"))
    eps_ivs = [iv.mpf(1) / iv.mpf(10**3), iv.mpf(1) / iv.mpf(10**6), iv.mpf(1) / iv.mpf(10**9)]

    n_z = 0
    for row in rows:
        q_f = Fraction(row["q"])
        d_f = Fraction(row["delta"])
        # Exact rational drift inequality: delta*q^2 - (2+delta)*q + 1 > 0
        drift_poly = d_f * q_f * q_f - (2 + d_f) * q_f + 1
        assert (drift_poly > 0) == row["safe"]
        assert row["safe"] is True

        q_iv = iv_frac(q_f)
        d_iv = iv_frac(d_f)
        p_iv = iv.mpf(1) - q_iv
        qmax_iv = iv.mpf(2) / (iv.mpf(2) + d_iv + iv.sqrt(iv.mpf(4) + d_iv * d_iv))
        assert q_iv.b < qmax_iv.a
        parse_rel_match(qmax_iv, row["q_max_2048"], 1e-15, f"q_max d={d_f}")

        th_iv = bracket_theta_star_iv(q_f, d_f)
        cstar_iv = (iv.mpf(1) - q_iv * iv.exp(th_iv)) / p_iv
        ch_iv = bracket_chernoff_base_iv(q_f, d_f, th_iv.b)

        parse_rel_match(th_iv, row["theta_star_2048"], 1e-13, f"theta* d={d_f} q={q_f}")
        parse_rel_match(cstar_iv, row["c_star_2048"], 1e-10, f"c* d={d_f} q={q_f}")
        parse_rel_match(ch_iv, row["chernoff_base_2048"], 1e-10, f"chernoff d={d_f} q={q_f}")

        for mode, key in [("tie", "z_tie"), ("strict", "z_strict")]:
            for i, eps_iv in enumerate(eps_ivs):
                z = int(row[key][i])
                b_z = eval_bounded_delay_oz_iv(q_iv, d_iv, th_iv, cstar_iv, z, mode)
                b_zm1 = eval_bounded_delay_oz_iv(q_iv, d_iv, th_iv, cstar_iv, z - 1, mode)
                assert b_z.b < eps_iv.a, f"Upper bound failed: d={d_f} q={q_f} {mode} z={z}"
                assert b_zm1.a >= eps_iv.b, f"Tightness failed: d={d_f} q={q_f} {mode} z-1={z-1}"
                n_z += 1

    print(f"[SEC11-DELAY] Verified 40/40 (delta,q) regimes and {n_z}/240 certified z* in 80-digit iv: PASS")


def r_sm1_exact(a: Fraction, g: Fraction) -> Fraction:
    num = a * (1 - a) ** 2 * (4 * a + g * (1 - 2 * a)) - a**3
    den = 1 - a * (1 + (2 - a) * a)
    return num / den


def verify_section6_all(data_dir: str, lean_file: str):
    # 1. Section 6 Bellman sandwiches (17 regimes)
    sand = json.load(open(os.path.join(data_dir, "section6_bellman_sandwiches.json"), encoding="ascii"))
    rows = sand["sandwiches"]
    assert len(rows) == 17
    assert [r["alpha"]+" "+r["gamma"] for r in rows] == ['1/4 1/2', '1/6 3/4', '3/10 1/4', '8/25 0', '1/3 0', '1/4 1', '3/10 1/2', '3/10 1', '7/20 0', '7/20 1/2', '7/20 1', '2/5 0', '2/5 1/2', '2/5 1', '9/20 0', '9/20 1/2', '9/20 1']
    for r in rows:
        verify_bounds(r)
    assert sum(r["honest_is_optimal"] for r in rows) == 2
    print("[SEC6-BELLMAN] 17 policies, invariant measures and dual bounds: PASS")

    # 2. Parse and independently verify 73-state stationary witness & 6C core dual from Lean file
    lean_txt = open(lean_file, "r", encoding="utf-8").read()
    mu_m = re.search(r"def muInt6D : Array Int := #\[(.*?)\]", lean_txt, re.S)
    tr_m = re.search(r"def trans6D : Array .*? := #\[(.*?)\]", lean_txt, re.S)
    assert mu_m and tr_m, "Could not parse 73-state witness from Section6Bellman.lean"
    mu = [int(x.strip()) for x in mu_m.group(1).split(",") if x.strip()]
    tr = [tuple(int(y) for y in m.groups()) for m in re.finditer(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", tr_m.group(1))]
    assert len(mu) == 73 and len(tr) == 73
    assert all(w >= 0 for w in mu) and sum(mu) > 0
    in_sums = [0] * 73
    e_att = 0
    e_tot = 0
    for i in range(73):
        w = mu[i]
        d1, d2, ra, rt = tr[i]
        in_sums[d1] += w
        in_sums[d2] += 2 * w
        e_att += w * ra
        e_tot += w * rt
    for i in range(73):
        assert 3 * mu[i] == in_sums[i], f"Stationarity failed at state {i}"
    rho_73 = Fraction(e_att, e_tot)
    assert rho_73 > Fraction(1, 3), f"Expected rho_73 > 1/3, got {rho_73}"
    # Recover the private/public branch lengths, retaining node ID as memory.
    labels = {0:(1,0), 1:(0,1)}
    chain = {}
    for i,(l,r,x,y) in enumerate(tr):
        a,h = labels[i]
        if x:
            assert x == y == h+1 and a > h
            a,h = a-h-1,0
        elif y:
            assert h == y
            a,h = 0,0
        assert labels.setdefault(l,(a+1,h)) == (a+1,h)
        assert labels.setdefault(r,(a,h+1)) == (a,h+1)
        chain[i] = [(l,Fraction(1,3),x,y),(r,Fraction(2,3),x,y)]
    assert revenue(chain,dict(enumerate(mu))) == [rho_73]
    assert rho_73 == Fraction(33412881968742139,100068742903403259)
    print(f"[SEC6-73STATE] Verified 73-state exact Fraction stationarity & rho = {float(rho_73):.12f} > 1/3: PASS")

    # Also verify Theorem 6C core + seam Bellman inequalities at (1/4, 1/2) in exact Fraction
    core_m = re.search(r"def vCore6C \(a h f : Nat\) : Q :=\s*match a, h, f with(.*?)\|\s*_,\s*_,\s*_\s*=>", lean_txt, re.S)
    assert core_m, "Could not parse vCore6C"
    v_core = {}
    for m in re.finditer(r"\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*\S(-?\d+),\s*(\d+),\s*by decide\S", core_m.group(1)):
        a, h, f, num, den = map(int, m.groups())
        v_core[(a, h, f)] = Fraction(num, den)
    assert len(v_core) > 100

    def u_plane(a, h):
        return Fraction(9 * a - 3 * h - 3, 8)

    def v_tail(a, h):
        return Fraction(-h, 4) + Fraction(h + 1, 3 ** (h - a + 1))

    def v_diag_match(h):
        return Fraction(5 * h + 1, 12)

    def eval_6c(a, h, f):
        if a <= 6 and h <= 6:
            return v_core.get((a, h, f), Fraction(0))
        if a > h:
            return u_plane(a, h)
        if a < h or f == 0:
            return v_tail(a, h)
        return max(v_tail(a, h), v_diag_match(h))

    assert eval_6c(0, 0, 0) == 0 and eval_6c(0, 1, 1) == Fraction(-1, 4)
    checked_ineq = 0
    for a in range(9):
        for h in range(9):
            for f in range(3):
                if f == 2 and (a < h or h == 0):
                    continue
                cur = eval_6c(a, h, f)
                assert Fraction(-h, 4) <= cur
                checked_ineq += 1
                if a > h:
                    assert Fraction(3 * (h + 1), 4) + eval_6c(a - h - 1, 0, 0) <= cur
                    checked_ineq += 1
                if f != 2:
                    rhs = Fraction(1, 4) * eval_6c(a + 1, h, 0) + Fraction(3, 4) * eval_6c(a, h + 1, 1)
                    assert rhs <= cur
                    checked_ineq += 1
                else:
                    rhs = (
                        Fraction(1, 4) * eval_6c(a + 1, h, 2)
                        + Fraction(3, 8) * (Fraction(3 * h, 4) + eval_6c(a - h, 1, 1))
                        + Fraction(3, 8) * eval_6c(a, h + 1, 1)
                    )
                    assert rhs <= cur
                    checked_ineq += 1
                if f == 1 and a >= h and h >= 1:
                    assert eval_6c(a, h, 2) <= cur
                    checked_ineq += 1
    for d in range(1, 7):
        assert v_core[(d, 0, 0)] <= u_plane(d, 0)
        assert v_core[(d, 1, 1)] <= u_plane(d, 1)
    print(f"[SEC6-6CDUAL] Verified {checked_ineq} exact Fraction core+seam Bellman inequalities at (1/4, 1/2): PASS")

    # 3. 2-Miner Nash equilibria (6 games)
    g2 = json.load(open(os.path.join(data_dir, "section6_two_miner_nash.json"), encoding="ascii"))
    assert len(g2["games"]) == 6
    assert [" ".join((t["alpha1"],t["alpha2"],t["gamma"])) for t in g2["games"]] == ['1/5 1/5 0', '1/4 1/4 1/2', '3/10 3/10 1/2', '7/20 7/20 0', '7/20 7/20 1/2', '2/5 1/4 1/2']
    for gm in g2["games"]:
        verify_game(gm)
        a1 = Fraction(gm["alpha1"])
        a2 = Fraction(gm["alpha2"])
        g = Fraction(gm["gamma"])
        r1 = r_sm1_exact(a1, g)
        r2 = r_sm1_exact(a2, g)
        # Payoffs:
        # (H, H): (a1, a2)
        # (SM1, H): (r1, a2/(1-a1)*(1-r1))
        # (H, SM1): (a1/(1-a2)*(1-r2), r2)
        # (SM1, SM1): (u1_ss, u2_ss)
        u2_sh = (a2 / (1 - a1)) * (1 - r1)
        u1_hs = (a1 / (1 - a2)) * (1 - r2)
        u1_ss = Fraction(gm["u_sm_sm"][0])
        u2_ss = Fraction(gm["u_sm_sm"][1])

        hh_nash = (r1 <= a1) and (r2 <= a2)
        sm_h_nash = (r1 >= a1) and (u2_sh >= u2_ss)
        h_sm_nash = (u1_hs >= u1_ss) and (r2 >= a2)
        sm_sm_nash = (u1_ss >= u1_hs) and (u2_ss >= u2_sh)
        miners_dilemma = sm_sm_nash and (u1_ss < a1) and (u2_ss < a2)

        assert hh_nash == gm["hh_nash"], f"hh_nash mismatch on {gm}"
        assert sm_h_nash == gm["sm_h_nash"], f"sm_h_nash mismatch on {gm}"
        assert h_sm_nash == gm["h_sm_nash"], f"h_sm_nash mismatch on {gm}"
        assert sm_sm_nash == gm["sm_sm_nash"], f"sm_sm_nash mismatch on {gm}"
        assert miners_dilemma == gm["miners_dilemma"], f"miners_dilemma mismatch on {gm}"
    print("[SEC6-NASH] Verified 6/6 exact Fraction 2-miner SM1 normal-form Nash equilibria: PASS")

    # 4. Upgrades 6A & 6B
    upg = json.load(open(os.path.join(data_dir, "section6_hardened_upgrades.json"), encoding="ascii"))
    model = upg["upgrade_6a"]
    assert model["model"] == "conditional_expected_credit"
    a = Fraction(model["alpha"])
    assert a == Fraction(49,100)
    assert [e["p_c"] for e in model["examples"]] == ["0","1/100","1/2"]
    for e in model["examples"]:
        assert Fraction(e["rho_upper"]) == a/(1-Fraction(e["p_c"])*(1-a))

    assert len(upg["upgrade_6b"]) == 3
    for row in upg["upgrade_6b"]:
        phi = Fraction(row["phi"])
        eps = Fraction(row["eps"])
        w_max = Fraction(row["w_max"])
        assert eps > 0
        assert eps < phi / (1 + phi)
        assert w_max == 1 - phi
        assert row["certified"] is True
        vr = eps * eps + phi * (1 - eps) ** 2 / (2 - phi)
        parse_rel_match(iv_frac(vr), row["variance_ratio"], 1e-8, f"6B vr phi={phi}")
    print("[SEC6-UPGRADES] Verified Upgrade 6A conditional examples & Upgrade 6B exact rational variance ratios: PASS")


def main():
    t0 = time.time()
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    data_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(repo_root, "data")
    lean_file = os.path.join(repo_root, "lean", "Nakamoto2", "Section6Bellman.lean")

    print("=== Independent Python Verifier (Exact Fraction + 80-Digit mpmath.iv) ===")
    verify_sha256sums(data_dir)
    verify_section11_zero_delay(data_dir)
    verify_section11_bounded_delay(data_dir)
    verify_section6_all(data_dir, lean_file)
    print(f"=== ALL CHECKS PASSED in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
