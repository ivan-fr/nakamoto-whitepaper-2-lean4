#!/usr/bin/env julia
#=
Independent FLINT-Arb Ball-Arithmetic & Exact Rational{BigInt} Cross-Verifier
(Julia 1.13 + Arblib.jl) for Confirmation Probabilities and Mining Incentives in Nakamoto Consensus.

Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
License: MIT

Performs zero search and zero optimization. Independently verifies:
  1. SHA-256 checksums of data/SHA256SUMS (all 5 JSON witness files).
  2. Section 11 exact zero-delay audit (all 8 rows of Satoshi's page-8 table,
     exact Rational{BigInt} NB_tie and Rosenfeld probabilities, 256-bit FLINT-Arb
     Poisson approximation, and all 48 exact minimal confirmations z*).
  3. Section 11 bounded-delay security (all 40 (delta, q) regimes and all 240
     certified confirmation counts in 256-bit FLINT-Arb ball arithmetic).
  4. Section 6 Bellman sandwiches (17 regimes), exact Rational{BigInt} 73-state
     stubborn-mining witness & (1/4, 1/2) core+seam Bellman dual parsed directly
     from lean/Nakamoto2/Section6Bellman.lean, exact 2-miner Nash classifications
     (6 games), and Upgrades 6A/6B.
=#

using Arblib
using JSON
using SHA
include("witness.jl")

const PREC = 256
const ARB_ZERO = Arb(0; prec=PREC)
const ARB_ONE  = Arb(1; prec=PREC)
const ARB_TWO  = Arb(2; prec=PREC)
const ARB_FOUR = Arb(4; prec=PREC)

@inline arb_int(x::Integer) = Arb(string(x); prec=PREC)
@inline arb_str(s::AbstractString) = Arb(String(s); prec=PREC)
@inline arb_rat(r::Rational{BigInt}) = arb_int(numerator(r)) / arb_int(denominator(r))
@inline arb_lo(x::Arb)::Arf = getinterval(Arf, x)[1]
@inline arb_hi(x::Arb)::Arf = getinterval(Arf, x)[2]
@inline arb_abs_hi(x::Arb)::Arf = max(arb_hi(-x), arb_hi(x))

function parse_rat(s::AbstractString)::Rational{BigInt}
    ss = strip(String(s))
    if occursin('/', ss)
        parts = split(ss, '/')
        return parse(BigInt, parts[1]) // parse(BigInt, parts[2])
    elseif occursin('e', ss) || occursin('E', ss) || occursin('.', ss)
        # Exact decimal scientific notation parser to Rational{BigInt}
        low = lowercase(ss)
        neg = startswith(low, "-")
        if neg || startswith(low, "+")
            low = low[2:end]
        end
        exp10 = 0
        if occursin('e', low)
            m_str, e_str = split(low, 'e')
            exp10 = parse(Int, e_str)
        else
            m_str = low
        end
        if occursin('.', m_str)
            ip, fp = split(m_str, '.')
            digits = ip * fp
            exp10 -= length(fp)
        else
            digits = m_str
        end
        val = parse(BigInt, digits)
        if neg
            val = -val
        end
        if exp10 >= 0
            return (val * (BigInt(10) ^ exp10)) // BigInt(1)
        else
            return val // (BigInt(10) ^ (-exp10))
        end
    else
        return parse(BigInt, ss) // BigInt(1)
    end
end

function assert_rel_match(x::Arb, archived_str::AbstractString, rel_tol::Float64, label::AbstractString)
    ref = arb_str(archived_str)
    diff_hi = Float64(arb_abs_hi(x - ref))
    ref_abs = max(1e-300, abs(Float64(ref)))
    rel_err = diff_hi / ref_abs
    rel_err < rel_tol || error("$label: mismatch computed=$(Float64(x)) vs archived=$archived_str (rel_err=$rel_err)")
end

function verify_sha256sums(data_dir::String)
    sums_path = joinpath(data_dir, "SHA256SUMS")
    isfile(sums_path) || error("Missing $sums_path")
    remaining = Set(["section11_bounded_delay_table.json", "section11_zero_delay_audit.json", "section6_bellman_sandwiches.json", "section6_hardened_upgrades.json", "section6_two_miner_nash.json"])
    cnt = 0
    for line in eachline(sums_path)
        s = strip(line)
        (isempty(s) || startswith(s, "#")) && continue
        parts = split(s)
        expected = parts[1]
        fname = parts[2]
        @assert length(parts)==2 && fname in remaining
        delete!(remaining,fname)
        actual = open(joinpath(data_dir, fname), "r") do io
            bytes2hex(sha256(io))
        end
        actual == expected || error("SHA-256 mismatch for $fname: $expected vs $actual")
        cnt += 1
    end
    cnt == 5 || error("Expected 5 files in SHA256SUMS, got $cnt")
    println("[SHA256] Verified $cnt/5 files in data/SHA256SUMS: PASS")
end

function p_nb_tie_exact(q::Rational{BigInt}, z::Int)::Rational{BigInt}
    z <= 0 && return BigInt(1) // BigInt(1)
    qn = numerator(q)
    qd = denominator(q)
    p = qd - qn
    pq = p * qn
    qd2 = qd * qd
    c = BigInt(1)
    pq_pow = BigInt(1)
    acc = BigInt(0)
    for k in 0:(z - 1)
        acc = acc * qd2 + c * pq_pow
        c = div(c * BigInt(4 * k + 2), BigInt(k + 1))
        pq_pow *= pq
    end
    den = qd ^ (2 * z - 1)
    num = den - (p - qn) * acc
    return num // den
end

function p_rosenfeld_exact(q::Rational{BigInt}, z::Int)::Rational{BigInt}
    return p_nb_tie_exact(q, z + 1) / (BigInt(2) * ((BigInt(1) // BigInt(1)) - q))
end

function p_satoshi_arb(q_r::Rational{BigInt}, z::Int)::Arb
    q = arb_rat(q_r)
    p = ARB_ONE - q
    r = q / p
    lam = arb_int(z) * r
    term = exp(-lam)
    s = ARB_ZERO
    for k in 0:z
        s += term * (ARB_ONE - r ^ (z - k))
        term = term * lam / arb_int(k + 1)
    end
    return ARB_ONE - s
end

function verify_section11_zero_delay(data_dir::String)
    doc = JSON.parsefile(joinpath(data_dir, "section11_zero_delay_audit.json"))
    rows = doc["rows"]
    length(rows) == 8 || error("Expected 8 zero-delay rows")
    @assert [parse_rat(r["q"]) for r in rows]==[i//20 for i in 2:9]
    @assert [r["z_satoshi"] for r in rows]==[5,8,11,15,24,41,89,340]
    @assert all(length(r[key])==3 && all(z->z isa Integer && z>0,r[key])
                for r in rows for key in ("z_star_nb_tie","z_star_rosenfeld"))
    eps_rats = [BigInt(1) // BigInt(10)^3, BigInt(1) // BigInt(10)^6, BigInt(1) // BigInt(10)^9]
    n_fail_tie = 0
    n_fail_ros = 0
    thresh_1e3 = arb_rat(BigInt(1) // BigInt(1000))

    for row in rows
        q = parse_rat(row["q"])
        z_sat = Int(row["z_satoshi"])
        p_sat = p_satoshi_arb(q, z_sat)
        p_tie = p_nb_tie_exact(q, z_sat)
        p_ros = p_rosenfeld_exact(q, z_sat)
        p_tie_a = arb_rat(p_tie)
        p_ros_a = arb_rat(p_ros)

        assert_rel_match(p_sat, row["p_satoshi_2048"], 1e-15, "p_satoshi q=$q")
        assert_rel_match(p_tie_a, row["p_nb_tie_2048"], 1e-15, "p_nb_tie q=$q")
        assert_rel_match(p_ros_a, row["p_rosenfeld_2048"], 1e-15, "p_rosenfeld q=$q")

        arb_hi(p_sat) < arb_lo(thresh_1e3) || error("Satoshi row should be < 0.001 at q=$q")
        arb_lo(p_tie_a) > arb_hi(p_sat) || error("NB_tie must strictly exceed Satoshi Poisson at q=$q")
        row["satoshi_underestimates_nb_tie"] == true || error("Flag mismatch")

        fail_tie = p_tie > (BigInt(1) // BigInt(1000))
        fail_ros = p_ros > (BigInt(1) // BigInt(1000))
        fail_tie == Bool(row["satoshi_z_fails_nb_tie"]) || error("NB_tie fail flag mismatch")
        fail_ros == Bool(row["satoshi_z_fails_rosenfeld"]) || error("Rosenfeld fail flag mismatch")
        fail_tie && (n_fail_tie += 1)
        fail_ros && (n_fail_ros += 1)

        for i in 1:3
            eps = eps_rats[i]
            zt = Int(row["z_star_nb_tie"][i])
            zr = Int(row["z_star_rosenfeld"][i])
            p_nb_tie_exact(q, zt) < eps || error("z_star_nb_tie upper failed at q=$q i=$i")
            p_nb_tie_exact(q, zt - 1) >= eps || error("z_star_nb_tie lower failed at q=$q i=$i")
            p_rosenfeld_exact(q, zr) < eps || error("z_star_rosenfeld upper failed at q=$q i=$i")
            p_rosenfeld_exact(q, zr - 1) >= eps || error("z_star_rosenfeld lower failed at q=$q i=$i")
        end
    end

    n_fail_tie == 8 || error("Expected 8/8 NB_tie failures")
    n_fail_ros == 5 || error("Expected 5/8 Rosenfeld failures")
    println("[SEC11-ZERO] Verified 8/8 Satoshi rows (8/8 fail NB_tie, 5/8 fail Rosenfeld) + 48 exact z*: PASS")
end

@inline function phi_arb(q::Arb, d::Arb, th::Arb)::Arb
    p = ARB_ONE - q
    et = exp(th)
    return exp(-th + q * d * (et - ARB_ONE)) * p / (ARB_ONE - q * et)
end

@inline function dlogphi_arb(q::Arb, d::Arb, s::Arb)::Arb
    es = exp(s)
    return -ARB_ONE + q * d * es + (q * es) / (ARB_ONE - q * es)
end

function bracket_theta_star_arb(q_a::Arb, d_a::Arb)::Arb
    # High-precision bisection using Arb midpoints, then certified Arb ball enclosure
    lo = arb_str("1e-25")
    hi = -log(q_a) - arb_str("1e-25")
    # Extract clean Arf endpoints for bisection
    lo_f = arb_lo(lo)
    hi_f = arb_lo(hi)
    for _ in 1:230
        mid_a = (Arb(lo_f; prec=PREC) + Arb(hi_f; prec=PREC)) / ARB_TWO
        mid_f = arb_lo(mid_a)
        (mid_f == lo_f || mid_f == hi_f) && break
        val = phi_arb(q_a, d_a, Arb(mid_f; prec=PREC))
        if arb_hi(val) < Arf(1; prec=PREC)
            lo_f = mid_f
        elseif arb_lo(val) > Arf(1; prec=PREC)
            hi_f = mid_f
        else
            break
        end
    end
    th_lo_a = Arb(lo_f; prec=PREC)
    th_hi_a = Arb(hi_f; prec=PREC)
    arb_hi(phi_arb(q_a, d_a, th_lo_a)) < Arf(1; prec=PREC) || error("Lower theta* bracket failed")
    arb_lo(phi_arb(q_a, d_a, th_hi_a)) > Arf(1; prec=PREC) || error("Upper theta* bracket failed")
    arb_lo(ARB_ONE - q_a * exp(th_hi_a)) > Arf(0; prec=PREC) || error("Domain pole violated")
    return Arb((lo_f, hi_f); prec=PREC)
end

function bracket_chernoff_base_arb(q_a::Arb, d_a::Arb, th_hi_f::Arf)::Arb
    lo_f = arb_lo(arb_str("1e-25"))
    hi_f = th_hi_f
    for _ in 1:230
        mid_a = (Arb(lo_f; prec=PREC) + Arb(hi_f; prec=PREC)) / ARB_TWO
        mid_f = arb_lo(mid_a)
        (mid_f == lo_f || mid_f == hi_f) && break
        val = dlogphi_arb(q_a, d_a, Arb(mid_f; prec=PREC))
        if arb_hi(val) < Arf(0; prec=PREC)
            lo_f = mid_f
        elseif arb_lo(val) > Arf(0; prec=PREC)
            hi_f = mid_f
        else
            break
        end
    end
    arb_hi(dlogphi_arb(q_a, d_a, Arb(lo_f; prec=PREC))) < Arf(0; prec=PREC) || error("Chernoff lower bracket failed")
    arb_lo(dlogphi_arb(q_a, d_a, Arb(hi_f; prec=PREC))) > Arf(0; prec=PREC) || error("Chernoff upper bracket failed")
    return phi_arb(q_a, d_a, Arb((lo_f, hi_f); prec=PREC))
end

function eval_bounded_delay_oz_arb(q_a::Arb, d_a::Arb, is_zero_d::Bool, th_a::Arb, cstar_a::Arb, z::Int, is_tie::Bool)::Arb
    p_a = ARB_ONE - q_a
    M = is_tie ? (z - 1) : z
    M0 = M

    pois = Vector{Arb}(undef, is_zero_d ? 1 : (M + 1))
    if is_zero_d
        pois[1] = ARB_ONE
    else
        lam = q_a * arb_int(z) * d_a
        pois[1] = exp(-lam)
        for j in 1:M
            pois[j + 1] = pois[j] * lam / arb_int(j)
        end
    end

    nb = Vector{Arb}(undef, M + 1)
    nb[1] = p_a ^ z
    for m in 1:M
        nb[m + 1] = nb[m] * arb_int(z + m - 1) * q_a / arb_int(m)
    end

    B = Vector{Arb}(undef, M + 1)
    B[1] = nb[1]
    for m in 1:M
        B[m + 1] = B[m] + nb[m + 1]
    end

    eth = exp(th_a)
    em = ARB_ONE
    E = Vector{Arb}(undef, M + 1)
    E[1] = nb[1]
    for m in 1:M
        em = em * eth
        E[m + 1] = E[m] + nb[m + 1] * em
    end

    em_step = exp(-th_a * arb_int(M0))
    s1 = ARB_ZERO
    s2 = ARB_ZERO
    j_max = is_zero_d ? 0 : M
    for j in 0:j_max
        pj = pois[j + 1]
        idx = M - j + 1
        s1 += pj * B[idx]
        s2 += pj * em_step * E[idx]
        em_step = em_step * eth
    end
    return (ARB_ONE - s1) + cstar_a * s2
end

function verify_section11_bounded_delay(data_dir::String)
    doc = JSON.parsefile(joinpath(data_dir, "section11_bounded_delay_table.json"))
    rows = doc["rows"]
    length(rows) == 40 || error("Expected 40 bounded-delay rows")
    grid=Set((i//20,d) for i in 2:9 for d in (0,1//60,1//20,1//10,1//5))
    @assert Set((parse_rat(r["q"]),parse_rat(r["delta"])) for r in rows)==grid
    @assert all(length(r[key])==3 && all(z->z isa Integer && z>0,r[key])
                for r in rows for key in ("z_tie","z_strict"))
    eps_arbs = [arb_rat(BigInt(1) // BigInt(10)^3),
                arb_rat(BigInt(1) // BigInt(10)^6),
                arb_rat(BigInt(1) // BigInt(10)^9)]
    n_z = 0
    for row in rows
        q_r = parse_rat(row["q"])
        d_r = parse_rat(row["delta"])
        drift_poly = d_r * q_r * q_r - (BigInt(2) + d_r) * q_r + BigInt(1)
        (drift_poly > 0) == Bool(row["safe"]) || error("Safe flag mismatch")
        Bool(row["safe"]) || error("Expected safe=true")

        q_a = arb_rat(q_r)
        d_a = arb_rat(d_r)
        p_a = ARB_ONE - q_a
        qmax_a = ARB_TWO / (ARB_TWO + d_a + sqrt(ARB_FOUR + d_a * d_a))
        arb_hi(q_a) < arb_lo(qmax_a) || error("q >= q_max")
        assert_rel_match(qmax_a, row["q_max_2048"], 1e-15, "q_max d=$d_r")

        th_a = bracket_theta_star_arb(q_a, d_a)
        cstar_a = (ARB_ONE - q_a * exp(th_a)) / p_a
        ch_a = bracket_chernoff_base_arb(q_a, d_a, arb_hi(th_a))

        assert_rel_match(th_a, row["theta_star_2048"], 1e-13, "theta* d=$d_r q=$q_r")
        assert_rel_match(cstar_a, row["c_star_2048"], 1e-10, "c* d=$d_r q=$q_r")
        assert_rel_match(ch_a, row["chernoff_base_2048"], 1e-10, "chernoff d=$d_r q=$q_r")

        is_zero_d = (d_r == 0)
        for (is_tie, key) in ((true, "z_tie"), (false, "z_strict"))
            for i in 1:3
                z = Int(row[key][i])
                eps_a = eps_arbs[i]
                b_z = eval_bounded_delay_oz_arb(q_a, d_a, is_zero_d, th_a, cstar_a, z, is_tie)
                b_zm1 = eval_bounded_delay_oz_arb(q_a, d_a, is_zero_d, th_a, cstar_a, z - 1, is_tie)
                arb_hi(b_z) < arb_lo(eps_a) || error("Upper bound failed: d=$d_r q=$q_r tie=$is_tie z=$z")
                arb_lo(b_zm1) >= arb_hi(eps_a) || error("Tightness failed: d=$d_r q=$q_r tie=$is_tie z-1=$(z-1)")
                n_z += 1
            end
        end
    end
    println("[SEC11-DELAY] Verified 40/40 (delta,q) regimes and $n_z/240 certified z* in 256-bit FLINT-Arb: PASS")
end

function r_sm1_exact(a::Rational{BigInt}, g::Rational{BigInt})::Rational{BigInt}
    one_r = BigInt(1) // BigInt(1)
    num = a * (one_r - a)^2 * (BigInt(4) * a + g * (one_r - BigInt(2) * a)) - a^3
    den = one_r - a * (one_r + (BigInt(2) - a) * a)
    return num / den
end

function verify_section6_all(data_dir::String, lean_file::String)
    # 1. 17 Bellman sandwiches
    sand = JSON.parsefile(joinpath(data_dir, "section6_bellman_sandwiches.json"))
    rows = sand["sandwiches"]
    length(rows) == 17 || error("Expected 17 Bellman sandwiches")
    @assert [r["alpha"]*" "*r["gamma"] for r in rows] == ["1/4 1/2", "1/6 3/4", "3/10 1/4", "8/25 0", "1/3 0", "1/4 1", "3/10 1/2", "3/10 1", "7/20 0", "7/20 1/2", "7/20 1", "2/5 0", "2/5 1/2", "2/5 1", "9/20 0", "9/20 1/2", "9/20 1"]
    foreach(check_bounds,rows)
    @assert count(r->r["honest_is_optimal"],rows)==2
    println("[SEC6-BELLMAN] 17 policies, invariant measures and dual bounds: PASS")

    # 2. 73-state witness parsed directly from Lean file
    lean_txt = read(lean_file, String)
    mu_m = match(r"def muInt6D : Array Int := #\[(.*?)\]"s, lean_txt)
    tr_m = match(r"def trans6D : Array .*? := #\[(.*?)\]"s, lean_txt)
    (mu_m !== nothing && tr_m !== nothing) || error("Failed to parse 73-state witness")
    mu = [parse(BigInt, strip(x)) for x in split(mu_m.captures[1], ',') if !isempty(strip(x))]
    tr = [(parse(Int, m.captures[1]), parse(Int, m.captures[2]),
           parse(BigInt, m.captures[3]), parse(BigInt, m.captures[4]))
          for m in eachmatch(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", tr_m.captures[1])]
    (length(mu) == 73 && length(tr) == 73) || error("Expected 73 states")
    all(w -> w >= 0, mu) && sum(mu) > 0 || error("Invalid weights")

    in_sums = fill(BigInt(0), 73)
    e_att = BigInt(0)
    e_tot = BigInt(0)
    for i in 1:73
        w = mu[i]
        d1, d2, ra, rt = tr[i]
        in_sums[d1 + 1] += w
        in_sums[d2 + 1] += BigInt(2) * w
        e_att += w * ra
        e_tot += w * rt
    end
    for i in 1:73
        BigInt(3) * mu[i] == in_sums[i] || error("Stationarity failed at state $(i-1)")
    end
    rho_73 = e_att // e_tot
    rho_73 > (BigInt(1) // BigInt(3)) || error("Expected rho_73 > 1/3")
    labels=Dict(0=>(1,0),1=>(0,1))
    edges=[Tuple[] for _ in mu]
    for (i,(l,r,x,y)) in enumerate(tr)
        a,h=labels[i-1]
        if x>0
            @assert x==y==h+1 && a>h
            a,h=a-h-1,0
        elseif y>0
            @assert h==y
            a=h=0
        end
        @assert get!(labels,l,(a+1,h))==(a+1,h)
        @assert get!(labels,r,(a,h+1))==(a,h+1)
        push!(edges[i],(l+1,1//3,x,0,y),(r+1,2//3,x,0,y))
    end
    @assert check_flow(mu .// mu[1],edges)[1]==rho_73==33412881968742139//100068742903403259
    println("[SEC6-73STATE] Verified 73-state exact Rational{BigInt} stationarity & rho = $(Float64(rho_73)) > 1/3: PASS")

    # 2b. Verify Theorem 6C core + seam Bellman inequalities at (1/4, 1/2) in exact Rational{BigInt}
    core_m = match(r"def vCore6C \(a h f : Nat\) : Q :=\s*match a, h, f with(.*?)\|\s*_,\s*_,\s*_\s*=>"s, lean_txt)
    core_m !== nothing || error("Failed to parse vCore6C")
    v_core = Dict{NTuple{3,Int},Rational{BigInt}}()
    for m in eachmatch(r"\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*\S(-?\d+),\s*(\d+),\s*by decide\S", core_m.captures[1])
        a = parse(Int, m.captures[1])
        h = parse(Int, m.captures[2])
        f = parse(Int, m.captures[3])
        v_core[(a, h, f)] = parse(BigInt, m.captures[4]) // parse(BigInt, m.captures[5])
    end
    length(v_core) > 100 || error("Expected >100 core cells")
    u_plane(a, h) = BigInt(9 * a - 3 * h - 3) // BigInt(8)
    v_tail(a, h) = (BigInt(-h) // BigInt(4)) + (BigInt(h + 1) // (BigInt(3) ^ (h - a + 1)))
    v_diag_match(h) = BigInt(5 * h + 1) // BigInt(12)
    function eval_6c(a, h, f)
        if a <= 6 && h <= 6
            return get(v_core, (a, h, f), BigInt(0) // BigInt(1))
        elseif a > h
            return u_plane(a, h)
        elseif a < h || f == 0
            return v_tail(a, h)
        else
            return max(v_tail(a, h), v_diag_match(h))
        end
    end
    (eval_6c(0, 0, 0) == 0 && eval_6c(0, 1, 1) == (BigInt(-1) // BigInt(4))) || error("6C anchor mismatch")
    checked_ineq = 0
    for a in 0:8, h in 0:8, f in 0:2
        (f == 2 && (a < h || h == 0)) && continue
        cur = eval_6c(a, h, f)
        (BigInt(-h) // BigInt(4)) <= cur || error("6C adopt failed at ($a,$h,$f)")
        checked_ineq += 1
        if a > h
            (BigInt(3 * (h + 1)) // BigInt(4)) + eval_6c(a - h - 1, 0, 0) <= cur || error("6C override failed")
            checked_ineq += 1
        end
        if f != 2
            rhs = (BigInt(1) // BigInt(4)) * eval_6c(a + 1, h, 0) + (BigInt(3) // BigInt(4)) * eval_6c(a, h + 1, 1)
            rhs <= cur || error("6C wait_IR failed")
            checked_ineq += 1
        else
            rhs = (BigInt(1) // BigInt(4)) * eval_6c(a + 1, h, 2) +
                  (BigInt(3) // BigInt(8)) * ((BigInt(3 * h) // BigInt(4)) + eval_6c(a - h, 1, 1)) +
                  (BigInt(3) // BigInt(8)) * eval_6c(a, h + 1, 1)
            rhs <= cur || error("6C wait_A failed")
            checked_ineq += 1
        end
        if f == 1 && a >= h && h >= 1
            eval_6c(a, h, 2) <= cur || error("6C match failed")
            checked_ineq += 1
        end
    end
    for d in 1:6
        v_core[(d, 0, 0)] <= u_plane(d, 0) || error("T3 (d,0,0) failed")
        v_core[(d, 1, 1)] <= u_plane(d, 1) || error("T3 (d,1,1) failed")
    end
    println("[SEC6-6CDUAL] Verified $checked_ineq exact Rational{BigInt} core+seam Bellman inequalities at (1/4, 1/2): PASS")

    # 3. 2-miner Nash equilibria (6 games)
    g2 = JSON.parsefile(joinpath(data_dir, "section6_two_miner_nash.json"))
    length(g2["games"]) == 6 || error("Expected 6 two-miner games")
    one_r = BigInt(1) // BigInt(1)
    @assert [t["alpha1"]*" "*t["alpha2"]*" "*t["gamma"] for t in g2["games"]] == ["1/5 1/5 0", "1/4 1/4 1/2", "3/10 3/10 1/2", "7/20 7/20 0", "7/20 7/20 1/2", "2/5 1/4 1/2"]
    for gm in g2["games"]
        a1 = parse_rat(gm["alpha1"])
        a2 = parse_rat(gm["alpha2"])
        g = parse_rat(gm["gamma"])
        check_game(gm,a1,a2,g)
        r1 = r_sm1_exact(a1, g)
        r2 = r_sm1_exact(a2, g)
        u2_sh = (a2 / (one_r - a1)) * (one_r - r1)
        u1_hs = (a1 / (one_r - a2)) * (one_r - r2)
        u1_ss = parse_rat(gm["u_sm_sm"][1])
        u2_ss = parse_rat(gm["u_sm_sm"][2])

        hh_nash = (r1 <= a1) && (r2 <= a2)
        sm_h_nash = (r1 >= a1) && (u2_sh >= u2_ss)
        h_sm_nash = (u1_hs >= u1_ss) && (r2 >= a2)
        sm_sm_nash = (u1_ss >= u1_hs) && (u2_ss >= u2_sh)
        miners_dilemma = sm_sm_nash && (u1_ss < a1) && (u2_ss < a2)

        hh_nash == Bool(gm["hh_nash"]) || error("hh_nash mismatch")
        sm_h_nash == Bool(gm["sm_h_nash"]) || error("sm_h_nash mismatch")
        h_sm_nash == Bool(gm["h_sm_nash"]) || error("h_sm_nash mismatch")
        sm_sm_nash == Bool(gm["sm_sm_nash"]) || error("sm_sm_nash mismatch")
        miners_dilemma == Bool(gm["miners_dilemma"]) || error("miners_dilemma mismatch")
    end
    println("[SEC6-NASH] Verified 6/6 exact Rational{BigInt} 2-miner SM1 Nash equilibria: PASS")

    # 4. Upgrades 6A & 6B
    upg = JSON.parsefile(joinpath(data_dir, "section6_hardened_upgrades.json"))
    model=upg["upgrade_6a"]
    @assert model["model"]=="conditional_expected_credit"
    a=parse_rat(model["alpha"])
    @assert a==49//100 && [e["p_c"] for e in model["examples"]]==["0","1/100","1/2"]
    for e in model["examples"]
        @assert parse_rat(e["rho_upper"])==a/(1-parse_rat(e["p_c"])*(1-a))
    end

    length(upg["upgrade_6b"]) == 3 || error("Expected 3 Upgrade 6B rows")
    for row in upg["upgrade_6b"]
        phi = parse_rat(row["phi"])
        eps = parse_rat(row["eps"])
        w_max = parse_rat(row["w_max"])
        eps > 0 || error("eps <= 0")
        eps < phi / (one_r + phi) || error("eps >= phi/(1+phi)")
        w_max == one_r - phi || error("w_max mismatch")
        Bool(row["certified"]) || error("certified flag false")
        vr = eps * eps + phi * (one_r - eps)^2 / (BigInt(2) - phi)
        assert_rel_match(arb_rat(vr), row["variance_ratio"], 1e-8, "6B vr phi=$phi")
    end
    println("[SEC6-UPGRADES] Verified Upgrade 6A conditional examples & Upgrade 6B exact variance ratios: PASS")
end

function main()
    t0 = time()
    repo_root = dirname(dirname(abspath(@__FILE__)))
    data_dir = length(ARGS) >= 1 ? ARGS[1] : joinpath(repo_root, "data")
    lean_file = joinpath(repo_root, "lean", "Nakamoto2", "Section6Bellman.lean")

    println("=== Independent Julia 1.13 Verifier (Rational{BigInt} + 256-Bit FLINT-Arb) ===")
    verify_sha256sums(data_dir)
    verify_section11_zero_delay(data_dir)
    verify_section11_bounded_delay(data_dir)
    verify_section6_all(data_dir, lean_file)
    println("=== ALL CHECKS PASSED in $(round(time() - t0; digits=2))s ===")
end

main()
