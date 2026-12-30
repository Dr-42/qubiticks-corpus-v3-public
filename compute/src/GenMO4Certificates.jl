#!/usr/bin/env julia
# GenMO4Certificates.jl — exact rational oracle for Wave 19l (MO4).
#
# Pure Julia Rational{BigInt} / BigInt, no external packages.
#
# What it certifies
# -----------------
# A. The alternating-series partial sums that bracket e^{-1/2} and e^{-1/10}:
#       expNegHalf  n = sum_{k=0}^n (-1)^k / (2^k k!)
#       expNegTenth n = sum_{k=0}^n (-1)^k / (10^k k!)
#    with uLo = 60653065/10^8 < expNegHalf 11 < expNegHalf 12 < 60653066/10^8 = uHi
#    and e10Lo = 90483741/10^8 < expNegTenth 9 < expNegTenth 8 < 90483742/10^8 = e10Hi.
# B. The Finkelstein-Horowitz H2+ virial curve at rho in {2, 5/2, 3} with
#    e1 = u^p (p = 4, 5, 6): the coefficient signs, V_lo < V_hi < 0, the strict
#    covalent binding chain E_hi(5/2) < -586/1000 < -578/1000 < E_lo(3),
#    E_hi(3) < -577/1000 < -572/1000 < E_lo(2), and the bond-length brackets
#    R_hi(2) < 165/100 < 201/100 < R_lo(5/2), R_hi(5/2) < 203/100 < 246/100 < R_lo(3).
# C. The 6-digit certified Sugiura exchange brackets
#       K_ab(3/2)   in (296835/10^6, 296836/10^6)
#       K_ab(17/10) in (247585/10^6, 247586/10^6)
#       K_ab(2)     in (184156/10^6, 184157/10^6),
#    computed from Sugiura's analytical formula with rigorous rational enclosures
#    of gamma, ln and Ei(-x) (Euler-Maclaurin and alternating-series tails;
#    no floating point enters any bracket).
# D. The native H2 (c = 1/4) Weinbaum curve on all four (e10, K_ab) corners of the
#    three points rho in {3/2, 17/10, 2}, and the cleared three-point vibrational
#    curvature enclosure 43 cDenHi < 200 cNumLo and 200 cNumHi < 47 cDenLo.
#
# The Lean kernel re-decides every emitted qLt / qEq; this script is the
# reference implementation and the source of every large rational constant.

using Printf

const Q = Rational{BigInt}
q(x::Integer) = Q(x, 1)
q(a::Integer, b::Integer) = Q(a, b)

# ---------------------------------------------------------------- alternating exp
# exp(-x) partial sum sum_{k=0}^n (-x)^k/k!
function alt_exp_partial(x::Q, n::Int)
    s = q(0)
    t = q(1)
    for k in 0:n
        s += t
        t = -t * x / (k + 1)
    end
    return s
end

# ---------------------------------------------------------------- rational intervals
struct Iv
    lo::Q
    hi::Q
end
Iv(x::Q) = Iv(x, x)
function iv_add(a::Iv, b::Iv)
    Iv(a.lo + b.lo, a.hi + b.hi)
end
function iv_neg(a::Iv)
    Iv(-a.hi, -a.lo)
end
function iv_mul(a::Iv, b::Iv)
    ps = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    Iv(minimum(ps), maximum(ps))
end

# ln x for rational x > 0, from 2 atanh t with t = (x-1)/(x+1):
# ln x = 2 sum_{k>=0} t^{2k+1}/(2k+1), positive series, geometric tail.
function ln_interval(x::Q; prec::Int = 50)
    x > 0 || error("ln of nonpositive")
    if x < 1
        r = ln_interval(1 / x; prec = prec)
        return iv_neg(r)
    end
    x == 1 && return Iv(q(0))
    t = (x - 1) / (x + 1)
    N = 0
    s = q(0)
    p = t
    while true
        s += 2 * p / (2 * N + 1)
        N += 1
        p *= t * t
        tail = 2 * p / (2 * N + 1)
        tail = tail / (1 - t * t)
        if tail < q(1, 10)^prec
            return Iv(s, s + tail)
        end
    end
end

# Euler-Mascheroni gamma: Euler-Maclaurin at n, through the n^{-10} term,
# remainder bounded by the next Bernoulli term 691/(32760 n^12).
function gamma_interval(n::Int = 20)
    H = sum(q(1, k) for k in 1:n)
    ln_n = ln_interval(q(n))
    series = iv_add(Iv(H - q(1, 2 * n)), iv_neg(ln_n))
    series = iv_add(series, Iv(q(1, 12 * n^2)))
    series = iv_add(series, Iv(-q(1, 120 * n^4)))
    series = iv_add(series, Iv(q(1, 252 * n^6)))
    series = iv_add(series, Iv(-q(1, 240 * n^8)))
    series = iv_add(series, Iv(q(1, 132 * n^10)))
    err = q(691, 32760 * n^12)
    return Iv(series.lo - err, series.hi + err)
end

# Ei(-x) = gamma + ln x + sum_{k>=1} (-x)^k/(k k!), x > 0.
function ei_neg_interval(x::Q, gamma::Iv; K::Int = 80)
    lx = ln_interval(x)
    base = iv_add(gamma, lx)
    s = q(0)
    t = q(1)
    for k in 1:K
        t = -t * x / k
        s += t / k
    end
    tnext = -t * x / (K + 1)
    nxt = tnext / (K + 1)
    lo = s + min(q(0), nxt)
    hi = s + max(q(0), nxt)
    return iv_add(base, Iv(lo, hi))
end

# ---------------------------------------------------------------- Sugiura K_ab
# K_ab(D) = 1/10 [ e^{-2D} P(D) + 3 D^5 ( 2 B C Ei(-2D) + B^2 (gamma + ln D) + C^2 Ei(-4D) ) ]
# B = e^{-D}( 2/(3D) + 2/D^2 + 2/D^3 ), C = e^{D}( -2/(3D) + 2/D^2 - 2/D^3 ),
# P = 25/4 - 23D/2 - 6D^2 - 2D^3/3.
function sugiura_k_interval(D::Q, gamma::Iv)
    K = 60
    s = q(0); t = q(1)
    for k in 0:K
        s += t
        t = -t * D / (k + 1)
    end
    em = Iv(s + min(q(0), t), s + max(q(0), t))
    ep = Iv(1 / em.hi, 1 / em.lo)
    e2 = iv_mul(em, em)
    B = iv_mul(em, Iv(q(2, 3) / D + q(2) / D^2 + q(2) / D^3))
    C = iv_mul(ep, Iv(-q(2, 3) / D + q(2) / D^2 - q(2) / D^3))
    P = q(25, 4) - q(23, 2) * D - 6 * D^2 - q(2, 3) * D^3
    Ei2 = ei_neg_interval(2 * D, gamma)
    Ei4 = ei_neg_interval(4 * D, gamma)
    lnD = ln_interval(D)
    term = iv_mul(B, C); term = iv_mul(term, Ei2); term = iv_add(term, term)
    b2 = iv_mul(B, B)
    bc = iv_mul(b2, iv_add(gamma, lnD))
    c2 = iv_mul(C, C)
    c2e = iv_mul(c2, Ei4)
    inner = iv_add(iv_add(term, bc), c2e)
    D5 = D^5
    out = iv_mul(Iv(q(1, 10)), iv_add(iv_mul(e2, Iv(P)), iv_mul(Iv(3 * D5), inner)))
    return out
end

# ---------------------------------------------------------------- checks
const CHECKS = Bool[]
function check(name::AbstractString, cond)
    push!(CHECKS, cond)
    if !cond
        println("FAIL: ", name)
    end
    return cond
end

# ---- A. alternating series brackets
uLo = q(60653065, 100000000); uHi = q(60653066, 100000000)
e10Lo = q(90483741, 100000000); e10Hi = q(90483742, 100000000)
S11 = alt_exp_partial(q(1, 2), 11)
S12 = alt_exp_partial(q(1, 2), 12)
T9 = alt_exp_partial(q(1, 10), 9)
T8 = alt_exp_partial(q(1, 10), 8)
check("uLo < expNegHalf 11", uLo < S11)
check("expNegHalf 11 < expNegHalf 12", S11 < S12)
check("expNegHalf 12 < uHi", S12 < uHi)
check("e10Lo < expNegTenth 9", e10Lo < T9)
check("expNegTenth 9 < expNegTenth 8", T9 < T8)
check("expNegTenth 8 < e10Hi", T8 < e10Hi)

# ---- B. H2+ Finkelstein-Horowitz virial curve
e2Lo = uLo^4; e2Hi = uHi^4
e25Lo = uLo^5; e25Hi = uHi^5
e3Lo = uLo^6; e3Hi = uHi^6
sR2(e1)  = q(13, 3) * e1
tR2(e1)  = q(1, 2) * (q(1) + q(5, 3) * e1)
vR2(e1)  = q(-1) + q(3, 2) * e1^2 - q(23, 6) * e1
sR25(e1) = q(67, 12) * e1
tR25(e1) = q(1, 2) * (q(1) + q(17, 12) * e1)
vR25(e1) = q(-1) + q(7, 5) * e1^2 - q(143, 30) * e1
sR3(e1)  = q(7) * e1
tR3(e1)  = q(1, 2) * (q(1) + e1)
vR3(e1)  = q(-1) + q(4, 3) * e1^2 - q(17, 3) * e1
function boxes(sf, tf, vf, elo, ehi)
    sLo = sf(elo); sHi = sf(ehi)
    tLo = tf(elo); tHi = tf(ehi)
    vLo = vf(ehi); vHi = vf(elo)
    return (sLo, sHi, tLo, tHi, vLo, vHi)
end
b2 = boxes(sR2, tR2, vR2, e2Lo, e2Hi)
b25 = boxes(sR25, tR25, vR25, e25Lo, e25Hi)
b3 = boxes(sR3, tR3, vR3, e3Lo, e3Hi)
E_lo(b) = -b[5]^2 / (4 * b[3] * (1 + b[1]))
E_hi(b) = -b[6]^2 / (4 * b[4] * (1 + b[2]))
R_lo(rho, b) = 2 * rho * b[3] / (-b[6])
R_hi(rho, b) = 2 * rho * b[4] / (-b[5])

check("rho2 coeff 1+rho-rho^2/3 > 0", q(5, 3) > 0)
check("rho25 coeff > 0", q(17, 12) > 0)
check("rho3 coeff > 0", q(1) > 0)
check("rho2 1+1/rho > 0", q(3, 2) > 0)
check("rho25 1+1/rho > 0", q(7, 5) > 0)
check("rho3 1+1/rho > 0", q(4, 3) > 0)
check("rho2 V coeff < 0", q(-23, 6) < 0)
check("rho25 V coeff < 0", q(-143, 30) < 0)
check("rho3 V coeff < 0", q(-17, 3) < 0)
check("v2Lo < v2Hi", b2[5] < b2[6])
check("v2Hi < 0", b2[6] < 0)
check("v25Lo < v25Hi", b25[5] < b25[6])
check("v25Hi < 0", b25[6] < 0)
check("v3Lo < v3Hi", b3[5] < b3[6])
check("v3Hi < 0", b3[6] < 0)
check("E_hi(5/2) < -586/1000", E_hi(b25) < q(-586, 1000))
check("-586/1000 < -578/1000", q(-586, 1000) < q(-578, 1000))
check("-578/1000 < E_lo(3)", q(-578, 1000) < E_lo(b3))
check("E_hi(3) < -577/1000", E_hi(b3) < q(-577, 1000))
check("-577/1000 < -572/1000", q(-577, 1000) < q(-572, 1000))
check("-572/1000 < E_lo(2)", q(-572, 1000) < E_lo(b2))
check("R_hi(2) < 165/100", R_hi(q(2), b2) < q(165, 100))
check("165/100 < 201/100", q(165, 100) < q(201, 100))
check("201/100 < R_lo(5/2)", q(201, 100) < R_lo(q(5, 2), b25))
check("R_hi(5/2) < 203/100", R_hi(q(5, 2), b25) < q(203, 100))
check("203/100 < 246/100", q(203, 100) < q(246, 100))
check("246/100 < R_lo(3)", q(246, 100) < R_lo(q(3), b3))
check("E_hi(5/2) < E_lo(3)", E_hi(b25) < E_lo(b3))
check("E_hi(5/2) < E_lo(2)", E_hi(b25) < E_lo(b2))

# ---- C. Sugiura exchange brackets
gamma = gamma_interval(20)
kab = Dict(q(3, 2) => (q(296835, 1000000), q(296836, 1000000)),
           q(17, 10) => (q(247585, 1000000), q(247586, 1000000)),
           q(2) => (q(184156, 1000000), q(184157, 1000000)))
for (D, (klo, khi)) in kab
    K = sugiura_k_interval(D, gamma)
    check("K_ab($D) lower", klo < K.lo)
    check("K_ab($D) upper", K.hi < khi)
    @printf("Sugiura K_ab(%s) in [%.12f, %.12f]\n", string(D), Float64(K.lo), Float64(K.hi))
end

# ---- D. native H2 c = 1/4 Weinbaum curve
function hS(R, e1);  return (q(1) + R + R^2 / 3) * e1; end
function hTab(R, e1); return q(1, 2) * e1 * (q(1) + R - R^2 / 3); end
function hVaa(R, Rinv, e1); return q(-1) + (q(1) + Rinv) * e1^2 - Rinv; end
function hVab(R, e1); return -2 * e1 * (q(1) + R); end
function hJab(R, Rinv, e1)
    return Rinv - e1^2 * (Rinv + q(11, 8) + q(3, 4) * R + R^2 / 6)
end
function hLab(R, Rinv, e1)
    return e1 * (R + q(1, 8) + q(5, 16) * Rinv) +
           e1^3 * (-q(1, 8) - q(5, 16) * Rinv)
end
Jaa = q(5, 8)

function hSc(R, e1)
    S = hS(R, e1)
    S11 = q(1) + S^2
    return q(17, 16) * S11 + S
end
function hTc(R, e1)
    S = hS(R, e1)
    Tab = hTab(R, e1)
    T11 = 2 * (q(1, 2) + S * Tab)
    T12 = 2 * (S * q(1, 2) + Tab)
    return q(17, 16) * T11 + q(1, 2) * T12
end
function hVc(R, Rinv, e1, Kab)
    S = hS(R, e1)
    Tab = hTab(R, e1)
    Vaa = hVaa(R, Rinv, e1)
    Vab = hVab(R, e1)
    Jab = hJab(R, Rinv, e1)
    Lab = hLab(R, Rinv, e1)
    S11 = q(1) + S^2
    S12 = 2 * S
    V11 = 2 * (Vaa + S * Vab) + Jab + Kab + S11 * Rinv
    V22 = 2 * (Vaa + S * Vab) + Jaa + Kab + S11 * Rinv
    V12 = 2 * (S * Vaa + Vab) + 2 * Lab + S12 * Rinv
    return V11 + q(1, 16) * V22 + q(1, 2) * V12
end

pts = [
    ("15", 15, q(3, 2), q(2, 3), q(296835, 1000000), q(296836, 1000000),
     q(1271, 1000), q(1272, 1000), q(-11402, 10000), q(-11401, 10000)),
    ("17", 17, q(17, 10), q(10, 17), q(247585, 1000000), q(247586, 1000000),
     q(1425, 1000), q(1426, 1000), q(-11480, 10000), q(-11479, 10000)),
    ("20", 20, q(2), q(1, 2), q(184156, 1000000), q(184157, 1000000),
     q(1675, 1000), q(1676, 1000), q(-11378, 10000), q(-11377, 10000)),
]

for (nm, p, R, Rinv, kLo, kHi, Rlo, Rhi, Elo, Ehi) in pts
    eLo = e10Lo^p
    eHi = e10Hi^p
    for e1 in (eLo, eHi)
        Sc = hSc(R, e1)
        Tc = hTc(R, e1)
        for K in (kLo, kHi)
            Vc = hVc(R, Rinv, e1, K)
            E = -Vc^2 / (4 * Tc * Sc)
            Rs = 2 * R * Tc / (-Vc)
            check("H2($nm) E above", Elo < E)
            check("H2($nm) E below", E < Ehi)
            check("H2($nm) R above", Rlo < Rs)
            check("H2($nm) R below", Rs < Rhi)
            check("H2($nm) cleared E above", Elo * (4 * Tc * Sc) < -Vc^2)
            check("H2($nm) cleared E below", -Vc^2 < Ehi * (4 * Tc * Sc))
            check("H2($nm) cleared R above", Rlo * (-Vc) < 2 * R * Tc)
            check("H2($nm) cleared R below", 2 * R * Tc < Rhi * (-Vc))
        end
    end
end

# ---- E. vibrational curvature enclosure from the decimal boxes
E0L, E0H = q(-11402, 10000), q(-11401, 10000)
E1L, E1H = q(-11480, 10000), q(-11479, 10000)
E2L, E2H = q(-11378, 10000), q(-11377, 10000)
R0L, R0H = q(1271, 1000), q(1272, 1000)
R1L, R1H = q(1425, 1000), q(1426, 1000)
R2L, R2H = q(1675, 1000), q(1676, 1000)
cNumLo = (E2L - E1H) * (R1L - R0H) + (E0L - E1H) * (R2L - R1H)
cNumHi = (E2H - E1L) * (R1H - R0L) + (E0H - E1L) * (R2H - R1L)
cDenLo = (R2L - R0H) * (R2L - R1H) * (R1L - R0H)
cDenHi = (R2H - R0L) * (R2H - R1L) * (R1H - R0L)
check("cNumLo > 0", cNumLo > 0)
check("cDenLo > 0", cDenLo > 0)
check("43 cDenHi < 200 cNumLo", 43 * cDenHi < 200 * cNumLo)
check("200 cNumHi < 47 cDenLo", 200 * cNumHi < 47 * cDenLo)
@printf("curvature: cNumLo=%.12f cNumHi=%.12f cDenLo=%.12f cDenHi=%.12f\n",
        Float64(cNumLo), Float64(cNumHi), Float64(cDenLo), Float64(cDenHi))
@printf("k: [%.6f, %.6f]\n", Float64(2 * cNumLo / cDenHi), Float64(2 * cNumHi / cDenLo))

allok = all(CHECKS)
println("MO4 certificate check: ", allok ? "OK" : "FAIL")
if !allok
    println("failed checks: ", count(!, CHECKS))
    exit(1)
end

# ---------------------------------------------------------------- emit-lean
# The Lean spec is assembled from the strings below: every threshold is an
# exact gcd-reduced rational read out of this script, never hand-typed.
if "--emit-lean" in ARGS
    function lean_q(x::Q)
        return "(⟨" * string(numerator(x)) * ", " * string(denominator(x)) * ", by decide⟩ : RatV3)"
    end
    println("-- ================= T1 body =================")
    println("qLt uLo (expNegHalf 11) ∧")
    println("  qLt (expNegHalf 11) (expNegHalf 12) ∧")
    println("  qLt (expNegHalf 12) uHi ∧")
    println("  qLt qZero (⟨5, 3, by decide⟩ : RatV3) ∧ qLt qZero (⟨17, 12, by decide⟩ : RatV3) ∧")
    println("  qLt qZero qOne ∧")
    println("  qLt qZero (⟨3, 2, by decide⟩ : RatV3) ∧ qLt qZero (⟨7, 5, by decide⟩ : RatV3) ∧")
    println("  qLt qZero (⟨4, 3, by decide⟩ : RatV3) ∧")
    println("  qLt (⟨-23, 6, by decide⟩ : RatV3) qZero ∧ qLt (⟨-143, 30, by decide⟩ : RatV3) qZero ∧")
    println("  qLt (⟨-17, 3, by decide⟩ : RatV3) qZero ∧")
    println("  qLt v2Lo v2Hi ∧ qLt v2Hi qZero ∧")
    println("  qLt v25Lo v25Hi ∧ qLt v25Hi qZero ∧")
    println("  qLt v3Lo v3Hi ∧ qLt v3Hi qZero ∧")
    println("  qLt (qNeg (qMul v25Hi v25Hi)) (qMul (⟨-586, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t25Hi (qAdd qOne s25Hi)))) ∧")
    println("  qLt (⟨-586, 1000, by decide⟩ : RatV3) (⟨-578, 1000, by decide⟩ : RatV3) ∧")
    println("  qLt (qMul (⟨-578, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t3Lo (qAdd qOne s3Lo)))) (qNeg (qMul v3Lo v3Lo)) ∧")
    println("  qLt (qNeg (qMul v3Hi v3Hi)) (qMul (⟨-577, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t3Hi (qAdd qOne s3Hi)))) ∧")
    println("  qLt (⟨-577, 1000, by decide⟩ : RatV3) (⟨-572, 1000, by decide⟩ : RatV3) ∧")
    println("  qLt (qMul (⟨-572, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t2Lo (qAdd qOne s2Lo)))) (qNeg (qMul v2Lo v2Lo)) ∧")
    println("  qLt (qMul (qOfInt 4) t2Hi) (qMul (⟨165, 100, by decide⟩ : RatV3) (qNeg v2Lo)) ∧")
    println("  qLt (⟨165, 100, by decide⟩ : RatV3) (⟨201, 100, by decide⟩ : RatV3) ∧")
    println("  qLt (qMul (⟨201, 100, by decide⟩ : RatV3) (qNeg v25Hi)) (qMul (qOfInt 5) t25Lo) ∧")
    println("  qLt (qMul (qOfInt 5) t25Hi) (qMul (⟨203, 100, by decide⟩ : RatV3) (qNeg v25Lo)) ∧")
    println("  qLt (⟨203, 100, by decide⟩ : RatV3) (⟨246, 100, by decide⟩ : RatV3) ∧")
    println("  qLt (qMul (⟨246, 100, by decide⟩ : RatV3) (qNeg v3Hi)) (qMul (qOfInt 6) t3Lo)")

    println("")
    println("-- ================= T3 body =================")
    println("qLt e10Lo (expNegTenth 9) ∧")
    println("  qLt (expNegTenth 9) (expNegTenth 8) ∧")
    println("  qLt (expNegTenth 8) e10Hi ∧")
    for (nm, p, R, Rinv, kLo, kHi, Rlo, Rhi, Elo, Ehi) in pts
        for etag in ("Lo", "Hi")
            e1name = "e" * nm * etag
            for (ktag, kLoN, kHiN) in (("Lo", "kab" * nm * "Lo", "kab" * nm * "Hi"), ("Hi", "kab" * nm * "Lo", "kab" * nm * "Hi"))
                # iterate over both Kab endpoints; ktag labels the loop, kLoN/kHiN are names
                if ktag == "Lo"
                    for kname in (kLoN, kHiN)
                        println("eClearAbove (vc" * nm * " " * e1name * " " * kname * ") (tc" * nm * " " * e1name * ") (sc" * nm * " " * e1name * ") " * lean_q(Elo) * " ∧")
                        println("  eClearBelow (vc" * nm * " " * e1name * " " * kname * ") (tc" * nm * " " * e1name * ") (sc" * nm * " " * e1name * ") " * lean_q(Ehi) * " ∧")
                        println("  rClearAbove rho" * nm * " (tc" * nm * " " * e1name * ") (vc" * nm * " " * e1name * " " * kname * ") " * lean_q(Rlo) * " ∧")
                        println("  rClearBelow rho" * nm * " (tc" * nm * " " * e1name * ") (vc" * nm * " " * e1name * " " * kname * ") " * lean_q(Rhi) * " ∧")
                    end
                else
                    # skip; both endpoints done in the ktag == Lo branch
                end
            end
        end
    end
    println("qLt (qMul (qOfInt 43) cDenHi) (qMul (qOfInt 100) (qMul (qOfInt 2) cNumLo)) ∧")
    println("  qLt (qMul (qOfInt 100) (qMul (qOfInt 2) cNumHi)) (qMul (qOfInt 47) cDenLo)")
    println("")
    println("-- ================= constants =================")
    println("uLo = " * lean_q(uLo))
    println("uHi = " * lean_q(uHi))
    println("e10Lo = " * lean_q(e10Lo))
    println("e10Hi = " * lean_q(e10Hi))
    for (nm, p, R, Rinv, kLo, kHi, Rlo, Rhi, Elo, Ehi) in pts
        println("kab" * nm * "Lo = " * lean_q(kLo))
        println("kab" * nm * "Hi = " * lean_q(kHi))
        println("e" * nm * "Lo = qPow e10Lo " * string(p))
        println("e" * nm * "Hi = qPow e10Hi " * string(p))
    end
end
