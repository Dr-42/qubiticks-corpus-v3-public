#!/usr/bin/env julia
# GenQB16CutCertificates.jl — pure-stdlib exact-rational telescoping certificate
# generator for Qubiticks/Era0/Strata1_Qubitic/QB16_DedekindCutPrecisionClosure.
#
# Emits and self-verifies gcd-reduced Rational{BigInt} partial-sum chains so the
# Lean kernel verifies true Dedekind-cut enclosures on BT3a.eCut, BT3a.ln2Cut,
# BT3a.ln3Cut, BT3a.piCut (15 digits each) and BT3a.log2Cut 3 (6 digits) with
# zero denominator blowup.
#
# Modes:
#   --check       self-verify every step and endpoint in exact Rational{BigInt}
#   --emit-lean   print private Lean helper definitions and step lists

using Printf

const R = Rational{BigInt}
r(x::Integer) = R(x, 1)
r(n::Integer, d::Integer) = R(n, d)

# Target endpoints (matching QB14 / QB16)
const E_LO15     = r(2718281828459045, 10^15)
const E_HI15     = r(2718281828459046, 10^15)
const LN2_LO15   = r(693147180559945, 10^15)
const LN2_HI15   = r(693147180559946, 10^15)
const LN3_LO15   = r(1098612288668109, 10^15)
const LN3_HI15   = r(1098612288668110, 10^15)
const PI_LO15    = r(3141592653589793, 10^15)
const PI_HI15    = r(3141592653589794, 10^15)
const LOG2_3_LO  = r(1054, 665)
const LOG2_3_HI  = r(1539, 971)

# Tiny-denominator continued-fraction convergents of pi/2
const X_PI_LO = r(122925461, 78256779)
const X_PI_HI = r(411557987, 262005952)

function fact_big(n::Int)::BigInt
    f = big(1)
    for k in 2:n
        f *= k
    end
    return f
end

# 1. eCut: eSum k = sum_{j=0}^k 1/j!
function e_steps(n::Int=18)
    steps = Vector{R}(undef, n + 1)
    s = r(0)
    for k in 0:n
        s += r(1, fact_big(k))
        steps[k + 1] = s
    end
    tail = r(2, fact_big(n + 1))
    return steps, tail
end

# 2. ln3Cut: ln3Sum k = sum_{j=0}^k 1/((2j+1) * 4^j)
function ln3_steps(n::Int=25)
    steps = Vector{R}(undef, n + 1)
    s = r(0)
    p4 = big(1)
    for k in 0:n
        s += r(1, big(2k + 1) * p4)
        steps[k + 1] = s
        p4 *= 4
    end
    tail = r(2, big(2 * (n + 1) + 1) * p4)
    return steps, tail
end

# 3. ln2Cut: ln2Sum k = sum_{j=1}^k 1/(j * 2^j), with ln2Sum 0 = 0
function ln2_steps(n::Int=52)
    steps = Vector{R}(undef, n + 1)
    s = r(0)
    steps[1] = s
    p2 = big(2)
    for k in 1:n
        s += r(1, big(k) * p2)
        steps[k + 1] = s
        p2 *= 2
    end
    tail = r(2, big(n + 1) * p2)
    return steps, tail
end

# 4. cosSum steps at x through degree index M (matching BT3a.cosSum)
function cos_steps(x::R, M::Int)
    x2 = x * x
    pows = Vector{R}(undef, M + 1)
    terms = Vector{R}(undef, M + 1)
    sums = Vector{R}(undef, M + 1)
    p = r(1)
    s = r(0)
    for j in 0:M
        pows[j + 1] = p
        sgn = iseven(j) ? r(1) : r(-1)
        t = sgn * p * r(1, fact_big(2 * j))
        terms[j + 1] = t
        s += t
        sums[j + 1] = s
        p *= x2
    end
    return x2, pows, terms, sums
end

function max_bits(xs::Vector{R})::Int
    m = 0
    for q in xs
        nb = ndigits(abs(numerator(q)), base=2)
        db = ndigits(denominator(q), base=2)
        m = max(m, nb, db)
    end
    return m
end

function lean_rat(q::R)::String
    return "⟨$(numerator(q)), $(denominator(q)), by decide⟩"
end

function emit_array(io::IO, prefix::String, xs::Vector{R})
    for (i, q) in enumerate(xs)
        idx = i - 1
        println(io, "private def $(prefix)$(idx) : RatV3 := $(lean_rat(q))")
    end
end

function verify_all()
    es, e_tail = e_steps(18)
    ln3s, ln3_tail = ln3_steps(25)
    ln2s, ln2_tail = ln2_steps(52)

    xlo2, plo, tlo, clo = cos_steps(X_PI_LO, 11)
    xhi2, phi, thi, chi = cos_steps(X_PI_HI, 12)

    ok = true
    # eCut
    ok &= E_LO15 < es[end]
    ok &= es[end] + e_tail < E_HI15
    for k in 0:17
        ok &= (es[k + 1] + r(1, fact_big(k + 1)) == es[k + 2])
    end

    # ln3Cut
    ok &= LN3_LO15 < ln3s[end]
    ok &= ln3s[end] + ln3_tail < LN3_HI15
    for k in 0:24
        ok &= (ln3s[k + 1] + r(1, big(2 * (k + 1) + 1) * (big(4)^(k + 1))) == ln3s[k + 2])
    end

    # ln2Cut
    ok &= LN2_LO15 < ln2s[end]
    ok &= ln2s[end] + ln2_tail < LN2_HI15
    for k in 0:51
        ok &= (ln2s[k + 1] + r(1, big(k + 1) * (big(2)^(k + 1))) == ln2s[k + 2])
    end

    # piCut via CF convergents of pi/2
    ok &= r(0) < clo[end]
    ok &= PI_LO15 < r(2) * X_PI_LO
    ok &= X_PI_LO < r(2)
    ok &= chi[end] < r(0)
    ok &= r(2) * X_PI_HI < PI_HI15
    ok &= r(0) < X_PI_HI
    ok &= X_PI_HI * X_PI_HI <= r(16)
    for j in 0:10
        ok &= (plo[j + 1] * xlo2 == plo[j + 2])
        ok &= (clo[j + 1] + tlo[j + 2] == clo[j + 2])
    end
    for j in 0:11
        ok &= (phi[j + 1] * xhi2 == phi[j + 2])
        ok &= (chi[j + 1] + thi[j + 2] == chi[j + 2])
    end

    # log2Cut 3
    ok &= big(2)^1054 < big(3)^665
    ok &= !(big(2)^1539 < big(3)^971)

    # max bit stats
    @printf("eCut   (n=18): ok=%s  max_bits=%d\n", (E_LO15 < es[end] && es[end] + e_tail < E_HI15), max_bits(es))
    @printf("ln3Cut (n=25): ok=%s  max_bits=%d\n", (LN3_LO15 < ln3s[end] && ln3s[end] + ln3_tail < LN3_HI15), max_bits(ln3s))
    @printf("ln2Cut (n=52): ok=%s  max_bits=%d\n", (LN2_LO15 < ln2s[end] && ln2s[end] + ln2_tail < LN2_HI15), max_bits(ln2s))
    @printf("piLo   (j=11): ok=%s  cos_bits=%d  term_bits=%d  pow_bits=%d\n",
            (r(0) < clo[end] && PI_LO15 < r(2) * X_PI_LO),
            max_bits(clo), max_bits(tlo), max_bits(plo))
    @printf("piHi   (j=12): ok=%s  cos_bits=%d  term_bits=%d  pow_bits=%d\n",
            (chi[end] < r(0) && r(2) * X_PI_HI < PI_HI15),
            max_bits(chi), max_bits(thi), max_bits(phi))
    @printf("log2 3 (CF)  : ok=%s  width=%.3e\n",
            (big(2)^1054 < big(3)^665 && !(big(2)^1539 < big(3)^971)),
            Float64(LOG2_3_HI - LOG2_3_LO))
    @printf("CHECK %s\n", ok ? "PASS" : "FAIL")
    return ok
end

function emit_lean(io::IO)
    es, _ = e_steps(18)
    ln3s, _ = ln3_steps(25)
    ln2s, _ = ln2_steps(52)
    xlo2, plo, tlo, clo = cos_steps(X_PI_LO, 11)
    xhi2, phi, thi, chi = cos_steps(X_PI_HI, 12)

    println(io, "/-! ## Auto-generated by compute/src/GenQB16CutCertificates.jl --emit-lean -/")
    println(io)
    emit_array(io, "eStep", es)
    println(io)
    emit_array(io, "ln3Step", ln3s)
    println(io)
    emit_array(io, "ln2Step", ln2s)
    println(io)
    println(io, "private def xPiLoSq : RatV3 := $(lean_rat(xlo2))")
    emit_array(io, "powLoStep", plo)
    emit_array(io, "termLoStep", tlo)
    emit_array(io, "cosLoStep", clo)
    println(io)
    println(io, "private def xPiHiSq : RatV3 := $(lean_rat(xhi2))")
    emit_array(io, "powHiStep", phi)
    emit_array(io, "termHiStep", thi)
    emit_array(io, "cosHiStep", chi)
end

if "--emit-lean" in ARGS
    emit_lean(stdout)
    exit(0)
end

ok = verify_all()
exit(ok ? 0 : 1)
