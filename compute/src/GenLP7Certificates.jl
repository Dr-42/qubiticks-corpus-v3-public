#!/usr/bin/env julia
# GenLP7Certificates.jl — pure-stdlib Rational{BigInt} witness oracle for
# Qubiticks/Era1/Strata3_Leptonic/LP7_SU3FlavorGeometryAndNeutrinoCert.
#
# The LP7 neutrino certificate needs the gcd-reduced cosSum 5 / cosSum 6
# partial sums at the three reduced angles
#
#     a1 = pi/3 - 1/8   (bracketed by pi10Lo/3 - 1/8 and pi10Hi/3 - 1/8),
#     a2 = pi/3 + 1/8   (bracketed by pi10Lo/3 + 1/8 and pi10Hi/3 + 1/8),
#     a3 = 1/8,
#
# together with the exact 1/sqrt(6) rational bracket invS6Lo/Hi and the
# outer tripod-root boxes.  Nothing here is trusted: Julia only emits reduced
# integers; the Lean kernel independently decides every qEq/qLt.
#
# Modes:
#   --check   self-verify the brackets in exact Rational{BigInt}; exit 0 iff ok
#   --emit    print gcd-reduced (num, den) witnesses for the LP7 spec

using Printf

const R = Rational{BigInt}
r(x::Integer) = R(x, 1)
r(n::Integer, d::Integer) = R(n, d)

# cosSum M x = sum_{j=0}^M (-1)^j x^(2j)/(2j)!
function cos_trunc(x::R, M::Int)::R
    s = r(0); x2 = x * x; term = r(1)
    for j in 0:M
        s += iseven(j) ? term : -term
        term *= x2
        term //= r((2j + 1) * (2j + 2))
    end
    return s
end

const PI10LO = r(31415926535, 10^10)
const PI10HI = r(31415926536, 10^10)
const EIGHTH = r(1, 8)
const THIRD  = r(1, 3)
const HALF   = r(1, 2)
const INV_S6_LO = r(408248290, 10^9)
const INV_S6_HI = r(408248291, 10^9)

const A1LO = PI10LO * THIRD - EIGHTH
const A1HI = PI10HI * THIRD - EIGHTH
const A2LO = PI10LO * THIRD + EIGHTH
const A2HI = PI10HI * THIRD + EIGHTH
const A3   = EIGHTH

const C5A1HI = cos_trunc(A1HI, 5)
const C6A1LO = cos_trunc(A1LO, 6)
const C5A2HI = cos_trunc(A2HI, 5)
const C6A2LO = cos_trunc(A2LO, 6)
const C5A3   = cos_trunc(A3, 5)
const C6A3   = cos_trunc(A3, 6)

# Outer tripod boxes: z1 = invS6 - cos(a1)/2, z2 = invS6 - cos(a2)/2,
# z3 = invS6 + cos(a3)/2.  The low/high cos choices are the legal ones:
# a1 is on a decreasing branch, so cosSum 6 at a1Lo upper-bounds it and
# cosSum 5 at a1Hi lower-bounds it; a3 is exact, so both truncations bracket it.
const Z1LO = INV_S6_LO - HALF * C6A1LO
const Z1HI = INV_S6_HI - HALF * C5A1HI
const Z2LO = INV_S6_LO - HALF * C6A2LO
const Z2HI = INV_S6_HI - HALF * C5A2HI
const Z3LO = INV_S6_LO + HALF * C5A3
const Z3HI = INV_S6_HI + HALF * C6A3

# The -1/16 Pauli-twirled outer boxes.
const T1LO = r(1062, 10000) - r(1, 16)
const T1HI = r(1063, 10000) - r(1, 16)
const T2LO = r(2141, 10000) - r(1, 16)
const T2HI = r(2142, 10000) - r(1, 16)
const T3LO = r(9043, 10000) - r(1, 16)
const T3HI = r(9044, 10000) - r(1, 16)

function check()
    ok = true
    function need(cond::Bool, msg::String)
        if !cond
            println("FAIL: ", msg)
            ok = false
        end
    end
    need(6 * INV_S6_LO^2 < 1, "6*invS6Lo^2 < 1")
    need(1 < 6 * INV_S6_HI^2, "1 < 6*invS6Hi^2")
    need(r(1062,10000) < Z1LO, "1062/10000 < z1Lo")
    need(Z1LO < Z1HI, "z1Lo < z1Hi")
    need(Z1HI < r(1063,10000), "z1Hi < 1063/10000")
    need(r(2141,10000) < Z2LO, "2141/10000 < z2Lo")
    need(Z2LO < Z2HI, "z2Lo < z2Hi")
    need(Z2HI < r(2142,10000), "z2Hi < 2142/10000")
    need(r(9043,10000) < Z3LO, "9043/10000 < z3Lo")
    need(Z3LO < Z3HI, "z3Lo < z3Hi")
    need(Z3HI < r(9044,10000), "z3Hi < 9044/10000")
    need(29 * (T3HI^2 - T1LO^2) < 1000 * (T2LO^2 - T1HI^2), "lower twirled ratio")
    need(1000 * (T2HI^2 - T1LO^2) < 30 * (T3LO^2 - T1HI^2), "upper twirled ratio")
    need(T1LO == r(437,10000) && T1HI == r(438,10000), "t1 box")
    need(T2LO == r(1516,10000) && T2HI == r(1517,10000), "t2 box")
    need(T3LO == r(8418,10000) && T3HI == r(8419,10000), "t3 box")
    println(ok ? "LP7 certificate check: OK" : "LP7 certificate check: FAIL")
    return ok
end

function emit()
    println("# gcd-reduced cosSum witnesses for LP7")
    for (name, val) in [
        ("a1Lo", A1LO), ("a1Hi", A1HI), ("a2Lo", A2LO), ("a2Hi", A2HI),
        ("c5a1Hi", C5A1HI), ("c6a1Lo", C6A1LO),
        ("c5a2Hi", C5A2HI), ("c6a2Lo", C6A2LO),
        ("c5a3", C5A3), ("c6a3", C6A3),
        ("invS6Lo", INV_S6_LO), ("invS6Hi", INV_S6_HI),
        ("z1Lo", Z1LO), ("z1Hi", Z1HI), ("z2Lo", Z2LO), ("z2Hi", Z2HI),
        ("z3Lo", Z3LO), ("z3Hi", Z3HI),
    ]
        println("def ", name, " : RatV3 := ⟨", numerator(val), ", ", denominator(val), ", by decide⟩")
    end
end

if "--check" in ARGS
    check() || exit(1)
end
if "--emit" in ARGS
    emit()
end
if !("--check" in ARGS) && !("--emit" in ARGS)
    println("usage: GenLP7Certificates.jl [--check] [--emit]")
end
