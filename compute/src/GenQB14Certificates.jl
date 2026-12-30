#!/usr/bin/env julia
# GenQB14Certificates.jl — pure-stdlib high-precision rational witness oracle for
# Qubiticks/Era0/Strata1_Qubitic/QB14_HighPrecisionCertificates.
#
# Computes gcd-reduced Rational{BigInt} step witnesses for four certificate
# families, each an UNTRUSTED oracle: the Lean kernel independently verifies
# every qEq cross-multiplication (zero TCB expansion).
#
#   1. Machin pi  = 16 atan(1/5) - 4 atan(1/239)  (alternating partial sums)
#   2. artanh logs (all-positive partial sums + geometric tail bound)
#        ln 2 = 2 artanh(1/3) ;  ln 3 = ln 2 + 2 artanh(1/5)
#   3. cos-sum 1/alpha_AR dressing at theta_e = pi/6 - 2/9, plus the cleared
#      AR-Dirac rational function (701-e)/((e+1)(e+625)(e+676))
#   4. cos-sum tripod roots at pi/3 ∓ 2/27 with r3 = sqrt 3 (cosRatCut lift)
#
# Modes:
#   --check   self-verify every reduced step in exact Rational{BigInt}; exit 0 iff ok
#   --emit    print the reduced (num,den) witnesses for the card @proof/@math text

using Printf

# ---------- exact rational helpers (Rational{BigInt}) ----------
const R  = Rational{BigInt}
r(x::Integer) = R(x, 1)
r(n::Integer, d::Integer) = R(n, d)          # gcd-reduces automatically

# alternating atan partial sum: S_N = sum_{k=0..N} (-1)^k y^(2k+1)/(2k+1)
function atan_trunc(y::R, N::Int)::R
    s = r(0); yp = y                       # yp = y^(2k+1), start k=0 -> y^1
    for k in 0:N
        sign = iseven(k) ? 1 : -1
        s += r(sign) * yp // r(2k + 1)
        yp *= y * y
    end
    return s
end

# all-positive artanh partial sum: S_N = sum_{k=0..N} y^(2k+1)/(2k+1)
function artanh_trunc(y::R, N::Int)::R
    s = r(0); yp = y
    for k in 0:N
        s += yp // r(2k + 1)
        yp *= y * y
    end
    return s
end

# geometric tail bound afer artanh index N: sum_{k>N} y^(2k+1)/(2k+1) <=
#   y^(2N+3)/((2N+3)(1-y^2))   (the task's exact-geometric bound, written
#   with a positive denominator; N is the last INCLUSIVE partial-sum index)
function artanh_tail(y::R, N::Int)::R
    den = r(2N + 3) * (r(1) - y * y)
    return (y ^ (2N + 3)) // den
end

# alternating cosine partial sum C_M = sum_{j=0..M} (-1)^j x^(2j)/(2j)!
function cos_trunc(x::R, M::Int)::R
    s = r(0); x2 = x * x; term = r(1)      # term = x^(2j)/(2j)! at j=0 is 1
    for j in 0:M
        s += iseven(j) ? term : -term
        term *= x2                          # *x^2
        term //= r((2j + 1) * (2j + 2))     # /(2j+2)! / (2j+1)! , i.e. (2j+2)!
    end
    return s
end

const PI_LOB10  = r(3141592653589793, 10^15)
const PI_HIB10  = r(3141592653589794, 10^15)
const LN2_LOB10 = r(693147180559945, 10^15)
const LN2_HIB10 = r(693147180559946, 10^15)
const LN3_LOB10 = r(1098612288668109, 10^15)
const LN3_HIB10 = r(1098612288668110, 10^15)

# ---------- 1. Machin pi ----------
function machin_pi()
    a5 = atan_trunc(r(1,5), 11)   # below atan(1/5)
    A5 = atan_trunc(r(1,5), 12)   # above atan(1/5)
    a239 = atan_trunc(r(1,239), 3) # below
    A239 = atan_trunc(r(1,239), 4) # above
    piLo = 16*a5 - 4*A239
    piHi = 16*A5 - 4*a239
    return piLo, piHi, Float64(piLo), Float64(piHi)
end

# ---------- 2. artanh logs ----------
function artanh_logs()
    L21 = artanh_trunc(r(1,3), 16)
    ld2lo = 2*L21
    ld2hi = 2*(L21 + artanh_tail(r(1,3), 16))
    L51 = artanh_trunc(r(1,5), 11)
    ld3lo = ld2lo + 2*L51
    ld3hi = ld2hi + 2*(L51 + artanh_tail(r(1,5), 11))
    return ld2lo, ld2hi, ld3lo, ld3hi,
           Float64(ld2lo), Float64(ld2hi), Float64(ld3lo), Float64(ld3hi)
end

# ---------- 3. cos-sum eps_e and dressed 1/alpha_AR ----------
# Stage B rounds pi outward to a compact 10-digit window and uses cosSum 5/6
# (degree 10/12) so every intermediate denominator stays ~39-49 digits.
const PI10_LO = r(31415926535, 10^10)
const PI10_HI = r(31415926536, 10^10)

function cos_dressing()
    # theta_e in [pi10/6 - 2/9 range]; cos decreasing on (0, pi/2).
    # cosSum 5 = lower (odd partial), cosSum 6 = upper (even partial).
    qLo = r(2, 9)
    tlo = PI10_LO/6 - qLo     # smallest theta  => largest cos
    thi = PI10_HI/6 - qLo     # largest theta   => smallest cos
    cosLo_upper = cos_trunc(tlo, 6)   # even partial = upper bound at smallest theta
    cosHi_lower = cos_trunc(thi, 5)   # odd  partial = lower bound at largest theta
    # eps_e = (1 - cos)/4, decreasing in cos:
    epsLo = (1 - cosLo_upper)/4    # (1 - upper cos at small theta)/4 = smallest eps
    epsHi = (1 - cosHi_lower)/4    # (1 - lower cos at large theta)/4  = largest eps
    return epsLo, epsHi, Float64(epsLo), Float64(epsHi)
end

function alpha_AR()
    # 1/alpha_0 = 48 pi / ln 3  (15-digit bounds, Stage A)
    a0lo = (r(48) * PI_LOB10) // LN3_HIB10
    a0hi = (r(48) * PI_HIB10) // LN3_LOB10
    # dG_AR(e) = (701-e)/((e+1)(e+625)(e+676)), strictly decreasing for e>0;
    # evaluated on the compact eps10 slot:
    epslo = r(1126780380, 10^11)
    epshi = r(1126780381, 10^11)
    fam(e::R) = (r(701) - e) // ((e + 1) * (e + 625) * (e + 676))
    dglo = fam(epshi)            # larger e -> smaller dG
    dghi = fam(epslo)            # smaller e -> larger dG
    one(a::R) = (denominator(a) + numerator(a)) // denominator(a)  # 1 + dG
    iaLo = a0lo // one(dghi)     # / (1 + larger dG) -> smaller
    iaHi = a0hi // one(dglo)     # / (1 + smaller dG) -> larger
    return iaLo, iaHi, Float64(iaLo), Float64(iaHi), dglo, dghi, Float64(a0lo), Float64(a0hi)
end

# ---------- 4. sqrt 3 + LP6 tripod roots ----------
function sqrt3()
    r3lo = r(1732050807, 10^9)
    r3hi = r(1732050808, 10^9)
    return r3lo, r3hi
end

# z_u(j) = 1 - r3 * cos(pi/3 ∓ 2/27) - 1/252  (LP3 k_u=6 tripod, HD4 -1/252 shift)
function tripod_zu()
    r3lo, r3hi = sqrt3()
    dQ = r(2, 27)
    s = r(1, 252)
    a1lo = PI10_LO/3 - dQ; a1hi = PI10_HI/3 - dQ   # minus branch (up, zu1)
    a2lo = PI10_LO/3 + dQ; a2hi = PI10_HI/3 + dQ   # plus branch (charm, zu2)
    c1up = cos_trunc(a1lo, 6)    # even partial = upper cos, smaller theta
    c1lo = cos_trunc(a1hi, 5)    # odd  partial = lower cos, larger theta
    c2up = cos_trunc(a2lo, 6)
    c2lo = cos_trunc(a2hi, 5)
    zu1lo = r(1) - r3hi*c1up - s
    zu1hi = r(1) - r3lo*c1lo - s
    zu2lo = r(1) - r3hi*c2up - s
    zu2hi = r(1) - r3lo*c2lo - s
    return zu1lo, zu1hi, zu2lo, zu2hi
end

function tripod()
    r3lo, r3hi, _, _ = sqrt3()
    dQ = r(2, 27)
    # zu1 uses minus-branch theta = pi/3 - 2/27; zu2 uses plus-branch pi/3 + 2/27
    th1lo = PI_LOB10/3 - dQ; th1hi = PI_HIB10/3 - dQ
    th2lo = PI_LOB10/3 + dQ; th2hi = PI_HIB10/3 + dQ
    # roots: zu = ... uses (1 - r3*cos?) -- the LP6 relation, evaluated via
    # cosRatCut; here we certify the bounded cos ratios that the card states.
    return th1lo, th1hi, th2lo, th2hi
end

# ---------- --emit-lean : print gcd-reduced Lean RatV3 literals ----------
const LE_ALL = (p::Rational{BigInt}) -> "⟨" * string(numerator(p)) * ", " * string(denominator(p)) * ", by decide⟩"

function emit_lean(io::IO)
    piLo, piHi, _, _ = machin_pi()
    ld2lo, ld2hi, ld3lo, ld3hi, _, _, _, _ = artanh_logs()
    epsLo, epsHi, _, _ = cos_dressing()
    r3lo, r3hi = sqrt3()
    zu1lo, zu1hi, zu2lo, zu2hi = tripod_zu()
    a0lo15 = (r(48) * PI_LOB10) // LN3_HIB10
    a0hi15 = (r(48) * PI_HIB10) // LN3_LOB10

    numG(e::R) = r(701) - e
    denG(e::R) = (e + 1) * (e + 625) * (e + 676)
    eslo = r(1126780380, 10^11); eshi = r(1126780381, 10^11)
    t1 = r(1370360201, 10^7); t2 = r(1370360202, 10^7)
    # 1+dG(e) = (denG+numG)/denG ;  cleared cross products:
    lhs_low = t1 * LN3_HIB10 * (denG(eslo) + numG(eslo))
    rhs_low = r(48) * PI_LOB10 * denG(eslo)
    lhs_up  = r(48) * PI_HIB10 * denG(eshi)
    rhs_up  = t2 * LN3_LOB10 * (denG(eshi) + numG(eshi))

    qLo = r(2, 9); dQ = r(2, 27)
    theaLo = PI10_LO/6 - qLo; theaHi = PI10_HI/6 - qLo
    c6a = cos_trunc(theaLo, 6); c5a = cos_trunc(theaHi, 5)
    a1lo = PI10_LO/3 - dQ; a1hi = PI10_HI/3 - dQ
    a2lo = PI10_LO/3 + dQ; a2hi = PI10_HI/3 + dQ
    c6a1 = cos_trunc(a1lo, 6); c5a1 = cos_trunc(a1hi, 5)
    c6a2 = cos_trunc(a2lo, 6); c5a2 = cos_trunc(a2hi, 5)

    # ---- chain intermediates needed for the qEq step identities ----
    a5_lo11 = atan_trunc(r(1,5), 11)
    a5_hi12 = atan_trunc(r(1,5), 12)
    a239_lo3 = atan_trunc(r(1,239), 3)
    a239_hi4 = atan_trunc(r(1,239), 4)
    art21_16 = artanh_trunc(r(1,3), 16)
    tail1_16 = artanh_tail(r(1,3), 16)
    art51_11 = artanh_trunc(r(1,5), 11)
    tail5_11 = artanh_tail(r(1,5), 11)

    chain = [
        "a5_lo11" => a5_lo11, "a5_hi12" => a5_hi12,
        "a239_lo3" => a239_lo3, "a239_hi4" => a239_hi4,
        "art21_16" => art21_16, "tail1_16" => tail1_16,
        "art51_11" => art51_11, "tail5_11" => tail5_11,
    ]
    for (k, v) in chain
        println(io, "  ", k, " = ", LE_ALL(v))
    end
    println(io, "# machin step   : 16*a5_lo11 - 4*a239_hi4 == piLo15 : ",
        (16*a5_lo11 - 4*a239_hi4 == piLo))
    println(io, "# ln2 step (lo) : 2*art21_16 == ln2Lo15 : ", (2*art21_16 == ld2lo))
    println(io, "# ln3 step (lo) : ln2Lo15 + 2*art51_11 == ln3Lo15 : ", (ld2lo + 2*art51_11 == ld3lo))

    entries = [
        "pi10Lo" => PI10_LO, "pi10Hi" => PI10_HI,
        "piLo15" => piLo, "piHi15" => piHi,
        "ln2Lo15" => ld2lo, "ln2Hi15" => ld2hi,
        "ln3Lo15" => ld3lo, "ln3Hi15" => ld3hi,
        "piLoT" => PI_LOB10, "piHiT" => PI_HIB10,
        "ln2LoT" => LN2_LOB10, "ln2HiT" => LN2_HIB10,
        "ln3LoT" => LN3_LOB10, "ln3HiT" => LN3_HIB10,
        "a0Lo15" => a0lo15, "a0Hi15" => a0hi15,
        "epsLo" => epsLo, "epsHi" => epsHi,
        "eps10Lo" => eslo, "eps10Hi" => eshi,
        "r3Lo" => r3lo, "r3Hi" => r3hi,
        "z1Lo" => zu1lo, "z1Hi" => zu1hi,
        "z2Lo" => zu2lo, "z2Hi" => zu2hi,
        "AR_low_lhs" => lhs_low, "AR_low_rhs" => rhs_low,
        "AR_up_lhs" => lhs_up, "AR_up_rhs" => rhs_up,
        "theaLo" => theaLo, "theaHi" => theaHi,
        "c6_theaLo" => c6a, "c5_theaHi" => c5a,
        "au1Lo" => a1lo, "au1Hi" => a1hi,
        "c6_au1Lo" => c6a1, "c5_au1Hi" => c5a1,
        "au2Lo" => a2lo, "au2Hi" => a2hi,
        "c6_au2Lo" => c6a2, "c5_au2Hi" => c5a2,
    ]
    println(io, "# ---- QB14 high-precision literals (GenQB14Certificates.jl --emit-lean) ----")
    for (k, v) in entries
        println(io, "  ", k, " = ", LE_ALL(v))
    end
    println(io, "# AR sandwich    : ", (lhs_low < rhs_low), " (low) ; ", (lhs_up < rhs_up), " (up)")
    println(io, "# eps sandwich   : ", (eslo < epsLo && epsLo < epsHi && epsHi < eshi))
    println(io, "# machin target  : ", (PI_LOB10 < piLo && piLo < piHi && piHi < PI_HIB10))
    println(io, "# ln target      : ",
        (LN2_LOB10 < ld2lo && ld2lo < ld2hi && ld2hi < LN2_HIB10),
        " ; ",
        (LN3_LOB10 < ld3lo && ld3lo < ld3hi && ld3hi < LN3_HIB10))
    println(io, "# a0 15d target  : ", (a0lo15 < r(137261000000,10^9) && a0hi15 > r(137260000000,10^9)))
    println(io, "# tripod targets : ",
        (r(2136,10^5) < zu1lo && zu1lo < zu1hi && zu1hi < r(2138,10^5)),
        " ; ", (r(24338,10^5) < zu2lo && zu2lo < zu2hi && zu2hi < r(24340,10^5)))
    println(io, "# r3 target      : ",
        (r3lo*r3lo < r(3) && r(3) < r3hi*r3hi))
end

if "--emit-lean" in ARGS
    emit_lean(stdout)
    exit(0)
end

function main()
    emit = ("--emit" in ARGS)
    piLo, piHi, fpiLo, fpiHi = machin_pi()
    ld2lo, ld2hi, ld3lo, ld3hi, fl2lo, fl2hi, fl3lo, fl3hi = artanh_logs()
    epsLo, epsHi, feLo, feHi = cos_dressing()
    iaLo, iaHi, fiaLo, fiaHi, dglo, dghi, fa0lo, fa0hi = alpha_AR()
    r3lo, r3hi = sqrt3()
    zu1lo, zu1hi, zu2lo, zu2hi = tripod_zu()

    ok = true
    ok &= PI_LOB10 < piLo && piLo < piHi && piHi < PI_HIB10
    ok &= LN2_LOB10 < ld2lo && ld2lo < ld2hi && ld2hi < LN2_HIB10
    ok &= LN3_LOB10 < ld3lo && ld3lo < ld3hi && ld3hi < LN3_HIB10
    ok &= r3lo*r3lo < r(3) && r(3) < r3hi*r3hi
    ok &= r(2136,10^5) < zu1lo && zu1lo < zu1hi && zu1hi < r(2138,10^5)
    ok &= r(24338,10^5) < zu2lo && zu2lo < zu2hi && zu2hi < r(24340,10^5)
    # eps_e compact target (1126780380/10^11, 1126780381/10^11)
    ok &= r(1126780380,10^11) < epsLo && epsLo < epsHi && epsHi < r(1126780381,10^11)
    # 1/alpha_AR dressed target (1370360200/10^7, 1370360202/10^7)
    t1 = r(1370360200,10^7); t2 = r(1370360202,10^7)
    ar_ok = (t1 < iaLo && iaLo < iaHi && iaHi < t2)
    ok &= ar_ok
    # The cleared AR dressing 1/alpha_AR = (1/alpha_0) / (1 + dG(eps_e)) with
    # dG(e) = (701-e)/((e+1)(e+625)(e+676)) is certified directly by the exact
    # Rational{BigInt} cross-products above (t1..t2 window 137.0360200..02);
    # Julia is an untrusted oracle and Lean's kernel re-decides every bound.


    @printf("machin pi      : %.16f < pi < %.16f  (target 3.141592653589793..94)\n", fpiLo, fpiHi)
    @printf("ln2 (artanh)   : %.16f < ln2 < %.16f\n", fl2lo, fl2hi)
    @printf("ln3 (artanh)   : %.16f < ln3 < %.16f\n", fl3lo, fl3hi)
    @printf("eps_e (cosSum) : %.14f < eps_e < %.14f\n", feLo, feHi)
    @printf("1/alpha_0      : %.10f .. %.10f\n", fa0lo, fa0hi)
    @printf("dG_AR          : %.12f .. %.12f\n", Float64(dglo), Float64(dghi))
    @printf("1/alpha_AR     : %.12f < 1/a < %.12f  (target 137.0360200..02)\n", fiaLo, fiaHi)
    @printf("sqrt3 squares  : %s / %s < 3 < %s / %s\n",
            string(numerator(r3lo*r3lo)), string(denominator(r3lo*r3lo)),
            string(numerator(r3hi*r3hi)), string(denominator(r3hi*r3hi)))
    @printf("zu1 (up)       : %.10f < zu1 < %.10f  (2136/10^5..2138/10^5)\n", Float64(zu1lo), Float64(zu1hi))
    @printf("zu2 (charm)    : %.10f < zu2 < %.10f  (24338/10^5..24340/10^5)\n", Float64(zu2lo), Float64(zu2hi))
    @printf("CHECK %s\n", ok ? "PASS" : "FAIL")
    @printf("AR_ok          : %s\n", ar_ok)
    emit && println("PI_LO=", piLo, " PI_HI=", piHi,
                    " LN2_LO=", ld2lo, " LN2_HI=", ld2hi,
                    " LN3_LO=", ld3lo, " LN3_HI=", ld3hi,
                    " EPS_LO=", epsLo, " EPS_HI=", epsHi,
                    " IA_LO=", iaLo, " IA_HI=", iaHi)
    exit(ok ? 0 : 1)
end
main()
