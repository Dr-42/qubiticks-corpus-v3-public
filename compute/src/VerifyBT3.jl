#!/usr/bin/env julia
# VerifyBT3.jl - independent verification of Era-0 stratum BT.3 (transcendental
# constants and the phase exponential).
#
# Mirrors the Lean definitions of BT3a_Transcendental_Spec.lean (log2Cut, eCut,
# ln2Cut, ln3Cut, cosSum/sinSum, cosRatCut/sinRatCut, piHalfCut/piCut, expI,
# T.BT.3.1 and T.BT.3.2) and the Pauli algebra that the phase exponential is
# built on.  Nothing here reads the Lean sources: every claim is recomputed.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for everything that
# is claimed exactly, BigFloat at an explicitly set precision for the two
# trigonometric values that a rational series cannot land on (cos pi, sin pi).
# Nemo/FLINT is NOT used, on purpose: this verifier must run standalone with no
# environment setup, and every claim below that needs exactness is certified in
# rational arithmetic instead of in a floating-point type.
#
# The transcendental brackets are not checked against a decimal: they are
# CERTIFIED from below and above by exact rational partial sums together with an
# exact tail bound for each series, so a change of machine or of libm cannot
# move them.
#
#   e    = sum 1/k!                  tail after n:  < 2/(n+1)!
#   ln2  = sum_{k>=1} 1/(k 2^k)      tail after n:  < 2^-n/(n+1)
#   ln3  = sum 1/((2k+1) 4^k)        tail after n:  < 4^-n/(3 (2n+3))
#   pi   = 16 atan(1/5) - 4 atan(1/239),  atan series alternating, so the
#          remainder after n terms is bounded by the first omitted term.
#   log2 3 is bracketed by integer powers alone: 2^3 < 3^2 gives 3/2 < log2 3 and
#          2^8 > 3^5 gives log2 3 < 8/5; no real logarithm is ever evaluated.
#
# The projector layer is checked on the COMPUTATIONAL-BASIS swap, not on an
# eigenbasis: S sends 1 -> 1, 2 <-> 3, 4 -> 4, with PiR = (I4 + S)/2 and
# PiV = (I4 - S)/2.  Its vertical diagonal is therefore (0, 1/2, 1/2, 0), so the
# vertical population of a basis vector is 1/2 and NOT 0; the maximally mixed
# state gives 1/4, and the two are asserted different.  This is the audit point
# (a spec had claimed pV = 0 for a bit state, which the swap contradicts).
#
# Symplectic twist: T_op(X) = (sigma_2 kron sigma_2) X^T (sigma_2 kron sigma_2).
# On all 16 Pauli elements T_op(P_mn) = eta_m eta_n P_mn with
# eta = (-1, +1, +1, +1), and on all 256 products T_op(XY) = T_op(Y) T_op(X).
#
# Exit non-zero on any failed check.

using Printf

const QQ(idiv::BigInt, i::BigInt) = Rational{BigInt}(idiv, i)
qr(a::Integer, b::Integer) = Rational{BigInt}(BigInt(a), BigInt(b))

println("VerifyBT3: exact transcendental brackets, the phase exponential and the Pauli algebra")
println("  backend      : pure Julia stdlib (BigInt, Rational{BigInt}, BigFloat)")
println("  arithmetic   : exact rational certification; BigFloat only where noted")

## ---- 1. e: exact rational partial sums plus an exact tail bound ----

# S_n = sum_{k=0..n} 1/k!, computed in exact rationals.
function e_partial(n::Int)
    acc = qr(0, 1)
    fact = BigInt(1)
    for k in 0:n
        k > 0 && (fact *= k)
        acc += qr(1, 1) / qr(fact, 1)
    end
    acc
end

n_e = 18
Se = e_partial(n_e)
tail_e = (qr(2, 1) / qr(factorial(BigInt(n_e + 1)), 1))    # < 2/(n+1)!
@assert Se > qr(27, 10) "27/10 < e needs the partial sum above 27/10"
@assert Se + tail_e < qr(28, 10) "e < 28/10 needs partial sum plus tail below 28/10"
@assert tail_e > 0 && tail_e < qr(1, 10)^6 "the e tail bound is exhausted by the bracket"
println("  e            : 27/10 < e = sum 1/k! < 28/10  (certified by S_$n_e plus tail < 2/$(n_e+1)!)")

## ---- 2. ln2: sum_{k>=1} 1/(k 2^k), exact tail bound 2^-n/(n+1) ----

function ln2_partial(n::Int)
    acc = qr(0, 1)
    for k in 1:n
        acc += qr(1, 1) / (qr(k, 1) * qr(BigInt(2)^k, 1))
    end
    acc
end

n_l2 = 24
S2 = ln2_partial(n_l2)
tail_l2 = qr(1, 1) / (qr(BigInt(2)^n_l2, 1) * qr(n_l2 + 1, 1))
@assert S2 > qr(69, 100) "69/100 < ln2 needs the partial sum above 69/100"
@assert S2 + tail_l2 < qr(70, 100) "ln2 < 70/100 needs partial sum plus tail below 70/100"
println("  ln2          : 69/100 < ln2 = sum 1/(k 2^k) < 70/100  (certified by S_$n_l2 plus exact tail)")

## ---- 3. ln3: sum 1/((2k+1) 4^k), exact tail bound 4^-n/(3(2n+3)) ----

function ln3_partial(n::Int)
    acc = qr(0, 1)
    for k in 0:n
        acc += qr(1, 1) / (qr(2 * k + 1, 1) * qr(BigInt(4)^k, 1))
    end
    acc
end

n_l3 = 30
S3 = ln3_partial(n_l3)
tail_l3 = qr(1, 1) / (qr(3 * (2 * n_l3 + 3), 1) * qr(BigInt(4)^n_l3, 1))
@assert S3 > qr(109, 100) "109/100 < ln3 needs the partial sum above 109/100"
@assert S3 + tail_l3 < qr(110, 100) "ln3 < 110/100 needs partial sum plus tail below 110/100"
println("  ln3          : 109/100 < ln3 = sum 1/((2k+1) 4^k) < 110/100  (certified by S_$n_l3 plus exact tail)")

## ---- 4. pi: Machin's formula with the alternating arctan remainder bound ----

# arctan(1/d) as (partial, remainder_bound): the terms decrease from the first,
# so the remainder after n terms is below the first omitted term 1/((2n+3) d^(2n+3)).
function atan_inv(d::Int, n::Int)
    acc = qr(0, 1)
    for k in 0:n
        term = qr(1, 1) / (qr(2 * k + 1, 1) * qr(BigInt(d)^(2 * k + 1), 1))
        acc += (k % 2 == 0) ? term : -term
    end
    rem = qr(1, 1) / (qr(2 * n + 3, 1) * qr(BigInt(d)^(2 * n + 3), 1))
    (acc, rem)
end

(a5, r5) = atan_inv(5, 60)
(a239, r239) = atan_inv(239, 25)
pi_lo = qr(16, 1) * (a5 - r5) - qr(4, 1) * (a239 + r239)
pi_hi = qr(16, 1) * (a5 + r5) - qr(4, 1) * (a239 - r239)
@assert pi_lo > qr(314, 100) "314/100 < pi needs the certified lower end above 314/100"
@assert pi_hi < qr(315, 100) "pi < 315/100 needs the certified upper end below 315/100"
@assert pi_lo < pi_hi "the pi enclosure is an interval"
pi_mid = (pi_lo + pi_hi) / qr(2, 1)
pi_width = pi_hi - pi_lo
@assert pi_width < qr(1, 10)^40 "the pi enclosure is tight to better than 1e-40"
println("  pi           : 314/100 < pi = 16 atan(1/5) - 4 atan(1/239) < 315/100")
@printf("                 certified interval width < 1e-40 (exact rational endpoints)\n")

## ---- 5. log2 3: integer powers only, and the irrationality scan ----

@assert BigInt(2)^3 < BigInt(3)^2 "2^3 = 8 < 9 = 3^2, hence 3/2 < log2 3"
@assert BigInt(2)^8 > BigInt(3)^5 "2^8 = 256 > 243 = 3^5, hence log2 3 < 8/5"
println("  log2 3       : 3/2 < log2 3 < 8/5  (certified by 2^3 < 3^2 and 2^8 > 3^5, integers only)")

# Corroboration, not a proof: no positive exponents p, q <= 64 make 2^p = 3^q.
pow2 = Dict{BigInt,Int}()
for p in 1:64
    pow2[BigInt(2)^p] = p
end
hits = count(q -> haskey(pow2, BigInt(3)^q), 1:64)
@assert hits == 0 "no q <= 64 makes 3^q a power of 2"
@assert BigInt(2)^64 != BigInt(3)^40 "spot check at the edge of the scan"
println("  irrational   : 2^p != 3^q for every 1 <= p, q <= 64 (exact integer scan; corroboration only)")

## ---- 6. |e^{i theta}|^2 = 1 at rational theta, certified in exact rationals ----

# cos and sin at a share theta with |theta| <= 1: the Taylor terms decrease from
# the first, so the remainder after n terms is bounded by the first omitted term.
function cos_sin_bounds(theta::Rational{BigInt}, n::Int)
    c = qr(0, 1)
    s = qr(0, 1)
    for j in 0:n
        c += (j % 2 == 0 ? 1 : -1) * theta^(2 * j) / qr(factorial(BigInt(2 * j)), 1)
        s += (j % 2 == 0 ? 1 : -1) * theta^(2 * j + 1) / qr(factorial(BigInt(2 * j + 1)), 1)
    end
    ec = abs(theta)^(2 * (n + 1)) / qr(factorial(BigInt(2 * (n + 1))), 1)
    es = abs(theta)^(2 * (n + 1) + 1) / qr(factorial(BigInt(2 * (n + 1) + 1)), 1)
    (c, s, ec, es)
end

thetas = [qr(1, 3), qr(2, 5), qr(7, 8), qr(-3, 8), qr(-9, 10), qr(0, 1)]
for t in thetas
    (c, s, ec, es) = cos_sin_bounds(t, 40)
    # |c^2 + s^2 - 1| <= 2(|c| ec + |s| es) + ec^2 + es^2
    err = 2 * (abs(c) * ec + abs(s) * es) + ec^2 + es^2
    @assert abs(c^2 + s^2 - 1) <= err "|exp(i theta)|^2 = 1 fails at theta = $t"
    @assert err < qr(1, 10)^50 "the enclosure at theta = $t is tight"
end
println("  unit circle  : |e^(i theta)|^2 = 1 to < 1e-50 at theta = 1/3, 2/5, 7/8, -3/8, -9/10, 0 (exact rationals)")

## ---- 7. e^{i pi} = -1 at the working precision ----
# BigFloat, precision stated: 512 bits.  The angle is the midpoint of the exact
# rational enclosure of pi above, and its distance to pi is folded into the
# tolerance, so the check is a rigorous statement about the certified interval
# up to the BigFloat evaluation error (~1e-140 at this precision).
setprecision(BigFloat, 512) do
    mid = BigFloat(pi_mid)
    # Taylor series for cos and sin at mid, 60 terms (|mid| < 4, so the terms
    # collapse long before 60).
    c = BigFloat(0)
    s = BigFloat(0)
    term_c = BigFloat(1)
    for j in 0:60
        c += (j % 2 == 0 ? 1 : -1) * term_c
        term_c *= mid^2 / BigFloat((2 * j + 1) * (2 * j + 2))
    end
    term_s = mid
    for j in 0:60
        s += (j % 2 == 0 ? 1 : -1) * term_s
        term_s *= mid^2 / BigFloat((2 * j + 2) * (2 * j + 3))
    end
    tol = BigFloat(pi_width) / 2 + BigFloat(1e-100)
    @assert abs(c + 1) < tol "cos pi = -1 within the certified angle uncertainty"
    @assert abs(s) < tol "sin pi = 0 within the certified angle uncertainty"
    @printf("  phase at pi  : |cos pi + 1| < %.3e and |sin pi| < %.3e (512-bit BigFloat, exact angle bracket)\n",
            Float64(abs(c + 1)), Float64(abs(s)))
end

## ---- 8. the Pauli algebra over the Gaussian integers (exact, no float) ----
# A Gaussian integer is a pair (re, im) of BigInt.  All 16 two-qubit Pauli
# elements P[m][n] = sigma_m kron sigma_n are 4x4 matrices of Gaussian integers,
# and all 256 products are checked to be a sign or an i times exactly one of them.

const GI = Tuple{BigInt,BigInt}
gadd(a::GI, b::GI) = (a[1] + b[1], a[2] + b[2])
gneg(a::GI) = (-a[1], -a[2])
gmul(a::GI, b::GI) = (a[1] * b[1] - a[2] * b[2], a[1] * b[2] + a[2] * b[1])
gconj(a::GI) = (a[1], -a[2])
geq(a::GI, b::GI) = a[1] == b[1] && a[2] == b[2]

const GI0 = (BigInt(0), BigInt(0))
const GI1 = (BigInt(1), BigInt(0))
const GII = (BigInt(0), BigInt(1))
const GI4 = Matrix{GI}

sum_gis(xs) = reduce(gadd, xs; init = GI0)
zero4() = fill(GI0, 4, 4)
matmul(A::GI4, B::GI4) = [sum_gis([gmul(A[i, k], B[k, j]) for k in 1:4]) for i in 1:4, j in 1:4]
matadd(A::GI4, B::GI4) = [gadd(A[i, j], B[i, j]) for i in 1:4, j in 1:4]
matneg(A::GI4) = [gneg(A[i, j]) for i in 1:4, j in 1:4]
scale(u::GI, A::GI4) = [gmul(u, A[i, j]) for i in 1:4, j in 1:4]
mat_eq(A::GI4, B::GI4) = all(geq(A[i, j], B[i, j]) for i in 1:4 for j in 1:4)

# the four 2x2 sigma matrices as Gaussian-integer matrices
sigma = GI4[GI4([GI1 GI0; GI0 GI1]), GI4([GI0 GI1; GI1 GI0]),
           GI4([GI0 gneg(GII); GII GI0]), GI4([GI1 GI0; GI0 gneg(GI1)])]

function kron_gi(A::GI4, B::GI4)
    C = zero4()
    for i in 1:2, j in 1:2, k in 1:2, l in 1:2
        C[2 * (i - 1) + k, 2 * (j - 1) + l] = gmul(A[i, j], B[k, l])
    end
    C
end

P = Array{GI4}(undef, 4, 4)
for m in 0:3, n in 0:3
    P[m + 1, n + 1] = kron_gi(sigma[m + 1], sigma[n + 1])
end
basis = [P[m + 1, n + 1] for m in 0:3 for n in 0:3]
@assert length(basis) == 16 "the two-qubit Pauli group has 16 elements"

units = [GI1, gneg(GI1), GII, gneg(GII)]   # 1, -1, i, -i
nprod = 0
for A in basis, B in basis
    global nprod += 1
    M = matmul(A, B)
    found = false
    for u in units, C in basis
        if mat_eq(M, scale(u, C))
            found = true
            break
        end
    end
    @assert found "a product of two Pauli elements is not a unit times a Pauli element"
end
@assert nprod == 256 "all 16 x 16 = 256 products were checked"
println("  pauli        : all 256 products P_mn * P_ab are +-1 or +-i times exactly one of the 16 (Gaussian integers)")

# hermiticity of all 16: entry (i,j) conj equals entry (j,i)
for A in basis, i in 1:4, j in 1:4
    @assert geq(gconj(A[i, j]), A[j, i]) "a Pauli element is not Hermitian"
end
println("  hermitian    : all 16 elements satisfy P^dagger = P")

# trace-orthogonality tr(P P') = 4 delta
for A in basis, B in basis
    tr = sum_gis([sum_gis([gmul(A[i, k], B[k, i]) for k in 1:4]) for i in 1:4])
    target = mat_eq(A, B) ? (BigInt(4), BigInt(0)) : GI0
    @assert geq(tr, target) "trace orthogonality tr(P P') = 4 delta fails"
end
println("  orthogonal   : tr(P P') = 4 delta_ab on all 16 x 16 pairs")

## ---- 9. the projectors on the computational basis (swap involution) ----
# The grading is the COMPUTATIONAL-BASIS swap, not an eigenbasis: S sends
# 1 -> 1, 2 <-> 3, 4 -> 4, and the two sectors are PiR = (I4 + S)/2 and
# PiV = (I4 - S)/2.  This is the point the audit caught: with the swap, the
# diagonal of PiV is (0, 1/2, 1/2, 0), so the vertical population of a single
# basis vector is 1/2, NOT 0.  pV on the maximally mixed state is 1/4 instead,
# and the two numbers are asserted different.

I4 = [qr((i == j) ? 1 : 0, 1) for i in 1:4, j in 1:4]
S_mat = [qr(((i == j && (i == 1 || i == 4)) ||
             ((i == 2 && j == 3) || (i == 3 && j == 2))) ? 1 : 0, 1) for i in 1:4, j in 1:4]
PiR = (I4 + S_mat) / qr(2, 1)
PiV = (I4 - S_mat) / qr(2, 1)

# the action of S on the four basis vectors, stated as the map itself
basis_map = [1, 3, 2, 4]          # S e_j = e_{basis_map[j]}
for j in 1:4
    e = [qr((i == j) ? 1 : 0, 1) for i in 1:4]
    @assert S_mat * e == [qr((i == basis_map[j]) ? 1 : 0, 1) for i in 1:4] "S must send 1->1, 2<->3, 4->4"
end
@assert S_mat * S_mat == I4 "S^2 = I4"
@assert PiR + PiV == I4 "PiR + PiV = I4"
@assert PiR * PiV == zeros(Rational{BigInt}, 4, 4) "PiR * PiV = 0"
@assert sum(PiR[i, i] for i in 1:4) == qr(3, 1) "tr PiR = 3"
@assert sum(PiV[i, i] for i in 1:4) == qr(1, 1) "tr PiV = 1"
@assert S_mat * S_mat == PiR + PiV "S is the grading PiR - PiV, an involution"
@assert [PiV[i, i] for i in 1:4] == [qr(0, 1), qr(1, 2), qr(1, 2), qr(0, 1)] "the diagonal of PiV is (0, 1/2, 1/2, 0)"
println("  projectors   : S^2 = I4 (swap 1->1, 2<->3, 4->4), PiR + PiV = I4, PiR PiV = 0, tr PiR = 3, tr PiV = 1")

# pV(rho) = tr(PiV rho): the population of the swap-symmetric sector.
function pV(rho::Matrix{Rational{BigInt}})
    sum(sum(PiV[i, k] * rho[k, i] for k in 1:4) for i in 1:4)
end

pV_basis = [pV([qr((a == i && b == i) ? 1 : 0, 1) for a in 1:4, b in 1:4]) for i in 1:4]
@assert pV_basis == [qr(0, 1), qr(1, 2), qr(1, 2), qr(0, 1)] "pV on E_11..E_44 must be (0, 1/2, 1/2, 0)"
rho_mix = I4 / qr(4, 1)
@assert pV(rho_mix) == qr(1, 4) "pV on the maximally mixed state must be 1/4"
@assert pV_basis[2] != pV(rho_mix) "1/2 != 1/4: a basis vector is not maximally mixed"
@assert pV_basis[2] != qr(0, 1) "the audit case: pV of a basis vector is 1/2, not 0"
for i in 1:4
    @assert pV_basis[i] == PiV[i, i] "pV of a basis projector is the PiV diagonal entry"
end
println("  pV           : pV(E_ii) = (0, 1/2, 1/2, 0) on the four basis projectors, pV(mixed) = 1/4, and 1/2 != 1/4")

# the exact finite Pauli twirl: (1/16) sum_P P rho P = (tr rho / 4) I4, with the
# Gaussian integers split into real and imaginary parts by hand.
function twirl(rho::Matrix{Rational{BigInt}})
    acc = zeros(Rational{BigInt}, 4, 4)
    imag_max = qr(0, 1)
    for A in basis, i in 1:4, j in 1:4
        re = qr(0, 1)
        im = qr(0, 1)
        for k in 1:4, l in 1:4
            (ar, ai) = A[i, k]
            (br, bi) = A[l, j]
            re += ar * rho[k, l] * br - ai * rho[k, l] * bi
            im += ar * rho[k, l] * bi + ai * rho[k, l] * br
        end
        acc[i, j] += re / qr(16, 1)
        imag_max = max(imag_max, abs(im))
    end
    (acc, imag_max)
end

for rho in (
    [qr(i * 4 + j, 37) for i in 1:4, j in 1:4],
    [qr((i == j) ? 1 : 0, 1) for i in 1:4, j in 1:4],
    [qr(i * j, 11) for i in 1:4, j in 1:4],
    [qr((i - j)^2 - 3 * i + j, 13) for i in 1:4, j in 1:4],
)
    (t, imag_max) = twirl(rho)
    @assert imag_max == qr(0, 1) "the twirl of a real matrix has no imaginary part"
    expected = (sum(rho[i, i] for i in 1:4) / qr(4, 1)) * I4
    @assert t == expected "twirl(rho) = (tr rho / 4) I4 fails"
end
println("  twirl        : (1/16) sum_P P rho P = (tr rho / 4) I4 on four exact rational inputs")

# [P_01, P_02] != 0, and the four diagonal directions commute
P01 = P[1, 2]        # sigma_0 kron sigma_1
P02 = P[1, 3]        # sigma_0 kron sigma_2
@assert !mat_eq(matmul(P01, P02), matmul(P02, P01)) "P_01 and P_02 do not commute"
diag = [P[m + 1, m + 1] for m in 0:3]
for A in diag, B in diag
    @assert mat_eq(matmul(A, B), matmul(B, A)) "the four diagonal directions must commute"
end
println("  commutators  : [P_01, P_02] != 0; the four diagonal directions P_00, P_11, P_22, P_33 commute")

## ---- 10. the symplectic twist T_op ----
# T_op(X) = (sigma_2 kron sigma_2) X^T (sigma_2 kron sigma_2).  It fixes every Pauli
# element up to the sign eta_mu eta_nu with eta = (-1, +1, +1, +1), and it reverses
# products.  Everything below is exact Gaussian-integer arithmetic.

Y_tw = kron_gi(sigma[3], sigma[3])          # sigma_2 kron sigma_2
transpose_gi(A::GI4) = [A[j, i] for i in 1:4, j in 1:4]
T_op(A::GI4) = matmul(matmul(Y_tw, transpose_gi(A)), Y_tw)
eta(m::Int) = (m == 0) ? BigInt(-1) : BigInt(1)

@assert mat_eq(matmul(Y_tw, Y_tw), [GI1 GI0 GI0 GI0; GI0 GI1 GI0 GI0; GI0 GI0 GI1 GI0; GI0 GI0 GI0 GI1]) "Y^2 = I4"

for m in 0:3, n in 0:3
    A = P[m + 1, n + 1]
    @assert mat_eq(T_op(A), scale((eta(m) * eta(n), BigInt(0)), A)) "T_op(P_mu_nu) = eta_mu eta_nu P_mu_nu fails"
end
for A in basis, B in basis
    @assert mat_eq(T_op(matmul(A, B)), matmul(T_op(B), T_op(A))) "T_op(XY) = T_op(Y) T_op(X) fails"
end
for A in basis
    @assert mat_eq(T_op(T_op(A)), A) "T_op is an involution on the Pauli group"
end
@assert mat_eq(T_op(P01), scale((BigInt(-1), BigInt(0)), P01)) "T_op sends P_01 to -P_01"
println("  T_op         : T_op(P_mn) = eta_m eta_n P_mn on all 16, eta = (-1,+1,+1,+1); T_op(XY) = T_op(Y) T_op(X) on all 256 pairs")

println("VerifyBT3: ALL CHECKS PASSED (exact rational coverage, BigFloat only for cos pi / sin pi)")
