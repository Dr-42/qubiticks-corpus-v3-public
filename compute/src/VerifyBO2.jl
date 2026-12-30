#!/usr/bin/env julia
# VerifyBO2.jl - independent verification of Era-1 stratum BO.2 (the bosonic
# capstone: the nine-interface 26D carrier, rung activation, the 19+7 coset, the
# unitary conjugation and additive obstruction, the routed 2x2 blocks, Pi24, the
# propagation exhaustion, the sealed rung tower and the Ihara zeta pole).
#
# Mirrors the definitions of Qubiticks/Era1/Strata2_Bosonic/BO2_Carrier_Spec.lean
# and recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for every share, and
# Complex{Rational{BigInt}} for the Gaussian shares.  No floats anywhere.

using LinearAlgebra

const R = Rational{BigInt}
const G = Complex{R}

qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
zg(a::Integer, b::Integer) = Complex{R}(qr(a, b), qr(0, 1))
const One = zg(1, 1); const Zero = zg(0, 1)

qzero = qr(0, 1); qone = qr(1, 1); const qtwo = qr(2, 1); const qhalf = qr(1, 2)
const qquarter = qr(1, 4); const qnegone = qr(-1, 1); const qfour = qr(4, 1)

ok(what, n) = println("  ok  ", rpad(what, 68), " ", n)

## ---- the nine interfaces, ranks, rungs and the coset ---------------------

const NAMES = [:Jp, :Jm, :G, :W, :H, :Dp, :EM, :S, :Dm]
const RANKS = [3, 3, 5, 3, 1, 1, 1, 8, 1]
const SIGNS = [1, -1, 1, -1, 1, 1, 1, 1, -1]
indexof(name) = findfirst(==(name), NAMES)
rank(name) = RANKS[indexof(name)]
sign(name) = SIGNS[indexof(name)]

inRung(n, name) =
    name in (:Jp, :Jm) ? true :
    name in (:G, :W, :H, :Dp) ? (1 <= n) :
    name == :EM ? (2 <= n) :
    name == :S ? (3 <= n) :
    name == :Dm ? (4 <= n) : false

rungCarrierDim(n) = sum(rank(A) for A in NAMES if inRung(n, A))
C_q = 16
D_tau(n) = big(2)^(n + 1)
O(n) = D_tau(n) - 16

@assert length(NAMES) == 9
@assert sum(RANKS) == 26
@assert rungCarrierDim.(0:5) == [6, 16, 17, 25, 26, 26]
@assert rungCarrierDim(0) == 6
@assert rungCarrierDim(1) == C_q
@assert rungCarrierDim(2) == 17
@assert rungCarrierDim(3) == 25
for n in 4:20
    @assert rungCarrierDim(n) == 26 "the carrier is saturated at rung $(n)"
end
for n in 0:20
    @assert (inRung(n, :EM) == true) == (2 <= n)
    @assert (inRung(n, :S) == true) == (3 <= n)
    @assert (inRung(n, :Dm) == true) == (4 <= n)
end
for n in 0:1
    @assert !inRung(n, :EM) && !inRung(n, :S) && !inRung(n, :Dm)
end
ok("nine interfaces, rank sum 26, five rung carrier dimensions", 9)

emReachDiff(A) = qr(sign(:EM) - sign(A), 1)
isReachable(A) = emReachDiff(A) != qzero
reachable = [A for A in NAMES if isReachable(A)]
@assert reachable == [:Jm, :W, :Dm]
dimPlus = sum(rank(A) for A in NAMES if sign(A) == 1)
dimMinus = sum(rank(A) for A in NAMES if sign(A) == -1)
@assert dimPlus == 19 && dimMinus == 7 && dimPlus + dimMinus == 26
@assert dimPlus * dimMinus == 133
@assert 2 * dimPlus * dimMinus == 266
@assert sign(:Jp) == 1 && sign(:G) == 1 && sign(:H) == 1 &&
        sign(:Dp) == 1 && sign(:EM) == 1 && sign(:S) == 1
@assert sign(:W) == -1 && sign(:Jm) == -1 && sign(:Dm) == -1
@assert sum(rank(A) for A in NAMES if isReachable(A)) == 7
@assert qr(11, 1) + qone == 12
ok("19 + 7 coset split, reachable massless complement and carrier trace", 12)

## ---- the routed 2x2 blocks and Pi24 --------------------------------------

routed2(fa, fb, c) = Complex{R}[zg(1, 1) * Complex{R}(fa, qr(0, 1)) Complex{R}(c, qr(0, 1));
                                    Complex{R}(c, qr(0, 1)) Complex{R}(fb, qr(0, 1))]
det2(M) = M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1]
routedCharPoly(fa, fb, c, lam) = (fa - lam) * (fb - lam) - c * c
routedDisc(fa, fb, c) = (fa - fb) * (fa - fb) + 4 * c * c

for (fa, fb, c, lam) in ((qr(1, 1), qr(-1, 1), qr(1, 1), qr(3, 5)),
                         (qr(2, 3), qr(5, 7), qr(-1, 4), qr(2, 5)),
                         (qr(1, 1), qr(1, 1), qr(1, 2), qr(1, 2)))
    M = routed2(fa, fb, c)
    @assert tr(M) == Complex{R}(fa + fb, qr(0, 1))
    @assert det2(M) == Complex{R}(fa * fb - c * c, qr(0, 1))
    @assert routedCharPoly(fa, fb, c, lam) ==
            lam * lam - (fa + fb) * lam + (fa * fb - c * c)
    @assert routedDisc(fa, fb, c) ==
            (fa + fb) * (fa + fb) - 4 * (fa * fb - c * c)
end
@assert routedDisc(qone, qnegone, qone) == qr(8, 1)
@assert routedDisc(qone, qone, qhalf) == qr(1, 1)
@assert routedCharPoly(qone, qone, qhalf, qr(3, 2)) == qzero
@assert routedCharPoly(qone, qone, qhalf, qhalf) == qzero
@assert routedDisc(qone, qnegone, qr(3, 10)) == qr(109, 25)
@assert routedDisc(qone, qnegone, qr(1, 10)) == qr(101, 25)
@assert 26 - rank(:Dp) - rank(:Dm) == 24
@assert 24 == 6 * 4 && 26 % 4 == 2 && 24 % 4 == 0
ok("routed trace, determinant, characteristic polynomial and Pi24 split", 14)

## ---- the propagation exhaustion -----------------------------------------

isDynamical(A) = A in (:EM, :S)
isMasslessSector(A) = A in (:EM, :S)
propInf(A) = isMasslessSector(A) && (rank(A) == 1) && isDynamical(A)
sectorPol(A) = isMasslessSector(A) ? 2 : 3
@assert [A for A in NAMES if propInf(A)] == [:EM]
@assert [A for A in NAMES if isDynamical(A)] == [:EM, :S]
@assert sectorPol(:EM) == 2 && sectorPol(:S) == 2
@assert sectorPol(:W) == 3 && sectorPol(:H) == 3
@assert sectorPol(:EM) * rank(:EM) == 2
ok("the photon is the unique infinite-range dynamical rank-one sector", 9)

## ---- the sealed rung tower and the Ihara zeta values --------------------

function cumOverflow(n::Int)
    n <= 3 && return big(0)
    return cumOverflow(n - 1) + O(n)
end
for n in 3:15
    @assert cumOverflow(n) + 16 * n == 4 * 2^n + 16 "cumulative overflow closed form at $(n)"
end
@assert cumOverflow(4) == C_q
@assert (cumOverflow(4), cumOverflow(5), cumOverflow(6)) == (16, 64, 176)
for n in 5:15
    @assert C_q < cumOverflow(n) "cumulative overflow exceeds capacity after the fourth rung"
end
ok("cumulative overflow closed form through n = 15", 13)

iharaTopPoly(d, u) = 1 - d * u + (d - 1) * u * u
iharaPoleCond(d, u) = (d - 1) * u == 1
for d in 1:10, u in (qr(0, 1), qr(1, 2), qr(2, 3), qr(3, 5), qr(-1, 7))
    @assert iharaTopPoly(d, u) == (1 - u) * (1 - (d - 1) * u) "Ihara factorisation at d = $(d)"
end
for d in 2:10
    @assert (iharaPoleCond(d, qhalf) == (d == 3)) "the half pole is the order-three pole"
    @assert iharaPoleCond(d, qr(1, d - 1))
    @assert iharaTopPoly(d, qr(1, d - 1)) == 0 "the Ihara polynomial vanishes at its pole"
end
@assert iharaTopPoly(3, qhalf) == 0
ok("Ihara factorisation, half pole and order-three pole vanishing", 20)

zetaRegPart(inv1p2e) = -2 * C_q * inv1p2e
zetaFinitePart = -2 * C_q
fStarSign = qr(-1, 1)
for eps in (qr(0, 1), qr(1, 2), qr(1, 10), qr(2, 3), qr(-1, 5))
    inv1p2e = inv(1 + 2 * eps)
    @assert zetaRegPart(inv1p2e) - zetaFinitePart == 4 * C_q * eps * inv1p2e
end
@assert zetaRegPart(qone) == zetaFinitePart
@assert zetaFinitePart == -32
@assert fStarSign * fStarSign == 1
@assert fStarSign * (2 * C_q) == zetaFinitePart
# Laurent sample: at eps = 1/10 the first correction is 64 * eps / (1 + 2 eps)
@assert zetaRegPart(inv(1 + 2 * qr(1, 10))) - zetaFinitePart ==
        4 * C_q * qr(1, 10) * inv(1 + 2 * qr(1, 10))
ok("zeta regular part, finite part, sign square and unit value", 10)

## ---- concrete 4x4 unitary conjugation, vertex and obstruction -----------

mat4(f) = [f(i, j) for i in 1:4, j in 1:4]
I4 = mat4((i, j) -> i == j ? One : Zero)
F4 = mat4((i, j) -> i == j ? (i <= 2 ? One : -One) : Zero)
W4 = mat4((i, j) -> ((i == 1 && j == 3) || (i == 3 && j == 1)) ? One : Zero)
K4 = mat4((i, j) -> (i == 1 && j == 3) ? One : (i == 3 && j == 1) ? -One : Zero)
U4 = zeros(G, 4, 4)
U4[1, 2] = One; U4[2, 1] = One; U4[3, 3] = One; U4[4, 4] = One
id4 = zeros(G, 4, 4)
conjMat(U, F) = U * F * adjoint(U)
linVertex(theta, K, F) = theta * (K * F - F * K)

@assert adjoint(U4) * U4 == I4 && U4 * adjoint(U4) == I4
@assert F4 * F4 == I4 && adjoint(F4) == F4
@assert adjoint(W4) == W4 && W4 != id4
@assert adjoint(K4) == -K4
@assert F4 * W4 + W4 * F4 == id4
@assert (F4 + W4) * (F4 + W4) != I4
@assert adjoint(conjMat(U4, W4)) == conjMat(U4, W4)
@assert conjMat(U4, W4) isa Matrix{G}
@assert conjMat(U4, F4) * conjMat(U4, F4) == I4
@assert tr(conjMat(U4, W4)) == tr(W4)
@assert adjoint(linVertex(One, K4, F4)) == linVertex(One, K4, F4)
ok("conjugation, involution, trace, commutator vertex and additive obstruction", 11)

println()
println("VerifyBO2: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
