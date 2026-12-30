#!/usr/bin/env julia
# VerifyBO1.jl - independent verification of Era-1 stratum BO.1 (the vacuum tier:
# the dark overflow and the Platonic dark densities, the two-fluid vacuum and the
# ambient field, the mass-dimension ledger, and the Z_2-graded supertrace).
#
# Mirrors the definitions of Qubiticks/Era1/Strata2_Bosonic/BO1_Vacuum_Spec.lean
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

ok(what, n) = println("  ok  ", rpad(what, 66), " ", n)

## ---- 1. the overflow datum and the capacity ------------------------------

C_q = 16
D_tau(n) = big(2)^(n + 1)
O(n) = D_tau(n) - 16

@assert C_q == 16 "the capacity is sixteen"
for n in 4:24
    @assert O(n) == big(2)^(n + 1) - 16 && O(n) > 0 "overflow onset at $(n)"
end
@assert O(4) == C_q "the fourth overflow equals the capacity"
@assert O(4) == 16 && O(6) == 112 && O(8) == 496 && O(10) == 2032 && O(12) == 8176
ok("overflow onset beyond n = 3 and the five recorded values", 5)

## ---- 2. Pascal binomial, admissible fraction and dark overflow ---------

function chooseNat(n::Int, k::Int)
    k == 0 && return 1
    n == 0 && return 0
    return chooseNat(n - 1, k - 1) + chooseNat(n - 1, k)
end

function qpow(x, k::Int)
    k == 0 && return qone
    return x * qpow(x, k - 1)
end

binomTerm(n, k, p) = qr(chooseNat(n, k), 1) * qpow(p, k) * qpow(qone - p, n - k)

function fAdm(n::Int, p)
    acc = qzero
    for k in 0:min(3, n)
        acc += binomTerm(n, k, p)
    end
    return acc
end

pDMinus(n, p) = qone - fAdm(n, p)
regDarkDensity(V::Int, deg::Int, p) = qr(V * O(deg), 1) * pDMinus(deg, p)
polyDarkDensity(m::Int, p) = regDarkDensity(m, 4, p)

# the Pascal triangle, built row by row, checks the recursion itself
function pascalRow(n::Int)
    row = BigInt[1]
    for _ in 1:n
        nxt = BigInt[1]
        for i in 1:(length(row) - 1)
            push!(nxt, row[i] + row[i + 1])
        end
        push!(nxt, big(1))
        row = nxt
    end
    return row
end
for n in 0:12
    row = pascalRow(n)
    for k in 0:(n + 1)
        want = k <= n ? row[k + 1] : big(0)
        @assert chooseNat(n, k) == want "chooseNat($(n), $(k))"
    end
end

samplep = (qr(0, 1), qr(1, 7), qr(1, 2), qr(2, 3), qr(1, 1), qr(-3, 5))
for n in 0:3, p in samplep
    @assert fAdm(n, p) == qone "admissible fraction is one below n = 4"
    @assert pDMinus(n, p) == qzero "dark overflow vanishes below n = 4"
end
for n in 4:12
    @assert fAdm(n, qone) == qzero "admissible fraction vanishes at p = 1"
    @assert pDMinus(n, qone) == qone "dark overflow is one at p = 1"
    for p in (qr(1, 10), qr(1, 2), qr(2, 3), qr(7, 8), qr(1, 1))
        @assert pDMinus(n, p) > 0 "strict overflow for 0 < p <= 1 at n = $(n)"
    end
end
ok("admissible cutoff: one below n = 4 and strict onset beyond", 16)

for n in 3:10, p in samplep
    lhs = fAdm(n + 1, p)
    rhs = fAdm(n, p) - qr(chooseNat(n, 3), 1) * qpow(p, 4) * qpow(qone - p, n - 3)
    @assert lhs == rhs "admissible step at n = $(n)"
end
ok("admissible step identity", 48)

for m in 0:10, p in samplep
    @assert polyDarkDensity(m, p) == qr(16 * m, 1) * qpow(p, 4) "Platonic density"
end
for V in 0:5, deg in 0:8
    @assert regDarkDensity(V, deg, qzero) == qzero "regular density vanishes at p = 0"
end
@assert regDarkDensity(4, 6, qone) == qr(448, 1)
@assert regDarkDensity(8, 6, qone) == qr(896, 1)
@assert regDarkDensity(6, 8, qone) == qr(2976, 1)
@assert regDarkDensity(20, 6, qone) == qr(2240, 1)
@assert regDarkDensity(12, 10, qone) == qr(24384, 1)
@assert regDarkDensity(4, 6, qhalf) == qr(154, 1)
@assert regDarkDensity(8, 6, qhalf) == qr(308, 1)
@assert regDarkDensity(6, 8, qhalf) == qr(15159, 8)
@assert regDarkDensity(20, 6, qhalf) == qr(770, 1)
@assert regDarkDensity(12, 10, qhalf) == qr(20193, 1)
ok("Platonic dark densities at p = 1 and p = 1/2", 10)

## ---- 3. the two-fluid vacuum and the ambient field ----------------------

wDPlus = qnegone
wDMinus = qzero
rhoVac(rhoDp, rhoDm) = rhoDp + rhoDm
pVac(rhoDp) = -rhoDp
xDPlus(rhoDp, rhoVacInv) = rhoDp * rhoVacInv
xDMinus(rhoDm, rhoVacInv) = rhoDm * rhoVacInv
wVac(rhoDp, rhoVacInv) = -(rhoDp * rhoVacInv)

@assert wDPlus != wDMinus "the two weights differ"
for rhoDp in (qr(1, 3), qr(1, 1), qr(2, 1), qr(7, 5)),
    rhoDm in (qr(0, 1), qr(1, 4), qr(1, 1), qr(5, 2))
    rhoVacInv = inv(rhoDp + rhoDm)
    @assert rhoVac(rhoDp, rhoDm) * rhoVacInv == qone "the two densities sum to the vacuum"
    @assert xDPlus(rhoDp, rhoVacInv) + xDMinus(rhoDm, rhoVacInv) == qone "fractions sum to one"
    @assert wVac(rhoDp, rhoVacInv) == qnegone + xDMinus(rhoDm, rhoVacInv) "the weight identity"
    @assert pVac(rhoDp) * rhoVacInv == wVac(rhoDp, rhoVacInv) "the pressure identity"
    @assert -qone <= wVac(rhoDp, rhoVacInv) < 0 "the weight lies in the closed unit interval"
    @assert (wVac(rhoDp, rhoVacInv) == qnegone) == (rhoDm == 0) "the dust endpoint"
    @assert (wVac(rhoDp, rhoVacInv) == qnegone / 2) == (rhoDm == rhoDp) "the equipartition share"
    if wVac(rhoDp, rhoVacInv) == -qhalf
        @assert rhoVac(rhoDp, rhoDm) == 2 * rhoDp "equipartition doubles the positive density"
    end
end
# the recorded equipartition sample: rhoDp = rhoDm = 2 gives vacuum density 4
@assert rhoVac(qtwo, qtwo) == qfour
@assert wVac(qtwo, inv(qfour)) == -qhalf
@assert pVac(qtwo) * inv(qfour) == wVac(qtwo, inv(qfour))
ok("two-fluid fractions, endpoints and equipartition", 16)

omegaSq(eps) = qone - 4 * eps
thetaStar(eps, theta0) = omegaSq(eps) * theta0
for theta0 in (qr(1, 1), qr(2, 1), qr(7, 3))
    @assert thetaStar(qzero, theta0) == theta0 "the bare pole"
    for eps in (qr(0, 1), qr(1, 10), qr(1, 4))
        @assert 0 <= thetaStar(eps, theta0) <= theta0 "the closed window"
    end
    for eps in (qr(1, 100), qr(1, 8), qr(1, 5))
        @assert 0 < thetaStar(eps, theta0) < theta0 "the strict window"
    end
end
ok("ambient pole at zero and over the first quarter", 6)

## ---- 4. the mass-dimension ledger, the critical energy and scale -------

dimH = qr(-1, 2); dimL = qr(-1, 2); dimArea = qr(-1, 1); dimE = qr(1, 2)
dimGN = qr(-1, 1); dimKappaSq = qr(-1, 1); dimCurv = qr(1, 1)
dimTheta = qr(1, 1); dimStress = qr(2, 1); dimAction = qr(0, 1)
dimFfull = qr(0, 1); dimThetaStar = qr(0, 1)
eCrit(r, h0Inv) = 2 * r * h0Inv
suDim(n::Int) = n * n - 1
maxSectorRank = 8

@assert dimGN == 2 * dimH
@assert dimArea == 2 * dimL
@assert dimThetaStar == dimTheta + 2 * dimH
@assert dimStress == dimTheta - dimKappaSq
@assert dimStress == -4 * dimH
@assert dimE == -dimH
@assert dimAction == 0 && dimFfull == 0
@assert dimCurv == dimTheta
@assert dimCurv == dimKappaSq + dimStress
ok("mass-dimension ledger", 8)

gNewton(h0, l2inv) = qr(1, 4) * h0 * h0 * l2inv
for lam in (qr(2, 1), qr(1, 3), qr(-5, 7)),
    h0 in (qr(1, 2), qr(3, 1)), h0Inv in (qr(1, 1), qr(2, 1)),
    l2inv in (qr(4, 1), qr(5, 3)), r in (qr(1, 1), qr(2, 5))
    lamInv = inv(lam)
    @assert lam * lamInv == qone
    @assert gNewton(lam * h0, l2inv) == lam * lam * gNewton(h0, l2inv)
    @assert eCrit(r, lamInv * h0Inv) == lamInv * eCrit(r, h0Inv)
end
ok("Newton coupling and critical energy scale invariance", 12)

@assert suDim(3) == maxSectorRank == 8
for n in 4:30
    @assert maxSectorRank < suDim(n) && 15 <= suDim(n) "sector exclusion at n = $(n)"
end
ok("locked-sector exclusion: rank 8 at order three and 15 beyond", 30)

## ---- 5. the Z_2 grading, the supertrace and the graded commutator ------

gradingMat4 = [i == j ? (i <= 2 ? One : -One) : Zero for i in 1:4, j in 1:4]
I4 = [i == j ? One : Zero for i in 1:4, j in 1:4]
str4(M) = M[1, 1] + M[2, 2] - M[3, 3] - M[4, 4]
tr4(M) = M[1, 1] + M[2, 2] + M[3, 3] + M[4, 4]
superComm4(oddX, oddY, X, Y) = (oddX && oddY) ? (X * Y + Y * X) : (X * Y - Y * X)

@assert str4(I4) == Zero
@assert str4(gradingMat4) == 4 * One
function mat4(entries)
    M = zeros(G, 4, 4)
    for i in 1:4, j in 1:4
        M[i, j] = entries[4 * (i - 1) + j]
    end
    return M
end
sampleM1 = mat4([zg(1, 1), zg(2, 1), Zero, Zero,
                 zg(0, 1), zg(-1, 1), zg(1, 1), Zero,
                 Zero, Zero, zg(3, 1), zg(0, 1),
                 Zero, Zero, zg(1, 1), zg(2, 1)])
sampleM2 = mat4([Zero, zg(1, 1), zg(0, 1), Zero,
                 Zero, Zero, Zero, zg(1, 1),
                 Zero, Zero, Zero, Zero,
                 zg(0, -1), Zero, Zero, Zero])
for M in (sampleM1, sampleM2, gradingMat4, I4)
    @assert str4(M) == tr4(gradingMat4 * M) "the supertrace is the trace against the grading"
end
ok("supertrace as the graded trace, on the identity and the grading", 6)

# block constructors: even matrices are block diagonal, odd matrices are block
# off-diagonal.  A and B are arbitrary two-by-two Gaussian matrices.
blk4(A, B) = [A zeros(G, 2, 2); zeros(G, 2, 2) B]
off4(A, B) = [zeros(G, 2, 2) A; B zeros(G, 2, 2)]
isEven4(M) = all(M[i, j] == Zero for i in 1:4, j in 1:4
                  if (i <= 2 && j >= 3) || (i >= 3 && j <= 2))
isOdd4(M) = all(M[i, j] == Zero for i in 1:4, j in 1:4
                 if (i <= 2 && j <= 2) || (i >= 3 && j >= 3))

function mat2(entries)
    M = zeros(G, 2, 2)
    for i in 1:2, j in 1:2
        M[i, j] = entries[2 * (i - 1) + j]
    end
    return M
end
blocks = (mat2([One, zg(1, 1), zg(0, 1), -One]),
          mat2([zg(2, 1), Zero, zg(1, 1), One]),
          mat2([zg(1, 2), zg(-1, 3), zg(0, 1), zg(2, 1)]),
          mat2([Zero, One, One, Zero]))

evens = Matrix{G}[]
odds = Matrix{G}[]
for A in blocks, B in blocks
    push!(evens, blk4(A, B))
    push!(odds, off4(A, B))
end
# all four are block diagonal / block off-diagonal respectively
@assert all(isEven4, evens) "the even matrices are block diagonal"
@assert all(isOdd4, odds) "the odd matrices are block off-diagonal"
# the supertrace identity on every pair
for M in vcat(evens, odds)
    @assert str4(M) == tr4(gradingMat4 * M) "graded trace identity"
end
for X in evens, Y in evens
    @assert str4(X * Y) == str4(Y * X) "even-even cyclicity"
    @assert str4(superComm4(false, false, X, Y)) == Zero "even-even commutator trace"
end
for X in evens, Y in odds
    @assert str4(X * Y) == Zero && str4(Y * X) == Zero "mixed products are off-diagonal"
    @assert str4(superComm4(false, true, X, Y)) == Zero "mixed graded commutator"
    @assert str4(superComm4(true, false, Y, X)) == Zero "mixed graded commutator reversed"
end
for X in odds, Y in odds
    @assert str4(X * Y) == -str4(Y * X) "odd-odd antisymmetry"
    @assert str4(superComm4(true, true, X, Y)) == Zero "odd-odd graded commutator"
end
ok("supertrace cyclicity and graded commutator on even and odd matrices",
   length(evens) + length(odds) + 4 * length(blocks)^4)

println()
println("VerifyBO1: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
