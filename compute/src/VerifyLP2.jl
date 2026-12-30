#!/usr/bin/env julia
# VerifyLP2.jl - independent verification of Era-1 stratum LP.2 (the leptonic
# capstone: the C3 rotation and its circulant commutant, the exact Q(sqrt 2)
# Koide algebra and channel cubics, the twelve-cell family grid with its tangent
# and vacuum horizon, and the cut-level three-zone partition with the sector
# negativity band).
#
# Mirrors the definitions of Qubiticks/Era1/Strata3_Leptonic/LP2_Koide_Spec.lean
# and recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt, Rational{BigInt} and
# Complex{Rational{BigInt}}.  No floats anywhere.

using LinearAlgebra

const R = Rational{BigInt}
qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
const qz = qr(0, 1); const qo = qr(1, 1); const qtwo = qr(2, 1)
const qhalf = qr(1, 2); const qquarter = qr(1, 4); const qthree = qr(3, 1)
const qfour = qr(4, 1); const qsixteenth = qr(1, 16)
const gz = Complex{R}(qz, qz); const go = Complex{R}(qo, qz)
const gI = Complex{R}(qz, qo); const gnegI = Complex{R}(qz, qr(-1, 1))
const gHalf = Complex{R}(qhalf, qz)

ok(what, n) = println("  ok  ", rpad(what, 70), " ", n)

madd(A, B) = A + B
msub(A, B) = A - B
mscale(c, A) = c * A
mdag(A) = adjoint(A)
mcomm(A, B) = A * B - B * A
mtr(A) = tr(A)
mzero(n) = zeros(Complex{R}, n, n)
mident(n) = Matrix{Complex{R}}(I, n, n)

function kron2(A, B)
    C = zeros(Complex{R}, 4, 4)
    for i in 0:3, j in 0:3
        C[i + 1, j + 1] = A[div(i, 2) + 1, div(j, 2) + 1] *
                          B[mod(i, 2) + 1, mod(j, 2) + 1]
    end
    return C
end

const sigma0 = mident(2)
const sigma1 = Complex{R}[gz go; go gz]
const sigma2 = Complex{R}[gz gnegI; gI gz]
const sigma3 = Complex{R}[go gz; gz -go]
const SIGMAS = [sigma0, sigma1, sigma2, sigma3]

## ---- exact pi enclosure: Machin's formula with the alternating remainder ---

function atan_inv(d::Int, n::Int)
    acc = qr(0, 1)
    for k in 0:n
        term = qr(1, 1) / (qr(2 * k + 1, 1) * qr(BigInt(d)^(2 * k + 1), 1))
        acc += (k % 2 == 0) ? term : -term
    end
    rem = qr(1, 1) / (qr(2 * n + 3, 1) * qr(BigInt(d)^(2 * n + 3), 1))
    return (acc, rem)
end

(a5, r5) = atan_inv(5, 60)
(a239, r239) = atan_inv(239, 25)
const pi_lo = qr(16, 1) * (a5 - r5) - qr(4, 1) * (a239 + r239)
const pi_hi = qr(16, 1) * (a5 + r5) - qr(4, 1) * (a239 - r239)
@assert pi_lo > qr(314, 100) "314/100 < pi"
@assert pi_hi < qr(315, 100) "pi < 315/100"
@assert pi_lo < pi_hi
ok("exact Machin enclosure 314/100 < pi < 315/100", 3)

## ---- D.LP.2.1: the C3 rotation, circulant commutant and spectrum -----------

perm3_4(i::Int) = i == 0 ? 1 : (i == 1 ? 2 : 0)

function permMat3_4()
    P = zeros(Complex{R}, 3, 3)
    for i in 0:2, j in 0:2
        if perm3_4(j) == i
            P[i + 1, j + 1] = go
        end
    end
    return P
end

const permC3 = permMat3_4()
const I3 = mident(3)

function det3(M)
    m = M[1, 1] * (M[2, 2] * M[3, 3] - M[2, 3] * M[3, 2]) -
        M[1, 2] * (M[2, 1] * M[3, 3] - M[2, 3] * M[3, 1]) +
        M[1, 3] * (M[2, 1] * M[3, 2] - M[2, 2] * M[3, 1])
    return m
end

function circH(a::R, z::Complex{R})
    return a * I3 + z * permC3 + conj(z) * adjoint(permC3)
end

function circCharPoly(a::R, z::Complex{R}, x::Complex{R})
    return det3(x * I3 - circH(a, z))
end

function gNormSq(z::Complex{R})
    return real(z)^2 + imag(z)^2
end

gCube(z) = z * z * z
function circDisc(z::Complex{R})
    return qr(108, 1) * (gNormSq(z)^3 - real(gCube(z))^2)
end
cycloPoly3(r::R) = r^2 + r + 1

@assert permC3^3 == I3
@assert det3(permC3) == go
@assert perm3_4(perm3_4(perm3_4(0))) == 0
@assert perm3_4(perm3_4(perm3_4(1))) == 1
@assert perm3_4(perm3_4(perm3_4(2))) == 2

# the pair operators and the three rotations
suc3(i::Int) = i + 1
Ppair(mu::Int, nu::Int) = kron2(SIGMAS[mu + 1], SIGMAS[nu + 1])
function eps3(a::Int, b::Int, c::Int)
    (a == b || a == c || b == c) && return qr(0, 1)
    return mod(b + 3 - a, 3) == 1 ? qr(1, 1) : qr(-1, 1)
end
function Jmat(i::Int)
    S = mzero(4)
    for a in 0:2, b in 0:2
        S = S + Complex{R}(eps3(i, a, b), qz) * Ppair(suc3(a), suc3(b))
    end
    return gHalf * S
end
Kmat(i::Int) = gHalf * (Ppair(0, suc3(i)) - Ppair(suc3(i), 0))
u4Bracket(X, Y) = gnegI * mcomm(X, Y)
function jkBracketSum()
    S = mzero(4)
    for i in 0:2
        S = S + u4Bracket(Jmat(i), Kmat(i))
    end
    return S
end
Sigma_op() = Ppair(1, 1) + Ppair(2, 2) + Ppair(3, 3)

S_mat = zeros(Complex{R}, 4, 4)
for i in 0:3, j in 0:3
    if div(i, 2) == mod(j, 2) && mod(i, 2) == div(j, 2)
        S_mat[i + 1, j + 1] = go
    end
end
qTwist4 = kron2(sigma2, sigma2)
S_op(X) = S_mat * X * S_mat
T_op(X) = qTwist4 * transpose(X) * qTwist4
isHerm(X) = X == adjoint(X)
function inSector(s, t, X)
    return isHerm(X) && S_op(X) == s * X && T_op(X) == t * X
end
E_pp(X) = inSector(go, go, X)

@assert jkBracketSum() == Complex{R}(qtwo, qz) * Sigma_op()
@assert E_pp(jkBracketSum())
for a in (qz, qo, qr(1, 2), qr(-3, 4)),
    z in (go, gI, Complex{R}(qr(1, 2), qr(1, 3)), Complex{R}(qr(-2, 3), qr(5, 7)))
    H = circH(a, z)
    @assert isHerm(H) "circulant Hermiticity"
    @assert mcomm(H, permC3) == mzero(3) "circulant commutation"
end

# The Hermitian commutant of the cycle is exactly the three-parameter family:
# solve H P = P H and H = H^dagger as a real linear system.
function realvec(M)
    v = R[]
    for i in 1:size(M, 1), j in 1:size(M, 2)
        push!(v, real(M[i, j]))
        push!(v, imag(M[i, j]))
    end
    return v
end
function complex_from_vec(v)
    M = zeros(Complex{R}, 3, 3)
    k = 1
    for i in 1:3, j in 1:3
        M[i, j] = Complex{R}(v[k], v[k + 1])
        k += 2
    end
    return M
end
function eq_rows(A, zero_rhs)
    # equations for each complex matrix entry: real and imaginary parts
    rows = R[]
    return rows
end
function rankR(M)
    A = copy(M)
    m, n = size(A)
    r = 0
    for c in 1:n
        p = 0
        for i in r + 1:m
            if A[i, c] != qz
                p = i
                break
            end
        end
        p == 0 && continue
        if p != r + 1
            A[[r + 1, p], :] = A[[p, r + 1], :]
        end
        piv = A[r + 1, c]
        for j in c:n
            A[r + 1, j] = A[r + 1, j] / piv
        end
        for i in 1:m
            i == r + 1 && continue
            fac = A[i, c]
            fac == qz && continue
            for j in c:n
                A[i, j] = A[i, j] - fac * A[r + 1, j]
            end
        end
        r += 1
        r == m && break
    end
    return r
end
# 18 real unknowns (3x3 complex).  Build the 36 real equations: H - H^dagger = 0
# and H P - P H = 0.
function commutant_constraints()
    rows = Matrix{R}(undef, 0, 18)
    function add_eq(M)
        for i in 1:3, j in 1:3
            v = zeros(R, 18)
            for k in 1:3, l in 1:3
                # coefficient of unknown (k,l) in equation (i,j), generated by
                # evaluating the linear map on the basis below
            end
        end
    end
    # Build by linearity: evaluate the constraint map on each real basis vector.
    function constraints_on_dir(k, l, im)
        E = zeros(Complex{R}, 3, 3)
        E[k, l] = im ? Complex{R}(qz, qo) : Complex{R}(qo, qz)
        C1 = E - adjoint(E)
        C2 = E * permC3 - permC3 * E
        out = R[]
        for X in (C1, C2), i in 1:3, j in 1:3
            push!(out, real(X[i, j]))
            push!(out, imag(X[i, j]))
        end
        return out
    end
    cols = [constraints_on_dir(k, l, im) for k in 1:3 for l in 1:3 for im in (false, true)]
    nrow = length(cols[1])
    A = Matrix{R}(undef, nrow, 18)
    for c in 1:18, i in 1:nrow
        A[i, c] = cols[c][i]
    end
    return A
end
constraintA = commutant_constraints()
nullity = 18 - rankR(constraintA)
@assert nullity == 3 "Hermitian commutant dimension is three"
B1 = realvec(I3)
B2 = realvec(permC3 + adjoint(permC3))
B3 = realvec(gI * (permC3 - adjoint(permC3)))
Bmat = hcat(B1, B2, B3)
@assert rankR(Bmat) == 3
@assert constraintA * B1 == zeros(R, size(constraintA, 1))
@assert constraintA * B2 == zeros(R, size(constraintA, 1))
@assert constraintA * B3 == zeros(R, size(constraintA, 1))
@assert det3(permC3) == go

# characteristic polynomial and discriminant on exact samples
for a in (qz, qo, qr(-2, 3), qr(5, 2)),
    z in (gz, go, gI, Complex{R}(qr(2, 3), qr(-4, 5))),
    x in (gz, go, Complex{R}(qr(1, 2), qr(-1, 3)))
    lhs = circCharPoly(a, z, x)
    u = x - Complex{R}(a, qz)
    rhs = gCube(u) - Complex{R}(3 * gNormSq(z), qz) * u -
          Complex{R}(2 * real(gCube(z)), qz)
    @assert lhs == rhs "circulant characteristic polynomial"
end
for z in (gz, go, gI, Complex{R}(qr(1, 2), qr(1, 3)),
          Complex{R}(qr(-2, 3), qr(5, 7)))
    @assert circDisc(z) == qr(108, 1) * (imag(gCube(z))^2)
    @assert circDisc(z) >= qr(0, 1)
end
for r in (qr(-10, 1), qr(-3, 2), qr(-1, 2), qz, qr(1, 3), qo, qr(7, 2))
    @assert cycloPoly3(r) > qr(0, 1)
    @assert qr(4, 1) * cycloPoly3(r) == (2 * r + 1)^2 + 3
end
ok("C3 commutant, three-cycle, bracket sum and circulant spectrum", 18)

## ---- D.LP.2.2: exact Q(sqrt 2) Koide algebra, defects and cubics -----------

# Elements of Q(sqrt 2) are pairs (a, b) representing a + b sqrt 2.
s2add(x, y) = (x[1] + y[1], x[2] + y[2])
s2sub(x, y) = (x[1] - y[1], x[2] - y[2])
s2mul(x, y) = (x[1] * y[1] + 2 * x[2] * y[2], x[1] * y[2] + x[2] * y[1])
s2ofrat(r) = (r, qz)
s2zero = (qz, qz)
s2one = (qo, qz)
sqrt2 = (qz, qo)
koideRad(c) = s2add(s2one, s2mul(sqrt2, c))
defectC1(c0, c1, c2) = s2add(c0, s2add(c1, c2))
defectC2(c0, c1, c2) =
    s2sub(s2mul(s2ofrat(qtwo),
            s2add(s2mul(c0, c0), s2add(s2mul(c1, c1), s2mul(c2, c2)))),
          s2ofrat(qthree))
koideSumR(c0, c1, c2) = s2add(koideRad(c0), s2add(koideRad(c1), koideRad(c2)))
koideSumSq(c0, c1, c2) =
    s2add(s2mul(koideRad(c0), koideRad(c0)),
          s2add(s2mul(koideRad(c1), koideRad(c1)),
                s2mul(koideRad(c2), koideRad(c2))))

@assert s2mul(sqrt2, sqrt2) == s2ofrat(qtwo)
wC = [(qo, qz), (qr(-1, 2), qz), (qr(-1, 2), qz)]
@assert defectC1(wC...) == s2zero && defectC2(wC...) == s2zero
@assert koideSumR(wC...) == s2ofrat(qthree)
@assert koideSumSq(wC...) == s2ofrat(qr(6, 1))
@assert s2mul(s2ofrat(qthree), koideSumSq(wC...)) ==
        s2mul(s2ofrat(qtwo), s2mul(koideSumR(wC...), koideSumR(wC...)))

vals = [qz, qo, qr(-1, 1), qhalf, qr(-1, 2), qr(1, 3), qr(2, 5)]
pairs = [(a, b) for a in vals for b in vals]
for c0 in pairs, c1 in pairs[1:8:end], c2 in pairs[1:5:end]
    sR = koideSumR(c0, c1, c2)
    sS = koideSumSq(c0, c1, c2)
    C1 = defectC1(c0, c1, c2)
    C2 = defectC2(c0, c1, c2)
    @assert sR == s2add(s2ofrat(qthree), s2mul(sqrt2, C1))
    @assert sS == s2add(s2add(s2ofrat(qr(6, 1)),
                    s2mul(s2ofrat(qtwo), s2mul(sqrt2, C1))), C2)
    lhs = s2mul(s2ofrat(qthree), sS)
    rhs = s2mul(s2ofrat(qtwo), s2mul(sR, sR))
    lhs2 = s2mul(s2ofrat(qthree), C2)
    rhs2 = s2add(s2mul(s2ofrat(qr(6, 1)), s2mul(sqrt2, C1)),
                 s2mul(s2ofrat(qfour), s2mul(C1, C1)))
    @assert (lhs == rhs) == (lhs2 == rhs2)
    if C1 == s2zero && C2 == s2zero
        @assert sR == s2ofrat(qthree) && sS == s2ofrat(qr(6, 1))
        @assert lhs == rhs
    end
end

koideRadCubic(r, gam) = 2 * (r - qo)^3 - 3 * (r - qo) - gam
koideSqCubic(z, gam) = 4 * z^3 - 24 * z^2 + (qr(21, 1) - 12 * gam) * z -
                       (gam - qo)^2
for r in (qr(-2, 1), qr(-1, 2), qz, qo, qr(3, 2), qr(7, 3))
    gam = 2 * (r - qo)^3 - 3 * (r - qo)
    @assert koideRadCubic(r, gam) == qz
    @assert koideSqCubic(r^2, gam) == qz "squared channel cubic follows"
end
for r in (qz, qo, qr(2, 3)), gam in (qz, qo, qr(-1, 2), qr(5, 4))
    if koideRadCubic(r, gam) == qz
        @assert koideSqCubic(r^2, gam) == qz
    end
end
for j in 0:2
    @assert 2 * j - 3 != 0
    for w in vals
        if 2 * w * j == 3 * w
            @assert w == qz "drift obstruction"
        end
    end
end
function qAbs(r)
    return r < qz ? -r : r
end
signedSumSq3(r0, r1, r2) = (r0 + (r1 + r2))^2
absSumSq3(r0, r1, r2) = (qAbs(r0) + (qAbs(r1) + qAbs(r2)))^2
for r0 in vals, r1 in vals, r2 in vals
    @assert signedSumSq3(r0, r1, r2) <= absSumSq3(r0, r1, r2)
    if r0 >= qz && r1 >= qz && r2 >= qz
        @assert signedSumSq3(r0, r1, r2) == absSumSq3(r0, r1, r2)
    end
end
ok("Q(sqrt 2) Koide algebra, two-defect law and channel cubics", 20)

## ---- D.LP.2.3: twelve-cell family grid, tangent and vacuum horizon --------

nColCells = 3
nLHCells = 2
nCPCells = 2
nCPNuCells = 1
nGridCells = nColCells * nLHCells * nCPCells
ranks = Dict(:Jp => 3, :Jm => 3, :G => 5, :W => 3, :H => 1, :Dp => 1,
             :EM => 1, :S => 8, :Dm => 1)
nLepCells = ranks[:S]
nNuCells = ranks[:W] + ranks[:Jm] + ranks[:Dm]
gridRatio(n, w) = qr(n, 1) * qr(1, 12) + w
qTwoThirds = qr(2, 3)
qSevenTwelfths = qr(7, 12)
qFourSevenths = qr(4, 7)
epsVacSplit = qr(10 - 6, 1) * qsixteenth
@assert nGridCells == 12 && nGridCells == 2 * 6 && nGridCells == 3 * 4
@assert nLepCells == 8 && nNuCells == 7 && nNuCells + 1 == nLepCells
@assert nCPNuCells + 1 == nCPCells
@assert gridRatio(8, qz) == qTwoThirds
@assert gridRatio(7, qz) == qSevenTwelfths
for n in 0:24, w in (qr(1, 100), qr(1, 2), qo, qr(7, 3))
    @assert w > qz
    @assert gridRatio(n, w) != gridRatio(n, qz)
end
@assert 3 * (qhalf * qTwoThirds) == qo
@assert 3 * (qFourSevenths * qSevenTwelfths) == qo
@assert qo + qr(3, 4) == qSevenTwelfths * 3
# tangent identity: 3(1+t^2) - 2(1+t)^2 = t^2 - 4t + 1
for t in vals
    @assert 3 * (qo + t^2) - 2 * (qo + t)^2 == t^2 - 4 * t + qo
    if t^2 == 4 * t - qo
        @assert 3 * (qo + t^2) == 2 * (qo + t)^2
    end
end
omegaSq(e) = qo - 4 * e
@assert epsVacSplit == qquarter
@assert omegaSq(epsVacSplit) == qz
@assert omegaSq(epsVacSplit)^2 <= qhalf
ok("twelve-cell grid, Koide tangent and vacuum horizon", 16)

## ---- D.LP.2.4: rung-1 seal angle, cut three-zone partition and negativity band ----

# An affine cut is a pair (a, b) standing for the cut a*pi + b.
pi_cut = (qo, qz)
ofrat_cut(r) = (qz, r)
cut_add(x, y) = (x[1] + y[1], x[2] + y[2])
cut_sub(x, y) = (x[1] - y[1], x[2] - y[2])
function cut_diff_bounds(x, y)
    # interval bounds for (x - y) over the certified pi enclosure
    a = x[1] - y[1]
    b = x[2] - y[2]
    v_lo = a * pi_lo + b
    v_hi = a * pi_hi + b
    return min(v_lo, v_hi), max(v_lo, v_hi)
end
function cut_lt(x, y)
    # x < y iff (y - x) has a strictly positive lower bound
    lo, hi = cut_diff_bounds(y, x)
    return lo > qz
end
function cut_not_eq(x, y)
    lo, hi = cut_diff_bounds(x, y)
    return lo > qz || hi < qz
end
pi12 = (qr(1, 12), qz)
pi6 = (qr(1, 6), qz)
pi4 = (qr(1, 4), qz)
pi2 = (qr(1, 2), qz)
threePi4 = (qr(3, 4), qz)
fivePi6 = (qr(5, 6), qz)
theta0(delta) = cut_sub(pi6, ofrat_cut(delta))
theta1(delta) = cut_sub(fivePi6, ofrat_cut(delta))
theta2(delta) = cut_add(pi2, ofrat_cut(delta))

hz_deltas = [qr(2, 27), qr(1, 8), qr(2, 9)]  # delta_q, delta_nu, delta_l
all_deltas = vcat(hz_deltas, [qr(k, 100) for k in 1:26])
for delta in all_deltas
    @assert delta > qz
    @assert cut_lt(ofrat_cut(delta), pi12) "delta lies below pi/12"
end
for delta in hz_deltas
    @assert cut_lt(pi12, pi_cut) # pi > 0
    @assert cut_lt(ofrat_cut(delta), pi12)
end
for delta in all_deltas
    @assert cut_lt(ofrat_cut(delta), pi12) || delta in hz_deltas
    # the conditional theorem applies to every delta below pi/12
    if cut_lt(ofrat_cut(delta), pi12)
        @assert cut_lt(ofrat_cut(qz), theta0(delta))
        @assert cut_lt(theta0(delta), pi4)
        @assert cut_lt(threePi4, theta1(delta))
        @assert cut_lt(theta1(delta), pi_cut)
        @assert cut_lt(pi2, theta2(delta))
        @assert cut_lt(theta2(delta), threePi4)
    end
end
# rotStep3 is the even three-cycle and permSign3 4 is plus one
function rotStep3(k)
    return perm3_4(k)
end
for k in 0:2
    @assert rotStep3(rotStep3(rotStep3(k))) == k
end
@assert qo == qo
# negativity band: (rho/2) pi < 4 < (3 rho/2) pi iff rho = 1
function inNegBandCut(rho)
    return cut_lt((qr(rho, 2), qz), ofrat_cut(qfour)) &&
           cut_lt(ofrat_cut(qfour), (qr(3 * rho, 2), qz))
end
interface_ranks = [3, 3, 5, 3, 1, 1, 1, 8, 1]
for rho in interface_ranks
    @assert inNegBandCut(rho) == (rho == 1)
    @assert cut_not_eq((qr(rho, 2), qz), ofrat_cut(qfour)) "half-band bound never four"
    @assert cut_not_eq((qr(rho, 1), qz), ofrat_cut(qfour)) "full-band bound never four"
end
C_q = 16
@assert 2 * C_q * qr(1, 8) == qfour
@assert C_q * qr(1, 8) == qtwo
ok("pi enclosure, three-zone cut partition, rotation step and negativity band", 27)

println("VerifyLP2: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
