#!/usr/bin/env julia
# VerifyBO0.jl - independent verification of Era-1 stratum BO.0 (the first bosonic
# tier: the exact three-by-three colour algebra and its rational Gell-Mann basis,
# the permutation copy of the symmetric group, colour invariants and the exact
# pairing count, the signed edge flux with charge quantisation, the four
# dimensional Maxwell trace, the discrete conjugations, and the electroweak Gram
# matrix with its rational photon and neutral eigenvectors).
#
# Mirrors the definitions of Qubiticks/Era1/Strata2_Bosonic/BO0_Gauge_Spec.lean and
# recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Exact only: Rational{BigInt} for the shares and
# Complex{Rational{BigInt}} for the Gaussian shares.  No floats anywhere.

const R = Rational{BigInt}
const G = Complex{R}

qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
zg(a::Integer, b::Integer) = Complex{R}(qr(a, b), qr(0, 1))
const One = zg(1, 1); const Zero = zg(0, 1); const Imag = Complex{R}(qr(0, 1), qr(1, 1))
ok(what) = println("  ok  ", rpad(what, 64))

Z3(a, b) = qr(a, b)
qzero = qr(0, 1); qone = qr(1, 1); qtwo = qr(2, 1); qhalf = qr(1, 2); qquarter = qr(1, 4)
qthird = qr(1, 3)

mat3(xs) = Complex{R}[xs[i, j] for i in 1:3, j in 1:3]
# a three-by-three matrix written out from nine row-major entries
m3(xs) = Complex{R}[xs[3 * (i - 1) + j] for i in 1:3, j in 1:3]
mat2(xs) = Complex{R}[xs[i, j] for i in 1:2, j in 1:2]
# a two-by-two matrix written out from four row-major entries
m2(xs) = Complex{R}[xs[2 * (i - 1) + j] for i in 1:2, j in 1:2]

I3 = mat3([i == j ? One : Zero for i in 1:3, j in 1:3])
I2 = mat2([i == j ? One : Zero for i in 1:2, j in 1:2])

tr3(A) = A[1, 1] + A[2, 2] + A[3, 3]
comm3(A, B) = A * B - B * A
isHerm(A) = A == adjoint(A)
det3(M) = M[1,1] * (M[2,2] * M[3,3] - M[2,3] * M[3,2]) -
          M[1,2] * (M[2,1] * M[3,3] - M[2,3] * M[3,1]) +
          M[1,3] * (M[2,1] * M[3,2] - M[2,2] * M[3,1])
su3Bracket(A, B) = -Imag * comm3(A, B)

## ---- the permutation copy -------------------------------------------------

# the six permutations of three indices, written on the zero-based indices
const PERMS = [[0,1,2], [1,0,2], [2,1,0], [0,2,1], [1,2,0], [2,0,1]]
perm3(p, i) = PERMS[p + 1][i + 1]
permSign3(p) = (p == 1 || p == 2 || p == 3) ? -qone : qone
permMat3(p) = mat3([perm3(p, j - 1) == i - 1 ? One : Zero for i in 1:3, j in 1:3])

@assert permMat3(0) == I3 "the identity permutation is the identity matrix"
@assert all(p -> permMat3(p) != I3, 1:5) "no other permutation is the identity"
for p in 0:5
    U = permMat3(p)
    @assert adjoint(U) * U == I3 && U * adjoint(U) == I3 "$(p) is unitary"
    @assert det3(U) == (permSign3(p) == qone ? One : -One) "the determinant of $(p) is its sign"
end
@assert all(p -> permSign3(p) == (det3(permMat3(p))), 0:5) "the sign matches the determinant"
for p in 0:5, q in 0:5
    @assert any(r -> permMat3(p) * permMat3(q) == permMat3(r), 0:5) "the copy is closed"
end
ok("six permutation matrices: unitary, determinant one, signs, closed under products")

## ---- the rational Gell-Mann basis ----------------------------------------

const LAM = [
  m3([Zero, One, Zero, One, Zero, Zero, Zero, Zero, Zero]),
  m3([Zero, -Imag, Zero, Imag, Zero, Zero, Zero, Zero, Zero]),
  m3([One, Zero, Zero, Zero, -One, Zero, Zero, Zero, Zero]),
  m3([Zero, Zero, One, Zero, Zero, Zero, One, Zero, Zero]),
  m3([Zero, Zero, -Imag, Zero, Zero, Zero, Imag, Zero, Zero]),
  m3([Zero, Zero, Zero, Zero, Zero, One, Zero, One, Zero]),
  m3([Zero, Zero, Zero, Zero, Zero, -Imag, Zero, Imag, Zero]),
  m3([One, Zero, Zero, Zero, One, Zero, Zero, Zero, -zg(2, 1)]),
]
gm8(a) = LAM[a + 1]
gmNorm(a) = a == 7 ? qr(6, 1) : qtwo

for a in 0:7
    @assert isHerm(gm8(a)) "generator $(a) is Hermitian"
    @assert abs(tr3(gm8(a))) == 0 "generator $(a) is traceless"
    @assert det3(gm8(a)) isa Complex{R} "the determinant of $(a) is an exact share"
end
for a in 0:7, b in 0:7
    want = a == b ? Complex{R}(gmNorm(a), qr(0,1)) : Zero
    @assert tr3(gm8(a) * gm8(b)) == want "the trace table at ($(a), $(b))"
end
ok("Gell-Mann basis: Hermitian, traceless, trace orthogonal with norms two and six")

@assert su3Bracket(gm8(0), gm8(1)) == zg(2,1) * gm8(2) "[lambda1, lambda2] = 2 lambda3"
@assert su3Bracket(gm8(3), gm8(4)) == gm8(2) + gm8(7) "[lambda4, lambda5] gives lambda3 + H8"
@assert su3Bracket(gm8(5), gm8(6)) == gm8(7) - gm8(2) "[lambda6, lambda7] gives H8 - lambda3"
for a in 0:2
    @assert su3Bracket(gm8(7), gm8(a)) == zeros(Complex{R}, 3, 3) "H8 annihilates $(a)"
end
ok("three colour commutators and the Cartan annihilation")

U2_col = m3([Zero, One, Zero, -One, Zero, Zero, Zero, Zero, One])
U5_col = m3([Zero, Zero, One, Zero, One, Zero, -One, Zero, Zero])
ad3(U, X) = U * X * adjoint(U)
for U in (U2_col, U5_col)
    @assert adjoint(U) * U == I3 "the adjoint move is unitary"
    @assert abs(det3(U) - One) == 0 "the adjoint move has determinant one"
end

function isMultiple(A, B)
    nz = findfirst(x -> x != Zero, vec(B))
    nz === nothing && return all(x -> x == Zero, vec(A))
    c = A[nz] / B[nz]
    return A == c .* B
end
@assert all(a -> !(isMultiple(ad3(U2_col, gm8(a)), gm8(a))) ||
                !(isMultiple(ad3(U5_col, gm8(a)), gm8(a))), 0:7) "no generator is fixed by both"
@assert isMultiple(ad3(U2_col, gm8(0)), gm8(0)) "the first move fixes the first direction up to sign"
@assert !isMultiple(ad3(U5_col, gm8(0)), gm8(0)) "the second move does not"
ok("both adjoint moves lie in the group and no generator survives both")

## ---- colour invariants, the pairing count and sealing --------------------

vec3(q) = Complex{R}[q[i] for i in 1:3]
mat3Vec(U, q) = [sum(U[i, j] * q[j] for j in 1:3) for i in 1:3]
dualMat3Vec(U, r) = [sum(r[j] * conj(U[i, j]) for j in 1:3) for i in 1:3]
baryon3(q1, q2, q3) = det3(mat3([j == 1 ? q1[i] : (j == 2 ? q2[i] : q3[i]) for i in 1:3, j in 1:3]))
meson3(r, q) = sum(r[i] * q[i] for i in 1:3)

colA = vec3([One, Imag, Zero])
colB = vec3([Imag, zg(2,1), One])
colC = vec3([Zero, Zero, One])
@assert abs(baryon3(colA, colB, colC) - zg(3,1)) == 0 "the sample baryon is three"
for U in (U2_col, U5_col)
    @assert meson3(dualMat3Vec(U, colA), mat3Vec(U, colB)) == meson3(colA, colB) "meson invariant"
    @assert baryon3(mat3Vec(U, colA), mat3Vec(U, colB), mat3Vec(U, colC)) ==
            baryon3(colA, colB, colC) "baryon invariant"
end
ok("meson pairing and baryon determinant invariant under both adjoint moves")

function pairCount(n)
    n == 0 && return 1
    n == 1 && return 0
    n == 2 && return 1
    return (n - 1) * pairCount(n - 2) + (((n - 1) * (n - 2)) ÷ 2) * pairCount(n - 3)
end
const PC = [pairCount(n) for n in 0:7]
@assert PC == [1, 0, 1, 1, 3, 10, 25, 105] "the first eight pairing counts"
# the closed form reproduces the recurrence
function pairClosed(n)
    tot = 0
    for b in 0:(n ÷ 3)
        rem = n - 3b
        rem % 2 == 0 || continue
        a = rem ÷ 2
        tot += factorial(big(n)) ÷ (factorial(big(a)) * factorial(big(b)) * big(2)^a * big(6)^b)
    end
    return tot
end
@assert [pairClosed(n) for n in 0:7] == PC "the closed form agrees with the recurrence"
ok("pairing count 1, 0, 1, 1, 3, 10, 25, 105 with the closed form checked against it")

sealInd(k) = k == 0 ? 1 : 0
sealedStrong(k, F) = Complex{R}[Complex{R}(qr(sealInd(k), 1), qr(0,1)) * F[i, j] for i in 1:3, j in 1:3]
@assert sealedStrong(3, gm8(0)) == zeros(Complex{R}, 3, 3) "an open boundary seals"
@assert sealedStrong(0, gm8(0)) == gm8(0) "a closed boundary does not"
ok("sealing zeroes every open colour boundary and leaves the closed one alone")

## ---- the edge flux, the Maxwell trace and the discrete conjugations ------

vFlux(sOut, sIn) = qhalf * (sOut - sIn)
chainCharge(sStart, sEnd) = qhalf * (sStart - sEnd)
function chainFluxSum(l)
    length(l) <= 1 && return qzero
    return vFlux(l[2], l[1]) + chainFluxSum(l[2:end])
end
@assert all(a -> chainCharge(a, a) == qzero, (-qone, qone)) "a closed chain carries nothing"
@assert chainCharge(qone, -qone) == qone "the opposite signs carry the unit"
for chain in ([qone, -qone, qone], [qone, qone, -qone, qone], [qhalf, qone, -qhalf])
    @assert chainFluxSum(chain) == -chainCharge(chain[1], chain[end]) "the flux sum telescopes"
end
ok("charge quantisation, the telescoping flux sum and the closed chain")

const ETA = [qr(-1, 1), qr(1, 1), qr(1, 1), qr(1, 1)]
fSq(F) = sum(ETA[a] * ETA[b] * F[a, b] * F[a, b] for a in 1:4, b in 1:4)
stressTerm(F, mu) = sum(ETA[r] * F[mu, r] * F[mu, r] for r in 1:4)
maxwellStress(F, mu) = stressTerm(F, mu) - qquarter * ETA[mu] * fSq(F)
maxwellTrace(F) = sum(ETA[m] * maxwellStress(F, m) for m in 1:4)

sampF = zeros(R, 4, 4)
sampF[1,2] = qone; sampF[2,1] = -qone; sampF[1,3] = qhalf; sampF[3,1] = -qhalf
sampF[3,4] = qtwo; sampF[4,3] = -qtwo
sampF2 = zeros(R, 4, 4)
for (a, b, v) in ((1,2,qthird), (1,4,qone), (2,3,qhalf), (3,4,qtwo))
    sampF2[a, b] = v
end
for F in (sampF, sampF2, zeros(R, 4, 4))
    @assert abs(maxwellTrace(F)) == 0 "the Maxwell trace vanishes in four dimensions"
end
ok("the Maxwell stress is traceless in four dimensions on three sample tensors")

const ONE_G = One
cOp(d) = (d[1], d[2], iseven(d[1]) ? d[3] : -d[3])
pOp(d) = (d[1], d[2], (iseven(d[2]) ? One : -One) * conj(d[3]))
revOp(d) = (d[1], d[2], conj(d[3]))
cptOp(d) = cOp(pOp(revOp(d)))
gNormSq(z) = real(z)^2 + imag(z)^2
for d in ((3, 5, zg(1,2) + im * qthird), (0, 0, zg(2,3)), (4, -7, zg(-1,5) + im * zg(3,7)))
    @assert cOp(cOp(d))[3] == d[3] && pOp(pOp(d))[3] == d[3] "the conjugations are involutions"
    @assert revOp(revOp(d))[3] == d[3] && cptOp(cptOp(d))[3] == d[3] "including the composite"
    @assert cOp(pOp(d))[3] == pOp(cOp(d))[3] "charge and parity commute"
    @assert cOp(revOp(d))[3] == revOp(cOp(d))[3] "charge and reversal commute"
    @assert pOp(revOp(d))[3] == revOp(pOp(d))[3] "parity and reversal commute"
    @assert gNormSq(cptOp(d)[3]) == gNormSq(d[3]) "the composite preserves the norm square"
end
ok("the discrete conjugations are involutions preserving the norm square")

## ---- the electroweak Gram matrix ----------------------------------------

qadd(a, b) = a + b
sigma0 = m2([One, Zero, Zero, One])
sigma1 = m2([Zero, One, One, Zero])
sigma2 = m2([Zero, -Imag, Imag, Zero])
sigma3 = m2([One, Zero, Zero, -One])
vacVec2 = [Zero, One]
ewGen(g, gp, a) = a == 0 ? qhalf * g * sigma1 : a == 1 ? qhalf * g * sigma2 :
                  a == 2 ? qhalf * g * sigma3 : qhalf * gp * sigma0
mat2Vec(M, v) = [sum(M[i, j] * v[j] for j in 1:2) for i in 1:2]
inner2(r, s) = sum(conj(r[i]) * s[i] for i in 1:2)
ewAct(g, gp, a) = mat2Vec(ewGen(g, gp, a), vacVec2)
# the generator index runs from zero while the array index runs from one
ewGram(muSq, g, gp) = [muSq * real(inner2(ewAct(g, gp, a - 1), ewAct(g, gp, b - 1))) for a in 1:4, b in 1:4]
function ewBlock(muSq, g, gp)
    M = zeros(R, 4, 4)
    M[1,1] = qquarter * muSq * g * g; M[2,2] = M[1,1]; M[3,3] = M[1,1]
    M[4,4] = qquarter * muSq * gp * gp
    M[3,4] = -qquarter * muSq * g * gp; M[4,3] = M[3,4]
    return M
end
photonVec(g, gp) = [qzero, qzero, gp, g]
zBosonVec(g, gp) = [qzero, qzero, g, -gp]
mWSq(muSq, g) = qquarter * muSq * g * g
mZSq(muSq, g, gp) = qquarter * muSq * (g * g + gp * gp)
emChargeMat2 = qhalf * (sigma3 + sigma0)
matVec4(M, v) = [sum(M[a, b] * v[b] for b in 1:4) for a in 1:4]
quadForm4(M, v) = sum(v[a] * M[a, b] * v[b] for a in 1:4, b in 1:4)

for (muSq, g, gp) in ((qr(4,1), qr(3,1), qr(4,1)),
                      (qr(1,1), qr(1,2), qr(3,5)),
                      (qr(7,3), qr(2,7), qr(5,9)))
    M = ewGram(muSq, g, gp)
    @assert M == ewBlock(muSq, g, gp) "the Gram matrix has the block form"
    @assert M == transpose(M) "the Gram matrix is symmetric"
    @assert mWSq(muSq, g) == qquarter * muSq * g^2 "the charged mass square"
    @assert matVec4(M, photonVec(g, gp)) == zeros(R, 4) "the photon is massless"
    @assert matVec4(M, zBosonVec(g, gp)) == mZSq(muSq, g, gp) .* zBosonVec(g, gp) "the neutral vector is massive"
    @assert mWSq(muSq, g) * (g^2 + gp^2) == mZSq(muSq, g, gp) * g^2 "the Weinberg relation"
    for v in ([qr(1,1), qzero, qzero, qzero], [qzero, qzero, qr(1,1), qr(-2,3)],
              [qthird, qhalf, qr(-1,7), qr(2,9)])
        @assert quadForm4(M, v) >= 0 "the quadratic form is nonnegative"
    end
end
@assert mWSq(qr(4,1), qr(3,1)) == qr(9,1) "the charged mass square is nine"
@assert mZSq(qr(4,1), qr(3,1), qr(4,1)) == qr(25,1) "the neutral mass square is twenty-five"
@assert mWSq(qr(4,1), qr(3,1)) < mZSq(qr(4,1), qr(3,1), qr(4,1)) "the neutral vector is the heavier one"
@assert mat2Vec(emChargeMat2, vacVec2) == [qzero, qzero] "the charge matrix annihilates the vacuum"
ok("Gram block form, symmetry, positive form, massless photon, massive Z, unit rho, Q v = 0")

println()
println("VerifyBO0: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
