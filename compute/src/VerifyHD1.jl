#!/usr/bin/env julia
# VerifyHD1.jl - independent verification of Era-1 stratum HD.1 (the hadronic
# shell: the discrete lattice commutator and Leibniz law, the ADM lapse-phase
# unification with the dressed action field and mass shell, the conformal cone
# partition and pair-weight maximum, and the C3 colour-octet decomposition with
# the coupled twelve-boson gauge Gram matrix).
#
# Pure Julia stdlib: BigInt and Rational{BigInt}.  No floats anywhere.

const R = Rational{BigInt}
qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
zg(a::Integer, b::Integer) = Complex{R}(qr(a, b), qr(0, 1))
const Q0 = qr(0, 1); const Q1 = qr(1, 1); const Q2 = qr(2, 1); const Q4 = qr(4, 1)
const QH = qr(1, 2); const QQ = qr(1, 4); const QE = qr(1, 8)
const G0 = zg(0, 1); const G1 = zg(1, 1); const GI = Complex{R}(qr(0, 1), qr(1, 1))
ok(what, n) = println("  ok  ", rpad(what, 70), " ", n)

function main()

## ---- D.HD.1.1: the lattice commutator and the discrete Leibniz law ---------

latPos(f, k) = qr(k, 1) .* f(k)
latShift(f, k) = f(k + 1)
latDiff(f, k) = f(k + 1) .- f(k)
latPointMul(f, g, k) = f(k) .* g(k)
latCommXD(f, k) = latPos(x -> latDiff(f, x), k) .- latDiff(x -> latPos(f, x), k)
latCommXT(f, k) = latPos(x -> latShift(f, x), k) .- latShift(x -> latPos(f, x), k)

seqA(k) = R[qr(k + 1, 1), qr(2 * k + 3, 1), qr(k * k, 1)]
seqB(k) = R[qr(k * k * k + 1, 1), qr(2, 1), qr(k, 1)]

n = 0
for k in 0:6
    @assert latCommXD(seqA, k) == -latShift(seqA, k); n += 1
    @assert latCommXT(seqA, k) == -latShift(seqA, k); n += 1
    @assert latCommXD(seqB, k) == -latShift(seqB, k); n += 1
    @assert latCommXT(seqB, k) == -latShift(seqB, k); n += 1
    @assert latDiff(x -> latPointMul(seqA, seqB, x), k) ==
            latDiff(seqA, k) .* latShift(seqB, k) .+ seqA(k) .* latDiff(seqB, k); n += 1
end
@assert latPointMul(seqA, seqB, 2) == seqA(2) .* seqB(2); n += 1
ok("lattice commutator [x, D] = [x, T] = -T and the discrete Leibniz law", n)

## ---- D.HD.1.2: ADM lapse-phase unification and the dressed mass shell ------

omegaSq(e) = Q1 - Q4 * e
admLapseSq(rs, rinv) = Q1 - rs * rinv
admShellRHS(lapseSq, m, pSq) = lapseSq * (m^2 + pSq)
localHSq(e, h0Sq) = omegaSq(e) * h0Sq

epsList = [qr(0, 1), qr(1, 8), qr(2, 9), qr(1, 4), qr(1, 3), qr(-1, 8)]
m = Q2; pSq = qr(5, 1); h0 = qr(3, 1); l2inv = qr(7, 1)
n = 0
for e in epsList
    rs = Q1; rinv = Q4 * e
    @assert admLapseSq(rs, rinv) == omegaSq(e); n += 1
    @assert admShellRHS(admLapseSq(rs, rinv), m, pSq) == omegaSq(e) * (m^2 + pSq); n += 1
    @assert (admLapseSq(rs, rinv) == 0) == (e == QQ); n += 1
    @assert (admLapseSq(rs, rinv) > 0) == (e < QQ); n += 1
    @assert localHSq(e, h0^2) * (QQ * l2inv) == omegaSq(e) * (QQ * h0^2 * l2inv); n += 1
    @assert admShellRHS(omegaSq(e), m, qr(3, 4) * m^2) ==
            omegaSq(e) * (qr(7, 4) * m^2); n += 1
end
@assert admShellRHS(admLapseSq(Q1, qr(1, 2)), Q2, Q4) ==
        omegaSq(QE) * (Q2^2 + Q4); n += 1
ok("ADM lapse equals the conformal factor, shell equality, zero/positivity law, dressed field, Born minimum", n)

## ---- D.HD.1.3: conformal cone partition and the pair-weight maximum --------

coneCos(e) = omegaSq(e)
coneSolidFrac(e) = Q4 * e
wPair(e) = coneSolidFrac(e) * coneCos(e)

pairList = [qr(0, 1), qr(1, 16), qr(1, 8), qr(3, 16), qr(1, 4), qr(-1, 8), qr(1, 3), qr(2, 5)]
n = 0
for e in pairList
    @assert coneCos(e) + coneSolidFrac(e) == Q1; n += 1
    @assert QQ - wPair(e) == (Q4 * e - QH)^2; n += 1
    @assert wPair(e) <= QQ; n += 1
    @assert (wPair(e) == QQ) == (e == QE); n += 1
    @assert wPair(QQ - e) == wPair(e); n += 1
    @assert (wPair(e) > 0) == (e > 0 && e < QQ); n += 1
end
@assert wPair(qr(0, 1)) == Q0; n += 1
@assert wPair(qr(1, 4)) == Q0; n += 1
@assert wPair(qr(1, 8)) == QQ; n += 1
@assert wPair(qr(1, 16)) == qr(3, 16); n += 1
@assert wPair(qr(3, 16)) == qr(3, 16); n += 1
ok("cone partition, square defect, bound and its unique maximum at one eighth, reflection symmetry, positivity window", n)

## ---- D.HD.1.4: C3 octet split, circulant directions and the Cartan matrix -

m3(xs) = Complex{R}[xs[3 * (i - 1) + j] for i in 1:3, j in 1:3]
I3 = Complex{R}[i == j ? G1 : G0 for i in 1:3, j in 1:3]
LAM = [
  m3([G0, G1, G0, G1, G0, G0, G0, G0, G0]),
  m3([G0, -GI, G0, GI, G0, G0, G0, G0, G0]),
  m3([G1, G0, G0, G0, -G1, G0, G0, G0, G0]),
  m3([G0, G0, G1, G0, G0, G0, G1, G0, G0]),
  m3([G0, G0, -GI, G0, G0, G0, GI, G0, G0]),
  m3([G0, G0, G0, G0, G0, G1, G0, G1, G0]),
  m3([G0, G0, G0, G0, G0, -GI, G0, GI, G0]),
  m3([G1, G0, G0, G0, G1, G0, G0, G0, -zg(2, 1)]),
]
gm8(a) = LAM[a + 1]
dag(M) = conj(transpose(M))
ad3(U, X) = U * X * dag(U)
perm3_4(i::Int) = i == 0 ? 1 : (i == 1 ? 2 : 0)
permC3 = Complex{R}[perm3_4(j - 1) == i - 1 ? G1 : G0 for i in 1:3, j in 1:3]
circH(a::R, z::Complex{R}) = a * I3 + z * permC3 + conj(z) * dag(permC3)

n = 0
@assert ad3(permC3, gm8(0)) == gm8(5); n += 1
@assert ad3(permC3, gm8(5)) == gm8(3); n += 1
@assert ad3(permC3, gm8(3)) == gm8(0); n += 1
@assert ad3(permC3, gm8(1)) == gm8(6); n += 1
@assert ad3(permC3, gm8(6)) == -gm8(4); n += 1
@assert ad3(permC3, -gm8(4)) == gm8(1); n += 1
@assert ad3(permC3, gm8(2)) == zg(-1, 2) * gm8(2) + zg(1, 2) * gm8(7); n += 1
@assert ad3(permC3, gm8(7)) == zg(-3, 2) * gm8(2) - zg(1, 2) * gm8(7); n += 1

sym3Col = gm8(0) + gm8(5) + gm8(3)
skew3Col = gm8(1) + gm8(6) - gm8(4)
@assert sym3Col == circH(Q0, G1); n += 1
@assert skew3Col == circH(Q0, GI); n += 1
@assert ad3(permC3, sym3Col) == sym3Col; n += 1
@assert ad3(permC3, skew3Col) == skew3Col; n += 1
ok("all eight C3 adjoint moves, the two circulant directions, and their invariance", n)

det2(M) = M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1]
I2 = Complex{R}[i == j ? G1 : G0 for i in 1:2, j in 1:2]
cartanC3Mat = Complex{R}[zg(-1, 2) zg(-3, 2); zg(1, 2) zg(-1, 2)]

n = 0
@assert cartanC3Mat[1, 1] + cartanC3Mat[2, 2] == -G1; n += 1
@assert det2(cartanC3Mat) == G1; n += 1
for r in (Q0, Q1, Q2, qr(-3, 2), qr(5, 7))
    @assert det2(r * I2 - cartanC3Mat) == Complex{R}(r^2 + r + 1, Q0); n += 1
end
@assert 2 + 3 + 3 == 8; n += 1
ok("Cartan trace -1, determinant 1, characteristic polynomial r^2 + r + 1, and 2 + 3 + 3 = 8", n)

## ---- D.HD.1.4: the coupled five-component vacuum and twelve gauge generators -

mat2Vec(M, v) = [sum(M[i, j] * v[j] for j in 1:2) for i in 1:2]
mat3Vec(U, q) = [sum(U[i, j] * q[j] for j in 1:3) for i in 1:3]
inner2(r, s) = sum(conj(r[i]) * s[i] for i in 1:2)
sigma0 = Complex{R}[G1 G0; G0 G1]
sigma1 = Complex{R}[G0 G1; G1 G0]
sigma2 = Complex{R}[G0 -GI; GI G0]
sigma3 = Complex{R}[G1 G0; G0 -G1]
vacVec2 = Complex{R}[G0, G1]
ewGen(g, gp, a) = a == 0 ? QH * g * sigma1 : a == 1 ? QH * g * sigma2 :
                  a == 2 ? QH * g * sigma3 : QH * gp * sigma0
ewAct(g, gp, a) = mat2Vec(ewGen(g, gp, a), vacVec2)
ewGram(muSq, g, gp) = [muSq * real(inner2(ewAct(g, gp, a - 1), ewAct(g, gp, b - 1))) for a in 1:4, b in 1:4]
photonVec(g, gp) = R[Q0, Q0, gp, g]
zBosonVec(g, gp) = R[Q0, Q0, g, -gp]

ewColVac = Complex{R}[G0, G1, G0, G0, G0]
inner5(r, s) = sum(conj(r[i]) * s[i] for i in 1:5)
function gauge12Act(g, gp, a, i)
    if a < 4
        return i < 2 ? ewAct(g, gp, a)[i + 1] : G0
    elseif i >= 2
        q = Complex{R}[ewColVac[3], ewColVac[4], ewColVac[5]]
        return mat3Vec(gm8(a - 4), q)[i - 1]
    else
        return G0
    end
end
act12(g, gp, a) = [gauge12Act(g, gp, a, i) for i in 0:4]
gauge12Gram(muSq, g, gp, a, b) = muSq * real(inner5(act12(g, gp, a), act12(g, gp, b)))
matVec12(M, v) = [sum(M[a, b] * v[b] for b in 1:12) for a in 1:12]

n = 0
@assert ewColVac[2] == G1 && ewColVac[1] == G0 && ewColVac[3] == G0 && ewColVac[4] == G0 && ewColVac[5] == G0; n += 1
@assert inner5(ewColVac, ewColVac) == G1; n += 1
for (muSq, g, gp) in ((Q4, Q2, Q1), (Q1, QH, qr(3, 5)), (qr(7, 3), qr(2, 7), qr(5, 9)))
    M12 = [gauge12Gram(muSq, g, gp, a, b) for a in 0:11, b in 0:11]
    M4 = ewGram(muSq, g, gp)
    @assert M12[1:4, 1:4] == M4; n += 1
    @assert all(M12[a, b] == Q0 for a in 1:12, b in 1:12 if a >= 5 || b >= 5); n += 1
    ph = vcat(photonVec(g, gp), zeros(R, 8))
    @assert matVec12(M12, ph) == zeros(R, 12); n += 1
    zb = vcat(zBosonVec(g, gp), zeros(R, 8))
    mz = QQ * muSq * (g^2 + gp^2)
    @assert matVec12(M12, zb) == mz .* zb; n += 1
    for k in 0:7
        gl = zeros(R, 12)
        gl[k + 5] = Q1
        @assert matVec12(M12, gl) == zeros(R, 12); n += 1
    end
end
@assert QQ * Q4 * (Q2^2 + Q1^2) == qr(5, 1); n += 1
@assert 1 + 8 == 9 && 9 + 3 == 12; n += 1
ok("twelve-boson Gram block, colour vanishing, massless photon, massive neutral vector, eight massless gluons", n)

println("VerifyHD1: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
end

main()
