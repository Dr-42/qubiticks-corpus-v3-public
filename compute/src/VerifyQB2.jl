#!/usr/bin/env julia
# VerifyQB2.jl - independent verification of Era-0 stratum QB.2 (the capstone: the
# second-order relative entropy, the Pauli-15 trace law, the thermal affine
# contraction, the traceless quadratic correction, the Born-radius duality, the
# ADM rest-plus-kinetic split, the logarithm-of-two horizon and the four-read
# taxonomy with the Koide channel step lock).
#
# Mirrors the definitions of Qubiticks/Era0/Strata1_Qubitic/QB2_Entropy_Spec.lean
# and recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for every share, and
# Complex{Rational{BigInt}} for the Gaussian shares.  No floats anywhere.
#
# The logarithm of two is enclosed, never evaluated: Machin-free series
# sum_{k>=1} 1/(k 2^k) with the exact tail bound 1/((n+1) 2^n).

using LinearAlgebra

const R = Rational{BigInt}
const G = Complex{R}

qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
zg(a::Integer, b::Integer) = Complex{R}(qr(a, b), qr(0, 1))

ok(what) = println("  ok  ", rpad(what, 62))

## ---- the pair algebra, replicated exactly --------------------------------

s0 = G[zg(1,1) zg(0,1); zg(0,1) zg(1,1)]
s1 = G[zg(0,1) zg(1,1); zg(1,1) zg(0,1)]
s2 = G[zg(0,1) -im; im zg(0,1)]          # sigma2 = [[0, -i], [i, 0]]
s3 = G[zg(1,1) zg(0,1); zg(0,1) zg(-1,1)]

kron(A, B) = [A[(i - 1) ÷ 2 + 1, (j - 1) ÷ 2 + 1] * B[(i - 1) % 2 + 1, (j - 1) % 2 + 1]
             for i in 1:4, j in 1:4]

sig = [s0, s1, s2, s3]
P(mu, nu) = kron(sig[mu + 1], sig[nu + 1])       # P mu nu with mu, nu zero based

I4 = Matrix{G}(I, 4, 4)
ki4(i) = (i - 1) ÷ 2 + 1                      # 1-based first tensor index
kj4(i) = (i - 1) % 2 + 1                      # 1-based second tensor index

# the swap of the two qubits: |x, y> is sent to |y, x>
Smat = [ (ki4(i) == kj4(j) && kj4(i) == ki4(j)) ? zg(1,1) : zg(0,1) for i in 1:4, j in 1:4 ]
Sop(X) = Smat * X * Smat

# the twist on the pair algebra: sigma2 kron sigma2, transpose, sigma2 kron sigma2
Qtw = kron(s2, s2)
Top(X) = Qtw * transpose(X) * Qtw

PiR = (1 // 2) * (I4 + Smat)
PiV = (1 // 2) * (I4 - Smat)
rhoCirc = (1 // 4) * I4

# the sixteen generators
E0 = P(0, 0)
Sigma = P(1, 1) + P(2, 2) + P(3, 3)
Wgen(i) = (1 // 2) * (P(0, i + 1) + P(i + 1, 0))
Kgen(i) = (1 // 2) * (P(0, i + 1) - P(i + 1, 0))
Esym(i, j) = (1 // 2) * (P(i + 1, j + 1) + P(j + 1, i + 1))
dl3(i, j) = (i == j) ? zg(1,1) : zg(0,1)
Ehat(i, j) = Esym(i, j) - (1 // 3) * dl3(i, j) * Sigma
Ehat5 = [Ehat(0,0), Ehat(1,1), Ehat(0,1), Ehat(0,2), Ehat(1,2)]
eps3(a, b, c) = (a == b || a == c || b == c) ? zg(0,1) :
                (((b + 3 - a) % 3 == 1) ? zg(1,1) : zg(-1,1))
Jgen(i) = (1 // 2) * sum(eps3(i, a, b) * P(a + 1, b + 1) for a in 0:2, b in 0:2)
gens16 = vcat([E0, Sigma], Ehat5, [Wgen(i) for i in 0:2],
               [Jgen(i) for i in 0:2], [Kgen(i) for i in 0:2])

# the tier's quantities
deltaRho(rho) = rho - rhoCirc
hsNormSq(X) = real(tr(X * X))
deltaS2(rho) = 2 * hsNormSq(deltaRho(rho))
varK2(rho) = 16 * hsNormSq(deltaRho(rho))
isHerm(X) = X == adjoint(X)
qpow(x, k) = k == 0 ? qr(1,1) : x * qpow(x, k - 1)
thermC(g) = qr(1,1) - qr(1,4) * g
thermD(g) = qr(1,8) * g * (qr(8,1) - g)
thermContract(g) = thermC(g)^2
quadTraceless(d) = d * d - qr(1,4) * hsNormSq(d) * E0
thermStep2(g, d) = thermC(g) * d - thermD(g) * quadTraceless(d)
omegaSq(e) = qr(1,1) - 4 * e

## ---- 1. the entropy extremes --------------------------------------------

@assert deltaS2(rhoCirc) == qr(0,1) "the circular state carries no entropy"
@assert deltaS2(PiV) == qr(3,2) "the antisymmetric projector carries 3/2"
@assert deltaS2((1 // 3) * PiR) == qr(1,6) "a third of the symmetric projector carries 1/6"
@assert hsNormSq(deltaRho(PiV)) == qr(3,4) "its squared norm is 3/4"
@assert hsNormSq(deltaRho((1 // 3) * PiR)) == qr(1,12) "its squared norm is 1/12"
@assert varK2(PiV) == 8 * deltaS2(PiV) "the variance is eight times the entropy"
ok("0 at the circle, 3/2 and 1/6 at the two extremes, variance = 8 entropy")

## ---- 2. the Pauli-15 trace law ------------------------------------------

vecNormSq15(r) = sum(r[k]^2 for k in 1:15; init = qr(0,1))

# the k-th of the fifteen non-identity pair directions is P ((k+1) div 4) ((k+1) mod 4)
pauliP(k) = P(div(k, 4), mod(k, 4))
pauliVec15(r) = (1 // 4) * sum(r[k] * pauliP(k) for k in 1:15; init = zeros(G, 4, 4))

for r in (fill(qr(1,1), 15), [qr(k, k + 1) for k in 1:15], [qr((-1)^k * k, 7) for k in 1:15])
    @assert hsNormSq(pauliVec15(r)) == qr(1,4) * vecNormSq15(r) "the Pauli-15 trace law"
    @assert deltaS2(rhoCirc + pauliVec15(r)) == qr(1,2) * vecNormSq15(r) "half the coefficient norm"
end
@assert hsNormSq(pauliVec15(fill(qr(1,1), 15))) == qr(15,4) "fifteen unit directions carry 15/4"
ok("|sum r_a G_a / 4|^2 = quarter of |r|^2 and the entropy is half of it")

## ---- 3. unitary invariance of the entropy -------------------------------

Uc = (1 // 2) * (s0 - im * (s1 + s2 + s3))
Uc2 = kron(Uc, Uc)
unitary(A) = A' * A == I4 && A * A' == I4
@assert unitary(Uc2) "the tensor square of the cyclic unitary is unitary"
@assert unitary(Smat) "the swap is unitary"
for U in (Uc2, Smat), rho in (PiV, (1 // 3) * PiR, Wgen(0), gens16[7])
    @assert deltaS2(U * rho * U') == deltaS2(rho) "the entropy is gauge invariant"
end
ok("deltaS2(U rho U^dagger) = deltaS2(rho) for two unitaries and four states")

## ---- 4. the site summation ----------------------------------------------

siteDeltaS2(ps) = sum(deltaS2, ps; init = qr(0,1))
siteVarK2(ps) = sum(varK2, ps; init = qr(0,1))
@assert siteDeltaS2([]) == qr(0,1) "the empty site carries nothing"
ps1 = [PiV, (1 // 3) * PiR]
ps2 = [Wgen(0), Kgen(1), Jgen(2)]
@assert siteDeltaS2(vcat(ps1, ps2)) == siteDeltaS2(ps1) + siteDeltaS2(ps2) "the site entropy is additive"
@assert siteVarK2(vcat(ps1, ps2)) == 8 * siteDeltaS2(vcat(ps1, ps2)) "the site variance is eight times it"
@assert siteDeltaS2(repeat([PiV], 3)) == 3 * deltaS2(PiV) "three copies carry three times the entropy"
ok("empty = 0, additive, variance = 8 entropy, n copies = n times")

## ---- 5. the thermal contraction -----------------------------------------

@assert thermC(qr(1,1)) == qr(3,4) && thermD(qr(1,1)) == qr(7,8) "at the critical factor"
@assert thermContract(qr(1,1)) == qr(9,16) "the contraction is nine sixteenths"
@assert qr(1,1) - thermContract(qr(1,1)) == qr(7,16) "its complement is seven sixteenths"
@assert thermC(qr(1,2)) == qr(7,8) && thermD(qr(1,2)) == qr(15,32) "at half the critical factor"
@assert thermContract(qr(1,2)) == qr(49,64) "the squared contraction is 49/64"
for g in (qr(1,1), qr(1,2), qr(1,3), qr(2,7), qr(9,10))
    @assert qr(1,1) - thermD(g) / 2 == thermContract(g) "the contraction is the defect complement"
    @assert 0 < thermContract(g) < 1 "the contraction is a strict contraction"
    @assert thermD(g) > 0 "the defect is positive"
end
ok("1 - D/2 = (1 - gamma/4)^2, both in (0,1), and the critical values")

## ---- 6. the thermal iterate ---------------------------------------------

for g in (qr(1,1), qr(1,2), qr(3,5))
    for k in 0:6
        @assert qpow(thermContract(g), k) > 0 "every iterate is positive"
        @assert qpow(thermContract(g), k + 1) < qpow(thermContract(g), k) "the iterates decrease"
    end
end
ok("every iterate is positive and strictly decreasing")

## ---- 7. the traceless quadratic correction and sector squaring ----------

sectorOf(X) = begin
    s = (Sop(X) == X) ? 1 : (Sop(X) == -X ? -1 : 0)
    t = (Top(X) == X) ? 1 : (Top(X) == -X ? -1 : 0)
    (s, t)
end
inEpp(X) = isHerm(X) && Sop(X) == X && Top(X) == X

for (k, g) in enumerate(gens16)
    @assert isHerm(g) "generator $k is Hermitian"
    (s, t) = sectorOf(g)
    @assert s in (1, -1) && t in (1, -1) "generator $k sits in one of the four sectors"
    @assert inEpp(g * g) "the square of generator $k is in the even-even sector"
    c = quadTraceless(g)
    @assert tr(c) == 0 "the correction of generator $k is traceless"
    @assert isHerm(c) "the correction of generator $k is Hermitian"
    @assert inEpp(c) "the correction of generator $k is in the even-even sector"
    for gam in (qr(0,1), qr(1,1), qr(1,2), qr(2,7))
        st = thermStep2(gam, g)
        @assert isHerm(st) "the second-order step of generator $k is Hermitian"
        if tr(g) == 0
            @assert tr(st) == 0 "the second-order step of generator $k is traceless"
        end
    end
end
# the identity direction keeps its trace and picks up only the contraction
for gam in (qr(0,1), qr(1,1), qr(1,2))
    @assert tr(thermStep2(gam, E0)) == 4 * thermC(gam) "the step on the identity scales its trace"
end
ok("all sixteen generators: Hermitian, in a sector, square and correction in ++, traceless")
ok("the second-order thermal step is Hermitian, keeps trace freeness and scales the identity trace")

## ---- 8. the Born-radius duality -----------------------------------------

## the logarithm of two, enclosed by its series with the exact tail bound
function ln2_partial(n::Int)
    acc = qr(0,1)
    for k in 1:n
        acc += qr(1,1) / (qr(k,1) * qr(BigInt(2)^k, 1))
    end
    acc
end
n2 = 80
ln2_lo = ln2_partial(n2)
ln2_hi = ln2_lo + qr(1,1) / (qr(n2 + 1,1) * qr(BigInt(2)^n2, 1))
@assert ln2_lo < ln2_hi "the ln2 enclosure is an interval"
@assert ln2_lo > qr(69,100) && ln2_hi < qr(70,100) "and reproduces the BT.3.1 bracket"

h0 = qr(1,1); h0inv = qr(1,1); l2 = qr(7,10); l2inv = qr(10,7); Einv = qr(1,6)
muHid(h0i, l2s, E) = E * l2s * h0i
bornWidth(h0s, l2i, Ei) = h0s * (Ei * l2i)
rSchw(h0s, E) = qr(1,2) * h0s * E
gNewton(h0s, l2i) = qr(1,4) * (h0s * h0s) * l2i
kCrit(l2s, E) = qr(1,2) * (E * E) * l2s

@assert muHid(h0inv, l2, 6) == qr(42,10) "the hidden mass is 42/10"
@assert bornWidth(h0, l2inv, Einv) == qr(5,21) "the Born width is 5/21"
@assert muHid(h0inv, l2, 6) * bornWidth(h0, l2inv, Einv) == qr(1,1) "mass times width is one"
@assert rSchw(h0, 6) == qr(3,1) "the Schwarz radius is three"
@assert gNewton(h0, l2inv) == qr(5,14) "the Newton coupling is 5/14"
@assert rSchw(h0, 6) == 2 * gNewton(h0, l2inv) * muHid(h0inv, l2, 6) "r_s = 2 G mu"
@assert bornWidth(h0, l2inv, Einv) * rSchw(h0, 6) == 2 * gNewton(h0, l2inv) "width times radius = 2 G"
@assert kCrit(l2, 6) == qr(126,10) "the critical count is 126/10"
@assert rSchw(h0, 6) == kCrit(l2, 6) * bornWidth(h0, l2inv, Einv) "r_s = k_crit times width"
ok("mu*Delta x = 1, r_s = 2 G mu, width*r_s = 2 G, r_s = k_crit width")

## ---- 9. the admissible split --------------------------------------------

admEnergySq(eps, m, pSq) = omegaSq(eps) * (m * m + pSq)
bornMinPSq(m) = qr(3,4) * m * m
bornMinESq(m) = qr(7,4) * m * m
@assert admEnergySq(qr(0,1), qr(2,1), bornMinPSq(qr(2,1))) == bornMinESq(qr(2,1)) "the ground energy is 7"
@assert bornMinESq(qr(2,1)) == qr(7,1) "seven quarters of four is seven"
@assert admEnergySq(qr(0,1), qr(2,1), qr(0,1)) == qr(4,1) "at rest the energy squared is the mass squared"
@assert admEnergySq(qr(0,1), qr(2,1), qr(0,1)) < admEnergySq(qr(0,1), qr(2,1), bornMinPSq(qr(2,1))) "the momentum raises it"
@assert admEnergySq(qr(0,1), qr(3,1), qr(0,1)) == qr(9,1) && omegaSq(qr(0,1)) == qr(1,1) "the bare pole has the unit factor"
ok("E^2 = Omega^2 (m^2 + p^2), the ground energy, and the bare-pole factor")

gLocal(eps, h0s, l2i) = omegaSq(eps) * gNewton(h0s, l2i)
@assert gLocal(qr(0,1), h0, l2inv) == gNewton(h0, l2inv) "the local coupling is the Newton one at the pole"
for eps in (qr(1,8), qr(1,5), qr(9,40)), (h0s, l2i) in ((qr(1,1), qr(10,7)), (qr(2,1), qr(3,5)))
    @assert 0 < gLocal(eps, h0s, l2i) < gNewton(h0s, l2i) "the local coupling lies strictly inside"
end
ok("0 < g_local < G_N strictly over the first band, and g_local(0) = G_N")

## ---- 10. the horizon criticality ----------------------------------------

for E in 2:10
    @assert qr(1,2) * (E * E) * ln2_lo > qr(1,1) "the critical count exceeds one at E = $E"
end
@assert qr(1,2) * 4 * ln2_lo == 2 * ln2_lo "at two registrations the count is twice the logarithm"
ok("E^2 ln2 / 2 > 1 for every registration count from two to ten")

## ---- 11. the four reads -------------------------------------------------

reality(e) = (qr(0,1) <= e) && (e < qr(1,4))
family(e) = (qr(0,1) <= e) && (e <= qr(1,2))
@assert reality(qr(0,1)) && omegaSq(qr(0,1)) == qr(1,1) "the floor and the pole are the reality window at the unit factor"
for e in (qr(0,1), qr(1,8), qr(1,5))
    @assert reality(e) && family(e) && omegaSq(e) > 0 "the reality window sits inside the family band"
end
for e in (qr(1,3), qr(2,5), qr(1,2))
    @assert family(e) && !reality(e) && omegaSq(e) < 0 "the family band reaches past the quarter"
end
ok("floor/pole -> reality -> family, and the band crosses the quarter")

## ---- 12. the Koide channel step lock ------------------------------------

dQ = qr(2,27); dNu = qr(1,8); dL = qr(2,9)
@assert 27 * dQ == qr(2,1) "twenty-seven quark steps are two"
@assert 16 * dNu == qr(2,1) "sixteen neutrino steps are two"
@assert 9 * dL == qr(2,1) "nine lepton steps are two"
@assert 3 * dQ == dL "three quark steps are one lepton step"
@assert dQ < dNu < dL "the steps increase from quark to lepton"
@assert 27 * dQ == 16 * dNu && 16 * dNu == 9 * dL "the three channels share the step two"
koideStep(k) = (k == 0) ? dQ : ((k == 1) ? dNu : dL)
@assert koideStep(0) == dQ && koideStep(1) == dNu && koideStep(2) == dL "the index selects the channel"
@assert koideStep(0) < koideStep(1) < koideStep(2) "and the index increases with the step"
ok("27 d_q = 16 d_nu = 9 d_l = 2, 3 d_q = d_l, the steps increase, and the index names them")

println()
println("VerifyQB2: ALL CHECKS PASSED (exact rational arithmetic, no floats)")

