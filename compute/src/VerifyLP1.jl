#!/usr/bin/env julia
# VerifyLP1.jl - independent verification of Era-1 stratum LP.1 (the chirality
# tier: the external doublet Pauli triplet and chiral projectors, the spin-half
# external carrier and field, the nilpotent left-handed vertex with causal Dyck
# words and Catalan counts, and the four-leg electroweak lepton register with
# reversal invariance).
#
# Mirrors the definitions of Qubiticks/Era1/Strata3_Leptonic/LP1_Chirality_Spec.lean
# and recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for shares and
# Complex{Rational{BigInt}} for Gaussian shares.  No floats anywhere.

using LinearAlgebra

const R = Rational{BigInt}
qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
g(r) = Complex{R}(r, qr(0, 1))
gi(a::Integer, b::Integer) = Complex{R}(qr(a, b), qr(0, 1))
gz = Complex{R}(qr(0, 1), qr(0, 1))
go = Complex{R}(qr(1, 1), qr(0, 1))
gnegone = Complex{R}(qr(-1, 1), qr(0, 1))
gii = Complex{R}(qr(0, 1), qr(1, 1))
gnegii = Complex{R}(qr(0, 1), qr(-1, 1))
ghalf = Complex{R}(qr(1, 2), qr(0, 1))
gquarter = Complex{R}(qr(1, 4), qr(0, 1))

ok(what, n) = println("  ok  ", rpad(what, 70), " ", n)

mtx2(a, b, c, d) = Complex{R}[a b; c d]
const I2 = mtx2(go, gz, gz, go)
const I4 = Matrix{Complex{R}}(I, 4, 4)
madd(A, B) = A + B
msub(A, B) = A - B
mscale(c, A) = c * A
mmul(A, B) = A * B
mdag(A) = adjoint(A)
mtr(A) = tr(A)
mcomm(A, B) = A * B - B * A

function kron2(A, B)
    C = zeros(Complex{R}, 4, 4)
    for i in 0:3, j in 0:3
        C[i + 1, j + 1] = A[div(i, 2) + 1, div(j, 2) + 1] *
                          B[mod(i, 2) + 1, mod(j, 2) + 1]
    end
    return C
end

const sigma0 = I2
const sigma1 = mtx2(gz, go, go, gz)
const sigma2 = mtx2(gz, gnegii, gii, gz)
const sigma3 = mtx2(go, gz, gz, gnegone)
const SIGMAS = [sigma0, sigma1, sigma2, sigma3]

function mat2vec(M, v)
    [sum(M[i, j] * v[j] for j in 1:2) for i in 1:2]
end

## ---- D.LP.1.1: Pauli triplet, chiral projectors, basis transform ----------

hatOmega = sigma1
hatChi = -sigma2
hatKappa = sigma3
projL = ghalf * (I2 + hatChi)
projR = ghalf * (I2 - hatChi)
vecL = Complex{R}[go, gnegii]
vecR = Complex{R}[go, gii]
matSChi = mtx2(go, go, gnegii, gii)
matUChi = kron2(I2, matSChi)

@assert hatOmega^2 == I2 && hatChi^2 == I2 && hatKappa^2 == I2
@assert hatOmega * hatChi + hatChi * hatOmega == zeros(Complex{R}, 2, 2)
@assert hatChi * hatKappa + hatKappa * hatChi == zeros(Complex{R}, 2, 2)
@assert hatKappa * hatOmega + hatOmega * hatKappa == zeros(Complex{R}, 2, 2)
@assert hatOmega * hatChi == gnegii * hatKappa
@assert hatChi * hatKappa == gnegii * hatOmega
@assert hatKappa * hatOmega == gnegii * hatChi
@assert projL * projL == projL && projR * projR == projR
@assert projL * projR == zeros(Complex{R}, 2, 2)
@assert projL + projR == I2
@assert mtr(projL) == go && mtr(projR) == go
@assert hatOmega * projL * hatOmega == projR
@assert hatKappa * projL * hatKappa == projR
for i in 1:2
    @assert mat2vec(projL, vecL)[i] == vecL[i]
    @assert mat2vec(projR, vecL)[i] == gz
    @assert mat2vec(projR, vecR)[i] == vecR[i]
    @assert mat2vec(hatKappa, vecL)[i] == vecR[i]
end
@assert ghalf * (mdag(matSChi) * matSChi) == I2
@assert ghalf * (mdag(matSChi) * hatChi * matSChi) == sigma3
@assert ghalf * (mdag(matSChi) * hatKappa * matSChi) == sigma1
ok("Pauli triplet, chiral projectors, basis vectors and transform", 20)

## ---- D.LP.1.2: spin-half carrier, external field, interaction strength ----

projLExt = kron2(I2, projL)
projRExt = kron2(I2, projR)
spinExt(i) = kron2(ghalf * SIGMAS[i + 2], I2)  # succ3 i = i + 1 over 0..2

for i in 0:2
    @assert mcomm(spinExt(i), projLExt) == zeros(Complex{R}, 4, 4)
    @assert mcomm(spinExt(i), projRExt) == zeros(Complex{R}, 4, 4)
end
@assert spinExt(0)^2 + spinExt(1)^2 + spinExt(2)^2 == gi(3, 4) * I4
S_swap = zeros(Complex{R}, 4, 4)
for i in 0:3, j in 0:3
    if div(i, 2) == mod(j, 2) && mod(i, 2) == div(j, 2)
        S_swap[i + 1, j + 1] = go
    end
end
PiR = ghalf * (I4 + S_swap)
@assert gi(3, 4) * I4 != g(qr(2, 1)) * PiR

function vacField2(c)
    S = zeros(Complex{R}, 2, 2)
    for mu in 1:4
        S = S + Complex{R}(c[mu], qr(0, 1)) * SIGMAS[mu]
    end
    return ghalf * S
end

function extField(c, q)
    return kron2(vacField2(c), I2) +
           Complex{R}(q, qr(0, 1)) * kron2(I2, hatKappa)
end

function extFieldLR(c, q)
    return projLExt * extField(c, q) * projRExt
end

function extInteractionStrength(c, q)
    F = extField(c, q)
    F0 = extField(c, qr(0, 1))
    return mtr(F * F) - mtr(F0 * F0)
end

c_samples = [
    [qr(1, 1), qr(0, 1), qr(0, 1), qr(0, 1)],
    [qr(1, 2), qr(-1, 3), qr(2, 5), qr(0, 1)],
    [qr(-1, 4), qr(1, 1), qr(-1, 2), qr(3, 7)],
]
q_samples = [qr(0, 1), qr(1, 1), qr(-3, 4), qr(2, 7)]
for c in c_samples, q in q_samples
    U = kron2(I2, matSChi)
    lhs = ghalf * (mdag(U) * extField(c, q) * U)
    rhs = kron2(vacField2(c), I2) + Complex{R}(q, qr(0, 1)) * kron2(I2, sigma1)
    @assert lhs == rhs "external field conjugation"
    @assert (extFieldLR(c, q) == zeros(Complex{R}, 4, 4)) == (q == qr(0, 1)) "left-right decoupling"
    @assert mtr(extField(c, q)) == Complex{R}(2 * c[1], qr(0, 1)) "external trace"
    @assert extInteractionStrength(c, q) == Complex{R}(4 * q * q, qr(0, 1)) "interaction strength"
end
ok("spin-half carrier, external field, left-right decoupling, strength", 24)

## ---- D.LP.1.3: nilpotent vertex, causal Dyck words, Catalan counts -------

ladderPlus = mtx2(gz, go, gz, gz)
ladderMinus = mtx2(gz, gz, go, gz)
weakVertex = kron2(ladderPlus, projL)
weakVertexR = kron2(ladderPlus, projR)
omegaExt = kron2(I2, hatOmega)
kappaExt = kron2(I2, hatKappa)

@assert mcomm(ladderPlus, ladderMinus) == sigma3
@assert mcomm(sigma3, ladderPlus) == g(qr(2, 1)) * ladderPlus
@assert mcomm(sigma3, ladderMinus) == Complex{R}(qr(-2, 1), qr(0, 1)) * ladderMinus
@assert weakVertex^2 == zeros(Complex{R}, 4, 4)
@assert weakVertex * projRExt == zeros(Complex{R}, 4, 4)
@assert projLExt * weakVertex == weakVertex
@assert mcomm(spinExt(2), weakVertex) == weakVertex
@assert omegaExt * weakVertex * omegaExt == weakVertexR
@assert kappaExt * weakVertex * kappaExt == weakVertexR

const Jp = :Jp
const Jm = :Jm

function isAdmFrom(h::Int, w::Vector{Symbol})
    isempty(w) && return true
    s = w[1]
    r = w[2:end]
    if h == 0 && s == Jp
        return isAdmFrom(1, r)
    elseif h == 1 && s == Jm
        return isAdmFrom(0, r)
    else
        return false
    end
end
isAdmissibleWord(w) = isAdmFrom(0, w)

function isDyckFrom(h::Int, w::Vector{Symbol})
    isempty(w) && return h == 0
    s = w[1]
    r = w[2:end]
    if s == Jp
        return isDyckFrom(h + 1, r)
    elseif h == 0
        return false
    else
        return isDyckFrom(h - 1, r)
    end
end
isDyckWord(w) = isDyckFrom(0, w)

altWord(n) = reduce(vcat, [Vector{Symbol}([Jp, Jm]) for _ in 1:n]; init=Symbol[])
revAltWord(n) = reduce(vcat, [Vector{Symbol}([Jm, Jp]) for _ in 1:n]; init=Symbol[])
wordRev(w) = reverse(w)
wordFlip(w) = [s == Jp ? Jm : Jp for s in w]
thetaLWord(w) = wordFlip(wordRev(w))

function allJWords(k::Int)
    k == 0 && return [Symbol[]]
    prev = allJWords(k - 1)
    out = Vector{Vector{Symbol}}()
    for w in prev
        push!(out, vcat(w, [Jp]))
        push!(out, vcat(w, [Jm]))
    end
    return out
end
catalan(n) = (binomial(big(2n), big(n)) ÷ (n + 1))
countDyck(m) = count(isDyckWord, allJWords(2 * m))

for m in 0:6
    ws = allJWords(2 * m)
    @assert length(ws) == big(2)^(2 * m)
    adm = [w for w in ws if isAdmissibleWord(w)]
    @assert length(adm) == 1 && adm[1] == altWord(m) "unique admissible word at m = $(m)"
end
for m in 1:8
    @assert isAdmissibleWord(altWord(m))
    @assert isDyckWord(altWord(m))
    @assert wordRev(altWord(m)) == revAltWord(m)
    @assert !isAdmissibleWord(wordRev(altWord(m)))
    @assert !isDyckWord(wordRev(altWord(m)))
    @assert thetaLWord(altWord(m)) == altWord(m)
end
catalans = [1, 1, 2, 5, 14, 42]
for n in 0:5
    @assert catalan(n) == catalans[n + 1] "Catalan at n = $(n)"
    @assert catalan(n) == (binomial(big(2n), big(n)) ÷ (n + 1))
end
for m in 0:4
    @assert countDyck(m) == catalan(m) "Dyck word count at m = $(m)"
end
ok("nilpotent vertex, unique causal word, Dyck reversal, Catalan counts", 30)

## ---- D.LP.1.4: leg register, right-handed neutral, reversal invariance -----

const legs = [:nuL, :lL, :nuBarR, :lBarR]
legIsLeft(l) = l == :nuL || l == :lL
function legT3(l)
    l == :nuL && return qr(-1, 2)
    l == :lL && return qr(1, 2)
    l == :nuBarR && return qr(1, 2)
    return qr(-1, 2)
end
function legY(l)
    l == :nuL && return qr(1, 2)
    l == :lL && return qr(1, 2)
    l == :nuBarR && return qr(-1, 2)
    return qr(-1, 2)
end
function legQ(l)
    l == :nuL && return qr(0, 1)
    l == :lL && return qr(1, 1)
    l == :nuBarR && return qr(0, 1)
    return qr(-1, 1)
end
function revLeg(l)
    l == :nuL && return :nuBarR
    l == :lL && return :lBarR
    l == :nuBarR && return :nuL
    return :lL
end

projNu2 = ghalf * (sigma0 - sigma3)
projLep2 = ghalf * (sigma0 + sigma3)
emChargeMat2 = ghalf * (sigma3 + sigma0)
@assert mtr(projNu2 * emChargeMat2) == gz
@assert mtr(projLep2 * emChargeMat2) == go
for l in legs
    @assert legT3(l) + legY(l) == legQ(l) "isospin hypercharge row at $(l)"
    @assert revLeg(revLeg(l)) == l
    @assert legT3(revLeg(l)) == -legT3(l)
    @assert legY(revLeg(l)) == -legY(l)
    @assert legQ(revLeg(l)) == -legQ(l)
    @assert legIsLeft(revLeg(l)) == !legIsLeft(l)
    @assert (!legIsLeft(l) && legQ(l) == qr(0, 1)) == (l == :nuBarR) "unique right-handed neutral"
end
@assert length(legs) == 4
@assert 3 * length(legs) == 12

function revObs(o::Tuple{R,R,R})
    return (-o[1], o[2], o[3])
end
for o in [(qr(1, 1), qr(1, 2), qr(2, 1)),
          (qr(-3, 4), qr(0, 1), qr(5, 3)),
          (qr(0, 1), qr(-1, 2), qr(7, 4))]
    r = revObs(o)
    @assert revObs(r) == o
    @assert r[1] == -o[1] && r[2] == o[2] && r[3] == o[3]
end
ok("four leg rows, right-handed neutral uniqueness, observation reversal", 24)

println("VerifyLP1: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
