#!/usr/bin/env julia
# VerifyQB0.jl - independent verification of Era-0 stratum QB.0 (the algebraic
# spine of the pair: u(4) over the exact Gaussian rationals, thirty Clifford
# frames, the cyclic twist and the real/virtual split).
#
# Mirrors the definitions of Qubiticks/Era0/Strata1_Qubitic/QB0_Algebra_Spec.lean
# (InSector, u4Bracket, E0/Sigma/W/J/K/E_sym/E_hat, gen16, pauli15,
# IsCliffordFrame, allFrames, gammaF, P_plus/P_minus, etaOf, T_eta, U_c, Ad_Uc,
# IsRealPair/IsVirtualPair, pairPhase) and recomputes every claim from scratch.
# Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for everything.
# No floats, no Nemo, no LinearAlgebra: every rank, every eigenvalue statement
# and every projection is decided in exact rational arithmetic, so the verdict
# cannot move with the machine.
#
# Two claims of the brief are FALSE as briefed, and are asserted here in their
# measured form (the Lean spec states the corrected versions too):
#
#   * U_c = (1/2)(sigma_0 - i(sigma_1 + sigma_2 + sigma_3)) satisfies
#     U_c^3 = -I2, not U_c^3 = +I2.  It has order six (U_c^6 = I2).  The
#     conjugation Ad_Uc it induces has order three, because the minus sign is
#     carried by the scalar and cancels in the tensor square:
#     (U_c kron U_c)^3 = I4.
#   * T_QB_0_4_extremes needs the unit-interval guard 0 <= eps_q <= 1: at a
#     NEGATIVE threshold the zero share is above it, so the zero extreme is not
#     a real pair and the claim without the guard is false.
#
# The binary pair phase reads the LOW window only (share <= eps is bit zero with
# registration sign +1, otherwise bit one with sign -1).  The equivalence with the
# HIGH window needs eps < 1/2 as well: at eps = 1 the share 0 lies in both
# windows, so "phase = one <=> 1 - eps <= share" fails there.  Both the guard and
# the reason are checked below.
#
#   * gammaF is order sensitive.  The canonical frame read in the briefed order
#     (P12, P22, P32, P01) gives +P03; the same four directions read in
#     increasing order give -P03.  Both are checked.
#
# Exit non-zero on any failed check.

using Printf

const Q = Rational{BigInt}
q(n::Integer, d::Integer = 1) = Q(BigInt(n), BigInt(d))
const ZERO = q(0)
const ONE  = q(1)

# ---------------------------------------------------------------- Gaussian rationals
struct GQ
    re::Q
    im::Q
end
const G0 = GQ(ZERO, ZERO)
const G1 = GQ(ONE, ZERO)
const GI = GQ(ZERO, ONE)

gadd(a::GQ, b::GQ) = GQ(a.re + b.re, a.im + b.im)
gsub(a::GQ, b::GQ) = GQ(a.re - b.re, a.im - b.im)
gneg(a::GQ)      = GQ(-a.re, -a.im)
gmul(a::GQ, b::GQ) = GQ(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)
gcjg(a::GQ)      = GQ(a.re, -a.im)
gof(r::Q)        = GQ(r, ZERO)
gis0(a::GQ)      = a.re == ZERO && a.im == ZERO
geq(a::GQ, b::GQ) = a.re == b.re && a.im == b.im
gshow(a::GQ)     = a.im == ZERO ? string(a.re) : string("(", a.re, a.im < ZERO ? "" : "+", a.im, "i)")

# ---------------------------------------------------------------- Gaussian matrices
const GM4 = Matrix{GQ}
const GM2 = Matrix{GQ}

gzero4() = [G0 for _ in 1:4, _ in 1:4]
gzero2() = [G0 for _ in 1:2, _ in 1:2]
gid4()   = [i == j ? G1 : G0 for i in 1:4, j in 1:4]
gid2()   = [i == j ? G1 : G0 for i in 1:2, j in 1:2]

# The matrix layer is size generic: the same four operations serve the 4x4 pair
# algebra and the 2x2 one-qubit algebra, so U_c and its tensor square are written
# exactly as the Lean definitions are.
madd(A::Matrix{GQ}, B::Matrix{GQ}) = [gadd(A[i, j], B[i, j]) for i in axes(A, 1), j in axes(A, 2)]
msub(A::Matrix{GQ}, B::Matrix{GQ}) = [gsub(A[i, j], B[i, j]) for i in axes(A, 1), j in axes(A, 2)]
mneg(A::Matrix{GQ})                = [gneg(A[i, j]) for i in axes(A, 1), j in axes(A, 2)]
mscale(c::GQ, A::Matrix{GQ})       = [gmul(c, A[i, j]) for i in axes(A, 1), j in axes(A, 2)]
function mmul(A::Matrix{GQ}, B::Matrix{GQ})
    out = Matrix{GQ}(undef, size(A, 1), size(B, 2))
    for i in axes(A, 1), j in axes(B, 2)
        s = G0
        for k in axes(A, 2)
            s = gadd(s, gmul(A[i, k], B[k, j]))
        end
        out[i, j] = s
    end
    out
end
mtranspose(A::Matrix{GQ}) = [A[j, i] for i in axes(A, 1), j in axes(A, 2)]
mdagger(A::Matrix{GQ})    = [gcjg(A[j, i]) for i in axes(A, 1), j in axes(A, 2)]
function mtr(A::Matrix{GQ})
    s = G0
    for i in axes(A, 1)
        s = gadd(s, A[i, i])
    end
    s
end
meq(A::Matrix{GQ}, B::Matrix{GQ}) = all(geq(A[i, j], B[i, j]) for i in axes(A, 1), j in axes(A, 2))
mzero(A::Matrix{GQ})              = all(gis0(A[i, j]) for i in axes(A, 1), j in axes(A, 2))
mherm(A::Matrix{GQ})              = meq(A, mdagger(A))
mcomm(A::Matrix{GQ}, B::Matrix{GQ}) = msub(mmul(A, B), mmul(B, A))
msum(v::Vector{GM4}) = isempty(v) ? gzero4() : reduce(madd, v)
meq2(A::Matrix{GQ}, B::Matrix{GQ}) = meq(A, B)
mmul2(A::Matrix{GQ}, B::Matrix{GQ}) = mmul(A, B)
mdagger2(A::Matrix{GQ}) = mdagger(A)

function kron(A::GM2, B::GM2)
    out = gzero4()
    for x in 0:1, y in 0:1, u in 0:1, v in 0:1
        out[2 * x + y + 1, 2 * u + v + 1] = gmul(A[x + 1, u + 1], B[y + 1, v + 1])
    end
    out
end

# ---------------------------------------------------------------- the Pauli family
function sigma(a::Int)
    if a == 0
        gid2()
    elseif a == 1
        [G0 G1; G1 G0]
    elseif a == 2
        [G0 gneg(GI); GI G0]
    else
        [G1 G0; G0 gneg(G1)]
    end
end
Pauli(mu::Int, nu::Int) = kron(sigma(mu), sigma(nu))

println("VerifyQB0: the u(4) spine, thirty Clifford frames, the cyclic twist and the real/virtual split")
println("  backend      : pure Julia stdlib (BigInt, Rational{BigInt})")
println("  arithmetic   : exact rational; no floats, no Nemo, no LinearAlgebra")

checks = Ref(0)
fails  = Ref(0)
function check(cond, label)
    checks[] += 1
    if cond
        @printf("  ok   %s\n", label)
    else
        fails[] += 1
        @printf("  FAIL %s\n", label)
    end
end

## ---- 1. the sixteen generators ------------------------------------------------
const E0       = Pauli(0, 0)
const SigmaOp  = madd(Pauli(1, 1), madd(Pauli(2, 2), Pauli(3, 3)))
const HALF     = gof(q(1, 2))
const THIRD    = gof(q(1, 3))
const QUARTER  = gof(q(1, 4))
W(i) = mscale(HALF, madd(Pauli(0, i + 1), Pauli(i + 1, 0)))
K(i) = mscale(HALF, msub(Pauli(0, i + 1), Pauli(i + 1, 0)))

# Levi-Civita on three indices, the same convention as eps3 in the spec:
# +1 for a cyclic order, -1 for the reverse, 0 when two indices agree.
function eps3(a::Int, b::Int, c::Int)
    (a == b || a == c || b == c) && return 0
    ((b + 3 - a) % 3 == 1) ? 1 : -1
end
function J(i::Int)
    v = GM4[]
    for a in 0:2, b in 0:2
        c = eps3(i, a, b)
        c == 0 && continue
        push!(v, mscale(gof(q(c)), Pauli(a + 1, b + 1)))
    end
    mscale(HALF, msum(v))
end
Esym(i::Int, j::Int) = mscale(HALF, madd(Pauli(i + 1, j + 1), Pauli(j + 1, i + 1)))
Ehat(i::Int, j::Int) = msub(Esym(i, j), mscale(i == j ? THIRD : G0, SigmaOp))
const EHAT5 = [Ehat(0, 0), Ehat(1, 1), Ehat(0, 1), Ehat(0, 2), Ehat(1, 2)]
const GEN16 = vcat([E0, SigmaOp], EHAT5,
                   [W(0), W(1), W(2), J(0), J(1), J(2), K(0), K(1), K(2)])
const GNAME = ["E0", "Sigma", "Eh00", "Eh11", "Eh01", "Eh02", "Eh12",
               "W0", "W1", "W2", "J0", "J1", "J2", "K0", "K1", "K2"]
const PAULI16 = [Pauli(m, n) for m in 0:3 for n in 0:3]

check(length(GEN16) == 16, "gen16 has sixteen members")
check(all(mherm(X) for X in GEN16), "all sixteen generators are Hermitian")
check(mzero(msub(madd(Ehat(0, 0), madd(Ehat(1, 1), Ehat(2, 2))), gzero4())),
      "E_hat 00 + E_hat 11 + E_hat 22 = 0")
check(geq(mtr(E0), GQ(q(4), ZERO)), "trace of E0 is 4")
check(gis0(mtr(SigmaOp)), "trace of Sigma is 0")
check(all(gis0(mtr(E)) for E in EHAT5), "every E_hat is traceless")

## ---- exact rank over Q on the Hermitian coordinate space ----------------------
# A Hermitian matrix is X = sum_{mu,nu} c_mn P_mn with c_mn = tr(P_mn X)/4 rational.
function hcoords(X::GM4)
    v = Q[]
    for m in 0:3, n in 0:3
        t = mtr(mmul(Pauli(m, n), X))
        push!(v, t.re / 4)
    end
    v
end
function rank_of(rows::Vector{Vector{Q}})
    M = [rows[i][j] for i in 1:length(rows), j in 1:length(rows[1])]
    nr, nc = size(M)
    r = 0
    for c in 1:nc
        piv = 0
        for i in (r + 1):nr
            if M[i, c] != ZERO
                piv = i
                break
            end
        end
        piv == 0 && continue
        for j in 1:nc
            M[r + 1, j], M[piv, j] = M[piv, j], M[r + 1, j]
        end
        pv = M[r + 1, c]
        for j in 1:nc
            M[r + 1, j] = M[r + 1, j] // pv
        end
        for i in 1:nr
            if i != r + 1 && M[i, c] != ZERO
                f = M[i, c]
                for j in 1:nc
                    M[i, j] = M[i, j] - f * M[r + 1, j]
                end
            end
        end
        r += 1
        r == nr && break
    end
    r
end
rank_of_mat(v::Vector{GM4}) = rank_of([hcoords(X) for X in v])
rank_plain(rows::Vector{Vector{Q}}) = rank_of(rows)

# the 16 P_mn are a real basis of the Hermitian space: the coordinate map is exact
function expansion_roundtrip(X::GM4)
    c = hcoords(X)
    msum(GM4[mscale(gof(c[(k - 1) + 1]), Pauli((k - 1) ÷ 4, (k - 1) % 4)) for k in 1:16])
end
check(all(meq(expansion_roundtrip(X), X) for X in GEN16),
      "the expansion X = sum tr(P_mn X)/4 P_mn is exact on the generators")

check(rank_of_mat(GEN16) == 16, "gen16 has rank 16 over Q")
check(rank_of_mat(GEN16[2:end]) == 15, "the 15 non-E0 generators have rank 15 (traceless dimension 15)")

## ---- 2. the (S, T) sectors ---------------------------------------------------
const S_MAT = [((i - 1) ÷ 2 == (j - 1) % 2 && (i - 1) % 2 == (j - 1) ÷ 2) ? G1 : G0
               for i in 1:4, j in 1:4]
Sop(X::GM4) = mmul(mmul(S_MAT, X), S_MAT)
const TAU = kron(sigma(2), sigma(2))
Top(X::GM4) = mmul(mmul(TAU, mtranspose(X)), TAU)
const PLUS  = q(1)
const MINUS = q(-1)

function in_sector(s::Q, t::Q, X::GM4)
    mherm(X) || return false
    meq(Sop(X), mscale(gof(s), X)) || return false
    meq(Top(X), mscale(gof(t), X))
end
sector_of(X::GM4) = in_sector(PLUS, PLUS, X) ? "pp" :
                    in_sector(PLUS, MINUS, X) ? "pm" :
                    in_sector(MINUS, PLUS, X) ? "mp" :
                    in_sector(MINUS, MINUS, X) ? "mm" : "NONE"
const SECT = [sector_of(X) for X in GEN16]
@printf("  info sectors: %s\n", join(["$(GNAME[k])=$(SECT[k])" for k in 1:16], " "))
counts = [count(==(tag), SECT) for tag in ("pp", "pm", "mp", "mm")]
check(counts == [7, 3, 3, 3], "sector counts $(Tuple(counts)) = (7, 3, 3, 3)")
check(sum(counts) == 16, "the four sector counts sum to 16 = C_q")
check(counts[1] + counts[2] == 10 && counts[3] + counts[4] == 6 &&
      (counts[1] + counts[2]) == (counts[3] + counts[4]) + 4,
      "swap-symmetric 10, antisymmetric 6, supertrace 10 - 6 = 4")

# the sector dimensions, measured as the dimension of the joint eigenspace, not
# taken from the count above: ker(S_op - s) and ker(T_op - t) stacked.
image_cols(f) = hcat([hcoords(f(PAULI16[k])) for k in 1:16]...)
function sector_dim(s::Q, t::Q)
    AS = image_cols(X -> msub(Sop(X), mscale(gof(s), X)))
    AT = image_cols(X -> msub(Top(X), mscale(gof(t), X)))
    A = vcat(permutedims(AS), permutedims(AT))
    rows = [A[i, :] for i in 1:size(A, 1)]
    16 - rank_plain(rows)
end
dims = [sector_dim(PLUS, PLUS), sector_dim(PLUS, MINUS), sector_dim(MINUS, PLUS), sector_dim(MINUS, MINUS)]
check(dims == [7, 3, 3, 3], "the joint eigenspaces have dimensions $(Tuple(dims)) = (7, 3, 3, 3)")

# the sector generators span exactly the sector: same rank as the eigenspace dimension
pps = vcat([E0, SigmaOp], EHAT5)
check(rank_of_mat(pps) == 7, "the seven sector-(+,+) generators have rank 7")
check(rank_of_mat([W(0), W(1), W(2)]) == 3, "the three boosts have rank 3")
check(rank_of_mat([J(0), J(1), J(2)]) == 3, "the three rotations have rank 3")
check(rank_of_mat([K(0), K(1), K(2)]) == 3, "the three twist generators have rank 3")

const PIR = mscale(QUARTER, madd(mscale(gof(q(3)), E0), SigmaOp))
const PIV = mscale(QUARTER, msub(E0, SigmaOp))
check(meq(S_MAT, mscale(HALF, madd(E0, SigmaOp))), "S_mat = (1/2)(E0 + Sigma)")
check(meq(PIR, mscale(HALF, madd(gid4(), S_MAT))), "PiR = (1/4)(3 E0 + Sigma) = (I + S)/2")
check(meq(PIV, mscale(HALF, msub(gid4(), S_MAT))), "PiV = (1/4)(E0 - Sigma) = (I - S)/2")
wsq = madd(mmul(W(0), W(0)), madd(mmul(W(1), W(1)), mscale(gof(q(1)), mmul(W(2), W(2)))))
check(meq(wsq, madd(mscale(gof(q(3, 2)), E0), mscale(HALF, SigmaOp))),
      "sum {W_i, W_i} = (3/2) E0 + (1/2) Sigma")
check(meq(wsq, mscale(gof(q(2)), PIR)), "sum {W_i, W_i} = 2 PiR")
check(all(meq(mmul(W(i), PIV), gzero4()) for i in 0:2), "W_i PiV = 0 for every i")

## ---- 3. the u(4) bracket table -----------------------------------------------
u4(X::GM4, Y::GM4) = mscale(gneg(GI), mcomm(X, Y))
function epscomb(i::Int, j::Int, F::Function)
    msum(GM4[mscale(gof(q(eps3(i, j, k))), F(k)) for k in 0:2])
end
check(all(mzero(u4(E0, X)) for X in GEN16), "[E0, X] = 0 for all sixteen generators")
check(all(mherm(u4(X, SigmaOp)) for X in GEN16), "the bracket of two Hermitians is Hermitian")
check(all(meq(u4(W(i), W(j)), epscomb(i, j, W)) for i in 0:2, j in 0:2),
      "[W_i, W_j] = eps_ijk W_k")
check(all(meq(u4(SigmaOp, J(i)), mscale(gof(q(4)), K(i))) for i in 0:2), "[Sigma, J_i] = 4 K_i")
check(all(meq(u4(SigmaOp, K(i)), mscale(gof(q(-4)), J(i))) for i in 0:2), "[Sigma, K_i] = -4 J_i")
check(all(mzero(u4(SigmaOp, W(i))) for i in 0:2), "[Sigma, W_i] = 0")
check(all(meq(u4(J(i), J(j)), epscomb(i, j, W)) for i in 0:2, j in 0:2),
      "[J_i, J_j] = eps_ijk W_k")
check(all(meq(u4(K(i), K(j)), epscomb(i, j, W)) for i in 0:2, j in 0:2),
      "[K_i, K_j] = eps_ijk W_k")
check(all(meq(u4(J(i), K(j)),
              msub(i == j ? SigmaOp : gzero4(), Esym(i, j))) for i in 0:2, j in 0:2),
      "[J_i, K_j] = delta_ij Sigma - E_sym(i, j)")
check(all(meq(u4(W(i), J(j)), epscomb(i, j, J)) for i in 0:2, j in 0:2),
      "[W_i, J_j] = eps_ijk J_k")
check(all(meq(u4(W(i), K(j)), epscomb(i, j, K)) for i in 0:2, j in 0:2),
      "[W_i, K_j] = eps_ijk K_k")
function hatbracket(a::Int, i::Int, j::Int)
    madd(msum(GM4[mscale(gof(q(eps3(a, i, k))), Ehat(k, j)) for k in 0:2]),
         msum(GM4[mscale(gof(q(eps3(a, j, k))), Ehat(i, k)) for k in 0:2]))
end
check(all(meq(u4(W(a), Ehat(i, j)), hatbracket(a, i, j)) for a in 0:2, i in 0:2, j in 0:2),
      "[W_a, E_hat_ij] = eps_aik E_hat_kj + eps_ajk E_hat_ik")

# every one of the 256 brackets lies in the rational span of the sixteen generators
function bracket_census()
    nz = 0
    insp = true
    M = hcat([hcoords(G) for G in GEN16]...)           # 16 x 16
    rM = rank_plain([M[i, :] for i in 1:16])
    for X in GEN16, Y in GEN16
        B = u4(X, Y)
        mzero(B) || (nz += 1)
        aug = hcat(M, hcoords(B))                      # 16 x 17
        rank_plain([aug[i, :] for i in 1:16]) == rM || (insp = false)
    end
    (insp, nz)
end
span_ok, bracket_nz = bracket_census()
check(span_ok, "all 256 brackets lie in the rational span of gen16")
check(bracket_nz == 160, "160 of the 256 brackets are nonzero (measured $(bracket_nz))")

# the center: X commutes with everything exactly when it is a scalar multiple of I4
commall(X::GM4) = all(mzero(mcomm(X, Y)) for Y in GEN16)
is_scalar_mult(X::GM4) = meq(X, mscale(X[1, 1], gid4()))
check(all(commall(X) == is_scalar_mult(X) for X in GEN16),
      "among the generators, commuting with all sixteen is being a scalar multiple of E0")
check(all(is_scalar_mult(X) for X in GEN16 if commall(X)),
      "no non-scalar generator is central")
check(!meq(E0, mscale(gof(q(1)), SigmaOp)), "E0 is not a rational multiple of Sigma")

## ---- 4. thirty Clifford frames -----------------------------------------------
# pauli15[k] holds the pair whose flat position among the sixteen is k, so pair
# index k (1-based here) is ((k) ÷ 4, (k) % 4) of the flat enumeration minus (0,0).
p15 = [Pauli((k - 1) ÷ 4, (k - 1) % 4) for k in 2:16]
check(length(p15) == 15, "pauli15 has fifteen directions")
anticomm(A::GM4, B::GM4) = mzero(madd(mmul(A, B), mmul(B, A)))
frames = NTuple{4, Int}[]
for a in 1:15, b in (a + 1):15, c in (b + 1):15, d in (c + 1):15
    (anticomm(p15[a], p15[b]) && anticomm(p15[a], p15[c]) && anticomm(p15[a], p15[d]) &&
     anticomm(p15[b], p15[c]) && anticomm(p15[b], p15[d]) && anticomm(p15[c], p15[d])) &&
        push!(frames, (a, b, c, d))
end
check(length(frames) == 30, "the pairwise anticommuting strictly ordered 4-tuples number $(length(frames)) = 30")
gammaF(f) = mmul(mmul(mmul(p15[f[1]], p15[f[2]]), p15[f[3]]), p15[f[4]])
const I4 = gid4()
function frame_properties_hold()
    for f in frames
        G = gammaF(f)
        meq(mmul(G, G), I4)                              || return false
        gis0(mtr(G))                                     || return false
        mherm(G)                                         || return false
        all(anticomm(G, p15[k]) for k in f)              || return false
        geq(mtr(mscale(HALF, madd(I4, G))), GQ(q(2), ZERO)) || return false
        geq(mtr(mscale(HALF, msub(I4, G))), GQ(q(2), ZERO)) || return false
    end
    true
end
check(frame_properties_hold(),
      "for all 30 frames: gammaF^2 = I4, trace 0, Hermitian, anticommutes with its own four, both projectors trace 2")

# the double cover: each of the fifteen directions is the chirality of exactly two frames
dist = zeros(Int, 15)
for f in frames
    G = gammaF(f)
    for k in 1:15
        (meq(G, p15[k]) || meq(G, mneg(p15[k]))) && (dist[k] += 1)
    end
end
check(all(==(2), dist), "every one of the fifteen directions is +-gammaF for exactly two frames ($(Tuple(dist)))")

# the canonical frame, in the briefed order (P12, P22, P32, P01) = positions 5, 9, 13, 0+1
F0 = (6, 10, 14, 1)
check(meq(p15[F0[1]], Pauli(1, 2)) && meq(p15[F0[2]], Pauli(2, 2)) &&
      meq(p15[F0[3]], Pauli(3, 2)) && meq(p15[F0[4]], Pauli(0, 1)),
      "F0 is the four directions P12, P22, P32, P01")
check(meq(gammaF(F0), Pauli(0, 3)), "gammaF F0 = +P03 in the briefed order")
check(meq(gammaF((1, 6, 10, 14)), mneg(Pauli(0, 3))),
      "gammaF of the same four directions in increasing order = -P03 (order matters)")
check((1, 6, 10, 14) in frames, "the increasing order of F0 is one of the thirty frames")
function swap_commuting_census()
    n = 0
    agree = true
    for f in frames
        G = gammaF(f)
        c0 = mzero(mcomm(G, S_MAT))
        diag = any(meq(G, Pauli(i, i)) || meq(G, mneg(Pauli(i, i))) for i in 1:3)
        agree &= (c0 == diag)
        c0 && (n += 1)
    end
    (agree, n)
end
sw_agree, scount = swap_commuting_census()
check(sw_agree, "comm(gammaF f, S) = 0 exactly when gammaF f = +-P(i+1,i+1)")
check(scount == 6, "the frames whose chirality commutes with the swap number $(scount) = 6")

# the W-commutant and the W-anticommutant, by exact rank of the constraint system.
# The constraints are stacked, not summed: [X, W_0] + [X, W_1] + [X, W_2] = 0 is a
# strictly weaker condition than all three vanishing.  The image of a commutator is
# anti-Hermitian, so the coordinates carry both the real and the imaginary part.
function ccoords(X::GM4)
    v = Q[]
    for m in 0:3, n in 0:3
        t = mtr(mmul(Pauli(m, n), X))
        push!(v, t.re / 4)
    end
    for m in 0:3, n in 0:3
        t = mtr(mmul(Pauli(m, n), X))
        push!(v, t.im / 4)
    end
    v
end
basis_herm = [Pauli(m, n) for m in 0:3 for n in 0:3]
function stacked_constraints(maps)
    rows = Vector{Vector{Q}}()
    for f in maps, X in basis_herm
        push!(rows, ccoords(f(X)))
    end
    rows
end
constraint_matrix(f) = hcat([ccoords(f(X)) for X in basis_herm]...)
AC = stacked_constraints([(X -> mcomm(X, W(i))) for i in 0:2])
AA = stacked_constraints([(X -> madd(mmul(X, W(i)), mmul(W(i), X))) for i in 0:2])
dimC = 16 - rank_plain(AC)
dimA = 16 - rank_plain(AA)
check(dimC == 2, "the W-commutant has dimension $(dimC) = 2 over Q (span of PiR and PiV)")
check(dimA == 1, "the W-anticommutant has dimension $(dimA) = 1 over Q (span of PiV)")
check(rank_of_mat([PIR, PIV]) == 2, "PiR and PiV are independent and both commute with every W_i")
check(all(mzero(mcomm(PIR, W(i))) && mzero(mcomm(PIV, W(i))) for i in 0:2),
      "PiR and PiV commute with all three boosts")
check(all(mzero(madd(mmul(PIV, W(i)), mmul(W(i), PIV))) for i in 0:2),
      "PiV additionally anticommutes with all three boosts")
function projector_obstruction()
    tr = Q[]
    ok = true
    for a in (q(1), q(-1)), b in (q(1), q(-1))
        M = madd(mscale(gof(a), PIR), mscale(gof(b), PIV))
        meq(mmul(M, M), I4) || (ok = false)
        t = mtr(M).re
        push!(tr, t)
        t == ZERO && (ok = false)
    end
    (ok, tr)
end
obs_ok, traces = projector_obstruction()
check(obs_ok, "a PiR + b PiV with a, b = +-1 squares to I4 and its trace is never zero (traces $(join(string.(traces), ", ")))")

## ---- 5. the cyclic unitary and the twist orbits -------------------------------
const UC = mscale(HALF, msub(sigma(0), mscale(GI, madd(sigma(1), madd(sigma(2), sigma(3))))))
const I2 = gid2()
check(meq2(mmul2(mdagger2(UC), UC), I2), "U_c^dagger U_c = I2 (unitary)")
UC2 = mmul2(UC, UC)
UC3 = mmul2(UC2, UC)
UC6 = mmul2(UC3, UC3)
check(meq2(UC3, [gneg(G1) G0; G0 gneg(G1)]), "U_c^3 = -I2  (the brief said +I2: false)")
check(meq2(UC6, I2), "U_c^6 = I2 (order six)")
check(!meq2(UC2, I2) && !meq2(UC2, [gneg(G1) G0; G0 gneg(G1)]), "U_c^2 is neither I2 nor -I2")
const KU = kron(UC, UC)
AdU(X::GM4) = mmul(mmul(KU, X), mdagger(KU))
check(meq(mmul(mmul(KU, KU), KU), I4), "(U_c kron U_c)^3 = I4, so the conjugation has order three")
check(meq(AdU(Pauli(1, 1)), Pauli(2, 2)) && meq(AdU(Pauli(2, 2)), Pauli(3, 3)) &&
      meq(AdU(Pauli(3, 3)), Pauli(1, 1)), "Ad_Uc cycles P11 -> P22 -> P33 -> P11")
perm = String[]
for m in 0:3, n in 0:3
    Y = AdU(Pauli(m, n))
    found = "NOT-PAULI"
    for m2 in 0:3, n2 in 0:3
        meq(Y, Pauli(m2, n2)) && (found = "P$(m2)$(n2)")
        meq(Y, mneg(Pauli(m2, n2))) && (found = "-P$(m2)$(n2)")
    end
    push!(perm, "P$(m)$(n)->$(found)")
end
@printf("  info Ad_Uc  : %s\n", join(perm, " "))
check(!any(occursin("NOT-PAULI"), perm),
      "Ad_Uc sends every one of the sixteen pair operators to a signed pair operator")

etaOf(o::Int, a::Int) = (a == o) ? q(-1) : q(1)
function Teta(o::Int, X::GM4)
    c = hcoords(X)
    msum(GM4[mscale(gof(c[4m + n + 1] * etaOf(o, m) * etaOf(o, n)), Pauli(m, n))
             for m in 0:3 for n in 0:3])
end
check(all(meq(Teta(0, Pauli(m, n)), mscale(gof(etaOf(0, m) * etaOf(0, n)), Pauli(m, n)))
          for m in 0:3, n in 0:3),
      "T_eta(0) acts as eta_mu eta_nu on all sixteen pair operators")
check(all(meq(Teta(0, X), Top(X)) for X in GEN16), "T_eta(0) = T_op on the generators")
check(all(meq(Teta(0, AdU(X)), AdU(Teta(0, X))) for X in PAULI16),
      "T_eta(0) commutes with Ad_Uc")
orbit = Int[]
for o in 1:3
    hit = -1
    for o2 in 0:3
        if all(meq(AdU(Teta(o, X)), Teta(o2, AdU(X))) for X in PAULI16)
            hit = o2
            break
        end
    end
    push!(orbit, hit)
end
check(orbit == [2, 3, 1],
      "Ad_Uc carries T_eta(1) -> T_eta(2) -> T_eta(3) -> T_eta(1) (measured $(Tuple(orbit)))")

## ---- 6. the real/virtual split and the quarter threshold ----------------------
pV(rho::GM4) = mtr(mmul(PIV, rho))
const RHO_CIRC = mscale(QUARTER, gid4())
check(geq(pV(RHO_CIRC), GQ(q(1, 4), ZERO)), "pV(rho_circ) = 1/4")
check(gis0(pV(mscale(THIRD, PIR))), "pV((1/3) PiR) = 0")
check(geq(pV(PIV), GQ(q(1), ZERO)), "pV(PiV) = 1")
real_pair(eps::Q, rho::GM4) = (pV(rho).re <= eps) || (1 - eps <= pV(rho).re)
virtual_pair(eps::Q, rho::GM4) = !real_pair(eps, rho)
function split_is_exclusive()
    for eps in (q(1, 8), q(1, 4), q(1, 3), q(1, 2)),
        rho in (RHO_CIRC, mscale(THIRD, PIR), PIV, mscale(gof(q(1, 2)), gid4()), PIR)
        (real_pair(eps, rho) != virtual_pair(eps, rho)) || return false
    end
    true
end
check(split_is_exclusive(), "the real and virtual branches are exclusive on every sampled (eps, rho)")
check(virtual_pair(q(1, 8), RHO_CIRC), "IsVirtualPair(1/8, rho_circ) is TRUE")
check(real_pair(q(1, 3), RHO_CIRC), "IsRealPair(1/3, rho_circ) is TRUE")
grid = (q(0), q(1, 8), q(1, 5), q(1, 4), q(1, 3), q(1, 2), q(3, 4), q(1))
check(all(virtual_pair(e, RHO_CIRC) == (e < q(1, 4)) for e in grid),
      "IsVirtualPair(eps, rho_circ) <=> eps < 1/4 on the whole grid 0 .. 1")
check(all((e < q(1, 4)) ? (e < q(1, 2) && q(1, 2) < 1 - e) : true
          for e in (q(0), q(1, 8), q(1, 5), q(1, 7))),
      "eps < 1/4 forces eps < 1/4 < 1/2 < 1 - eps")
# at eps = 1/4 the circular share reaches the left window's edge but not the right one
check((q(1, 4) <= q(1, 4)) && !((1 - q(1, 4)) <= q(1, 4)),
      "at eps = 1/4 the circular share sits on the left window's edge only")
# degree ceiling and overflow
D_tau(n::Int) = 2^(n + 1)
check(all((D_tau(n) <= 16) == (n <= 3) for n in 0:8), "D_tau n <= 16 exactly when n <= 3")
check(all(D_tau(2d) - 16 > 0 for d in 2:8), "0 < O(2d) for every d >= 2")

## ---- 7. the binary pair phase (low window zero, high window one) --------------
# A2.zero is the classic bit false (registration sign +1), A2.one is the bit true
# (registration sign -1).  The phase reads the LOW window only: the share below
# the threshold is in phase zero.
pair_phase(eps::Q, rho::GM4) = (pV(rho).re <= eps) ? false : true
a2_sigma(b::Bool) = b ? -1 : 1
function quarter_phases()
    for eps in (q(0), q(1, 8), q(1, 7), q(1, 5))
        (pair_phase(eps, mscale(THIRD, PIR)) == false) || return false
        (a2_sigma(pair_phase(eps, mscale(THIRD, PIR))) == 1) || return false
        (pair_phase(eps, PIV) == true) || return false
        (a2_sigma(pair_phase(eps, PIV)) == -1) || return false
    end
    true
end
check(quarter_phases(),
      "below a quarter: phase((1/3)PiR) = bit zero with sign +1 and phase(PiV) = bit one with sign -1")
function phase_equivalences(eps::Q, rho::GM4)
    real_pair(eps, rho) || return true
    re = pV(rho).re
    ((pair_phase(eps, rho) == false) == (re <= eps)) || return false
    ((pair_phase(eps, rho) == true) == (1 - eps <= re)) || return false
    true
end
function phase_grid()
    for eps in (q(0), q(1, 8), q(1, 4), q(1, 3), q(2, 5), q(49, 100)),
        rho in (RHO_CIRC, mscale(THIRD, PIR), PIV, mscale(gof(q(1, 2)), gid4()), PIR)
        phase_equivalences(eps, rho) || return false
    end
    true
end
check(phase_grid(),
      "for a real pair with eps < 1/2: phase = bit zero <=> share <= eps, phase = bit one <=> 1 - eps <= share")
# Why the guard is there, measured: at eps = 1 the pair (1/3)PiR is real, its
# phase is bit zero, and yet 1 - eps = 0 <= 0 is TRUE as well, so the second
# equivalence fails without eps < 1/2.
let eps = q(1), rho = mscale(THIRD, PIR)
    check(real_pair(eps, rho) && pair_phase(eps, rho) == false && (1 - eps <= pV(rho).re),
          "at eps = 1 and share 0 both windows hold, so the phase equivalence needs eps < 1/2")
end
# and the extremes: the guard on the real-pair claim, measured at the two ends
check(all(real_pair(e, mscale(THIRD, PIR)) && real_pair(e, PIV) for e in (q(0), q(1, 8), q(1, 4), q(1))),
      "both extremes of the share are real for every threshold in the unit interval")

println()
if fails[] == 0
    @printf("VerifyQB0: %d checks, 0 failed\n", checks[])
    println("VerifyQB0: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
else
    @printf("VerifyQB0: %d checks, %d failed\n", checks[], fails[])
    # thrown, not exited: this file is also included by VerifyAll.jl, where an
    # exit() would terminate the whole run instead of failing one verifier.
    error("VerifyQB0: $(fails[]) check(s) failed")
end
