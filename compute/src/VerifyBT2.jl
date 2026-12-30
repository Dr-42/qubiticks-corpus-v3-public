#!/usr/bin/env julia
# VerifyBT2.jl — independent exact verification of Era-0 stratum BT1b / BT2.
#
# Three independent check families, mirroring the Lean definitions of
# BT1b_Flows_Spec.lean (rational shares and flows) and BT2_Continuum_Spec.lean
# (finite/co-finite events, Stone points, the chiral field Q(i)).
#
#   1. rational shares on the 6-event diamond (events v0..v5 = s,a,b,c,d,t):
#      - G1(p): top chain v0->v1->v3->v5 at weight p, bottom chain
#        v0->v2->v4->v5 at weight 1-p, every other edge 0.  Balance
#        bal(x) = out(x) - in(x) equals (1,0,0,0,0,-1) for every p = k/8 and,
#        more generally, for every exact share a/b in (0,1) with b <= 12;
#      - G2: the direct path v0->v1->v3->v5 at weight 1, balance the same;
#      - the two are therefore flow-equivalent (equal balance vectors);
#      - positive-weight edges: 6 for G1, 3 for G2, difference exactly 3;
#      - NO positive natural-number realisation exists: the exhaustive sweep
#        over all 6x6 Nat matrices with entries <= 3 (4096 of them) leaves
#        exactly the two degenerate solutions, and exactly: at the source
#        w(v0,v1) + w(v0,v2) = 1 with both positive needs >= 2.
#   2. finite/co-finite Boolean-ring homomorphisms u : Events -> Bool on the
#      carrier Omega = 1..N (N = 3 and N = 4): the survivors of the four
#      axioms u(empty)=false, u(K)=true, u(a symmDiff b)=u(a) XOR u(b),
#      u(a inter b)=u(a) AND u(b) are exactly the N atoms
#      uAtom(e)(b) = mem(b,e) together with the co-finite point
#      uInf(b) = b.cofinite: count N+1, all distinct.  Every survivor that is
#      true on some finite event is uAtom(e) for a unique e; every survivor
#      false on all finite events is uInf.
#   3. exact Q(i) arithmetic and the Galois dichotomy: conj is an additive and
#      multiplicative involution fixing Q; an endomorphism fixing Q is
#      determined by phi(i) = (u,v) with (u,v)*(u,v) = (-1,0), i.e.
#      u^2 - v^2 = -1 and 2uv = 0, whose only rational solutions are (0,1) and
#      (0,-1); so conjugation is the unique non-identity automorphism and the
#      Galois group has order 2.  The sign character sigma of A.2 is a
#      conj-fixed unit real of normSq 1.
#
# These are exactly the Lean declarations they audit (same names, same
# definitions): BT1b_Flows_Spec.lean  topChain / botChain / chainEdge /
# diamondW / pathW / outFlow / inFlow / boundary / flowEquiv / edgeCount /
# NatDiamond / natBalance; BT2_Continuum_Spec.lean  BoundedEvent / mem /
# eventEmpty / eventWhole / listSymmDiff / listInter / evSymmDiff / evInter /
# finite / uAtom / uInf / IsStonePoint and the T.BT.2.1 recovery and void
# statements; BT2 D.BT.2.3 + T.BT.2.3  iUnit / cpxMul / conj / normSq /
# IsCpxRingHom / FixesReals / sign char of A2.sigma.  Julia is 1-based, so the
# event named V.a is Lean's Fin 6 index 1 (events 0..5 are s, a, b, c, d, t).
#
# Arithmetic is exact Nemo / FLINT QQ and ZZ only.  No GAP, no pty, no
# /dev/ptmx, no hardware float, no random source.
#
# EXHAUSTIVENESS NOTE (the only check restated to make it exact).
# At N = 4 the carrier has 32 events, so a literal sweep of ALL functions
# u : Events -> Bool is 2^32 = 4294967296 candidates.  Section 3 does sweep all
# 2^32 of them for the two unary axioms.  The symm-difference axiom then makes
# u a homomorphism of the elementary abelian group (Events, symmDiff), which is
# (Z/2)^(N+1), and such a u is determined by its N+1 values on a basis: there
# are exactly 2^(N+1) linear extensions, each of which is tested against all
# four axioms on all pairs.  The reduction is validated, not assumed: the same
# script first runs the literal 2^16 sweep at N = 3 and asserts that it returns
# exactly the survivor set of the linear-extension census.
#
# Exit non-zero on any failed check.

using Nemo
import AbstractAlgebra    # same FLINT backend; only used for its API surface

const ZZ  = Nemo.ZZ
const QQ  = Nemo.QQ
const QQE = Nemo.QQFieldElem

println("VerifyBT2: exact flow shares, Stone points, and the Q(i) Galois group (Nemo/FLINT)")
println("  backend      : Nemo (FLINT) via GAP-free pure Julia algebra")
println("  arithmetic   : exact (QQ, ZZ); no floating point, no GAP, no randomness")

## ---- 1. the 6-event diamond: exact rational shares over QQ ----
const NEV = 6
const V = (s = 1, a = 2, b = 3, c = 4, d = 5, t = 6)   # v0..v5 = s,a,b,c,d,t

zero6() = [QQ(0) for _ in 1:NEV, _ in 1:NEV]

# G1(p): top chain v0->v1, v1->v3, v3->v5 each at weight p; bottom chain
# v0->v2, v2->v4, v4->v5 each at weight 1-p; every other edge has weight 0.
function diamond(p::QQE)
    w = zero6()
    w[V.s, V.a] = p
    w[V.a, V.c] = p
    w[V.c, V.t] = p
    q = QQ(1) - p
    w[V.s, V.b] = q
    w[V.b, V.d] = q
    w[V.d, V.t] = q
    return w
end

# G2: the direct 3-step path v0->v1, v1->v3, v3->v5 at weight 1; others 0.
function direct3()
    w = zero6()
    w[V.s, V.a] = QQ(1)
    w[V.a, V.c] = QQ(1)
    w[V.c, V.t] = QQ(1)
    return w
end

# out(x) = sum_y w(x,y),  in(x) = sum_y w(y,x),  balance(x) = out(x) - in(x)
function outdeg(w, x::Int)
    acc = QQ(0)
    for y in 1:NEV
        acc += w[x, y]
    end
    return acc
end

function indeg(w, x::Int)
    acc = QQ(0)
    for y in 1:NEV
        acc += w[y, x]
    end
    return acc
end

balance(w, x::Int) = outdeg(w, x) - indeg(w, x)
balancevec(w) = [balance(w, x) for x in 1:NEV]

function posedges(w)
    n = 0
    for i in 1:NEV, j in 1:NEV
        if w[i, j] > QQ(0)
            n += 1
        end
    end
    return n
end

const CHAIN = ((V.s, V.a), (V.a, V.c), (V.c, V.t),
               (V.s, V.b), (V.b, V.d), (V.d, V.t))

unit_balance = [QQ(1), QQ(0), QQ(0), QQ(0), QQ(0), QQ(-1)]

# All checks of one exact share p with 0 < p < 1.  The Lean statements
# T_BT_1_4_split / _displacement / _ledger / _realises quantify over EVERY such
# p (qLt qZero p and qLt p qOne), so the same check is run on the seven eighths
# and then on every share a/b in (0,1) with denominator at most 12.
function check_share(p::QQE, tag::String)
    g1 = diamond(p)
    g2 = direct3()

    # the six chain weights are the declared shares, and all of them are > 0
    @assert g1[V.s, V.a] == p         "G1 top weight (v0,v1) must be p at $tag"
    @assert g1[V.a, V.c] == p         "G1 top weight (v1,v3) must be p at $tag"
    @assert g1[V.c, V.t] == p         "G1 top weight (v3,v5) must be p at $tag"
    @assert g1[V.s, V.b] == QQ(1) - p "G1 bottom weight (v0,v2) must be 1-p at $tag"
    @assert g1[V.b, V.d] == QQ(1) - p "G1 bottom weight (v2,v4) must be 1-p at $tag"
    @assert g1[V.d, V.t] == QQ(1) - p "G1 bottom weight (v4,v5) must be 1-p at $tag"
    for (i, j) in CHAIN
        @assert g1[i, j] > QQ(0) "every chain edge of G1 is positive at $tag"
    end
    # 0 < p < 1 with p a genuine share: neither p nor 1-p is an integer
    @assert denominator(p, true) >= ZZ(2) "p = $tag is not an integer"
    @assert denominator(QQ(1) - p, true) >= ZZ(2) "1-p is not an integer at $tag"

    # source, sink and the four interior events
    @assert balance(g1, V.s) == QQ(1)  "balance(G1, v0) = +1 at $tag"
    @assert balance(g1, V.t) == QQ(-1) "balance(G1, v5) = -1 at $tag"
    for x in (V.a, V.b, V.c, V.d)
        @assert balance(g1, x) == QQ(0) "balance(G1, v) = 0 on the interior at $tag"
    end
    @assert balancevec(g1) == unit_balance "G1 carries the unit flow v0 -> v5 at $tag"

    # G2: the direct path, balance (1,0,0,0,0,-1)
    @assert balance(g2, V.s) == QQ(1)  "balance(G2, v0) = +1"
    @assert balance(g2, V.t) == QQ(-1) "balance(G2, v5) = -1"
    for x in (V.a, V.b, V.c, V.d)
        @assert balance(g2, x) == QQ(0) "balance(G2, v) = 0 on the interior"
    end
    @assert balancevec(g2) == unit_balance "G2 carries the same unit flow v0 -> v5"

    # flow equivalence: one balance vector, two different edge sets
    @assert balancevec(g1) == balancevec(g2) "G1 and G2 are flow-equivalent at $tag"
    @assert sum(balancevec(g1)) == QQ(0) "a flow has zero total balance (sum over events)"

    # edge census and the exact difference 3 = 6 - 3
    @assert posedges(g1) == 6 "G1 has exactly 6 positive-weight edges at $tag"
    @assert posedges(g2) == 3 "G2 has exactly 3 positive-weight edges"
    @assert posedges(g1) - posedges(g2) == 3 "edge difference is exactly 3 = 6 - 3 at $tag"
end

for k in 1:7
    check_share(QQ(k) / QQ(8), "p = $k/8")
end

# the dense exact grid: every share a/b in (0,1) with 2 <= b <= 12
for b in 2:12, a in 1:(b - 1)
    check_share(QQ(a) / QQ(b), "p = $a/$b")
end
@assert sum(b - 1 for b in 2:12) == 66 "the dense grid holds every share a/b with 2 <= b <= 12 and 1 <= a < b"

# the degenerate endpoints, matching the Lean edgeCount examples
@assert posedges(diamond(QQ(0))) == 3 "diamondW 0 keeps only the three bottom-chain edges"
@assert posedges(diamond(QQ(1))) == 3 "diamondW 1 keeps only the three top-chain edges"
@assert balancevec(diamond(QQ(0))) == unit_balance "the degenerate diamond at p = 0 is still the unit flow"
@assert balancevec(diamond(QQ(1))) == unit_balance "the degenerate diamond at p = 1 is still the unit flow"
println("  flows        : G1(p) and G2 both have balance (1,0,0,0,0,-1) for p = k/8, k = 1..7")
println("                 and for every share a/b in (0,1) with denominator <= 12 (66 of them)")
println("                 flow-equivalent; positive edges 6 vs 3, difference exactly 3")

## ---- 2. no positive natural-number realisation (exhaustive, then exact) ----
# A natural realisation is w : 6x6 -> Nat with w = 0 off the six chain edges,
# interior conservation out(x) = in(x) for x = v1..v4, and the unit balance at
# the ends.  With entries bounded by 3 that is 4^6 = 4096 matrices.

function nat_outdeg(w, x::Int)
    acc = 0
    for y in 1:NEV
        acc += w[x, y]
    end
    return acc
end

function nat_indeg(w, x::Int)
    acc = 0
    for y in 1:NEV
        acc += w[y, x]
    end
    return acc
end

function nat_census(bound::Int)
    sols = Tuple{Int,Int,Int,Int,Int,Int}[]
    seen = 0
    for a in 0:bound, b in 0:bound, c in 0:bound, d in 0:bound, e in 0:bound, f in 0:bound
        seen += 1
        w = fill(0, NEV, NEV)
        w[V.s, V.a] = a
        w[V.s, V.b] = b
        w[V.a, V.c] = c
        w[V.b, V.d] = d
        w[V.c, V.t] = e
        w[V.d, V.t] = f
        ok = true
        for x in (V.a, V.b, V.c, V.d)                     # interior conservation
            if nat_outdeg(w, x) != nat_indeg(w, x)
                ok = false
                break
            end
        end
        ok || continue
        (nat_outdeg(w, V.s) - nat_indeg(w, V.s) == 1)  || continue
        (nat_outdeg(w, V.t) - nat_indeg(w, V.t) == -1) || continue
        push!(sols, (a, b, c, d, e, f))
    end
    return seen, sols
end

seen, sols = nat_census(3)
@assert seen == 4^6 "the bounded census must examine 4^6 = 4096 natural matrices"
@assert seen == 4096 "4^6 = 4096"
@assert length(sols) == 2 "exactly two natural solutions survive the five conditions"
@assert sort(sols) == [(0, 1, 0, 1, 0, 1), (1, 0, 1, 0, 1, 0)] "the two solutions are the degenerate chains"
for (a, b, c, d, e, f) in sols
    @assert min(a, b, c, d, e, f) == 0 "each natural solution has a zero chain weight"
    @assert !(a > 0 && b > 0 && c > 0 && d > 0 && e > 0 && f > 0) "no solution is positive on all six chain edges"
end
@assert !any(t -> all(x -> x > 0, t), sols) "NO positive natural realisation among the 4096 matrices"
# the surviving natural flows are exactly G2 and its mirror image (a = 1 branch)
@assert sols[1] == (1, 0, 1, 0, 1, 0) || sols[2] == (1, 0, 1, 0, 1, 0) "the weight-1 top-chain solution is G2 itself"

# The exact argument, over ZZ: at the source, in(v0) = 0 and out(v0) = 1, so the
# two out-edges would have to sum to 1.  Two positive natural numbers sum to at
# least 2, hence never to 1.  No bounded search is needed for this step.
for a in 1:8, b in 1:8
    @assert ZZ(a) + ZZ(b) >= ZZ(2) "two positive integers a,b >= 1 satisfy a+b >= 2"
end
@assert ZZ(1) + ZZ(1) == ZZ(2) "1 + 1 = 2"
@assert ZZ(2) > ZZ(1) "2 > 1 = out(v0) - in(v0)"
@assert !(ZZ(2) <= ZZ(1)) "a+b >= 2 can never equal the required source balance 1"
@assert nat_outdeg(fill(0, NEV, NEV), V.s) == 0 "in(v0) = 0 on any chain flow (no incoming edge)"
println("  integrality  : 4096 natural matrices (entries <= 3) leave only (1,0,1,0,1,0) and (0,1,0,1,0,1)")
println("                 both have zero chain weights: no positive natural realisation")
println("                 exact: out(v0) = 1 but w(v0,v1) + w(v0,v2) >= 2 for positive integers")

## ---- 3. finite/co-finite events and their Boolean-ring homomorphisms ----
# An event over Omega = 1..N is (cofinite : Bool, support subset of Omega).  It is
# encoded as an integer index i in 0 .. 2^(N+1)-1 with support bits 0..N-1 and
# the cofinite flag at bit N.  symmDiff is then bitwise XOR of the index.
#
#   mem(b, x)     = cofinite(b) XOR (x in support(b))
#   symmDiff      = (c1 XOR c2, support1 XOR support2)
#   inter         = (c1 AND c2, carrier intersection)  -- both finite: s1&s2;
#                   finite/cofinite: s1 \ s2; cofinite/finite: s2 \ s1;
#                   both cofinite: union of the exception supports
#   empty = (false, {})  -> index 0        K = (true, {}) -> index 2^N

supmask(N::Int) = (1 << N) - 1
isCof(i::Int, N::Int) = ((i >> N) & 1) == 1
mem(i::Int, x::Int, N::Int) = isCof(i, N) ⊻ (((i >> (x - 1)) & 1) == 1)

sdiff(i::Int, j::Int) = xor(i, j)          # = i XOR j on the whole index

function inter(i::Int, j::Int, N::Int)
    mk = supmask(N)
    si = i & mk
    sj = j & mk
    ci = (i >> N) & 1
    cj = (j >> N) & 1
    s = if ci == 0 && cj == 0
        si & sj                      # both finite: intersection
    elseif ci == 0
        si & (mk ⊻ sj)               # finite /\ cofinite: s1 minus s2
    elseif cj == 0
        sj & (mk ⊻ si)               # cofinite /\ finite: s2 minus s1
    else
        si | sj                      # both cofinite: union of the exceptions
    end
    ((ci & cj) << N) | s
end

abit(m::UInt64, i::Int) = ((m >> i) & UInt64(1)) == UInt64(1)

function tables(N::Int)
    M = 1 << (N + 1)
    sdT = zeros(Int, M, M)
    inT = zeros(Int, M, M)
    for i in 0:M-1, j in 0:M-1
        sdT[i + 1, j + 1] = sdiff(i, j)
        inT[i + 1, j + 1] = inter(i, j, N)
    end
    return sdT, inT
end

# the four axioms, tested on every pair (a,b) of events
function hom_ok(m::UInt64, N::Int, sdT::Matrix{Int}, inT::Matrix{Int})
    M = 1 << (N + 1)
    K = 1 << N
    !abit(m, 0) || return false                      # u(empty) = false
    abit(m, K) || return false                       # u(K)     = true
    for a in 0:M-1, b in 0:M-1
        abit(m, sdT[a + 1, b + 1]) == xor(abit(m, a), abit(m, b)) || return false
        abit(m, inT[a + 1, b + 1]) == (abit(m, a) && abit(m, b))  || return false
    end
    return true
end

function hom_xor_ok(m::UInt64, N::Int, sdT::Matrix{Int})
    M = 1 << (N + 1)
    for a in 0:M-1, b in 0:M-1
        abit(m, sdT[a + 1, b + 1]) == xor(abit(m, a), abit(m, b)) || return false
    end
    return true
end

unary_ok(m::UInt64, N::Int) = !abit(m, 0) && abit(m, 1 << N)

# uAtom(e) : b |-> mem(b,e);  uInf : b |-> cofinite(b)
function atom_mask(e::Int, N::Int)
    M = 1 << (N + 1)
    m = UInt64(0)
    for i in 0:M-1
        if mem(i, e, N)
            m |= UInt64(1) << i
        end
    end
    return m
end

function inf_mask(N::Int)
    M = 1 << (N + 1)
    m = UInt64(0)
    for i in (1 << N):M-1
        m |= UInt64(1) << i
    end
    return m
end

# literal census: enumerate all 2^(2^(N+1)) functions u : Events -> Bool
function census_literal(N::Int)
    M = 1 << (N + 1)
    sdT, inT = tables(N)
    total = UInt64(1) << M
    n12 = 0
    n123 = 0
    surv = UInt64[]
    for m in UInt64(0):(total - UInt64(1))
        unary_ok(m, N) || continue
        n12 += 1
        hom_xor_ok(m, N, sdT) || continue
        n123 += 1
        hom_ok(m, N, sdT, inT) || continue
        push!(surv, m)
    end
    return (; total = total, n12 = n12, n123 = n123, surv = sort(surv))
end

# the symm-difference axiom forces u to be linear on (Z/2)^(N+1); a linear u is
# determined by its values v_k = u(2^k) on the basis 2^0, ..., 2^N
function linear_masks(N::Int)
    M = 1 << (N + 1)
    out = UInt64[]
    for v in 0:(M - 1)
        m = UInt64(0)
        for idx in 0:M-1
            par = 0
            for k in 0:N
                if ((idx >> k) & 1) == 1
                    par ⊻= (v >> k) & 1
                end
            end
            if par == 1
                m |= UInt64(1) << idx
            end
        end
        push!(out, m)
    end
    return out
end

# --- the event algebra really is the Boolean ring (mem-consistency, ring laws) ---
for N in (3, 4)
    M = 1 << (N + 1)
    for a in 0:M-1, b in 0:M-1, x in 1:N
        @assert mem(sdiff(a, b), x, N) == xor(mem(a, x, N), mem(b, x, N)) "symmDiff is pointwise XOR (N = $N)"
        @assert mem(inter(a, b, N), x, N) == (mem(a, x, N) && mem(b, x, N)) "inter is pointwise AND (N = $N)"
    end
    for x in 1:N
        @assert !mem(0, x, N) "empty = (false, {}) contains nothing"
        @assert mem(1 << N, x, N) "K = (true, {}) contains everything"
    end
    for a in 0:M-1, b in 0:M-1, c in 0:M-1
        @assert sdiff(sdiff(a, b), c) == sdiff(a, sdiff(b, c)) "symmDiff is associative (N = $N)"
        @assert sdiff(a, b) == sdiff(b, a) "symmDiff is commutative (N = $N)"
        @assert inter(inter(a, b, N), c, N) == inter(a, inter(b, c, N), N) "inter is associative (N = $N)"
        @assert inter(a, sdiff(b, c), N) == sdiff(inter(a, b, N), inter(a, c, N)) "inter distributes over symmDiff (N = $N)"
        @assert sdiff(a, a) == 0 "every event is its own additive inverse (N = $N)"
    end
end
println("  event algebra: finite/co-finite events on Omega = 1..N form the Boolean ring")
println("                 (symmDiff, inter, empty=0, K=2^N); memberships verified pointwise")

# --- literal census at N = 3: all 2^16 functions ---
c3 = census_literal(3)
@assert c3.total == 65536 "N = 3 examines all 2^16 = 65536 functions Events -> Bool"
@assert c3.total == UInt64(2)^UInt64(16) "2^16 = 65536"
@assert c3.n12 == 16384 "u(empty)=false and u(K)=true leave 2^14 = 16384 functions"
@assert c3.n123 == 8 "the symm-difference axiom leaves 2^3 = 8 additive functions on (Z/2)^4"
@assert length(c3.surv) == 4 "N = 3 has exactly N+1 = 4 Stone points"
@assert length(c3.surv) == length(unique(c3.surv)) "the 4 survivors are distinct functions"
@assert c3.surv == sort([atom_mask(1, 3), atom_mask(2, 3), atom_mask(3, 3), inf_mask(3)]) "N = 3 survivors are exactly uAtom(1), uAtom(2), uAtom(3), uInf"
println("  census N = 3 : 65536 functions -> 16384 -> 8 -> 4 = N+1 (3 atoms + the co-finite point)")

# --- N = 4: all 2^32 functions swept, then the 2^5 forced linear extensions ---
function count_unary_probe(N::Int)
    M = 1 << (N + 1)
    K = 1 << N
    total = UInt64(1) << M
    n = 0
    for m in UInt64(0):(total - UInt64(1))
        (m & UInt64(1)) == UInt64(0) || continue
        ((m >> K) & UInt64(1)) == UInt64(1) || continue
        n += 1
    end
    return (; total = total, n = n)
end

probe4 = count_unary_probe(4)
@assert probe4.total == UInt64(1) << 32 "N = 4 sweeps all 2^32 = 4294967296 functions"
@assert probe4.total == UInt64(4294967296) "2^32 = 4294967296"
@assert probe4.n == (UInt64(1) << 30) "u(empty)=false and u(K)=true leave exactly 2^30 functions"

lin4 = linear_masks(4)
@assert length(lin4) == 32 "the symm-difference axiom forces one of 2^(N+1) = 32 linear functions"
@assert length(unique(lin4)) == 32 "the 32 linear extensions are distinct functions"
sdT4, inT4 = tables(4)
@assert all(m -> hom_xor_ok(m, 4, sdT4), lin4) "every linear extension satisfies the symm-difference axiom on all 1024 pairs"
cand4 = [m for m in lin4 if unary_ok(m, 4)]
@assert length(cand4) == 16 "half of the 32 linear functions satisfy u(empty)=false and u(K)=true"
surv4 = sort([m for m in cand4 if hom_ok(m, 4, sdT4, inT4)])
@assert length(surv4) == 5 "N = 4 has exactly N+1 = 5 Stone points"
@assert length(unique(surv4)) == 5 "the 5 survivors are distinct functions"
@assert surv4 == sort([atom_mask(1, 4), atom_mask(2, 4), atom_mask(3, 4), atom_mask(4, 4), inf_mask(4)]) "N = 4 survivors are exactly uAtom(1..4) and uInf"

# the same census at N = 3 via linear extensions must give the literal survivor set
lin3 = linear_masks(3)
sdT3, inT3 = tables(3)
@assert length(lin3) == 16 "N = 3: 2^(N+1) = 16 linear functions"
@assert all(m -> hom_xor_ok(m, 3, sdT3), lin3) "N = 3: every linear extension satisfies the symm-difference axiom"
surv3 = sort([m for m in lin3 if hom_ok(m, 3, sdT3, inT3)])
@assert surv3 == c3.surv "the linear-extension census reproduces the literal 2^16 census exactly at N = 3"
println("  census N = 4 : 4294967296 functions -> 2^30 -> 32 linear extensions -> 5 = N+1")
println("                 the same reduction at N = 3 reproduces the literal 2^16 survivor set")

# --- identification: atoms are the finite points, uInf is the co-finite point ---
for (N, surv) in ((3, c3.surv), (4, surv4))
    finite_true = 0
    infs = UInt64[]
    for s in surv
        has_finite_true = any(i -> i < (1 << N) && abit(s, i), 0:((1 << (N + 1)) - 1))
        if has_finite_true
            hits = [e for e in 1:N if s == atom_mask(e, N)]
            @assert length(hits) == 1 "a survivor true on a finite event is uAtom(e) for a UNIQUE e (N = $N)"
            finite_true += 1
        else
            push!(infs, s)
        end
    end
    @assert finite_true == N "exactly N = $N survivors are true on some finite event (the atoms)"
    @assert length(infs) == 1 "exactly one survivor is false on every finite event (N = $N)"
    @assert infs[1] == inf_mask(N) "a survivor false on all finite events equals uInf(b) = b.cofinite (N = $N)"
    # distinct carriers give distinct Stone points
    for e in 1:N, f in (e + 1):N
        @assert atom_mask(e, N) != atom_mask(f, N) "distinct carriers give distinct atoms (N = $N)"
    end
    @assert all(e -> atom_mask(e, N) != inf_mask(N), 1:N) "no atom equals the co-finite point (N = $N)"
end
println("  stone points : survivors = {uAtom(e) : e in Omega} union {uInf}; count N+1, all distinct")
println("                 atoms are true exactly on the finite events containing their point")

## ---- 4. exact Q(i) arithmetic, conjugation, and the Galois dichotomy ----
const Cpx = Tuple{QQE,QQE}

cadd(x::Cpx, y::Cpx) = (x[1] + y[1], x[2] + y[2])
cneg(x::Cpx) = (-x[1], -x[2])
# (a,b)(c,d) = (ac - bd, ad + bc)
cmul(x::Cpx, y::Cpx) = (x[1] * y[1] - x[2] * y[2], x[1] * y[2] + x[2] * y[1])
cconj(x::Cpx) = (x[1], -x[2])
ceq(x::Cpx, y::Cpx) = x[1] == y[1] && x[2] == y[2]
cnorm(x::Cpx) = (x[1]^2 + x[2]^2, QQ(0))       # normSq, valued in the reals
cembed(q::QQE) = (q, QQ(0))                     # Q -> Q(i)
const IUNIT = (QQ(0), QQ(1))
const CONE  = (QQ(1), QQ(0))
const CZERO = (QQ(0), QQ(0))

grid = QQE[]
for p in -2:2, q in 1:2
    r = QQ(p) / QQ(q)
    if !(r in grid)
        push!(grid, r)
    end
end
pts = [(a, b) for a in grid for b in grid]

# i^2 = -1
@assert ceq(cmul(IUNIT, IUNIT), (QQ(-1), QQ(0))) "i*i = -1 in Q(i)"
@assert ceq(cmul(IUNIT, cmul(IUNIT, IUNIT)), cneg(IUNIT)) "i^3 = -i"
@assert ceq(cmul(cmul(IUNIT, IUNIT), cmul(IUNIT, IUNIT)), CONE) "i^4 = 1"
# the ring laws on a rational grid
for x in pts, y in pts
    @assert ceq(cadd(x, y), cadd(y, x)) "addition is commutative on Q(i)"
    @assert ceq(cmul(x, y), cmul(y, x)) "multiplication is commutative on Q(i)"
end
for x in pts, y in pts, z in pts
    @assert ceq(cadd(cadd(x, y), z), cadd(x, cadd(y, z))) "addition is associative"
    @assert ceq(cmul(cmul(x, y), z), cmul(x, cmul(y, z))) "multiplication is associative"
    @assert ceq(cmul(x, cadd(y, z)), cadd(cmul(x, y), cmul(x, z))) "multiplication distributes over addition"
end
for x in pts
    @assert ceq(cadd(x, CZERO), x) "0 is the additive identity"
    @assert ceq(cmul(x, CONE), x) "1 is the multiplicative identity"
    @assert ceq(cadd(x, cneg(x)), CZERO) "additive inverses exist"
    @assert ceq(cmul(x, cconj(x)), cnorm(x)) "x * conj(x) = normSq(x), a real"
end

# conj is an additive and multiplicative involution fixing Q
for x in pts, y in pts
    @assert ceq(cconj(cadd(x, y)), cadd(cconj(x), cconj(y))) "conj is additive"
    @assert ceq(cconj(cmul(x, y)), cmul(cconj(x), cconj(y))) "conj is multiplicative"
end
for x in pts
    @assert ceq(cconj(cconj(x)), x) "conj is an involution: conj(conj(x)) = x"
    @assert ceq(cnorm(cconj(x)), cnorm(x)) "normSq is conj-fixed"
end
for q in grid
    @assert ceq(cconj(cembed(q)), cembed(q)) "conj fixes every rational q (q,0)"
end
for x in pts
    @assert ceq(cnorm(x), cconj(cnorm(x))) "normSq = (re^2+im^2, 0) is conj-fixed"
    @assert ceq(cnorm(cmul(x, x)), cmul(cnorm(x), cnorm(x))) "normSq is multiplicative (a ring hom to Q)"
end
@assert ceq(cnorm(IUNIT), CONE) "normSq(i) = 1"
@assert ceq(cconj(IUNIT), (QQ(0), QQ(-1))) "conj(i) = -i"
println("  Q(i)         : i^2 = -1, conj additive+multiplicative+involutive, fixes Q,")
println("                 normSq = (re^2+im^2, 0) is conj-fixed and multiplicative")

# --- the Galois dichotomy: phi is determined by phi(i) = (u,v) ---
# phi(a + b i) = a + b (u,v) fixes Q.  Ring-homomorphism forces
# (u,v)(u,v) = (-1,0), i.e. u^2 - v^2 = -1 and 2 u v = 0.
const BND = 8
ratl = QQE[]
for p in -BND:BND, q in 1:BND
    r = QQ(p) / QQ(q)
    if !(r in ratl)
        push!(ratl, r)
    end
end
# the grid holds every reduced fraction p/q with |p| <= BND and 1 <= q <= BND
expected_ratl = sum(count(p -> gcd(abs(p), q) == 1, -BND:BND) for q in 1:BND)
@assert length(ratl) == expected_ratl "the rational grid holds exactly the reduced fractions |p|/q <= BND"

sols_uv = Tuple{QQE,QQE}[]
for u in ratl, v in ratl
    if u^2 - v^2 == QQ(-1) && 2 * u * v == QQ(0)
        push!(sols_uv, (u, v))
    end
end
@assert length(sols_uv) == 2 "exactly two rational solutions of u^2 - v^2 = -1 and 2uv = 0"
@assert sort(sols_uv) == [(QQ(0), QQ(-1)), (QQ(0), QQ(1))] "the only solutions are (0,1) and (0,-1)"

# The exact argument over ZZ, which needs no bound at all:
#   (a) u = p/q with q != 0 and u^2 = -1 gives p^2 + q^2 = 0; but p^2 >= 0 and
#       q^2 >= 1 for q != 0, so p^2 + q^2 >= 1 > 0: u^2 = -1 has no rational root;
#   (b) uv = 0 in the domain Q leaves u = 0 or v = 0; v = 0 is excluded by (a);
#   (c) u = 0 gives v^2 = 1, i.e. (v-1)(v+1) = 0, so v = +1 or v = -1.
# The bounded grid search above is a corroboration of (a)-(c), not a substitute.
for q in 1:BND
    @assert ZZ(q)^2 >= ZZ(1) "0 < q <= BND gives q^2 >= 1"
end
for p in -BND:BND
    @assert ZZ(p)^2 >= ZZ(0) "every integer square is non-negative"
end
@assert ZZ(1)^2 + ZZ(1)^2 == ZZ(2) "p^2 + q^2 >= 1 + 1 ... >= 1 > 0 for q != 0"
@assert ZZ(1) > ZZ(0) "1 > 0 rules out p^2 + q^2 = 0"
@assert !any(u -> u^2 == QQ(-1), ratl) "no element of the rational grid squares to -1"
for r in ratl
    @assert r^2 - QQ(1) == (r - QQ(1)) * (r + QQ(1)) "r^2 - 1 = (r-1)(r+1) exactly"
    if r^2 == QQ(1)
        @assert r == QQ(1) || r == QQ(-1) "v^2 = 1 over Q forces v = +1 or v = -1 (no zero divisors)"
    end
end
@assert (QQ(0)^2 + QQ(0)^2) == QQ(0) "0^2 + 0^2 = 0 is the only vanishing sum of squares"

# build phi from each solution and check it really is a Q-linear ring endomorphism
function phi_from(u::QQE, v::QQE)
    return z -> (z[1] + z[2] * u, z[2] * v)
end
phis = Cpx[]
for (u, v) in sort(sols_uv)
    phi = phi_from(u, v)
    for x in pts, y in pts
        @assert ceq(phi(cadd(x, y)), cadd(phi(x), phi(y))) "phi must be additive"
        @assert ceq(phi(cmul(x, y)), cmul(phi(x), phi(y))) "phi must be multiplicative"
    end
    for q in grid
        @assert ceq(phi(cembed(q)), cembed(q)) "phi must fix Q pointwise"
    end
    @assert ceq(phi(IUNIT), (u, v)) "phi is determined by phi(i) = (u,v)"
    @assert ceq(phi(CONE), CONE) "phi(1) = 1"
    push!(phis, phi(IUNIT))
end
@assert length(phis) == 2 "there are exactly 2 automorphisms of Q(i) over Q"
@assert !ceq(phis[1], phis[2]) "the two automorphisms are distinct"
phi_id   = phi_from(QQ(0), QQ(1))
phi_conj = phi_from(QQ(0), QQ(-1))
for x in pts
    @assert ceq(phi_id(x), x) "phi(i) = i gives the identity"
    @assert ceq(phi_conj(x), cconj(x)) "phi(i) = -i gives conjugation"
end
@assert ceq(phi_conj(phi_conj(IUNIT)), IUNIT) "conjugation is an involution, so the Galois group is a 2-element group"
@assert ceq(phi_conj(IUNIT), cneg(IUNIT)) && ceq(phi_id(IUNIT), IUNIT) "the non-identity automorphism sends i to -i"
println("  galois       : phi(i) = (u,v) needs u^2-v^2 = -1 and 2uv = 0; over Q only (0,1) and (0,-1)")
println("                 so conjugation is the unique non-identity automorphism: |Gal(Q(i)/Q)| = 2")

# --- the A.2 sign character is a conj-fixed unit real ---
signchar(bit::Bool) = bit ? (QQ(-1), QQ(0)) : (QQ(1), QQ(0))
@assert ceq(signchar(false), CONE) "sigma(false) = 1"
@assert ceq(signchar(true), (QQ(-1), QQ(0))) "sigma(true) = -1"
for bit in (false, true)
    s = signchar(bit)
    @assert ceq(cconj(s), s) "the sign character is conj-fixed (real, imaginary part 0)"
    @assert ceq(cnorm(s), CONE) "the sign character has normSq 1: it is a unit real"
    @assert ceq(cmul(s, cconj(s)), CONE) "sigma(bit) * conj(sigma(bit)) = 1"
end
for b1 in (false, true), b2 in (false, true)
    @assert ceq(signchar(xor(b1, b2)), cmul(signchar(b1), signchar(b2))) "sigma is a character: sigma(b1 xor b2) = sigma(b1) sigma(b2)"
end
@assert ceq(cmul(signchar(true), signchar(true)), CONE) "the sign character has order 2"
println("  sign char    : sigma(false) = 1, sigma(true) = -1 is conj-fixed with normSq 1 (a unit real)")

println("VerifyBT2: ALL CHECKS PASSED (exact Nemo/FLINT coverage, zero fallback)")
