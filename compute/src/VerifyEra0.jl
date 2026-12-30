#!/usr/bin/env julia
# VerifyEra0.jl — independent exact verification of the Bitic era counts and
# finite groups, using Nemo / AbstractAlgebra (pure Julia + FLINT).
#
# No GAP, no /dev/ptmx, no pty spawn: every check below is exact integer or
# GF(2) linear algebra run through Nemo's FLINT backend. Full coverage.
#
# Exit non-zero on any failed check.

using Nemo
import AbstractAlgebra    # same FLINT backend; only used for its API surface

const ZZ = Nemo.ZZ

println("VerifyEra0: exact Bitic counts & finite groups (Nemo/FLINT)")
println("  backend      : Nemo (FLINT) via GAP-free pure Julia algebra")
println("  arithmetic   : exact (ZZ, GF(2)); no floating point, no GAP")

## ---- 1. Bitic capacity counts (exact ZZ arithmetic) ----
C_q = ZZ(2)^(ZZ(2)^2)
@assert C_q == 16 "C_q = 2^(2^2) must equal 16"

D_tau(n::Int) = ZZ(2)^(n + 1)
for n in 1:3
    @assert D_tau(n) <= 16 "D_tau($n) must fit 16"
    @assert 16 - D_tau(n) >= 0 "complement inside 16 must exist"
end
@assert D_tau(4) == 16 + 16 "D_tau(4) = 16 + 16 (additive overflow)"
println("  counts       : C_q = 16 | D_tau(1..3) <= 16 | D_tau(4) = 16 + 16")

## ---- 2. degree census S_Xi n = sum_{k=1..n} (k+1) 2^k = n 2^(n+1) ----
function S_Xi(n::Int)
    acc = ZZ(0)
    for k in 1:n
        acc += ZZ(k + 1) * ZZ(2)^k
    end
    acc
end
for n in 0:40
    @assert S_Xi(n) == ZZ(n) * ZZ(2)^(n + 1) "census closed form fails at n = $n"
end
@assert S_Xi(1) == 4 && S_Xi(2) == 16 && S_Xi(3) == 48 "census base values"
println("  census       : S_Xi(1)=4, S_Xi(2)=16, S_Xi(3)=48 | closed form exact for n = 0..40")

## ---- 3. pair channel: the 16 Boolean functions as the F_2-vector space F_2^4 ----
F = Nemo.GF(2)
V = Nemo.matrix_space(F, 1, 4)              # row space of dimension 4
vecs = [Nemo.matrix(F, 1, 4, [ZZ((m >> i) & 1) for i in 0:3]) for m in 0:15]
@assert length(vecs) == 16 "the pair channel carries 16 elements"
@assert length(unique([Nemo.Array(collect(v)) for v in vecs])) == 16 "the 16 vectors are distinct"
zero = Nemo.matrix(F, 1, 4, [ZZ(0) for _ in 1:4])
@assert all(v + zero == v for v in vecs) "identity"
@assert all(u + v in vecs for u in vecs for v in vecs) "closure"
@assert all((u + v) + w == u + (v + w) for u in vecs for v in vecs for w in vecs) "associativity"
@assert all(u + v == v + u for u in vecs for v in vecs) "commutativity"
@assert all(any(u + v == zero for v in vecs) for u in vecs) "inverses (self-inverse: v + v = 0)"
@assert all(v + v == zero for v in vecs) "every element is its own inverse (Z_2)"
println("  channel      : |(B x B) -> B| = 16 distinct channels; (Z/2)^4 group laws exact over GF(2)")

## ---- 4. permutation group S_4 as 4x4 permutation matrices over GF(2) ----
perms = [p for p in Iterators.product(1:4, 1:4, 1:4, 1:4) if length(unique(collect(p))) == 4]
@assert length(perms) == 24 "|S4| = 24"
perm_matrix(p) = Nemo.matrix(F, 4, 4, [ZZ(p[j] == i ? 1 : 0) for i in 1:4 for j in 1:4])
mats = [perm_matrix(p) for p in perms]
@assert length(unique([Nemo.Array(collect(m)) for m in mats])) == 24 "the 24 permutations are distinct"
I4 = Nemo.identity_matrix(F, 4)
@assert all(any(m * n == I4 for n in mats) for m in mats) "every permutation matrix is invertible inside S4"
@assert all(any(m * n == I4 && n * m == I4 for n in mats) for m in mats) "two-sided inverses"
@assert all(m * n in mats for m in mats for n in mats) "closure"
@assert length(unique([Nemo.Array(collect(m * n)) for m in mats for n in mats])) <= 24 "products stay in the group"
t = perm_matrix([2, 1, 3, 4])
c = perm_matrix([2, 3, 4, 1])
@assert t * c != c * t "S4 is non-abelian (transposition vs 4-cycle)"

## ---- 5. factorial cross-check of the group orders (exact) ----
@assert factorial(ZZ(4)) == 24 "4! = 24"
@assert ZZ(2)^4 == 16 "2^4 = 16"
println("  groups       : |S4| = 24 (permutation matrices over GF(2)), non-abelian; (Z/2)^4 order 16")

println("VerifyEra0: ALL CHECKS PASSED (exact Nemo/FLINT coverage, zero fallback)")
