#!/usr/bin/env julia
# VerifyQB1.jl - independent verification of Era-0 stratum QB.1 (the metric tier:
# the edge field, the emergent Lorentzian metric, the Poisson tick dilation, the
# projection band, the action calibration, chains and holonomy, the carrier
# ladder and the register closure, rung saturation and the reflection group).
#
# Mirrors the definitions of Qubiticks/Era0/Strata1_Qubitic/QB1_Metric_Spec.lean and
# recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for every share, and
# Complex{Rational{BigInt}} for the Gaussian shares.  No floats anywhere, so the
# verdict cannot move with the machine.
#
# The two transcendental constants are enclosed, never evaluated: ln 3 by its
# Machin-free series sum 1/((2k+1) 4^k) with the exact tail bound 4^-n/(3(2n+3)),
# and pi by Machin's formula 16 atan(1/5) - 4 atan(1/239) with the alternating
# arctan remainder.  The non-closure brackets are then decided between the two
# enclosures, which is what the Lean tier does with the cuts of BT.3a.

using LinearAlgebra

const R = Rational{BigInt}
const G = Complex{R}

qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
zg(a::Integer, b::Integer) = Complex{R}(qr(a, b), qr(0, 1))

ok(n, what) = println("  ok  ", rpad(what, 62), " ", n)

## ---- 1. enclosures for ln 3 and pi -----------------------------------------

function ln3_partial(n::Int)
    acc = qr(0, 1)
    for k in 0:n
        acc += qr(1, 1) / (qr(2k + 1, 1) * qr(BigInt(4)^k, 1))
    end
    acc
end

function atan_inv(d::Int, n::Int)
    acc = qr(0, 1)
    for k in 0:n
        term = qr(1, 1) / (qr(2k + 1, 1) * qr(BigInt(d)^(2k + 1), 1))
        acc += (k % 2 == 0) ? term : -term
    end
    (acc, qr(1, 1) / (qr(2n + 3, 1) * qr(BigInt(d)^(2n + 3), 1)))
end

n3 = 40
ln3_lo = ln3_partial(n3)
ln3_hi = ln3_lo + qr(1, 1) / (qr(3 * (2n3 + 3), 1) * qr(BigInt(4)^n3, 1))
@assert ln3_lo < ln3_hi "the ln3 enclosure is an interval"
(a5, r5) = atan_inv(5, 70)
(a239, r239) = atan_inv(239, 30)
pi_lo = qr(16, 1) * (a5 - r5) - qr(4, 1) * (a239 + r239)
pi_hi = qr(16, 1) * (a5 + r5) - qr(4, 1) * (a239 - r239)
@assert pi_lo < pi_hi "the pi enclosure is an interval"
ok("$ln3_lo < ln3 < $ln3_hi" |> (s -> "ln3 enclosed by its series"), "ln3 enclosure")
ok("pi enclosed by Machin", "pi enclosure")

## ---- 2. the action calibration and the finite-order brackets ---------------

@assert ln3_lo > qr(1, 1) && pi_lo > qr(3, 1) "both constants are positive"
h_lo = 2 * ln3_lo
h_hi = 2 * ln3_hi
@assert h_lo > qr(218, 100) "218/100 < 2 ln3"
@assert h_hi < qr(220, 100) "2 ln3 < 220/100"
ok("218/100 < h_Q = 2 ln3 < 220/100", "action bracket")

# ln3/(2 pi) between the two enclosures
ratio_lo = ln3_lo / (2 * pi_hi)
ratio_hi = ln3_hi / (2 * pi_lo)
@assert ratio_lo > qr(1, 6) "1/6 < ln3/(2 pi)"
@assert ratio_hi < qr(1, 5) "ln3/(2 pi) < 1/5"
ok("1/6 < ln3/(2 pi) < 1/5", "non-closure bracket, coarse")
@assert ratio_lo > qr(17, 100) "17/100 < ln3/(2 pi)"
@assert ratio_hi < qr(18, 100) "ln3/(2 pi) < 18/100"
ok("17/100 < ln3/(2 pi) < 18/100", "non-closure bracket, fine")
@assert ratio_lo > 0 "the ratio is positive"
ok("the ratio is strictly inside the two brackets, so every period q <= 5 fails",
   "finite-order non-closure witness")

## ---- 3. the conformal factor, three regimes --------------------------------

omega2(e) = 1 - 4e
@assert omega2(qr(0, 1)) == 1 "the bare real pole carries the unit factor"
@assert omega2(qr(1, 1) // 8) > 0 "sub-critical keeps the factor positive"
@assert omega2(qr(1, 4)) == 0 "the quarter is the virtual pole"
@assert omega2(qr(1, 2)) < 0 "super-critical flips the sign"
for e in (qr(0, 1), qr(1, 16), qr(249, 1000))
    @assert omega2(e) > 0 "sub-critical positive at $e"
end
for e in (qr(251, 1000), qr(1, 3), qr(1, 2))
    @assert omega2(e) < 0 "super-critical negative at $e"
end
ok("three regimes at 0, 1/4 and 1/2 and on a sample either side", "regimes")

## ---- 4. the projection band ------------------------------------------------

band(e0, d) = omega2(e0) - omega2(e0 + d)
for (e0, d) in ((qr(0, 1), qr(1, 1) // 4), (qr(1, 8), qr(1, 5)), (qr(1, 2), qr(1, 7)))
    @assert band(e0, d) == 4d "the band is four times the interval"
    d > 0 && @assert band(e0, d) > 0 "a positive interval opens a positive band"
end
ok("band = 4 delta on three samples, positive for positive delta", "projection band")

## ---- 5. the edge field, the action field and the tick rate -----------------

# edgeEps of an edge hosting the excitations listed, on a bare table
epsval(r, f) = (r == 1) ? qr(1, 25) : qr(0, 1)
edgeEps(host) = sum((epsval(r, f) for (r, f) in host); init = qr(0, 1))
h0 = qr(1, 1)
lam0 = qr(3, 2)
@assert edgeEps([]) == 0 "an empty edge carries no density"
@assert edgeEps([(1, 0)]) == qr(1, 25) "one excitation contributes its charge"
@assert edgeEps([(1, 0), (1, 2)]) == qr(2, 25) "the density is additive"
@assert omega2(edgeEps([])) * h0 == h0 "the empty edge carries the bare field"
@assert omega2(edgeEps([])) * lam0 == lam0 "the empty edge carries the bare rate"
@assert omega2(edgeEps([(1, 0)])) * h0 < h0 "one excitation dilates the field down"
@assert omega2(edgeEps([(1, 0)])) * lam0 < lam0 "one excitation dilates the rate down"
@assert omega2(edgeEps([(1, 0), (1, 2)])) < omega2(edgeEps([(1, 0)])) "more mass, more contraction"
# finitely many copies cross the quarter threshold
c = qr(1, 25)
n_cross = 0
while n_cross * c <= qr(1, 4)
    global n_cross += 1
end
@assert n_cross * c > qr(1, 4) "finitely many copies pass a quarter of epsilon"
ok("empty/bare, one excitation, additivity, strict dilation, crossing n=$n_cross", "density")

## ---- 6. the emergent signature --------------------------------------------

diag(e, mu) = omega2(e) * (mu == 0 ? qr(-1, 1) : qr(1, 1))
partial_interval(e, dx) = sum(diag(e, mu) * dx[mu + 1]^2 for mu in 0:3)
flat_interval(dx) = sum((mu == 0 ? qr(-1, 1) : qr(1, 1)) * dx[mu + 1]^2 for mu in 0:3)
for e in (qr(0, 1), qr(1, 8), qr(6, 25))
    @assert diag(e, 0) < 0 "the time direction is negative"
    @assert all(diag(e, mu) > 0 for mu in 1:3) "the space directions are positive"
    dx = (qr(1, 1), qr(1, 2), qr(1, 3), qr(1, 5))
    @assert partial_interval(e, dx) == omega2(e) * flat_interval(dx) "the interval scales by the factor"
end
ok("one negative and three positive diagonal entries, interval scales", "signature")

## ---- 7. the pole charge, the circle and the crossing ----------------------

poleEps(x) = (1 - x) / 4
@assert poleEps(qr(1, 1)) == 0 "the aligned pole is the zero charge"
@assert poleEps(qr(-1, 1)) == qr(1, 2) "the anti-aligned pole is a half"
for x in (qr(1, 1), qr(3, 5), qr(0, 1), qr(-1, 1), qr(-7, 25))
    @assert omega2(poleEps(x)) == x "the pole charge inverts the factor"
end
ok("pole charge inverts the conformal factor on five samples", "pole identity")

circle(z) = real(z)^2 + imag(z)^2
za = Complex{R}(qr(3, 5), qr(4, 5))
@assert circle(za) == 1 "the witness lies on the unit circle"
@assert real(za) > 0 && imag(za) > 0 "it sits in the left-handed matter quadrant"
z2 = za * za
@assert real(z2) == qr(-7, 25) && imag(z2) == qr(24, 25) "its square is the stated share"
@assert real(z2) < 0 && imag(z2) > 0 "the square sits in the left-handed antimatter quadrant"
@assert circle(z2) == 1 "the square stays on the circle"
for a in (0:12)
    for b in (0:12)
        z = Complex{R}(qr(a, 13), qr(b, 13))
        circle(z) == 1 || continue
        @assert circle(z * z) == 1 "the circle is closed under the product"
    end
end
ok("circle closed under products, (3/5,4/5)^2 = (-7/25,24/25) crosses the pole", "circle")

## ---- 8. the reflection group ---------------------------------------------

reflLR(z) = Complex{R}(-real(z), imag(z))
reflUD(z) = Complex{R}(real(z), -imag(z))
reflCPT(z) = Complex{R}(-real(z), -imag(z))
for z in (za, z2, Complex{R}(qr(0, 1), qr(1, 1)))
    @assert reflLR(reflLR(z)) == z "the left-right reflection is an involution"
    @assert reflUD(reflUD(z)) == z "the up-down reflection is an involution"
    @assert reflCPT(reflCPT(z)) == z "the charge reflection is an involution"
    @assert reflLR(reflUD(z)) == reflUD(reflLR(z)) "the two commute"
    @assert reflLR(reflCPT(z)) == reflCPT(reflLR(z)) "the two commute"
    @assert poleEps(real(z)) + poleEps(real(reflLR(z))) == qr(1, 2) "the charges complement to a half"
    @assert poleEps(real(z)) + poleEps(real(reflCPT(z))) == qr(1, 2) "the charges complement to a half"
    @assert circle(reflLR(z)) == circle(z) "the reflection preserves the circle"
    @assert circle(reflCPT(z)) == circle(z) "the reflection preserves the circle"
end
za_antimatter = Complex{R}(qr(-3, 5), qr(4, 5))
@assert real(za_antimatter) < 0 && imag(za_antimatter) > 0 "the mirrored witness is antimatter, left-handed"
@assert real(reflLR(za_antimatter)) > 0 && imag(reflLR(za_antimatter)) > 0 "it reflects into left-handed matter"
@assert real(reflCPT(za_antimatter)) > 0 && imag(reflCPT(za_antimatter)) < 0 "the charge reflection flips the hand"
# a right-handed antimatter share reflects into left-handed matter under the charge map
za_antimatter_r = Complex{R}(qr(-3, 5), qr(-4, 5))
@assert real(za_antimatter_r) < 0 && imag(za_antimatter_r) < 0 "right-handed antimatter"
@assert real(reflCPT(za_antimatter_r)) > 0 && imag(reflCPT(za_antimatter_r)) > 0 "and it lands in left-handed matter"
for z in (za, z2, za_antimatter_r)
    @assert reflCPT(z) == reflUD(reflLR(z)) "reflCPT is the composite of the two others"
    @assert reflCPT(z) == -z "and it is the negation"
end
ok("V_4 laws, charge complement to a half, both antimatter quadrants map to matter", "reflections")

## ---- 9. the carrier ladder and the register closure ----------------------

C_q = 2^(2^2)
dim_antisym = 6
dim_pair = C_q
dim_vac = dim_pair + 1
dim_col = dim_vac + 8
dim_carrier = dim_col + 1
@assert dim_pair == 10 + dim_antisym "the pair block is ten plus the antisymmetric block"
@assert dim_carrier == 26 "the carrier is twenty-six"
n_major = 6; n_lept = 12; n_quark = 24; n_dminus = 1; n_vac = 1
n_reg = n_major + n_lept + n_quark + n_dminus + n_vac
E_int = 6
n_crystal = 8 * (n_reg - dim_carrier)
n_close = 82 + n_reg
@assert n_reg == 44 "the register is forty-four"
@assert n_reg - dim_carrier == 3 * E_int "the excess is three internal ranks"
@assert n_crystal == 144 "the crystal count is a hundred forty-four"
@assert n_close == 126 "the closure count is a hundred twenty-six"
ladder = collect(18:26)
@assert last(ladder) == dim_carrier "the ladder closes on the carrier"
@assert length(ladder) == 9 && all(ladder[i] < ladder[i + 1] for i in 1:8) "the ladder is nine strictly rising interfaces"
@assert ladder[8] == dim_col "the eighth interface lands on the colour extension"
# the Bloch sphere: the pole is the only triple whose first square is one with the others zero
for (a, b) in ((qr(3, 5), qr(4, 5)), (qr(1, 1), qr(0, 1)), (qr(0, 1), qr(-1, 1)))
    @assert (a * a + b * b) == 1 || (a == qr(1, 1) && b == qr(0, 1)) "unit pairs"
end
@assert qr(1, 1)^2 + qr(0, 1)^2 == 1 "the north pole lies on the sphere"
@assert !(qr(1, 1)^2 + qr(1, 1)^2 == 1) "the off-axis triple does not"
ok("26, 44, 18 = 3*6, 144, 126 and the monotone nine-interface ladder", "ladder and register")

## ---- 10. rung saturation -------------------------------------------------

D_tau(n) = 2^(n + 1)
level_info(n) = (n + 1) * 2^n
cum = Int[0]
for n in 1:8
    push!(cum, cum[end] + level_info(n))
end
for n in 1:8
    @assert cum[n + 1] == n * D_tau(n) "the cumulative information saturates the rung dimension at $n"
end
@assert (cum[2], cum[3], cum[4], cum[5]) == (4, 16, 48, 128) "the four saturated values"
@assert cum[4] ÷ 3 == C_q "the third level carries one capacity per channel"
for n in 4:12
    @assert C_q < D_tau(n) "every rung from the fourth exceeds the capacity"
end
ok("cum 1..4 = 4,16,48,128, chan 3 = 16, C_q < D_tau from n = 4", "saturation")

## ---- 11. the non-abelian plaquette ---------------------------------------

s0 = Complex{R}[zg(1, 1) zg(0, 1); zg(0, 1) zg(1, 1)]
s1 = Complex{R}[zg(0, 1) zg(1, 1); zg(1, 1) zg(0, 1)]
s2 = Complex{R}[zg(0, 1) Complex{R}(qr(0, 1), qr(-1, 1)); Complex{R}(qr(0, 1), qr(1, 1)) zg(0, 1)]
s3 = Complex{R}[zg(1, 1) zg(0, 1); zg(0, 1) zg(-1, 1)]
kron(A, B) = [A[(i - 1) ÷ 2 + 1, (j - 1) ÷ 2 + 1] * B[(i - 1) % 2 + 1, (j - 1) % 2 + 1]
              for i in 1:4, j in 1:4]
Uc = (1 // 2) * (s0 - im * (s1 + s2 + s3))
Uc2 = kron(Uc, Uc)
P01 = kron(s0, s1)
dag(A) = adjoint(A)
I4 = Matrix{Complex{R}}(I, 4, 4)
unitary(A) = A' * A == I4 && A * A' == I4
plaquette(U1, U2, U3, U4) = U1 * U2 * dag(U3) * dag(U4)
@assert unitary(Uc2) "the tensor square of the cyclic unitary is unitary"
@assert unitary(P01) "the pair direction is unitary"
@assert plaquette(Uc2, P01, Uc2, P01) != I4 "the plaquette does not vanish: the curvature is non-abelian"
@assert plaquette(I4, I4, I4, I4) == I4 "the flat plaquette is the identity"
@assert Uc2 * Uc2 * Uc2 == I4 "the tensor square cubes to the identity"
@assert Uc * Uc * Uc == -I(2) "the cyclic unitary cubes to minus the identity"
@assert Uc^6 == I(2) "and has order six"
ok("U_c^3 = -1, (U_c kron U_c)^3 = 1, plaquette != 1", "plaquette")

## ---- 12. holonomy and gauge invariance ----------------------------------

holonomy(chain) = reduce(*, chain; init = I4)
@assert holonomy([]) == I4 "the empty chain is the identity"
@assert holonomy(vcat([Uc2], [P01])) == Uc2 * P01 "the holonomy is the ordered product"
g1 = [Uc2, P01]; g2 = [P01, Uc2]
@assert holonomy(vcat(g1, g2)) == holonomy(g1) * holonomy(g2) "the holonomy is multiplicative"
@assert holonomy([Uc2, dag(Uc2)]) == I4 "a link followed by its conjugate closes"
gauge(Vu, Vv, U) = Vu * U * dag(Vv)
@assert tr(gauge(Uc2, Uc2, P01)) == tr(P01) "the one-link Wilson loop is gauge invariant"
w2(V0, V1) = tr(gauge(V0, V1, P01) * gauge(V1, V0, Uc2))
@assert w2(Uc2, Uc2) == tr(P01 * Uc2) "the two-link Wilson loop is gauge invariant"
ok("empty, multiplicative, backtrack = 1, Wilson loops gauge invariant", "holonomy")

println()
println("VerifyQB1: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
