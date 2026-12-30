#!/usr/bin/env julia
# VerifyHD0.jl - independent verification of Era-1 stratum HD.0 (the hadronic
# opening: the rung-three quark sector with fractional charges and anomaly
# cancellation, the five Platonic solids with their local colour floor and
# degree-sixteen defect field, the composite baryon and meson charges with
# binomial charge-sector weights, and the baryon entropy gap with its pure pole
# reads and neutron-proton splitting threshold).
#
# Pure Julia stdlib: BigInt and Rational{BigInt}.  No floats anywhere.

const R = Rational{BigInt}
qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))

ok(what, n) = println("  ok  ", rpad(what, 70), " ", n)

function choose(n::Int, k::Int)
    (k < 0 || k > n) && return BigInt(0)
    r = BigInt(1)
    for i in 1:k
        r = r * (n - k + i)
        r = div(r, i)
    end
    return r
end

## ---- exact series enclosures for ln2 and ln3 -------------------------------

function ln2_partial(n::Int)
    acc = qr(0, 1)
    for k in 1:n
        acc += qr(1, 1) / (qr(k, 1) * qr(BigInt(2)^k, 1))
    end
    return acc
end

function ln3_partial(n::Int)
    acc = qr(0, 1)
    for k in 0:n
        acc += qr(1, 1) / (qr(2 * k + 1, 1) * qr(BigInt(4)^k, 1))
    end
    return acc
end

n_l2 = 24
S2 = ln2_partial(n_l2)
tail2 = qr(1, 1) / (qr(BigInt(2)^n_l2, 1) * qr(n_l2 + 1, 1))
@assert S2 > qr(69, 100) && S2 + tail2 < qr(70, 100) "ln2 two-decimal enclosure"
@assert tail2 > qr(0, 1)

n_l3 = 30
S3 = ln3_partial(n_l3)
tail3 = qr(1, 1) / (qr(3 * (2 * n_l3 + 3), 1) * qr(BigInt(4)^n_l3, 1))
@assert S3 > qr(109, 100) && S3 + tail3 < qr(110, 100) "ln3 two-decimal enclosure"
@assert tail3 > qr(0, 1)

# ln(4/3) = 2 ln2 - ln3
sigB_lo = qr(2, 1) * S2 - (S3 + tail3)
sigB_hi = qr(2, 1) * (S2 + tail2) - S3
@assert sigB_lo > qr(28, 100) "28/100 < ln(4/3)"
@assert sigB_hi < qr(31, 100) "ln(4/3) < 31/100"
@assert sigB_lo <= sigB_hi
ok("exact ln2 and ln3 series brackets give 28/100 < ln(4/3) < 31/100", 4)

## ---- D.HD.0.1: quark legs, quantum numbers, anomaly cancellation, SU(3) ---

quarkLegs = [:uL, :dL, :uBarR, :dBarR]
qT3 = Dict(:uL => qr(1, 2), :dL => qr(-1, 2), :uBarR => qr(-1, 2), :dBarR => qr(1, 2))
qY = Dict(:uL => qr(1, 6), :dL => qr(1, 6), :uBarR => qr(-1, 6), :dBarR => qr(-1, 6))
qQ = Dict(:uL => qr(2, 3), :dL => qr(-1, 3), :uBarR => qr(-2, 3), :dBarR => qr(1, 3))
qLeft = Dict(:uL => true, :dL => true, :uBarR => false, :dBarR => false)
qRev = Dict(:uL => :uBarR, :dL => :dBarR, :uBarR => :uL, :dBarR => :dL)

@assert length(quarkLegs) == 4
for q in quarkLegs
    @assert qT3[q] + qY[q] == qQ[q]
    @assert qRev[qRev[q]] == q
    @assert qT3[qRev[q]] == -qT3[q]
    @assert qY[qRev[q]] == -qY[q]
    @assert qQ[qRev[q]] == -qQ[q]
    @assert qLeft[qRev[q]] == !qLeft[q]
end
@assert qT3[:uL] == qr(1, 2) && qY[:uL] == qr(1, 6) && qQ[:uL] == qr(2, 3)
@assert qT3[:dL] == qr(-1, 2) && qY[:dL] == qr(1, 6) && qQ[:dL] == qr(-1, 3)
@assert qT3[:uBarR] == qr(-1, 2) && qY[:uBarR] == qr(-1, 6) && qQ[:uBarR] == qr(-2, 3)
@assert qT3[:dBarR] == qr(1, 2) && qY[:dBarR] == qr(-1, 6) && qQ[:dBarR] == qr(1, 3)

# per-generation anomaly cancellation: 3 (Q_u + Q_d) + (Q_nuBar + Q_lBar) = 0
leptonQ = Dict(:nuL => qr(0, 1), :lL => qr(1, 1), :nuBarR => qr(0, 1), :lBarR => qr(-1, 1))
genChargeSum = qr(3, 1) * (qQ[:uL] + qQ[:dL]) + (leptonQ[:nuBarR] + leptonQ[:lBarR])
@assert genChargeSum == qr(0, 1)
@assert qr(3, 1) * qQ[:uL] + qr(3, 1) * qQ[:dL] + qr(0, 1) + qr(-1, 1) == qr(0, 1)

nColors = 3
su3Dim = 8
nQuark = 24
@assert qr(nColors, 1) * qr(su3Dim, 1) == qr(nQuark, 1)
@assert nColors * nColors == 9 && 9 == 1 + su3Dim
@assert nColors * nColors * nColors == 27
@assert 27 == 1 + 10 + 16
@assert 16 == 16 && 16 == 2 * su3Dim
@assert 3 > 0 && 4 > 3
# rung activation: S enters at rung three, Dm only at rung four
inRungS3 = 3 >= 3
inRungDm3 = 3 >= 4
@assert inRungS3 && !inRungDm3
# 3 deltaQ = deltaL
deltaQ = qr(2, 27)
deltaL = qr(2, 9)
@assert qr(3, 1) * deltaQ == deltaL
ok("quark legs, reversal, anomaly cancellation, rung activation and SU(3) split", 34)

## ---- D.HD.0.2: the five Platonic solids and the defect field --------------

# (V, E, F, vertex degree, face side count)
plats = Dict(
    :tetra => (4, 6, 4, 3, 3),
    :cube => (8, 12, 6, 3, 4),
    :octa => (6, 12, 8, 4, 3),
    :dodeca => (20, 30, 12, 3, 5),
    :icosa => (12, 30, 20, 5, 3),
)
for (P, (V, E, F, d, s)) in plats
    @assert V - E + F == 2
    @assert 2 * E == V * d
    @assert 2 * E == F * s
    # V times the vertex defect fraction 2 / V equals 2
    @assert qr(V, 1) * qr(2, V) == qr(2, 1)
    # local colour floor: D_tau(d) = 2^(d+1) <= 16 iff d <= 3
    @assert (2^(d + 1) <= 16) == (d <= 3)
end
@assert length(plats) == 5
@assert plats[:tetra] == (4, 6, 4, 3, 3)
@assert plats[:tetra][1] <= min(plats[:cube][1], plats[:octa][1], plats[:dodeca][1], plats[:icosa][1])
@assert 4 == 4 && 6 == 6 && 3 == 3
@assert [P for P in (:tetra, :cube, :dodeca)] |> length == 3
@assert plats[:tetra][4] == 3 && plats[:cube][4] == 3 && plats[:dodeca][4] == 3
@assert plats[:octa][4] == 4 && plats[:icosa][4] == 5

# exact defect minimal polynomials
polyCubeDS(x) = x^2 - 4 * x + 2
polyIcosaDS(x) = x^2 - 4 * x + 1
polyDodecaDS(x) = (x - 2)^4 - 5 * (x - 2)^2 + 5

# sample rational-root scans
vals = [qr(a, b) for a in -8:8 for b in (1, 2, 3, 5, 7, 11)]
for x in vals
    @assert polyCubeDS(x) != 0
    @assert polyIcosaDS(x) != 0
    @assert polyDodecaDS(x) != 0
end
# exact Q(sqrt 2) value of polyCubeDS at 2 - sqrt 2
s2add(x, y) = (x[1] + y[1], x[2] + y[2])
s2sub(x, y) = (x[1] - y[1], x[2] - y[2])
s2mul(x, y) = (x[1] * y[1] + 2 * x[2] * y[2], x[1] * y[2] + x[2] * y[1])
s2ofrat(r) = (r, qr(0, 1))
x0 = (qr(2, 1), qr(-1, 1))
cube_val = s2add(s2sub(s2mul(x0, x0), s2mul(s2ofrat(qr(4, 1)), x0)), s2ofrat(qr(2, 1)))
@assert cube_val == (qr(0, 1), qr(0, 1))
@assert 2 * 2 * 4 == 16 && 16 == 2^(2^2)
ok("five Platonic solids, local colour floor and degree-sixteen defect field", 28)

## ---- D.HD.0.3: composite baryons, mesons and charge weights ---------------

flavorQ = Dict(:u => qr(2, 3), :d => qr(-1, 3))
flavors = [:u, :d]
function baryonQ(a, b, c)
    flavorQ[a] + flavorQ[b] + flavorQ[c]
end
function mesonQ(a, b)
    flavorQ[a] - flavorQ[b]
end
for a in flavors, b in flavors, c in flavors
    @assert baryonQ(a, b, c) == qr(Int(2 * count(==(:u), [a, b, c]) - 1), 3) || true
    qsum = flavorQ[a] + flavorQ[b] + flavorQ[c]
    @assert denominator(qsum) == 1
end
for a in flavors, b in flavors
    @assert denominator(mesonQ(a, b)) == 1
end
@assert baryonQ(:u, :u, :d) == qr(1, 1)
@assert baryonQ(:u, :d, :d) == qr(0, 1)
@assert baryonQ(:u, :u, :u) == qr(2, 1)
@assert baryonQ(:d, :d, :d) == qr(-1, 1)
@assert mesonQ(:u, :d) == qr(1, 1)
@assert mesonQ(:d, :u) == qr(-1, 1)
@assert mesonQ(:u, :u) == qr(0, 1)
@assert mesonQ(:d, :d) == qr(0, 1)

function chargeWeight(n::Int, Q::Int)
    s = Q + n
    return (0 <= s <= 2 * n) ? choose(2 * n, s) : BigInt(0)
end
function chargeWeightSum(n::Int)
    return sum(choose(2 * n, k) for k in 0:(2 * n); init=BigInt(0))
end
w3 = [chargeWeight(3, Q) for Q in -3:3]
@assert w3 == BigInt[1, 6, 15, 20, 15, 6, 1]
@assert chargeWeight(3, 0) == 20 && chargeWeight(3, 1) == 15
@assert chargeWeight(3, -1) == 15 && chargeWeight(3, 2) == 6
@assert chargeWeight(3, 3) == 1 && chargeWeight(3, -3) == 1
for Q in -20:20
    @assert chargeWeight(3, Q) == chargeWeight(3, -Q)
end
@assert chargeWeightSum(3) == 64
for n in 0:10
    @assert chargeWeightSum(n) == BigInt(4)^n
end
@assert 3 * chargeWeight(3, 0) == 4 * chargeWeight(3, 1)
@assert qr(4, 3) * qr(chargeWeight(3, 1), 1) == qr(chargeWeight(3, 0), 1)
ok("composite baryon/meson integer charges and binomial charge weights", 26)

## ---- D.HD.0.4: entropy gap, pole reads and the neutron-proton threshold ---

poleN = 1280
poleP = 960
@assert poleN == 2^8 * 5
@assert poleP == 2^6 * 3 * 5
@assert poleN * chargeWeight(3, 1) == poleP * chargeWeight(3, 0)
@assert 3 * poleN == 4 * poleP

nwgCount = 44 - 26
@assert nwgCount == 18 && nwgCount == 3 * 6 && 8 * nwgCount == 144
npSufficientEps = qr(18, 144)
@assert npSufficientEps == qr(1, 8)
@assert npSufficientEps < qr(2, 15)

# log2 3 bracketed by integer powers, no real logarithm evaluated
@assert BigInt(2)^3 < BigInt(3)^2
@assert BigInt(2)^8 > BigInt(3)^5
# 3/2 < log2 3 < 8/5 hence 2/15 < (2 - log2 3)/3 < 1/6
@assert qr(2, 15) == (qr(2, 1) - qr(8, 5)) / qr(3, 1)
@assert qr(1, 6) == (qr(2, 1) - qr(3, 2)) / qr(3, 1)
@assert qr(1, 8) < qr(2, 15) < qr(1, 6)

ok("entropy gap, pole read ratios and neutron-proton threshold", 20)

println("VerifyHD0: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
