#!/usr/bin/env julia
# VerifyLP0.jl - independent verification of Era-1 stratum LP.0 (the leptonic
# radar draft: observation bits, the two-leg radar resolvent, the causal
# round-trip order, the exact four-point cyclotomic transform over the Gaussian
# shares, the three read classes and the lepton spacetime polygon floor).
#
# Mirrors the definitions of Qubiticks/Era1/Strata3_Leptonic/LP0_Radar_Spec.lean
# and recomputes every claim from scratch.  Nothing here reads the Lean sources.
#
# Arithmetic.  Pure Julia stdlib: BigInt and Rational{BigInt} for every share and
# Complex{Rational{BigInt}} for the Gaussian shares.  No floats anywhere.

const R = Rational{BigInt}
qr(a::Integer, b::Integer) = R(BigInt(a), BigInt(b))
const qzero = qr(0, 1); const qone = qr(1, 1); const qtwo = qr(2, 1)
const qhalf = qr(1, 2); const qfour = qr(4, 1)
const gzero = Complex{R}(qzero, qzero)
const gone  = Complex{R}(qone, qzero)
const gone_i = Complex{R}(qzero, qone)

natsub(a::Int, b::Int) = a >= b ? a - b : 0
ok(what, n) = println("  ok  ", rpad(what, 68), " ", n)

## ---- D.LP.0.1 / T.LP.0.1: information cap and region masks ----------------

infoBudget(dh, dtau) = min(dh, 4 * dtau)
hiddenBits(eTot, eVis) = eTot - eVis
singleVertexHidden(deg) = deg - 1
chargeSteps() = 2
spinSteps(dh) = dh - 2
regionMaskDim(hasEM, hasS) = 9 + (hasEM ? 1 : 0) + (hasS ? 8 : 0)
boundaryAlgExcess(N) = N * N - N
validRegionDim(d) = d == 9 || d == 10 || d == 17 || d == 18
colorlessMaskDim(hasEM) = regionMaskDim(hasEM, false)

for dh in 0:60, dtau in 0:30
    b = infoBudget(dh, dtau)
    @assert b == min(dh, 4 * dtau)
    @assert b <= dh && b <= 4 * dtau "information cap at dh = $(dh), dtau = $(dtau)"
end
for eVis in 0:30, eTot in eVis:30
    @assert hiddenBits(eTot, eVis) + eVis == eTot
end
for deg in 2:30
    @assert 0 < singleVertexHidden(deg)
end
for dh in 2:60
    @assert chargeSteps() + spinSteps(dh) == dh
end
for N in 1:50
    @assert boundaryAlgExcess(N) + N == N * N
end
for hasEM in (false, true), hasS in (false, true)
    d = regionMaskDim(hasEM, hasS)
    @assert validRegionDim(d) && d <= 18 "region mask dimension at $(hasEM), $(hasS)"
end
@assert regionMaskDim(true, true) == 18
@assert regionMaskDim(false, false) == 9
@assert regionMaskDim(true, false) == 10
@assert regionMaskDim(false, true) == 17
@assert [regionMaskDim(a, s) for a in (false, true), s in (false, true)] == [9 17; 10 18]
for hasEM in (false, true)
    @assert colorlessMaskDim(hasEM) == 9 || colorlessMaskDim(hasEM) == 10
end
ok("information cap, hidden bits, charge-spin split and region masks", 26)

## ---- D.LP.0.2 / T.LP.0.2: the two-leg radar resolvent and windows --------

radarLegPlus(ell, invMinus) = ell * invMinus
radarLegMinus(ell, invPlus) = ell * invPlus
radarRoundTrip(ell, invMinus, invPlus) =
    radarLegPlus(ell, invMinus) + radarLegMinus(ell, invPlus)
radarLapseRead(ell, invMinus, invPlus) = qhalf * radarRoundTrip(ell, invMinus, invPlus)
radarShiftRead(ell, invMinus, invPlus) =
    qhalf * (radarLegPlus(ell, invMinus) - radarLegMinus(ell, invPlus))
minRadarWindow(k) = 2 * k

radar_samples = [
    (qr(3, 1), qr(5, 1), qr(1, 1)),
    (qr(3, 4), qr(7, 3), qr(-2, 5)),
    (qr(-5, 6), qr(11, 4), qr(3, 7)),
    (qr(1, 9), qr(-8, 5), qr(2, 3)),
    (qr(2, 1), qr(5, 1), qr(0, 1)),
    (qr(0, 1), qr(5, 1), qr(1, 1)),
]
for (ell, om, s) in radar_samples
    om != s && om != -s || error("sample has a singular leg")
    invMinus = inv(om - s)
    invPlus = inv(om + s)
    # the explicit inverse hypotheses
    @assert (om - s) * invMinus == qone && (om + s) * invPlus == qone
    d = om * om - s * s
    rt = radarRoundTrip(ell, invMinus, invPlus)
    lr = radarLapseRead(ell, invMinus, invPlus)
    sr = radarShiftRead(ell, invMinus, invPlus)
    @assert d * rt == qtwo * ell * om "round-trip resolvent identity"
    @assert d * lr == ell * om "lapse resolvent identity"
    @assert d * sr == ell * s "shift resolvent identity"
    if ell > 0
        @assert (sr == qzero) == (s == qzero) "shift vanishing criterion"
    end
end
# the exact sample from the witness: (ell, om, s) = (3, 5, 1)
@assert radarLegPlus(qr(3, 1), qr(1, 4)) == qr(3, 4)
@assert radarLegMinus(qr(3, 1), qr(1, 6)) == qhalf
@assert radarRoundTrip(qr(3, 1), qr(1, 4), qr(1, 6)) == qr(5, 4)
@assert radarLapseRead(qr(3, 1), qr(1, 4), qr(1, 6)) == qr(5, 8)
@assert radarShiftRead(qr(3, 1), qr(1, 4), qr(1, 6)) == qr(1, 8)
for k in 0:20
    @assert minRadarWindow(k) == 2 * k
    @assert k <= natsub(minRadarWindow(k), k)
    for n in 0:80
        @assert (k <= natsub(n, k)) == (minRadarWindow(k) <= n) "window economy"
        if n < minRadarWindow(k)
            @assert !(k <= natsub(n, k))
        end
    end
end
ok("two-leg radar resolvent and minimal window economy", 17)

## ---- D.LP.0.3 / T.LP.0.3: causal order and four-point DFT ---------------

is_causal(pos, n) =
    all(j -> pos[2j + 1] < pos[2j + 2], 0:(n - 1)) &&
    all(j -> pos[2j + 2] < pos[2j + 3], 0:(n - 2))

is_strict_mono(pos, m) = all(a -> all(b -> !(a < b) || pos[a + 1] < pos[b + 1], 0:(m - 1)), 0:(m - 1))

function check_causal_order(n::Int)
    m = 2 * n
    m == 0 && return 1
    ident = collect(0:(m - 1))
    @assert is_causal(ident, n)
    @assert is_strict_mono(ident, m)
    vals = copy(ident)
    count = 0
    function rec(k)
        if k == m
            if is_causal(vals, n)
                count += 1
                @assert vals == ident "a causal schedule that is not the identity"
                @assert is_strict_mono(vals, m)
            end
            return
        end
        for i in k:(m - 1)
            vals[k + 1], vals[i + 1] = vals[i + 1], vals[k + 1]
            rec(k + 1)
            vals[k + 1], vals[i + 1] = vals[i + 1], vals[k + 1]
        end
    end
    rec(0)
    return count
end
for n in 0:4
    @assert check_causal_order(n) == 1 "unique causal schedule for n = $(n)"
end
ok("unique strict-mono causal round-trip order for n = 0..4", 5)

const zeta4 = Complex{R}[gone, gone_i, -gone, -gone_i]
zeta4Pow(k) = zeta4[mod(k, 4) + 1]
zeta4InvPow(k) = conj(zeta4Pow(k))
gsumF4(f) = sum(f(t) for t in 0:3)
dft4(W) = [ (qr(1, 4) * gsumF4(t -> W[t + 1] * zeta4InvPow(j * t))) for j in 0:3 ]
idft4(What) = [ gsumF4(j -> What[j + 1] * zeta4Pow(j * t)) for t in 0:3 ]
energy4(W) = sum(abs2(W[t + 1]) for t in 0:3)  # exact rational: sum of |z|^2

@assert zeta4Pow(1) * zeta4Pow(1) + gone == gzero
for j in 0:3, k in 0:3
    s = gsumF4(t -> zeta4Pow(j * t) * zeta4InvPow(k * t))
    @assert s == (j == k ? qfour * gone : gzero) "four-point cyclotomic orthogonality"
end

signals = [
    [complex(qr(1, 1), qr(0, 1)), complex(qr(0, 1), qr(1, 1)),
     complex(qr(-1, 1), qr(0, 1)), complex(qr(1, 1), qr(1, 1))],
    [complex(qr(2, 3), qr(-1, 5)), complex(qr(0, 1), qr(7, 4)),
     complex(qr(-3, 7), qr(0, 1)), complex(qr(0, 1), qr(0, 1))],
    [complex(qr(5, 8), qr(11, 3)), complex(qr(-1, 2), qr(2, 9)),
     complex(qr(4, 5), qr(-7, 6)), complex(qr(1, 10), qr(-3, 4))],
    [complex(qr(0, 1), qr(0, 1)) for _ in 1:4],
]
for W in signals
    What = dft4(W)
    Wback = idft4(What)
    @assert Wback == W "four-point inversion"
    @assert energy4(W) == qfour * energy4(What) "four-point Parseval"
end
ok("exact four-point cyclotomic DFT, inversion and Parseval", 13)

## ---- D.LP.0.4 / T.LP.0.4: three reads, dark exclusion, polygon floor ------

read_classes = [:endCharge, :intWinding, :colorSeal]
@assert length(read_classes) == 3
@assert length(unique(read_classes)) == 3

NAMES = [:Jp, :Jm, :G, :W, :H, :Dp, :EM, :S, :Dm]
inRung(n, A) =
    A in (:Jp, :Jm) ? true :
    A in (:G, :W, :H, :Dp) ? (1 <= n) :
    A == :EM ? (2 <= n) :
    A == :S ? (3 <= n) :
    A == :Dm ? (4 <= n) : false

# BO1 admissible fraction and dark overflow for n <= 3
binom(n, k) = factorial(big(n)) ÷ (factorial(big(k)) * factorial(big(n - k)))
fAdm(n, p) = sum(qr(binom(n, k), 1) * p^k * (1 - p)^(n - k) for k in 0:min(3, n))
pDMinus(n, p) = qone - fAdm(n, p)

@assert inRung(2, :EM) && !inRung(2, :S)
for n in 0:3
    @assert inRung(n, :Dm) == false "dark interface absent below the fourth rung"
    for p in (qr(0, 1), qr(1, 2), qr(2, 3), qr(5, 7), qr(1, 1))
        @assert pDMinus(n, p) == qzero "dark overflow vanishes below the fourth rung"
        @assert fAdm(n, p) == qone
    end
end
ok("three read classes and the dark exclusion below the fourth rung", 9)

polyEint(L) = L
polyDirEdges(L) = 2 * L
polyBetti1(L) = L + 1
for L in 2:30
    @assert polyEint(L) == L
    @assert polyDirEdges(L) == 2 * L
    @assert polyBetti1(L) == L + 1
    @assert polyBetti1(L) + L == polyDirEdges(L) + 1
    @assert polyBetti1(L) == polyDirEdges(L) - polyEint(L) + 1
end

# exact finite pigeonhole: every map from four points to three values collides,
# and every map from three points to two values collides; this is the finite
# content of the arbitrary-function claims on the natural polygon family.
for code in 0:(3^4 - 1)
    vals = [div(code, 3^p) % 3 for p in 0:3]
    @assert length(unique(vals)) < 4
end
for code in 0:(2^3 - 1)
    vals = [div(code, 2^p) % 2 for p in 0:2]
    @assert length(unique(vals)) < 3
end
ok("lepton spacetime polygon floor and finite pigeonhole non-injectivity", 30)

println("VerifyLP0: ALL CHECKS PASSED (exact rational arithmetic, no floats)")
