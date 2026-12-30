#!/usr/bin/env julia
# VerifyAll.jl - one Nemo/FLINT load, then the three exact verifiers.
#
# Each verifier starts with "using Nemo"; paying the FLINT load twice costs about
# 20 s, so this entry point loads it once.  The two scripts both define top-level
# names (V, ZZ, ...), so each runs inside its own module: that isolates them
# without reloading the package.

# Standalone bootstrap.  tools/check_all.sh step 7 exports JULIA_LOAD_PATH with
# the local package directory; when this file is instead run directly, put that
# same directory (and the writable depot) on the load path, so that
# "julia --startup-file=no compute/src/VerifyAll.jl" works with no environment
# setup.  Both steps are no-ops when the directory is absent (CI) or already on
# the path (the gate).
let root = normpath(joinpath(@__DIR__, "..", ".."))
    jlenv = joinpath(root, "build", "jlenv")
    isdir(jlenv) && !(jlenv in LOAD_PATH) && push!(LOAD_PATH, jlenv)
    depot = joinpath(root, "build", "julia-depot")
    isdir(depot) && !(depot in DEPOT_PATH) && push!(DEPOT_PATH, depot)
end

using Nemo
import AbstractAlgebra    # same FLINT backend; only used for its API surface

println("VerifyAll: one Nemo load, then VerifyEra0, VerifyBT2, VerifyBT3, VerifyQB0, VerifyQB1, VerifyQB2, VerifyBO0, VerifyBO1, VerifyBO2, VerifyLP0, VerifyLP1, VerifyLP2, VerifyHD0, VerifyHD1, GenQB14Certificates, GenQB16CutCertificates, GenLP7Certificates and GenMO4Certificates")

const HERE = @__DIR__

module Era0Checks
    using Nemo
    import AbstractAlgebra
    include(joinpath(Main.HERE, "VerifyEra0.jl"))
end

module BiticContinuumChecks
    using Nemo
    import AbstractAlgebra
    include(joinpath(Main.HERE, "VerifyBT2.jl"))
end

# VerifyBT3 is pure stdlib (BigInt / Rational{BigInt}); it needs neither Nemo nor
# AbstractAlgebra, so this module is deliberately empty of imports.
module TranscendentalChecks
    include(joinpath(Main.HERE, "VerifyBT3.jl"))
end

# VerifyQB0 covers Stratum 1 QB.0 (the u(4) spine, thirty Clifford frames, the
# cyclic twist, the real/virtual split).  It is pure stdlib too, so the module
# imports nothing.
module AlgebraQubiticChecks
    include(joinpath(Main.HERE, "VerifyQB0.jl"))
end

# VerifyQB1 covers Stratum 1 QB.1 (the metric tier: the rung ladder, the interface
# ladder, the register closure, the pole charge, the reflection laws).  Pure
# stdlib as well.
module MetricQubiticChecks
    include(joinpath(Main.HERE, "VerifyQB1.jl"))
end

# VerifyQB2 covers Stratum 1 QB.2 (the capstone: the second-order entropy, the
# Pauli-15 trace law, the thermal contraction, the Born bridge, the four reads).
# Pure stdlib as well.
module EntropyQubiticChecks
    include(joinpath(Main.HERE, "VerifyQB2.jl"))
end

# VerifyBO0 covers Era 1 BO.0 (the first bosonic tier: the colour algebra and the
# rational Gell-Mann basis, the permutation copy, colour invariants and sealing,
# the signed edge flux and the Maxwell trace, the discrete conjugations, the
# electroweak Gram matrix and its photon and neutral eigenvectors).  Pure stdlib.
module BosonicChecks
    include(joinpath(Main.HERE, "VerifyBO0.jl"))
end

# VerifyBO1 covers Era 1 BO.1 (the vacuum tier: the dark overflow and Plato's
# densities, the two-fluid vacuum, the dimension ledger and the graded supertrace).
module VacuumChecks
    include(joinpath(Main.HERE, "VerifyBO1.jl"))
end

# VerifyBO2 covers Era 1 BO.2 (the bosonic capstone: the nine-interface carrier,
# rung activation, the 19+7 coset, unitary conjugation and the additive
# obstruction, the routed blocks, Pi24, propagation exhaustion, the sealed rung
# tower and the Ihara zeta pole).
module CarrierChecks
    include(joinpath(Main.HERE, "VerifyBO2.jl"))
end

# VerifyLP0 covers Era 1 LP.0 (the leptonic radar tier: observation bits, the
# two-leg radar resolvent, the causal round-trip order, the exact four-point
# cyclotomic transform and Parseval energy, the three read classes and the
# lepton spacetime polygon floor).  Pure stdlib.
module LeptonicChecks
    include(joinpath(Main.HERE, "VerifyLP0.jl"))
end

# VerifyLP1 covers Era 1 LP.1 (the chirality tier: the external doublet Pauli
# triplet and chiral projectors, the spin-half external carrier and field, the
# nilpotent vertex with causal Dyck words and Catalan counts, and the four-leg
# lepton register with reversal invariance).  Pure stdlib.
module ChiralityChecks
    include(joinpath(Main.HERE, "VerifyLP1.jl"))
end

# VerifyLP2 covers Era 1 LP.2 (the Koide capstone: the C3 rotation and its
# circulant commutant, the exact Q(sqrt 2) Koide algebra and channel cubics, the
# twelve-cell family grid with its tangent and vacuum horizon, and the cut-level
# three-zone partition with the sector negativity band).  Pure stdlib.
module KoideChecks
    include(joinpath(Main.HERE, "VerifyLP2.jl"))
end

# VerifyHD0 covers Era 1 HD.0 (the hadronic opening: the rung-three quark sector
# with fractional charges and anomaly cancellation, the five Platonic solids and
# the degree-sixteen defect field, the composite baryons and mesons with binomial
# charge-sector weights, and the baryon entropy gap with its threshold).  Pure stdlib.
module HadronicChecks
    include(joinpath(Main.HERE, "VerifyHD0.jl"))
end

# VerifyHD1 covers Era 1 HD.1 (the hadronic shell: the discrete lattice
# commutator and Leibniz law, the ADM lapse-phase unification with the dressed
# action field and mass shell, the conformal cone partition and the pair-weight
# maximum, and the C3 colour-octet decomposition with the coupled twelve-boson
# gauge Gram matrix).  Pure stdlib: BigInt and Rational{BigInt} only.
module ShellChecks
    include(joinpath(Main.HERE, "VerifyHD1.jl"))
end

# The three certificate oracles (QB14, LP7, MO4) are standalone exact-rational
# scripts whose top-level code calls exit() (QB14 always, LP7/MO4 on failure),
# so they cannot be include()d into VerifyAll's process without truncating it.
# Each runs in its own subprocess with --check and must exit 0; the subprocess
# also isolates their colliding top-level helpers (R, r, check, CHECKS, ...).
function run_oracle(name)
    script = joinpath(Main.HERE, name)
    ok = success(run(`$(Base.julia_cmd()) --startup-file=no $(script) --check`))
    ok || error(name * " self-check FAILED")
    return ok
end

run_oracle("GenQB14Certificates.jl")
run_oracle("GenQB16CutCertificates.jl")
run_oracle("GenLP7Certificates.jl")
run_oracle("GenMO4Certificates.jl")

println("VerifyAll: ALL EIGHTEEN VERIFIERS PASSED (exact coverage, zero fallback)")
