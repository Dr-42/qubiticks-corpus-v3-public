import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.2 — SEALING SPEC.

The explicit coarse-graining bridge for the Newton coupling: a continuum-limit
Lovelock order at most two and a boundary tiling with one bit per edge, with the
matching that forces the Newton and Einstein couplings.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks
namespace QB2

/-- The coarse-graining bridge: the continuum limit with Lovelock order at most
two and the proper boundary tiling with one bit per edge.  The bit and circle
values are carried as exact dimensionless coefficients so that the matching is
pure rational algebra. -/
structure CoarseGrainingGR where
  ordDomTau : Nat
  ord_le_two : ordDomTau ≤ 2
  h0 : RatV3
  h0_pos : qLt qZero h0
  areaPhys : RatV3
  boundaryEdges : Nat
  boundaryEdges_pos : 0 < boundaryEdges
  tiling : qEq (qMul (qOfInt (boundaryEdges : Int)) (qMul h0 h0)) areaPhys
  bitValue : RatV3
  bitValue_pos : qLt qZero bitValue
  circleValue : RatV3
  circleValue_pos : qLt qZero circleValue

/-- The quarter-area matching data in the rational coefficient model: the
boundary entropy equals the area over four Newton constants, and the Einstein
coupling is eight pi times the Newton constant. -/
structure NewtonMatching (C : CoarseGrainingGR) where
  G_N : RatV3
  kappaSq : RatV3
  matching : qEq (qMul (qMul (qOfInt (C.boundaryEdges : Int)) C.bitValue)
      (qMul qFour G_N)) C.areaPhys
  kappa_norm : qEq kappaSq (qMul (qOfInt 8) (qMul C.circleValue G_N))

/-- Matching the bit-per-edge boundary entropy against the quarter-area action
forces the Newton coupling and the Einstein coupling. -/
def T_QB_2_3_newton_bridge_stmt : Prop :=
  ∀ (C : CoarseGrainingGR) (M : NewtonMatching C),
    qEq (qMul (qMul qFour M.G_N) C.bitValue) (qMul C.h0 C.h0) ∧
    qEq (qMul M.kappaSq C.bitValue)
      (qMul (qOfInt 2) (qMul C.circleValue (qMul C.h0 C.h0)))

/-- The cut-level coarse-graining bridge: the same boundary tiling as
`CoarseGrainingGR`, with the boundary factor carried as a rational cut. -/
structure CoarseGrainingGRCut where
  ordDomTau : Nat
  ord_le_two : ordDomTau ≤ 2
  h0 : Cut
  h0_real : IsReal h0
  areaPhys : Cut
  boundaryEdges : Nat
  boundaryEdges_pos : 0 < boundaryEdges
  tiling : cEq (cMul (ofRat (qOfInt (boundaryEdges : Int))) (cMul h0 h0)) areaPhys

/-- The cut-level Newton matching with bit value `ln2Cut` and circle value
`piCut`: the matching and the Einstein normalization are cut equalities. -/
structure NewtonMatchingCut (C : CoarseGrainingGRCut) where
  G_N : Cut
  G_N_real : IsReal G_N
  kappaSq : Cut
  kappaSq_real : IsReal kappaSq
  matching : cEq
    (cMul (cMul (ofRat (qOfInt (C.boundaryEdges : Int))) ln2Cut)
      (cMul (ofRat qFour) G_N)) C.areaPhys
  kappa_norm : cEq kappaSq
    (cMul (ofRat (qOfInt 8)) (cMul piCut G_N))

/-- The cut-level corollary of the Newton bridge, instantiating the bit and
circle coefficients with `ln2Cut` and `piCut`: the same matching yields
`4 G_N ln2 = h0^2` and `kappa^2 ln2 = 2 pi h0^2` at cut level. -/
def T_QB_2_3_newton_bridge_cut_stmt : Prop :=
  ∀ (C : CoarseGrainingGRCut) (M : NewtonMatchingCut C),
    cEq (cMul (cMul (ofRat qFour) M.G_N) ln2Cut) (cMul C.h0 C.h0) ∧
    cEq (cMul M.kappaSq ln2Cut)
      (cMul (ofRat qTwo) (cMul piCut (cMul C.h0 C.h0)))

end QB2
end Qubiticks
