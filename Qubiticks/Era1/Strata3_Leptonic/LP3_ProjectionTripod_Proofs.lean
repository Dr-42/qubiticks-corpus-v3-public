import Qubiticks.Era1.Strata3_Leptonic.LP3_ProjectionTripod_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 3 (Leptonic) — LP.3 — PROOFS.

The three-qubit projection, the tripod algebra, the rung-2 Markov witness and the
unregistered vacuum.  Every statement closes on exact kernel arithmetic: the
shares are closed rationals, so `decide` reduces each block identity, and the
pair weights are computed from the exact swap expectations.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace LP3

open Qubiticks.RingKit

theorem LP3_tripod_pole : LP3_tripod_pole_stmt := by
  unfold LP3_tripod_pole_stmt
  decide

theorem LP3_weinberg_elevation : LP3_weinberg_elevation_stmt := by
  unfold LP3_weinberg_elevation_stmt
  decide

theorem LP3_cg_projection : LP3_cg_projection_stmt := by
  unfold LP3_cg_projection_stmt
  decide

theorem LP3_tbm : LP3_tbm_stmt := by
  unfold LP3_tbm_stmt
  decide

theorem LP3_markov : LP3_markov_stmt := by
  unfold LP3_markov_stmt
  decide


private def rV (i : Nat) : RExpr := RExpr.var i
private def rC (k : Int) : RExpr := RExpr.const k
private def e3kst (k S2 T2 : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then k else if i = 1 then S2 else T2

/-- The universal cleared parametric tripod charge law: the two tripod pole laws
2 (k+1) S2 = k+4 and (k+1) T2 = 6 force the charge 12 S2 = (k+4) T2 for every
k, via the common middle term M = 2 (k+1) S2 T2: the first law meets it at
(k+4) T2 and the second at 12 S2.  Axiom footprint: {propext, Quot.sound}. -/
theorem LP3_tripod_parametric : LP3_tripod_parametric_stmt := by
  unfold LP3_tripod_parametric_stmt
  intro k S2 T2 H1 H2
  have hS1 : qEq (qMul (qMul (qAdd k qOne) T2) (qMul (qOfInt 2) S2))
      (qMul (qOfInt 6) (qMul (qOfInt 2) S2)) :=
    qEq_congr_mul H2 (qEq_refl (qMul (qOfInt 2) S2))
  have hS2 : qEq (qMul (qOfInt 6) (qMul (qOfInt 2) S2)) (qMul (qOfInt 12) S2) :=
    qRing_eq (e3kst k S2 T2)
      (RExpr.mul (rC 6) (RExpr.mul (rC 2) (rV 1)))
      (RExpr.mul (rC 12) (rV 1))
      (by decide)
  have hS3 : qEq (qMul (qMul (qAdd k qOne) T2) (qMul (qOfInt 2) S2))
      (qMul (qMul (qMul (qOfInt 2) (qAdd k qOne)) S2) T2) :=
    qRing_eq (e3kst k S2 T2)
      (RExpr.mul (RExpr.mul (RExpr.add (rV 0) (rC 1)) (rV 2)) (RExpr.mul (rC 2) (rV 1)))
      (RExpr.mul (RExpr.mul (RExpr.mul (rC 2) (RExpr.add (rV 0) (rC 1))) (rV 1)) (rV 2))
      (by decide)
  have hSx : qEq (qMul (qMul (qAdd k qOne) T2) (qMul (qOfInt 2) S2)) (qMul (qOfInt 12) S2) :=
    qEq_trans hS1 hS2
  have h12M : qEq (qMul (qOfInt 12) S2) (qMul (qMul (qMul (qOfInt 2) (qAdd k qOne)) S2) T2) :=
    qEq_trans (qEq_symm hSx) hS3
  have hT1 : qEq (qMul (qMul (qMul (qOfInt 2) (qAdd k qOne)) S2) T2) (qMul (qAdd k (qOfInt 4)) T2) :=
    qEq_congr_mul H1 (qEq_refl T2)
  exact qEq_trans h12M hT1


theorem LP3_vacuum_pm_indistinguishable : LP3_vacuum_pm_indistinguishable_stmt := by
  unfold LP3_vacuum_pm_indistinguishable_stmt
  decide

end LP3

end Qubiticks
