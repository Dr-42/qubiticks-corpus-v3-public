import Qubiticks.Era1.Strata3_Leptonic.LP4_StoneReadoutClosure_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 3 (Leptonic) — LP.4 — PROOFS.

The Stone neutral-current charges, the active-pair ladder, the five-cell double
angle and the reactor bracket, closed on exact kernel arithmetic.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace LP4

open Qubiticks.RingKit

theorem LP4_stone_gv_neutrality : LP4_stone_gv_neutrality_stmt := by
  unfold LP4_stone_gv_neutrality_stmt
  decide

theorem lp4_one_not_quarter : qEq qOne qQuarter → False := by
  unfold qEq qOne qQuarter
  decide

theorem lp4_pair_sumA : qEq (qAdd (qAdd qOne qQuarter) qQuarter)
    (⟨3, 2, by decide⟩ : RatV3) := by
  unfold qAdd qOne qQuarter
  decide

theorem lp4_pair_sumB : qEq (qAdd (qAdd qZero (⟨3, 4, by decide⟩ : RatV3))
    (⟨3, 4, by decide⟩ : RatV3)) (⟨3, 2, by decide⟩ : RatV3) := by
  unfold qAdd qZero
  decide

theorem lp4_delta0 : qEq (deltaM 0) (⟨2, 9, by decide⟩ : RatV3) := by
  unfold deltaM
  decide

theorem lp4_delta1 : qEq (deltaM 1) (⟨1, 9, by decide⟩ : RatV3) := by
  unfold deltaM
  decide

theorem lp4_delta2 : qEq (deltaM 2) (⟨2, 27, by decide⟩ : RatV3) := by
  unfold deltaM
  decide

theorem lp4_scale9 : qEq (qMul (⟨9, 1, by decide⟩ : RatV3) (deltaM 0)) qTwo := by
  unfold deltaM
  decide

theorem lp4_scale18 : qEq (qMul (⟨18, 1, by decide⟩ : RatV3) (deltaM 1)) qTwo := by
  unfold deltaM
  decide

theorem lp4_scale27 : qEq (qMul (⟨27, 1, by decide⟩ : RatV3) (deltaM 2)) qTwo := by
  unfold deltaM
  decide

theorem LP4_active_pair_ladder : LP4_active_pair_ladder_stmt := by
  unfold LP4_active_pair_ladder_stmt
  exact ⟨lp4_one_not_quarter, lp4_pair_sumA, lp4_pair_sumB, lp4_delta0, lp4_delta1,
    lp4_delta2, lp4_scale9, lp4_scale18, lp4_scale27⟩

theorem LP4_r_operator_5cell : LP4_r_operator_5cell_stmt := by
  unfold LP4_r_operator_5cell_stmt
  decide

end LP4

end Qubiticks