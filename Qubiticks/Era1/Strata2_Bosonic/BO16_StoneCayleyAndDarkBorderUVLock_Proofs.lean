import Qubiticks.Era1.Strata2_Bosonic.BO16_StoneCayleyAndDarkBorderUVLock_Spec
import Qubiticks.Core.OrderKit
import Qubiticks.Core.RingKit

/-!
# BO.16 proofs — Stone Cayley compactification and the dark-border UV lock

Every statement of BO.16 is proved by reflection (qRing_eq on the rational
shares) or by kernel decide on closed rational comparisons.  No lemma, no
Mathlib, no qInv and no decimal literal enters; the axiom footprint stays
inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace BO16

open Qubiticks
open Qubiticks.RingKit

private def v0 : RExpr := RExpr.var 0

private def c (k : Int) : RExpr := RExpr.const k

/-! ## T.BO.16.1 — the Stone Cayley circle -/

theorem T_BO_16_1_circle : T_BO_16_1_circle_stmt := by
  unfold T_BO_16_1_circle_stmt
  intro y
  unfold cayRe cayIm cayDen
  exact qRing_eq (fun _ => y)
    (RExpr.add (RExpr.mul (RExpr.sub (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0)))
        (RExpr.sub (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0))))
      (RExpr.mul (RExpr.mul (c 8) v0) (RExpr.mul (c 8) v0)))
    (RExpr.mul (RExpr.add (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0)))
      (RExpr.add (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0))))
    rfl

theorem T_BO_16_1_quotient : T_BO_16_1_quotient_stmt := by
  unfold T_BO_16_1_quotient_stmt
  refine ⟨?_, ?_⟩
  · intro y
    unfold cayQuotRe cayRe cayIm cayDen
    exact qRing_eq (fun _ => y)
      (RExpr.add (RExpr.sub (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0)))
        (RExpr.mul (RExpr.mul (c 4) v0) (RExpr.mul (c 8) v0)))
      (RExpr.add (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0)))
      rfl
  · intro y
    unfold cayQuotIm cayRe cayIm cayDen
    exact qRing_eq (fun _ => y)
      (RExpr.sub (RExpr.mul (c 8) v0)
        (RExpr.mul (RExpr.mul (c 4) v0) (RExpr.sub (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0)))))
      (RExpr.mul (RExpr.mul (c 4) v0) (RExpr.add (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0))))
      rfl

theorem T_BO_16_1_puncture : T_BO_16_1_puncture_stmt := by
  unfold T_BO_16_1_puncture_stmt
  refine ⟨?_, ?_⟩
  · intro eR
    intro h
    have hsub : qEq (qSub (qMul (qOfInt 2) eR) (qNeg (qSub qOne (qMul (qOfInt 2) eR))))
        (qSub (qNeg (qSub qOne (qMul (qOfInt 2) eR))) (qNeg (qSub qOne (qMul (qOfInt 2) eR)))) := by
      exact qEq_congr_sub h (qEq_refl (qNeg (qSub qOne (qMul (qOfInt 2) eR))))
    have hB : qEq (qSub (qNeg (qSub qOne (qMul (qOfInt 2) eR))) (qNeg (qSub qOne (qMul (qOfInt 2) eR)))) qZero := by
      exact qRing_eq (fun _ => eR)
        (RExpr.sub (RExpr.neg (RExpr.sub (c 1) (RExpr.mul (c 2) v0)))
          (RExpr.neg (RExpr.sub (c 1) (RExpr.mul (c 2) v0))))
        (c 0) rfl
    have hz : qEq (qSub (qMul (qOfInt 2) eR) (qNeg (qSub qOne (qMul (qOfInt 2) eR)))) qZero :=
      qEq_trans hsub hB
    have h1 : qEq (qSub (qMul (qOfInt 2) eR) (qNeg (qSub qOne (qMul (qOfInt 2) eR)))) qOne := by
      exact qRing_eq (fun _ => eR)
        (RExpr.sub (RExpr.mul (c 2) v0) (RExpr.neg (RExpr.sub (c 1) (RExpr.mul (c 2) v0))))
        (c 1)
        rfl
    exact (by decide : ¬ qEq qOne qZero) (qEq_trans (qEq_symm h1) hz)
  · intro y
    unfold cayRe cayDen
    exact qRing_eq (fun _ => y)
      (RExpr.add (RExpr.sub (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0)))
        (RExpr.add (c 1) (RExpr.mul (c 16) (RExpr.mul v0 v0))))
      (c 2)
      rfl

theorem T_BO_16_1_cardinals : T_BO_16_1_cardinals_stmt := by
  unfold T_BO_16_1_cardinals_stmt
  unfold cayRe cayIm cayDen qBQuarter qBNegQuarter qZero qOne qOfInt
  decide

/-! ## T.BO.16.2 — the dark-border UV lock -/

theorem T_BO_16_2_reconstruction : T_BO_16_2_reconstruction_stmt := by
  unfold T_BO_16_2_reconstruction_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro g
    unfold Gpp
    exact qRing_eq (fun _ => g)
      (RExpr.add (RExpr.add v0 (c 26)) (RExpr.mul (c 25) v0))
      (RExpr.mul (c 26) (RExpr.add v0 (c 1)))
      rfl
  · intro g
    unfold Gpd
    exact qRing_eq (fun _ => g)
      (RExpr.sub (RExpr.add v0 (c 26)) v0) (c 26) rfl
  · intro g
    unfold Gdd
    exact qRing_eq (fun _ => g)
      (RExpr.add (RExpr.add
        (RExpr.mul (c 25) (RExpr.mul (RExpr.add v0 (c 1)) (RExpr.add v0 (c 26))))
        (RExpr.mul (c 624) (RExpr.mul v0 (RExpr.add v0 (c 26)))))
        (RExpr.mul v0 (RExpr.add v0 (c 1))))
      (RExpr.mul (c 650)
        (RExpr.add (RExpr.mul v0 v0) (RExpr.add (RExpr.mul (c 26) v0) (c 1))))
      rfl

theorem T_BO_16_2_determinant : T_BO_16_2_determinant_stmt := by
  unfold T_BO_16_2_determinant_stmt
  intro g
  unfold detB
  exact qRing_eq (fun _ => g)
    (RExpr.sub (RExpr.mul (RExpr.add v0 (c 1))
        (RExpr.add (RExpr.mul v0 v0) (RExpr.add (RExpr.mul (c 26) v0) (c 1))))
      (RExpr.add v0 (c 1)))
    (RExpr.mul v0 (RExpr.mul (RExpr.add v0 (c 1)) (RExpr.add v0 (c 26))))
    rfl

theorem T_BO_16_2_floor : T_BO_16_2_floor_stmt := by
  unfold T_BO_16_2_floor_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    unfold cRe floorArgSq
    exact qRing_eq (fun _ => b)
      (RExpr.sub (RExpr.mul (c 1) (RExpr.neg (RExpr.mul v0 v0)))
        (RExpr.mul v0 (RExpr.neg (RExpr.mul (c 26) v0))))
      (RExpr.mul (c 25) (RExpr.mul v0 v0))
      rfl
  · intro b
    unfold cRe floorArgSq
    exact qRing_eq (fun _ => b)
      (RExpr.sub (RExpr.mul (c 1) (RExpr.neg (RExpr.mul v0 v0)))
        (RExpr.mul (c 0) (RExpr.neg (RExpr.mul (c 26) v0))))
      (RExpr.neg (RExpr.mul v0 v0))
      rfl
  · intro b
    unfold cIm floorArgSq
    exact qRing_eq (fun _ => b)
      (RExpr.add (RExpr.mul (c 1) (RExpr.neg (RExpr.mul (c 26) v0)))
        (RExpr.mul v0 (RExpr.neg (RExpr.mul v0 v0))))
      (RExpr.neg (RExpr.mul v0 (RExpr.add (RExpr.mul v0 v0) (c 26))))
      rfl
  · intro b
    unfold floorArgSq
    exact qRing_eq (fun _ => b)
      (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul v0 v0)) (RExpr.neg (RExpr.mul v0 v0)))
        (RExpr.mul (RExpr.mul (c 26) v0) (RExpr.mul (c 26) v0)))
      (RExpr.mul (RExpr.mul v0 v0) (RExpr.add (RExpr.mul v0 v0) (c 676)))
      rfl

/-! ## T.BO.16.3 — the dark Cesaro census -/

/-- The cleared normalized dark-border lock with the explicit b neq 0 guard:
the strict positivity of the norm denominator and the three exact real-part
factorizations on the floor axis. -/
theorem T_BO_16_2_normalized_lock : T_BO_16_2_normalized_lock_stmt := by
  unfold T_BO_16_2_normalized_lock_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb0
    have hq : qLt qZero (qOfInt 676) := by decide
    have hsum : qLt qZero (qAdd (qMul b b) (qOfInt 676)) :=
      OrderKit.qAdd_pos hb0 hq
    exact OrderKit.qMul_pos hb0 hsum
  · intro b
    exact qRing_eq (fun _ => b)
      (RExpr.mul (RExpr.neg (RExpr.mul v0 v0))
        (RExpr.add (RExpr.mul v0 v0) (c 676)))
      (RExpr.mul (RExpr.neg (c 1))
        (RExpr.mul (RExpr.mul v0 v0) (RExpr.add (RExpr.mul v0 v0) (c 676))))
      rfl
  · intro b
    exact qRing_eq (fun _ => b)
      (RExpr.mul (RExpr.mul (c 25) (RExpr.mul v0 v0))
        (RExpr.add (RExpr.mul v0 v0) (c 676)))
      (RExpr.mul (c 25)
        (RExpr.mul (RExpr.mul v0 v0) (RExpr.add (RExpr.mul v0 v0) (c 676))))
      rfl
  · intro b
    exact qRing_eq (fun _ => b)
      (RExpr.mul (RExpr.neg (c 25)) (RExpr.neg (RExpr.mul v0 v0)))
      (RExpr.mul (c 25) (RExpr.mul v0 v0))
      rfl

theorem T_BO_16_3_sumsq : T_BO_16_3_sumsq_stmt := by
  unfold T_BO_16_3_sumsq_stmt
  unfold pDpDp
  decide

theorem T_BO_16_3_conservation : T_BO_16_3_conservation_stmt := by
  unfold T_BO_16_3_conservation_stmt
  unfold pDpDp pDpDm pDpLumEach pDmDm pDmLumEach
  decide

theorem T_BO_16_3_trapping : T_BO_16_3_trapping_stmt := by
  unfold T_BO_16_3_trapping_stmt
  unfold pDpDp pDmDm
  decide

end BO16

end Qubiticks
