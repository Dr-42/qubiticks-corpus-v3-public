import Qubiticks.Era1.Strata3_Leptonic.LP9_GivensVirtualPoleAndCKMClosure_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Core.OrderKit
import Qubiticks.Core.CutTrigKit

/-!
# LP.9 proofs — the Givens virtual pole and the CKM closure

Every universal statement of LP.9 is proved by reflection (qRing_eq / gRing_eq)
or by kernel decide on closed rational comparisons; the four-channel
certificates and the scale lock are kernel-decided.  No lemma, no Mathlib, no
qInv and no decimal literal enters; the axiom footprint stays inside
{propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace LP9

open Qubiticks
open Qubiticks.RingKit

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def env2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def env3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-! ## T.LP.9.1 — the single-C^2 step algebra and the brackets -/

theorem T_LP_9_1_steps : T_LP_9_1_steps_stmt := by
  unfold T_LP_9_1_steps_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c12 s12 c23 s23
    simp [mMul, List.finRange, List.foldr]
    simp [LP7.R23, LP7.R12]
    exact gRing_eq (fun i => if i = 0 then gOfRat c12 else if i = 1 then gOfRat s12 else if i = 2 then gOfRat c23 else gOfRat s23)
      (RExpr.add (RExpr.mul (rC 1) (rC 0))
        (RExpr.add (RExpr.mul (rC 0) (rC 0)) (RExpr.mul (rC 0) (rC 1))))
      (rC 0) rfl
  · intro c12 s12 c23 s23
    simp [mMul, List.finRange, List.foldr]
    simp [LP7.R23, LP7.R12]
    exact gRing_eq (fun i => if i = 0 then gOfRat c12 else if i = 1 then gOfRat s12 else if i = 2 then gOfRat c23 else gOfRat s23)
      (RExpr.add (RExpr.mul (rC 0) (rV 0))
        (RExpr.add (RExpr.mul (RExpr.neg (rV 3)) (RExpr.neg (rV 1)))
          (RExpr.add (RExpr.mul (rV 2) (rC 0)) (rC 0))))
      (RExpr.mul (rV 1) (rV 3)) rfl
  · intro c12 s12 c23 s23
    simp [mMul, List.finRange, List.foldr]
    simp [LP7.R12, LP7.R23]
    exact gRing_eq (fun i => if i = 0 then gOfRat c12 else if i = 1 then gOfRat s12 else if i = 2 then gOfRat s23 else gOfRat c23)
      (RExpr.add (RExpr.mul (rV 0) (rC 0))
        (RExpr.add (RExpr.mul (rV 1) (rV 2))
          (RExpr.add (RExpr.mul (rC 0) (rV 3)) (rC 0))))
      (RExpr.mul (rV 1) (rV 2)) rfl
  · intro c12 s12 c23 s23
    simp [mMul, List.finRange, List.foldr]
    simp [LP7.R12, LP7.R23]
    exact gRing_eq (fun i => if i = 0 then gOfRat c12 else if i = 1 then gOfRat s12 else if i = 2 then gOfRat s23 else gOfRat c23)
      (RExpr.add (RExpr.mul (rC 0) (rC 1))
        (RExpr.add (RExpr.mul (rC 0) (rC 0)) (RExpr.mul (rC 1) (rC 0))))
      (rC 0) rfl

theorem T_LP_9_1_jarlskog : ∀ c12 s12 c23 s23 : RatV3,
    qEq (LP7.jarlskog (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12))) qZero := by
  intro c12 s12 c23 s23
  have h02 : gEq (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3)) gZero :=
    T_LP_9_1_steps.1 c12 s12 c23 s23
  unfold LP7.jarlskog gIm
  -- the product is A . (gConj V02) . B with V02 the zero corner, so it vanishes.
  have hcz : gEq (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3))) gZero := by
    have hc : gEq (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3)))
        (gConj gZero) := by
      unfold gConj gEq
      unfold gEq at h02
      rcases h02 with ⟨h1, h2⟩
      constructor
      · exact h1
      · exact qEq_congr_neg h2
    exact bt3_gEq_trans hc (by simp [gConj, gZero, qNeg, qZero])
  have hzg : gEq (gMul (gMul (gMul (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (1 : Fin 3))
        (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (2 : Fin 3)))
        (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3))))
        (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (1 : Fin 3)))) gZero := by
    have h1 : gEq (gMul (gMul (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (1 : Fin 3))
          (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (2 : Fin 3)))
          (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3))))
        (gMul (gMul (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (1 : Fin 3))
          (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (2 : Fin 3))) gZero) :=
      bt3_gMul_congr (bt3_gEq_refl _) hcz
    have h2 : gEq (gMul (gMul (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (1 : Fin 3))
          (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (2 : Fin 3))) gZero) gZero :=
      bt3_gMul_zero_r _
    have h3 : gEq (gMul (gMul (gMul (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (1 : Fin 3))
          (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (2 : Fin 3)))
          (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3))))
          (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (1 : Fin 3))))
        (gMul gZero (gConj (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (1 : Fin 3) (1 : Fin 3)))) :=
      bt3_gMul_congr (bt3_gEq_trans h1 h2) (bt3_gEq_refl _)
    exact bt3_gEq_trans h3 (bt3_gMul_zero_l _)
  exact hzg.2

theorem T_LP_9_1_brackets : T_LP_9_1_brackets_stmt := by
  unfold T_LP_9_1_brackets_stmt
  unfold Atd B2td Ats B2ts qBTwoFifths qBSixthB
  unfold LP6.s12 LP6.s23 LP6.s13 LP6.q2_5 LP6.q5_6 LP6.q2_9
  decide

/-! ## T.LP.9.2 — the universal three-zone identities and the certificates -/

theorem T_LP_9_2_identities : T_LP_9_2_identities_stmt := by
  unfold T_LP_9_2_identities_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro c s r3
    unfold psiC1
    exact qRing_eq (env3 c s r3)
      (RExpr.sub (RExpr.mul (RExpr.add (rV 0) (RExpr.mul (rV 2) (rV 1)))
          (RExpr.add (rV 0) (RExpr.mul (rV 2) (rV 1)))) (rC 2))
      (RExpr.add (RExpr.add
          (RExpr.sub (RExpr.add (RExpr.mul (rC 2) (RExpr.mul (rV 1) (rV 1)))
            (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 2) (rV 0))) (rV 1))) (rC 1))
          (RExpr.sub (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))) (rC 1)))
        (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))))
      rfl
  · intro c s r3
    unfold psiC2
    exact qRing_eq (env3 c s r3)
      (RExpr.sub (rC 2) (RExpr.mul (RExpr.sub (RExpr.mul (rV 2) (rV 1)) (rV 0))
          (RExpr.sub (RExpr.mul (rV 2) (rV 1)) (rV 0))))
      (RExpr.sub (RExpr.sub
          (RExpr.add (RExpr.sub (rC 1) (RExpr.mul (rC 2) (RExpr.mul (rV 1) (rV 1))))
            (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 2) (rV 0))) (rV 1)))
          (RExpr.sub (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))) (rC 1)))
        (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))))
      rfl
  · intro c s r3
    exact qRing_eq (env3 c s r3)
      (RExpr.sub
        (RExpr.mul (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 2) (rV 0))) (rV 1))
          (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 2) (rV 0))) (rV 1)))
        (RExpr.mul (RExpr.sub (rC 1) (RExpr.mul (rC 2) (RExpr.mul (rV 1) (rV 1))))
          (RExpr.sub (rC 1) (RExpr.mul (rC 2) (RExpr.mul (rV 1) (rV 1))))))
      (RExpr.sub (RExpr.add
          (RExpr.mul (RExpr.sub (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 1))) (rC 1))
            (RExpr.add (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 1))) (rC 1)))
          (RExpr.mul (rC 4)
            (RExpr.mul (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
              (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3)))))
        (RExpr.mul (rC 4)
          (RExpr.mul (RExpr.mul (rV 1) (rV 1))
            (RExpr.sub (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))) (rC 1)))))
      (by decide)

theorem T_LP_9_2_certificate : T_LP_9_2_certificate_stmt := by
  unfold T_LP_9_2_certificate_stmt
  unfold cosLo sinLo piLo piHi qBSixthA d1 d2 d3 d4
  decide


/-! ## T.LP.9.2 zone — the full Gen 1/2/3 ordered-field implication -/

private def env3z (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-- The cleared Gen-1 readout: 1 < 2 c0^2 from 3 < 4 c0^2. -/
private theorem clear_gen1 (c0 : RatV3) (H3 : qLt (qOfInt 3) (qMul (qOfInt 4) (qMul c0 c0))) :
    qLt qOne (qMul (qOfInt 2) (qMul c0 c0)) := by
  have h23 : qLt (qOfInt 2) (qOfInt 3) := by decide
  have h24 : qLt (qOfInt 2) (qMul (qOfInt 4) (qMul c0 c0)) := OrderKit.qLt_trans h23 H3
  have hw : qLt (qMul qOne (qOfInt 2)) (qMul (qMul (qOfInt 2) (qMul c0 c0)) (qOfInt 2)) := by
    exact (OrderKit.qLt_congr
      (qRing_eq (env3z c0 qZero qZero) (RExpr.mul (rC 1) (rC 2)) (rC 2) (by decide))
      (qRing_eq (env3z c0 qZero qZero)
        (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0)))
        (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 0))) (rC 2)) (by decide))).mp h24
  have hc2 : qLt qZero (qOfInt 2) := by decide
  exact OrderKit.qLt_cancel_mul_right hc2 hw

/-- The circle identity 1 - 2 s0^2 = 2 c0^2 - 1. -/
private theorem circle_one_sub_two_sq (c0 s0 : RatV3)
    (Hc : qEq (qAdd (qMul c0 c0) (qMul s0 s0)) qOne) :
    qEq (qSub (qMul (qOfInt 2) (qMul c0 c0)) qOne) (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))) := by
  apply OrderKit.qEq_of_sub_zero
  have hsub : qEq (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne) qZero := OrderKit.qSub_zero_of_eq Hc
  have hd : qEq (qSub (qSub (qMul (qOfInt 2) (qMul c0 c0)) qOne)
      (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))))
      (qMul (qOfInt 2) (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)) :=
    qRing_eq (env3z c0 s0 qZero)
      (RExpr.sub (RExpr.sub (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 0))) (rC 1))
        (RExpr.sub (rC 1) (RExpr.mul (rC 2) (RExpr.mul (rV 1) (rV 1)))))
      (RExpr.mul (rC 2) (RExpr.sub (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))) (rC 1)))
      (by decide)
  have h2z : qEq (qMul (qOfInt 2) (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 2)) hsub) (qMul_zero _)
  exact qEq_trans hd h2z

/-- 0 < 1 - 2 s0^2, from 3 < 4 c0^2 and the circle. -/
private theorem clear_pos_one_sub_two_sq (c0 s0 : RatV3)
    (Hc : qEq (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
    (H3 : qLt (qOfInt 3) (qMul (qOfInt 4) (qMul c0 c0))) :
    qLt qZero (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))) := by
  have hg := clear_gen1 c0 H3
  have hz : qLt qZero (qSub (qMul (qOfInt 2) (qMul c0 c0)) qOne) := Qubiticks.qLt_qZero_qSub hg
  exact (OrderKit.qLt_congr (qEq_refl qZero) (circle_one_sub_two_sq c0 s0 Hc)).mp hz

/-- 0 < 2 r3 c0 s0, given the positivity legs. -/
private theorem clear_pos_two_r_cs (c0 s0 r3 : RatV3) (Hc0 : qLt qZero c0) (Hs0 : qLt qZero s0)
    (Hr0 : qLt qZero r3) : qLt qZero (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0) := by
  have h2p : qLt qZero (qOfInt 2) := by decide
  have h2r : qLt qZero (qMul (qOfInt 2) r3) := OrderKit.qMul_pos h2p Hr0
  have h2rc : qLt qZero (qMul (qMul (qOfInt 2) r3) c0) := OrderKit.qMul_pos h2r Hc0
  have h2rc' : qLt qZero (qMul (qOfInt 2) (qMul r3 c0)) := by
    have hA : qEq (qMul (qMul (qOfInt 2) r3) c0) (qMul (qOfInt 2) (qMul r3 c0)) :=
      qRing_eq (env3z r3 c0 qZero)
        (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 1))
        (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 1))) (by decide)
    exact (OrderKit.qLt_congr (qEq_refl qZero) hA).mp h2rc
  exact OrderKit.qMul_pos h2rc' Hs0

/-- The square bridge: (2 r3 c0 s0)^2 > (1 - 2 s0^2)^2, from the three-zone
identity, the circle, r3^2 = 3 and 1 < 4 c0 s0. -/
private theorem clear_sq_bridge (c0 s0 r3 : RatV3)
    (Hc : qEq (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
    (Hr : qEq (qMul r3 r3) (qOfInt 3))
    (Hc0 : qLt qZero c0) (Hs0 : qLt qZero s0) (_Hr0 : qLt qZero r3)
    (Hcs : qLt qOne (qMul (qOfInt 4) (qMul c0 s0))) :
    qLt (qMul (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))) (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))))
      (qMul (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0) (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0)) := by
  have hid := T_LP_9_2_identities.2.2 c0 s0 r3
  have hr3sub : qEq (qSub (qMul r3 r3) (qOfInt 3)) qZero := OrderKit.qSub_zero_of_eq Hr
  have hcs1sub : qEq (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne) qZero := OrderKit.qSub_zero_of_eq Hc
  have hRa : qEq (qMul (qOfInt 4) (qMul (qMul (qMul c0 c0) (qMul s0 s0)) (qSub (qMul r3 r3) (qOfInt 3)))) qZero := by
    have hin : qEq (qMul (qMul (qMul c0 c0) (qMul s0 s0)) (qSub (qMul r3 r3) (qOfInt 3))) qZero :=
      qEq_trans (qEq_congr_mul (qEq_refl _) hr3sub) (qMul_zero _)
    exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 4)) hin) (qMul_zero _)
  have hRb : qEq (qMul (qOfInt 4) (qMul (qMul s0 s0) (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne))) qZero := by
    have hin : qEq (qMul (qMul s0 s0) (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)) qZero :=
      qEq_trans (qEq_congr_mul (qEq_refl _) hcs1sub) (qMul_zero _)
    exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 4)) hin) (qMul_zero _)
  have hp1 : qLt qZero (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) := Qubiticks.qLt_qZero_qSub Hcs
  have hpos4cs : qLt qZero (qMul (qOfInt 4) (qMul c0 s0)) := by
    have h4n : qLt qZero (qOfInt 4) := by decide
    have h4c : qLt qZero (qMul (qOfInt 4) c0) := OrderKit.qMul_pos h4n Hc0
    have h4cs' : qLt qZero (qMul (qMul (qOfInt 4) c0) s0) := OrderKit.qMul_pos h4c Hs0
    have hA : qEq (qMul (qMul (qOfInt 4) c0) s0) (qMul (qOfInt 4) (qMul c0 s0)) :=
      qRing_eq (env3z c0 s0 r3)
        (RExpr.mul (RExpr.mul (rC 4) (rV 0)) (rV 1))
        (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 1))) (by decide)
    exact (OrderKit.qLt_congr (qEq_refl qZero) hA).mp h4cs'
  have hp2 : qLt qZero (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne) := OrderKit.qAdd_pos hpos4cs (by decide)
  have hP : qLt qZero (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) :=
    OrderKit.qMul_pos hp1 hp2
  have hPR : qEq (qAdd (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne))
      (qMul (qOfInt 4) (qMul (qMul (qMul c0 c0) (qMul s0 s0)) (qSub (qMul r3 r3) (qOfInt 3)))))
      (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) :=
    qEq_trans (qEq_congr_add (qEq_refl _) hRa) (qAdd_zero _)
  have hPR0 : qEq (qSub (qAdd (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne))
      (qMul (qOfInt 4) (qMul (qMul (qMul c0 c0) (qMul s0 s0)) (qSub (qMul r3 r3) (qOfInt 3)))))
      (qMul (qOfInt 4) (qMul (qMul s0 s0) (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne))))
      (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) := by
    have hc2 : qEq (qSub (qAdd (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne))
        (qMul (qOfInt 4) (qMul (qMul (qMul c0 c0) (qMul s0 s0)) (qSub (qMul r3 r3) (qOfInt 3)))))
        (qMul (qOfInt 4) (qMul (qMul s0 s0) (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne))))
        (qSub (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) qZero) :=
      qEq_congr_sub hPR hRb
    have hc3 : qEq (qSub (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) qZero)
        (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) := by
      unfold qSub
      have hz' : qEq (qNeg qZero) qZero := by simp [qNeg, qZero]
      have hz'' : qEq (qAdd (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) (qNeg qZero))
          (qAdd (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) qZero) :=
        qEq_congr_add (qEq_refl _) hz'
      exact qEq_trans hz'' (qAdd_zero _)
    exact qEq_trans hc2 hc3
  have hdiffEq : qEq (qSub (qMul (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0) (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0))
      (qMul (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))) (qSub qOne (qMul (qOfInt 2) (qMul s0 s0)))))
      (qMul (qSub (qMul (qOfInt 4) (qMul c0 s0)) qOne) (qAdd (qMul (qOfInt 4) (qMul c0 s0)) qOne)) :=
    qEq_trans hid hPR0
  have hq0 : qLt qZero (qSub (qMul (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0) (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0))
      (qMul (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))) (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))))) :=
    (OrderKit.qLt_congr (qEq_refl qZero) hdiffEq).mpr hP
  exact Qubiticks.qLt_of_qLt_qZero_qSub hq0

/-- The Gen-3 root bridge: r3 s0 < c0, via c0^2 - (r3 s0)^2 = 4 c0^2 - 3 > 0. -/
private theorem clear_low_r_s (c0 s0 r3 : RatV3)
    (Hc : qEq (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
    (Hr : qEq (qMul r3 r3) (qOfInt 3))
    (Hc0 : qLt qZero c0) (Hs0 : qLt qZero s0) (Hr0 : qLt qZero r3)
    (H3 : qLt (qOfInt 3) (qMul (qOfInt 4) (qMul c0 c0))) :
    qLt (qMul r3 s0) c0 := by
  -- 0 < c0^2 - (r3 s0)^2 (since = 4 c0^2 - 3 > 0), and 0 < c0, 0 < r3 s0, and (r3 s0)^2 < c0^2
  have hpos43 : qLt qZero (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) := Qubiticks.qLt_qZero_qSub H3
  -- c0^2 - (r3 s0)^2 = 4 c0^2 - 3
  have hsbeq : qEq (qSub (qMul c0 c0) (qMul (qMul r3 s0) (qMul r3 s0)))
      (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) := by
    apply OrderKit.qEq_of_sub_zero
    have hce : qEq (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne) qZero := OrderKit.qSub_zero_of_eq Hc
    have hre : qEq (qSub (qMul r3 r3) (qOfInt 3)) qZero := OrderKit.qSub_zero_of_eq Hr
    -- decomposition: (c0²-(rs0)²) - (4c0²-3) = 3(1-(c0²+s0²)) - s0²(r3²-3)
    have hz1 : qEq (qMul (qOfInt 3) (qSub qOne (qAdd (qMul c0 c0) (qMul s0 s0)))) qZero := by
      have hq : qEq (qSub qOne (qAdd (qMul c0 c0) (qMul s0 s0))) qZero := by
        -- qSub qOne X = qAdd qOne (qNeg X); and X = c0²+s0² = qOne via Hc
        have hneg : qEq (qNeg (qAdd (qMul c0 c0) (qMul s0 s0))) (qNeg qOne) := qEq_congr_neg Hc
        have h1 : qEq (qAdd qOne (qNeg (qAdd (qMul c0 c0) (qMul s0 s0))))
            (qAdd qOne (qNeg qOne)) := qEq_congr_add (qEq_refl qOne) hneg
        have h2 : qEq (qAdd qOne (qNeg qOne)) qZero := qAdd_neg qOne
        unfold qSub
        exact qEq_trans h1 h2
      exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 3)) hq) (qMul_zero _)
    have hz2 : qEq (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3))) qZero :=
      qEq_trans (qEq_congr_mul (qEq_refl (qMul s0 s0)) hre) (qMul_zero _)
    have hD : qEq (qSub (qSub (qMul c0 c0) (qMul (qMul r3 s0) (qMul r3 s0)))
        (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)))
        (qSub (qMul (qOfInt 3) (qSub qOne (qAdd (qMul c0 c0) (qMul s0 s0))))
          (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3)))) :=
      qRing_eq (env3z c0 s0 r3)
        (RExpr.sub (RExpr.sub (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (RExpr.mul (rV 2) (rV 1)) (RExpr.mul (rV 2) (rV 1))))
          (RExpr.sub (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0))) (rC 3)))
        (RExpr.sub (RExpr.mul (rC 3) (RExpr.sub (rC 1) (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))))
          (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))))
        (by decide)
    have hzsub : qEq (qSub (qMul (qOfInt 3) (qSub qOne (qAdd (qMul c0 c0) (qMul s0 s0))))
        (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3)))) qZero := by
      have hs : qEq (qSub (qMul (qOfInt 3) (qSub qOne (qAdd (qMul c0 c0) (qMul s0 s0))))
          (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3))))
          (qSub qZero qZero) := qEq_congr_sub hz1 hz2
      have hzz : qEq (qSub qZero qZero) qZero :=
        qRing_eq (fun _ => qZero) (RExpr.sub (rC 0) (rC 0)) (rC 0) (by decide)
      exact qEq_trans hs hzz
    exact qEq_trans hD hzsub
  have hsQ : qLt qZero (qSub (qMul c0 c0) (qMul (qMul r3 s0) (qMul r3 s0))) :=
    (OrderKit.qLt_congr (qEq_refl qZero) hsbeq).mpr hpos43
  have hsq : qLt (qMul (qMul r3 s0) (qMul r3 s0)) (qMul c0 c0) := Qubiticks.qLt_of_qLt_qZero_qSub hsQ
  have hposRS : qLt qZero (qMul r3 s0) := OrderKit.qMul_pos Hr0 Hs0
  exact OrderKit.qLt_of_sq_lt hposRS Hc0 hsq

/-- The cleared 4 c1^2 square and the Gen-2 positivity: 1 < 2 c1^2.  Uses
hkey: 1 - 2 s0^2 < 2 r3 c0 s0 to show (c0 + r3 s0)^2 > 2, hence 2 c1^2 > 1. -/
private theorem clear_gen2_sq (c0 s0 r3 : RatV3)
    (Hc : qEq (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
    (Hr : qEq (qMul r3 r3) (qOfInt 3))
    (hkey : qLt (qSub qOne (qMul (qOfInt 2) (qMul s0 s0))) (qMul (qMul (qOfInt 2) (qMul r3 c0)) s0)) :
    qLt qOne (qMul (qOfInt 2) (qMul (qMul qHalf (qSub (qNeg c0) (qMul r3 s0))) (qMul qHalf (qSub (qNeg c0) (qMul r3 s0))))) := by
  let X : RatV3 := qSub (qNeg c0) (qMul r3 s0)
  let T : RatV3 := qAdd c0 (qMul r3 s0)
  let c1 : RatV3 := qMul qHalf X
  change qLt qOne (qMul (qOfInt 2) (qMul c1 c1))
  have hXnegT : qEq X (qNeg T) :=
    qRing_eq (env3z c0 s0 r3)
      (RExpr.sub (RExpr.neg (rV 0)) (RExpr.mul (rV 2) (rV 1)))
      (RExpr.neg (RExpr.add (rV 0) (RExpr.mul (rV 2) (rV 1)))) (by decide)
  have h21 : qEq (qMul (qOfInt 2) qHalf) qOne := by decide
  have h2c1X : qEq (qMul (qOfInt 2) (qMul qHalf X)) X := by
    have ha : qEq (qMul (qOfInt 2) (qMul qHalf X)) (qMul (qMul (qOfInt 2) qHalf) X) :=
      qEq_symm (qMul_assoc (qOfInt 2) qHalf X)
    have hb : qEq (qMul (qMul (qOfInt 2) qHalf) X) (qMul qOne X) :=
      qEq_congr_mul h21 (qEq_refl X)
    have hc : qEq (qMul qOne X) X :=
      qRing_eq (fun i => if i = 0 then X else qZero) (RExpr.mul (rC 1) (rV 0)) (rV 0) (by decide)
    exact qEq_trans ha (qEq_trans hb hc)
  have h2c1negT : qEq (qMul (qOfInt 2) c1) (qNeg T) := qEq_trans h2c1X hXnegT
  have hSqD : qEq (qMul (qMul (qOfInt 2) c1) (qMul (qOfInt 2) c1)) (qMul (qNeg T) (qNeg T)) :=
    qEq_congr_mul h2c1negT h2c1negT
  have hL : qEq (qMul (qMul (qOfInt 2) c1) (qMul (qOfInt 2) c1)) (qMul (qOfInt 4) (qMul c1 c1)) :=
    qRing_eq (fun i => if i = 0 then c1 else qZero)
      (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (RExpr.mul (rC 2) (rV 0)))
      (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0))) (by decide)
  have hR : qEq (qMul (qNeg T) (qNeg T)) (qMul T T) :=
    qRing_eq (fun i => if i = 0 then T else qZero)
      (RExpr.mul (RExpr.neg (rV 0)) (RExpr.neg (rV 0)))
      (RExpr.mul (rV 0) (rV 0)) (by decide)
  have h4c1 : qEq (qMul (qOfInt 4) (qMul c1 c1)) (qMul T T) :=
    qEq_trans (qEq_symm hL) (qEq_trans hSqD hR)
  -- T² > 2, from the circle, r3² = 3 and hkey : 1 - 2 s0² < 2 r3 c0 s0
  let R : RatV3 := qMul (qMul (qOfInt 2) (qMul r3 c0)) s0
  let B : RatV3 := qSub qOne (qMul (qOfInt 2) (qMul s0 s0))
  have hRB : qLt qZero (qSub R B) := Qubiticks.qLt_qZero_qSub hkey
  have hre : qEq (qSub (qMul r3 r3) (qOfInt 3)) qZero := OrderKit.qSub_zero_of_eq Hr
  have hzA : qEq (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne) qZero := OrderKit.qSub_zero_of_eq Hc
  have hzB : qEq (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (qMul s0 s0)) hre) (qMul_zero _)
  have hzsum : qEq (qAdd (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
      (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3)))) qZero := by
    have hc2 : qEq (qAdd (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
        (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3)))) (qAdd qZero qZero) :=
      qEq_congr_add hzA hzB
    have hzz : qEq (qAdd qZero qZero) qZero :=
      qRing_eq (fun _ => qZero) (RExpr.add (rC 0) (rC 0)) (rC 0) (by decide)
    exact qEq_trans hc2 hzz
  have hD2 : qEq (qSub (qSub (qMul T T) (qOfInt 2)) (qSub R B))
      (qAdd (qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne)
        (qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3)))) :=
    qRing_eq (env3z c0 s0 r3)
      (RExpr.sub
        (RExpr.sub
          (RExpr.mul (RExpr.add (rV 0) (RExpr.mul (rV 2) (rV 1))) (RExpr.add (rV 0) (RExpr.mul (rV 2) (rV 1))))
          (rC 2))
        (RExpr.sub
          (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 2) (rV 0))) (rV 1))
          (RExpr.sub (rC 1) (RExpr.mul (rC 2) (RExpr.mul (rV 1) (rV 1))))))
      (RExpr.add
        (RExpr.sub (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))) (rC 1))
        (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))))
      (by decide)
  have hDRB : qEq (qSub (qMul T T) (qOfInt 2)) (qSub R B) :=
    OrderKit.qEq_of_sub_zero (qEq_trans hD2 hzsum)
  have hsq : qLt qZero (qSub (qMul T T) (qOfInt 2)) :=
    (OrderKit.qLt_congr (qEq_refl qZero) hDRB).mpr hRB
  have hT2 : qLt (qOfInt 2) (qMul T T) := Qubiticks.qLt_of_qLt_qZero_qSub hsq
  -- 2 < 4 c1², then clear the factor 2
  have h2lt : qLt (qOfInt 2) (qMul (qOfInt 4) (qMul c1 c1)) :=
    (OrderKit.qLt_congr (qEq_refl (qOfInt 2)) h4c1).mpr hT2
  have h4c1b : qEq (qMul (qOfInt 4) (qMul c1 c1)) (qMul (qMul (qOfInt 2) (qMul c1 c1)) (qOfInt 2)) :=
    qRing_eq (fun i => if i = 0 then c1 else qZero)
      (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0)))
      (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 0))) (rC 2)) (by decide)
  have hone : qEq (qMul qOne (qOfInt 2)) (qOfInt 2) :=
    qRing_eq (fun _ => qZero) (RExpr.mul (rC 1) (rC 2)) (rC 2) (by decide)
  have h2lt' : qLt (qMul qOne (qOfInt 2)) (qMul (qMul (qOfInt 2) (qMul c1 c1)) (qOfInt 2)) :=
    (OrderKit.qLt_congr hone h4c1b).mp h2lt
  exact OrderKit.qLt_cancel_mul_right (by decide : qLt qZero (qOfInt 2)) h2lt'
/-- The full Gen-1/2/3 ordered-field zone implication. -/
theorem T_LP_9_2_zone : T_LP_9_2_zone_stmt := by
  unfold T_LP_9_2_zone_stmt
  intro c0 s0 r3 Hc Hr Hc0 Hs0 Hr0 H3 Hcs
  let c1 : RatV3 := QB13.c1 c0 s0 r3
  let c2 : RatV3 := QB13.c2 c0 s0 r3
  let X : RatV3 := qSub (qNeg c0) (qMul r3 s0)
  let T : RatV3 := qAdd c0 (qMul r3 s0)
  let M : RatV3 := qSub (qMul r3 s0) c0
  let Y2 : RatV3 := qAdd (qNeg c0) (qMul r3 s0)
  let B : RatV3 := qSub qOne (qMul (qOfInt 2) (qMul s0 s0))
  let R : RatV3 := qMul (qMul (qOfInt 2) (qMul r3 c0)) s0
  let Z1 : RatV3 := qSub (qAdd (qMul c0 c0) (qMul s0 s0)) qOne
  let Z2 : RatV3 := qMul (qMul s0 s0) (qSub (qMul r3 r3) (qOfInt 3))
  -- 1. Gen-1 readout
  have hg1 : qLt qOne (qMul (qOfInt 2) (qMul c0 c0)) := clear_gen1 c0 H3
  -- Gen-2 positivity legs (shared by c1 < 0 and 1 < 2 c1^2)
  have hTpos : qLt qZero T := OrderKit.qAdd_pos Hc0 (OrderKit.qMul_pos Hr0 Hs0)
  have hNegT : qLt (qNeg T) qZero := (OrderKit.qNeg_lt_zero_iff T).mpr hTpos
  have hXnegT : qEq X (qNeg T) :=
    qRing_eq (env3z c0 s0 r3)
      (RExpr.sub (RExpr.neg (rV 0)) (RExpr.mul (rV 2) (rV 1)))
      (RExpr.neg (RExpr.add (rV 0) (RExpr.mul (rV 2) (rV 1)))) (by decide)
  have hXneg : qLt X qZero := (OrderKit.qLt_congr hXnegT (qEq_refl qZero)).mpr hNegT
  have hHalf : qLt qZero qHalf := by decide
  have hc1neg : qLt (qMul qHalf X) qZero := OrderKit.qMul_neg_of_pos_neg hHalf hXneg
  have hc1neg' : qLt c1 qZero := by
    change qLt (qMul qHalf X) qZero
    exact hc1neg
  have hBpos : qLt qZero B := clear_pos_one_sub_two_sq c0 s0 Hc H3
  have hRpos : qLt qZero R := clear_pos_two_r_cs c0 s0 r3 Hc0 Hs0 Hr0
  have hBr : qLt (qMul B B) (qMul R R) := clear_sq_bridge c0 s0 r3 Hc Hr Hc0 Hs0 Hr0 Hcs
  have hkey : qLt B R := OrderKit.qLt_of_sq_lt hBpos hRpos hBr
  have hg2 : qLt qOne (qMul (qOfInt 2) (qMul c1 c1)) := clear_gen2_sq c0 s0 r3 Hc Hr hkey
  -- Gen-3 root: r3 s0 < c0
  have hLow : qLt (qMul r3 s0) c0 := clear_low_r_s c0 s0 r3 Hc Hr Hc0 Hs0 Hr0 H3
  -- c2 < 0
  have hMpos : qLt qZero (qSub c0 (qMul r3 s0)) := (OrderKit.qSub_pos_iff (qMul r3 s0) c0).mpr hLow
  have hMneg : qLt (qNeg (qSub c0 (qMul r3 s0))) qZero := (OrderKit.qNeg_lt_zero_iff (qSub c0 (qMul r3 s0))).mpr hMpos
  have hM2eq : qEq M (qNeg (qSub c0 (qMul r3 s0))) :=
    qRing_eq (env3z c0 s0 r3)
      (RExpr.sub (RExpr.mul (rV 2) (rV 1)) (rV 0))
      (RExpr.neg (RExpr.sub (rV 0) (RExpr.mul (rV 2) (rV 1)))) (by decide)
  have hMneg' : qLt M qZero := (OrderKit.qLt_congr hM2eq (qEq_refl qZero)).mpr hMneg
  have hY2 : qEq Y2 M := qAdd_comm (qNeg c0) (qMul r3 s0)
  have h21 : qEq (qMul (qOfInt 2) qHalf) qOne := by decide
  have h2cc : qEq (qMul (qOfInt 2) (qMul qHalf Y2)) Y2 := by
    have ha : qEq (qMul (qOfInt 2) (qMul qHalf Y2)) (qMul (qMul (qOfInt 2) qHalf) Y2) :=
      qEq_symm (qMul_assoc (qOfInt 2) qHalf Y2)
    have hb : qEq (qMul (qMul (qOfInt 2) qHalf) Y2) (qMul qOne Y2) :=
      qEq_congr_mul h21 (qEq_refl Y2)
    have hcc : qEq (qMul qOne Y2) Y2 :=
      qRing_eq (fun i => if i = 0 then Y2 else qZero) (RExpr.mul (rC 1) (rV 0)) (rV 0) (by decide)
    exact qEq_trans ha (qEq_trans hb hcc)
  have h2c2 : qEq (qMul (qOfInt 2) c2) M := by
    change qEq (qMul (qOfInt 2) (qMul qHalf Y2)) M
    exact qEq_trans h2cc hY2
  have hcc2 : qEq c2 (qMul qHalf M) := by
    change qEq (qMul qHalf Y2) (qMul qHalf M)
    exact qEq_congr_mul (qEq_refl qHalf) hY2
  have hc2neg : qLt (qMul qHalf M) qZero := OrderKit.qMul_neg_of_pos_neg hHalf hMneg'
  have hc2neg' : qLt c2 qZero := (OrderKit.qLt_congr hcc2 (qEq_refl qZero)).mpr hc2neg
  -- 2 c2^2 < 1, via 2 - 4 c2^2 = (1 - 2 s0^2) + 2 r3 c0 s0 > 0
  have hSqD2 : qEq (qMul (qMul (qOfInt 2) c2) (qMul (qOfInt 2) c2)) (qMul M M) := qEq_congr_mul h2c2 h2c2
  have hL2 : qEq (qMul (qMul (qOfInt 2) c2) (qMul (qOfInt 2) c2)) (qMul (qOfInt 4) (qMul c2 c2)) :=
    qRing_eq (fun i => if i = 0 then c2 else qZero)
      (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (RExpr.mul (rC 2) (rV 0)))
      (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0))) (by decide)
  have h4c2M : qEq (qMul (qOfInt 4) (qMul c2 c2)) (qMul M M) := qEq_trans (qEq_symm hL2) hSqD2
  have h4c2psi : qEq (qMul (qOfInt 4) (qMul c2 c2)) (psiC2 c0 s0 r3) := h4c2M
  have hid2 := T_LP_9_2_identities.2.1 c0 s0 r3
  have h2minus : qEq (qSub (qOfInt 2) (qMul (qOfInt 4) (qMul c2 c2))) (qSub (qOfInt 2) (psiC2 c0 s0 r3)) :=
    qEq_congr_sub (qEq_refl (qOfInt 2)) h4c2psi
  have hzA : qEq Z1 qZero := OrderKit.qSub_zero_of_eq Hc
  have hzB : qEq Z2 qZero := qEq_trans (qEq_congr_mul (qEq_refl (qMul s0 s0)) (OrderKit.qSub_zero_of_eq Hr)) (qMul_zero _)
  have hstep1 : qEq (qSub (qSub (qAdd B R) Z1) Z2) (qSub (qSub (qAdd B R) qZero) qZero) :=
    qEq_congr_sub (qEq_congr_sub (qEq_refl (qAdd B R)) hzA) hzB
  have hstep2 : qEq (qSub (qSub (qAdd B R) qZero) qZero) (qAdd B R) :=
    qRing_eq (fun i => if i = 0 then (qAdd B R) else qZero)
      (RExpr.sub (RExpr.sub (rV 0) (rC 0)) (rC 0)) (rV 0) (by decide)
  have hred : qEq (qSub (qSub (qAdd B R) Z1) Z2) (qAdd B R) := qEq_trans hstep1 hstep2
  have h24 : qEq (qSub (qOfInt 2) (qMul (qOfInt 4) (qMul c2 c2))) (qAdd B R) :=
    qEq_trans h2minus (qEq_trans hid2 hred)
  have hBpR : qLt qZero (qAdd B R) := OrderKit.qAdd_pos hBpos hRpos
  have h2mpos : qLt qZero (qSub (qOfInt 2) (qMul (qOfInt 4) (qMul c2 c2))) :=
    (OrderKit.qLt_congr (qEq_refl qZero) h24).mpr hBpR
  have h4lt2 : qLt (qMul (qOfInt 4) (qMul c2 c2)) (qOfInt 2) :=
    (OrderKit.qSub_pos_iff (qMul (qOfInt 4) (qMul c2 c2)) (qOfInt 2)).mp h2mpos
  have h4c2b : qEq (qMul (qOfInt 4) (qMul c2 c2)) (qMul (qMul (qOfInt 2) (qMul c2 c2)) (qOfInt 2)) :=
    qRing_eq (fun i => if i = 0 then c2 else qZero)
      (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0)))
      (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 0))) (rC 2)) (by decide)
  have hone2 : qEq (qMul qOne (qOfInt 2)) (qOfInt 2) :=
    qRing_eq (fun _ => qZero) (RExpr.mul (rC 1) (rC 2)) (rC 2) (by decide)
  have h2lt1 : qLt (qMul (qMul (qOfInt 2) (qMul c2 c2)) (qOfInt 2)) (qMul qOne (qOfInt 2)) :=
    (OrderKit.qLt_congr h4c2b (qEq_symm hone2)).mp h4lt2
  have hg3 : qLt (qMul (qOfInt 2) (qMul c2 c2)) qOne :=
    OrderKit.qLt_cancel_mul_right (by decide : qLt qZero (qOfInt 2)) h2lt1
  exact ⟨hg1, hc1neg', hg2, hc2neg', hg3⟩

theorem T_LP_9_3_entanglement : T_LP_9_3_entanglement_stmt := by
  unfold T_LP_9_3_entanglement_stmt
  unfold tUpA tUpB tUpC tDownA tDownB tDownC
  unfold LP6.s12 LP6.q2_9
  decide

theorem T_LP_9_3_scale : T_LP_9_3_scale_stmt := by
  unfold T_LP_9_3_scale_stmt
  unfold norm6 norm5 qBTenNinths qB60
  decide



/-! ## LP.9.2 cut-level channel lifts (cosine clauses) -/

private theorem lg_hhi (d : RatV3) :
    cLe (cSub CutTrigKit.piSixth (ofRat d)) (ofRat (qSub (qMul qBSixthA piHi) d)) := by
  have hle : cLe CutTrigKit.piSixth (ofRat (bt3Ratio 21 40 (by decide))) := CutTrigKit.piSixth_upper_21_40
  have heq : qEq (bt3Ratio 21 40 (by decide)) (qMul qBSixthA piHi) := by decide
  have hceq : cEq (ofRat (bt3Ratio 21 40 (by decide))) (ofRat (qMul qBSixthA piHi)) :=
    bt2m_ofRat_congr heq
  have hle' : cLe CutTrigKit.piSixth (ofRat (qMul qBSixthA piHi)) :=
    bt2_cLe_of_cEq_right hceq hle
  exact CutTrigKit.cSub_ofRat_le (Y := CutTrigKit.piSixth) (hi := qMul qBSixthA piHi) (d := d) hle'

private theorem lg_hlo (d : RatV3) :
    cLe (ofRat (qSub (qMul qBSixthA piLo) d)) (cSub CutTrigKit.piSixth (ofRat d)) := by
  have hle : cLe (ofRat (bt3Ratio 157 300 (by decide))) CutTrigKit.piSixth := CutTrigKit.piSixth_lower_157_300
  have heq : qEq (bt3Ratio 157 300 (by decide)) (qMul qBSixthA piLo) := by decide
  have hceq : cEq (ofRat (bt3Ratio 157 300 (by decide))) (ofRat (qMul qBSixthA piLo)) :=
    bt2m_ofRat_congr heq
  have hle' : cLe (ofRat (qMul qBSixthA piLo)) CutTrigKit.piSixth :=
    bt2_cLe_of_cEq hceq hle
  exact CutTrigKit.ofRat_le_cSub (Y := CutTrigKit.piSixth) (lo := qMul qBSixthA piLo) (d := d) hle'

private theorem lg_cos_channel (d : RatV3) (hlo0 : qLt qZero (qSub (qMul qBSixthA piLo) d))
    (hhi2 : qLe (qSub (qMul qBSixthA piHi) d) qTwo) :
    cLe (ofRat (cosLo d)) (cosCut (cSub CutTrigKit.piSixth (ofRat d))) := by
  have h1 : cLe (ofRat (cosLo d)) (cosRatCut (qSub (qMul qBSixthA piHi) d)) := by
    change cLe (ofRat (cosSum 3 (qSub (qMul qBSixthA piHi) d))) (cosRatCut (qSub (qMul qBSixthA piHi) d))
    exact btsr_cos_low 1 (qSub (qMul qBSixthA piHi) d)
  let theta : Cut := cSub CutTrigKit.piSixth (ofRat d)
  have thetaReal : IsReal theta := CutTrigKit.piSixth_sub_delta_isReal d
  let lo : RatV3 := qSub (qMul qBSixthA piLo) d
  let hi : RatV3 := qSub (qMul qBSixthA piHi) d
  have htr := CutTrigKit.cosCut_between_of_rat_bounds theta thetaReal lo hi hlo0 hhi2 (lg_hlo d) (lg_hhi d)
  exact btl2_cLe_trans h1 htr.1

/-- **`T.LP.9.5`** the four-channel cut-level cosine lower lifts. -/
theorem T_LP_9_2_cut_lifts : T_LP_9_2_cut_lifts_stmt := by
  unfold T_LP_9_2_cut_lifts_stmt
  constructor
  · constructor
    · exact lg_cos_channel d1 (by decide) (by decide)
    · exact lg_cos_channel d2 (by decide) (by decide)
  · constructor
    · exact lg_cos_channel d3 (by decide) (by decide)
    · exact lg_cos_channel d4 (by decide) (by decide)


/-! ## LP.9.2 cut-level channel lifts (sine clauses) -/

/-- **`T.LP.9.2`** the four-channel cut-level sine lower lifts: the complement
identity at theta = piSixth - delta, phi = piThird + delta, then
`cosCut_between_of_rat_bounds` at phi and `btsr_cos_low 1`. -/
theorem T_LP_9_2_sine_lifts : T_LP_9_2_sine_lifts_stmt := by
  unfold T_LP_9_2_sine_lifts_stmt
  constructor
  · constructor
    · exact CutTrigKit.sinCut_piSixth_sub_lower (by decide : qLe qZero d1)
        (by decide : qLt (qAdd (bt3Ratio 21 20 (by decide)) d1) qTwo)
    · exact CutTrigKit.sinCut_piSixth_sub_lower (by decide : qLe qZero d2)
        (by decide : qLt (qAdd (bt3Ratio 21 20 (by decide)) d2) qTwo)
  · constructor
    · exact CutTrigKit.sinCut_piSixth_sub_lower (by decide : qLe qZero d3)
        (by decide : qLt (qAdd (bt3Ratio 21 20 (by decide)) d3) qTwo)
    · exact CutTrigKit.sinCut_piSixth_sub_lower (by decide : qLe qZero d4)
        (by decide : qLt (qAdd (bt3Ratio 21 20 (by decide)) d4) qTwo)

/-- **`T.LP.9.2`** the four-channel sine plateau certificates, kernel-decided. -/
theorem T_LP_9_2_sine_checks : T_LP_9_2_sine_checks_stmt := by
  unfold T_LP_9_2_sine_checks_stmt
  unfold d1 d2 d3 d4
  decide


end LP9
end Qubiticks