import Qubiticks.Era1.Strata3_Leptonic.LP6_FlavorSeesawAndOrientationA_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Proofs
import Qubiticks.Era1.Strata3_Leptonic.LP4_StoneReadoutClosure_Proofs
import Qubiticks.Core.RingKit

/-!
Era 1 - Strata 3 (Leptonic) - LP.6 - flavor seesaw and Orientation A:
PROOFS.

The characteristic, level-repulsion and mixing certificates, the Gaussian
rotation identities, the lapse split and the two CKM triangle laws are
certified by the RingKit reflection `qRing_eq`; the concrete witnesses are
kernel-decided.  No choice, no division, no floats.  The rational Wolfenstein
and Koide shares are referenced from the committed `QB2.deltaL`/`QB2.deltaQ`
(D.QB.2.4), `QB7.sin2Delta`/`QB7.cosThetaB` (D.QB.7.2, D.QB.7.1) and
`LP4.deltaM` / `T.LP.4.1` modules; the Wolfenstein CKM parameterisation itself
is evaluated on the committed shares; the s12/s23/s13 ladder is now derived from the LP11 one-tick Markov chain on the computed partition 54 = 9 + 18 + 27.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace LP6

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else e

private def qenv6 (a b c d e f : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else if i = 4 then e else f

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private theorem qEq_iff_qSub_zero (a b : RatV3) :
    qEq a b ↔ qEq (qSub a b) qZero := by
  constructor
  · intro h
    exact qEq_trans (qEq_congr_sub h (qEq_refl b)) (qSub_self b)
  · intro h
    have h1 : qEq (qAdd (qSub a b) b) (qAdd qZero b) :=
      qEq_congr_add h (qEq_refl b)
    have h2 : qEq (qAdd (qSub a b) b) a := qAdd_sub_cancel a b
    have h3 : qEq (qAdd qZero b) b := qZero_add b
    exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)

private theorem qEq_zero_mul (x : RatV3) : qEq (qMul qZero x) qZero :=
  qEq_trans (qMul_comm qZero x) (qMul_zero x)

private theorem qEq_zero_mul_of_left {a : RatV3} (h : qEq a qZero) (x : RatV3) :
    qEq (qMul a x) qZero := by
  have hm : qEq (qMul a x) (qMul qZero x) := qEq_congr_mul h (qEq_refl x)
  exact qEq_trans hm (qEq_zero_mul x)

private theorem qEq_zero_mul_of_right (x : RatV3) {a : RatV3} (h : qEq a qZero) :
    qEq (qMul x a) qZero := by
  have hm : qEq (qMul x a) (qMul x qZero) := qEq_congr_mul (qEq_refl x) h
  exact qEq_trans hm (qMul_zero x)

/-! ## Section 1: the Cabibbo seesaw -/

private theorem charZ_expand (z1 z2 h x : RatV3) :
    qEq (charZ z1 z2 h x)
      (qAdd (qSub (qMul x x) (qMul (qAdd z1 z2) x))
        (qSub (qMul z1 z2) (qMul h h))) := by
  unfold charZ
  exact qRing_eq (qenv4 z1 z2 h x)
    (RExpr.sub
      (RExpr.mul (RExpr.sub (rV 0) (rV 3)) (RExpr.sub (rV 1) (rV 3)))
      (RExpr.mul (rV 2) (rV 2)))
    (RExpr.add
      (RExpr.sub (RExpr.mul (rV 3) (rV 3))
        (RExpr.mul (RExpr.add (rV 0) (rV 1)) (rV 3)))
      (RExpr.sub (RExpr.mul (rV 0) (rV 1)) (RExpr.mul (rV 2) (rV 2))))
    rfl

private theorem repulsion_cert (z1 z2 h lm lp : RatV3) :
    qEq
      (qSub (qMul (qSub lp lm) (qSub lp lm))
        (qAdd (qMul (qSub z2 z1) (qSub z2 z1))
          (qMul (qOfInt 4) (qMul h h))))
      (qSub
        (qSub (qMul (qAdd lp lm) (qAdd lp lm))
          (qMul (qAdd z1 z2) (qAdd z1 z2)))
        (qMul (qOfInt 4)
          (qSub (qMul lm lp) (qSub (qMul z1 z2) (qMul h h))))) := by
  exact qRing_eq (qenv5 z1 z2 h lm lp)
    (RExpr.sub
      (RExpr.mul (RExpr.sub (rV 4) (rV 3)) (RExpr.sub (rV 4) (rV 3)))
      (RExpr.add
        (RExpr.mul (RExpr.sub (rV 1) (rV 0)) (RExpr.sub (rV 1) (rV 0)))
        (RExpr.mul (rC 4) (RExpr.mul (rV 2) (rV 2)))))
    (RExpr.sub
      (RExpr.sub
        (RExpr.mul (RExpr.add (rV 4) (rV 3)) (RExpr.add (rV 4) (rV 3)))
        (RExpr.mul (RExpr.add (rV 0) (rV 1)) (RExpr.add (rV 0) (rV 1))))
      (RExpr.mul (rC 4)
        (RExpr.sub
          (RExpr.mul (rV 3) (rV 4))
          (RExpr.sub (RExpr.mul (rV 0) (rV 1)) (RExpr.mul (rV 2) (rV 2))))))
    rfl

private theorem repulsion_vieta (z1 z2 h lm lp : RatV3)
    (h1 : qEq (qAdd lm lp) (qAdd z1 z2))
    (h2 : qEq (qMul lm lp) (qSub (qMul z1 z2) (qMul h h))) :
    qEq (qMul (qSub lp lm) (qSub lp lm))
      (qAdd (qMul (qSub z2 z1) (qSub z2 z1))
        (qMul (qOfInt 4) (qMul h h))) := by
  let A : RatV3 :=
    qSub (qMul (qAdd lp lm) (qAdd lp lm))
      (qMul (qAdd z1 z2) (qAdd z1 z2))
  let B : RatV3 :=
    qSub (qMul lm lp) (qSub (qMul z1 z2) (qMul h h))
  have hAz : qEq A qZero := by
    have h1' : qEq (qAdd lp lm) (qAdd z1 z2) :=
      qEq_trans (qAdd_comm lp lm) h1
    have hsq : qEq (qMul (qAdd lp lm) (qAdd lp lm))
        (qMul (qAdd z1 z2) (qAdd z1 z2)) :=
      qEq_congr_mul h1' h1'
    have hsub := qEq_congr_sub hsq (qEq_refl (qMul (qAdd z1 z2) (qAdd z1 z2)))
    exact qEq_trans hsub (qSub_self _)
  have hBz : qEq B qZero := by
    have hsub := qEq_congr_sub h2 (qEq_refl (qSub (qMul z1 z2) (qMul h h)))
    exact qEq_trans hsub (qSub_self _)
  have h4Bz : qEq (qMul (qOfInt 4) B) qZero :=
    qEq_zero_mul_of_right (qOfInt 4) hBz
  have hRz : qEq (qSub A (qMul (qOfInt 4) B)) qZero := by
    have hsub := qEq_congr_sub hAz h4Bz
    exact qEq_trans hsub (qSub_self qZero)
  have hcert := repulsion_cert z1 z2 h lm lp
  have hDz : qEq
      (qSub (qMul (qSub lp lm) (qSub lp lm))
        (qAdd (qMul (qSub z2 z1) (qSub z2 z1))
          (qMul (qOfInt 4) (qMul h h)))) qZero :=
    qEq_trans hcert hRz
  exact (qEq_iff_qSub_zero _ _).mpr hDz

private theorem mixing_cert (z1 z2 h c s lm : RatV3) :
    qEq
      (qSub (qMul h (qSub (qMul c c) (qMul s s)))
        (qMul (qMul (qSub z2 z1) c) s))
      (qAdd
        (qMul c (qSub (qMul h c) (qMul (qSub z2 lm) s)))
        (qMul s (qSub (qMul (qSub z1 lm) c) (qMul h s)))) := by
  exact qRing_eq (qenv6 z1 z2 h c s lm)
    (RExpr.sub
      (RExpr.mul (rV 2)
        (RExpr.sub (RExpr.mul (rV 3) (rV 3)) (RExpr.mul (rV 4) (rV 4))))
      (RExpr.mul
        (RExpr.mul (RExpr.sub (rV 1) (rV 0)) (rV 3)) (rV 4)))
    (RExpr.add
      (RExpr.mul (rV 3)
        (RExpr.sub (RExpr.mul (rV 2) (rV 3))
          (RExpr.mul (RExpr.sub (rV 1) (rV 5)) (rV 4))))
      (RExpr.mul (rV 4)
        (RExpr.sub (RExpr.mul (RExpr.sub (rV 0) (rV 5)) (rV 3))
          (RExpr.mul (rV 2) (rV 4)))))
    rfl

private theorem mixing_imply (z1 z2 h c s lm : RatV3)
    (hA : qEq (qMul (qSub z1 lm) c) (qMul h s))
    (hB : qEq (qMul h c) (qMul (qSub z2 lm) s)) :
    qEq (qMul h (qSub (qMul c c) (qMul s s)))
      (qMul (qMul (qSub z2 z1) c) s) := by
  let A : RatV3 := qSub (qMul h c) (qMul (qSub z2 lm) s)
  let B : RatV3 := qSub (qMul (qSub z1 lm) c) (qMul h s)
  have hAz : qEq A qZero := by
    have hsub := qEq_congr_sub hB (qEq_refl (qMul (qSub z2 lm) s))
    exact qEq_trans hsub (qSub_self _)
  have hBz : qEq B qZero := by
    have hsub := qEq_congr_sub hA (qEq_refl (qMul h s))
    exact qEq_trans hsub (qSub_self _)
  have hcA : qEq (qMul c A) qZero := qEq_zero_mul_of_right c hAz
  have hsB : qEq (qMul s B) qZero := qEq_zero_mul_of_right s hBz
  have hRz : qEq (qAdd (qMul c A) (qMul s B)) qZero := by
    have hsum := qEq_congr_add hcA hsB
    exact qEq_trans hsum (qZero_add qZero)
  have hcert := mixing_cert z1 z2 h c s lm
  have hDz : qEq
      (qSub (qMul h (qSub (qMul c c) (qMul s s)))
        (qMul (qMul (qSub z2 z1) c) s)) qZero :=
    qEq_trans hcert hRz
  exact (qEq_iff_qSub_zero _ _).mpr hDz

/-- **`T.LP.6.1`** the Cabibbo seesaw, the level-repulsion and mixing
certificates and the up-quark witness. -/
theorem LP6_cabibbo_seesaw_and_up_quark_flip :
    LP6_cabibbo_seesaw_and_up_quark_flip_stmt := by
  unfold LP6_cabibbo_seesaw_and_up_quark_flip_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z1 z2 h x
    exact charZ_expand z1 z2 h x
  · intro z1 z2 h lm lp
    exact repulsion_cert z1 z2 h lm lp
  · intro z1 z2 h lm lp h1 h2
    exact repulsion_vieta z1 z2 h lm lp h1 h2
  · intro z1 z2 h c s lm
    exact mixing_cert z1 z2 h c s lm
  · intro z1 z2 h c s lm hA hB
    exact mixing_imply z1 z2 h c s lm hA hB
  · decide

/-! ## Section 2: the two-phase orientation A selection -/

private theorem rot_minus (c s : RatV3) :
    gEq (rot3pi2 (c, qNeg s)) (qNeg s, qNeg c) := by
  constructor
  · unfold rot3pi2 gMul gNeg gI
    exact qRing_eq (qenv2 c s)
      (RExpr.sub
        (RExpr.mul (RExpr.neg (rC 0)) (rV 0))
        (RExpr.mul (RExpr.neg (rC 1)) (RExpr.neg (rV 1))))
      (RExpr.neg (rV 1)) rfl
  · unfold rot3pi2 gMul gNeg gI
    exact qRing_eq (qenv2 c s)
      (RExpr.add
        (RExpr.mul (RExpr.neg (rC 0)) (RExpr.neg (rV 1)))
        (RExpr.mul (RExpr.neg (rC 1)) (rV 0)))
      (RExpr.neg (rV 0)) rfl

private theorem rot_plus (c s : RatV3) :
    gEq (rot3pi2 (c, s)) (s, qNeg c) := by
  constructor
  · unfold rot3pi2 gMul gNeg gI
    exact qRing_eq (qenv2 c s)
      (RExpr.sub
        (RExpr.mul (RExpr.neg (rC 0)) (rV 0))
        (RExpr.mul (RExpr.neg (rC 1)) (rV 1)))
      (rV 1) rfl
  · unfold rot3pi2 gMul gNeg gI
    exact qRing_eq (qenv2 c s)
      (RExpr.add
        (RExpr.mul (RExpr.neg (rC 0)) (rV 1))
        (RExpr.mul (RExpr.neg (rC 1)) (rV 0)))
      (RExpr.neg (rV 0)) rfl

private theorem two_quarter : qEq (qMul (qOfInt 2) qQuarter) qHalf := by
  decide

private theorem lapse_sum (s : RatV3) :
    qEq (qAdd (epsA s) (epsB s)) qHalf := by
  have h : qEq (qAdd (epsA s) (epsB s)) (qMul (qOfInt 2) qQuarter) := by
    unfold epsA epsB
    exact qRing_eq (qenv2 s qQuarter)
      (RExpr.add
        (RExpr.mul (RExpr.add (rC 1) (rV 0)) (rV 1))
        (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (rV 1)))
      (RExpr.mul (rC 2) (rV 1)) rfl
  exact qEq_trans h two_quarter

private theorem lapse_diff (s : RatV3) :
    qEq (qSub (epsA s) (epsB s)) (qMul s qHalf) := by
  have h : qEq (qSub (epsA s) (epsB s))
      (qMul s (qMul (qOfInt 2) qQuarter)) := by
    unfold epsA epsB
    exact qRing_eq (qenv2 s qQuarter)
      (RExpr.sub
        (RExpr.mul (RExpr.add (rC 1) (rV 0)) (rV 1))
        (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (rV 1)))
      (RExpr.mul (rV 0) (RExpr.mul (rC 2) (rV 1))) rfl
  exact qEq_trans h (qEq_congr_mul (qEq_refl s) two_quarter)

private theorem qLt_qZero_mul_quarter (s : RatV3) (h : qLt qZero s) :
    qLt qZero (qMul s qQuarter) := by
  rw [qLt_qZero_iff] at h ⊢
  unfold qMul qQuarter
  simpa using h

private theorem lapse_ineq (s : RatV3) (hs : qLt qZero s) :
    qLt (epsB s) qQuarter ∧ qLt qQuarter (epsA s) := by
  constructor
  · have hsub : qEq (qSub qQuarter (epsB s)) (qMul s qQuarter) := by
      unfold epsB
      exact qRing_eq (qenv2 s qQuarter)
        (RExpr.sub (rV 1)
          (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (rV 1)))
        (RExpr.mul (rV 0) (rV 1)) rfl
    have hpos : qLt qZero (qMul s qQuarter) :=
      qLt_qZero_mul_quarter s hs
    have hpos' : qLt qZero (qSub qQuarter (epsB s)) :=
      qLt_congr_left (qEq_symm hsub) hpos
    exact qLt_of_qLt_qZero_qSub hpos'
  · have hsub : qEq (qSub (epsA s) qQuarter) (qMul s qQuarter) := by
      unfold epsA
      exact qRing_eq (qenv2 s qQuarter)
        (RExpr.sub
          (RExpr.mul (RExpr.add (rC 1) (rV 0)) (rV 1)) (rV 1))
        (RExpr.mul (rV 0) (rV 1)) rfl
    have hpos : qLt qZero (qMul s qQuarter) :=
      qLt_qZero_mul_quarter s hs
    have hpos' : qLt qZero (qSub (epsA s) qQuarter) :=
      qLt_congr_left (qEq_symm hsub) hpos
    exact qLt_of_qLt_qZero_qSub hpos'

/-- **`T.LP.6.2`** the 3*pi/2 orientation flips, the lapse split and the
electron vacuum bounds. -/
theorem LP6_two_phase_orientation_a_selection :
    LP6_two_phase_orientation_a_selection_stmt := by
  unfold LP6_two_phase_orientation_a_selection_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c s
    exact rot_minus c s
  · intro c s
    exact rot_plus c s
  · intro s
    exact lapse_sum s
  · intro s
    exact lapse_diff s
  · intro s hs
    exact lapse_ineq s hs
  · decide

/-! ## Section 3: the CKM unitarity triangle and the Jarlskog bracket -/

private theorem ckm_base (rho eta : RatV3) :
    qEq (qSub (rt2 rho eta) (rb2 rho eta))
      (qSub qOne (qMul (qOfInt 2) rho)) := by
  unfold rt2 rb2
  exact qRing_eq (qenv2 rho eta)
    (RExpr.sub
      (RExpr.add
        (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (RExpr.sub (rC 1) (rV 0)))
        (RExpr.mul (rV 1) (rV 1)))
      (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
    (RExpr.sub (rC 1) (RExpr.mul (rC 2) (rV 0)))
    rfl

private theorem ckm_heron (rho eta : RatV3) :
    qEq
      (qSub (qMul (qOfInt 4) (rb2 rho eta))
        (qMul
          (qSub (qAdd qOne (rb2 rho eta)) (rt2 rho eta))
          (qSub (qAdd qOne (rb2 rho eta)) (rt2 rho eta))))
      (qMul (qOfInt 4) (qMul eta eta)) := by
  unfold rt2 rb2
  exact qRing_eq (qenv2 rho eta)
    (RExpr.sub
      (RExpr.mul (rC 4)
        (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
      (RExpr.mul
        (RExpr.sub
          (RExpr.add (rC 1)
            (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
          (RExpr.add
            (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (RExpr.sub (rC 1) (rV 0)))
            (RExpr.mul (rV 1) (rV 1))))
        (RExpr.sub
          (RExpr.add (rC 1)
            (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
          (RExpr.add
            (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (RExpr.sub (rC 1) (rV 0)))
            (RExpr.mul (rV 1) (rV 1))))))
    (RExpr.mul (rC 4) (RExpr.mul (rV 1) (rV 1)))
    rfl

/-- **`T.LP.6.3`** the CKM unitarity-triangle Heron law, the Wolfenstein and
Jarlskog shares and the 54 scale lock. -/
theorem LP6_ckm_unitarity_jarlskog_and_scale_lock :
    LP6_ckm_unitarity_jarlskog_and_scale_lock_stmt := by
  unfold LP6_ckm_unitarity_jarlskog_and_scale_lock_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rho eta
    exact ckm_base rho eta
  · intro rho eta
    exact ckm_heron rho eta
  · decide
  · decide
  · decide
  · decide
  · decide

end LP6

end Qubiticks
