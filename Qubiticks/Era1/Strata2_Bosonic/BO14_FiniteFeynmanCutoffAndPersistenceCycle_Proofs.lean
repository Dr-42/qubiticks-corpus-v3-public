import Qubiticks.Era1.Strata2_Bosonic.BO14_FiniteFeynmanCutoffAndPersistenceCycle_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO6_LuminousCarrierAndRelativisticEM_Proofs
import Qubiticks.Core.RingKit

/-!
Era 1 - Strata 2 (Bosonic) - BO.14 - finite Feynman cutoff and the persistence cycle:
PROOFS.

The persistence/lapse certificate and the four-step telescoping identity are
certified by the RingKit reflection `qRing_eq`; the finite path-space ladder,
the SM charge-squared sum, the Landau-pole margin (including the internal
`137 < 1/alpha_0` closure from the committed `pi` and `ln 3` brackets) and the
self-energy bound are kernel-decided.  No choice, no division, no floats.  The
`T.BO.6.5`, `T.BT.3.1` and `T.BT.3.2` brackets are imported for provenance /
citation; the QED readout formulas themselves remain external textbook imports.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO14

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and zero-product helpers -/

private def qenv1 (a : RatV3) : Nat → RatV3 :=
  fun _ => a

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else e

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

/-! ## Section 1: the persistence / 10:6 lapse certificate -/

private theorem poly_cert (L Mbar Eh Ml : RatV3) :
    qEq
      (qSub (qMul (qOfInt 5) (qMul Eh Eh))
        (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml)))
      (qAdd
        (qMul (qOfInt 5)
          (qMul (qSub Eh (qMul L Mbar)) (qAdd Eh (qMul L Mbar))))
        (qMul (qMul L L)
          (qSub (qMul (qOfInt 5) (qMul Mbar Mbar))
            (qMul (qOfInt 8) (qMul Ml Ml))))) := by
  exact qRing_eq (qenv4 L Mbar Eh Ml)
    (RExpr.sub
      (RExpr.mul (rC 5) (RExpr.mul (rV 2) (rV 2)))
      (RExpr.mul
        (RExpr.mul (rC 8) (RExpr.mul (rV 0) (rV 0)))
        (RExpr.mul (rV 3) (rV 3))))
    (RExpr.add
      (RExpr.mul (rC 5)
        (RExpr.mul
          (RExpr.sub (rV 2) (RExpr.mul (rV 0) (rV 1)))
          (RExpr.add (rV 2) (RExpr.mul (rV 0) (rV 1)))))
      (RExpr.mul
        (RExpr.mul (rV 0) (rV 0))
        (RExpr.sub
          (RExpr.mul (rC 5) (RExpr.mul (rV 1) (rV 1)))
          (RExpr.mul (rC 8) (RExpr.mul (rV 3) (rV 3))))))
    rfl

private theorem persist_lapse (L Mbar Eh Ml : RatV3)
    (h1 : persistEq L Mbar Eh) (h2 : lapse10_6Eq Ml Mbar) :
    qEq (qMul (qOfInt 5) (qMul Eh Eh))
      (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml)) := by
  let A : RatV3 :=
    qMul (qOfInt 5)
      (qMul (qSub Eh (qMul L Mbar)) (qAdd Eh (qMul L Mbar)))
  let B : RatV3 :=
    qMul (qMul L L)
      (qSub (qMul (qOfInt 5) (qMul Mbar Mbar))
        (qMul (qOfInt 8) (qMul Ml Ml)))
  have h1s : qEq Eh (qMul L Mbar) := qEq_symm h1
  have h1z : qEq (qSub Eh (qMul L Mbar)) qZero := by
    exact (qEq_iff_qSub_zero Eh (qMul L Mbar)).mp h1s
  have h2s : qEq (qMul (qOfInt 5) (qMul Mbar Mbar))
      (qMul (qOfInt 8) (qMul Ml Ml)) := qEq_symm h2
  have h2z : qEq
      (qSub (qMul (qOfInt 5) (qMul Mbar Mbar))
        (qMul (qOfInt 8) (qMul Ml Ml))) qZero := by
    exact (qEq_iff_qSub_zero _ _).mp h2s
  have hAz : qEq A qZero := by
    have hz1 : qEq
        (qMul (qSub Eh (qMul L Mbar)) (qAdd Eh (qMul L Mbar))) qZero :=
      qEq_zero_mul_of_left h1z (qAdd Eh (qMul L Mbar))
    exact qEq_zero_mul_of_right (qOfInt 5) hz1
  have hBz : qEq B qZero := by
    exact qEq_zero_mul_of_right (qMul L L) h2z
  have hsum : qEq (qAdd A B) (qAdd qZero qZero) := qEq_congr_add hAz hBz
  have hRz : qEq (qAdd A B) qZero :=
    qEq_trans hsum (qZero_add qZero)
  have hcert := poly_cert L Mbar Eh Ml
  have hLz : qEq
      (qSub (qMul (qOfInt 5) (qMul Eh Eh))
        (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml))) qZero :=
    qEq_trans hcert hRz
  exact (qEq_iff_qSub_zero _ _).mpr hLz

private theorem dressing (L Mbar Eh EhD Ml del : RatV3)
    (hE : qEq EhD (qMul Eh (qAdd qOne del)))
    (hmain : qEq (qMul (qOfInt 5) (qMul Eh Eh))
      (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml))) :
    qEq (qMul (qOfInt 5) (qMul EhD EhD))
      (qMul
        (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml))
        (qMul (qAdd qOne del) (qAdd qOne del))) := by
  let A : RatV3 := qAdd qOne del
  have hEE : qEq (qMul EhD EhD) (qMul (qMul Eh A) (qMul Eh A)) :=
    qEq_congr_mul hE hE
  have hArr : qEq (qMul (qMul Eh A) (qMul Eh A))
      (qMul (qMul Eh Eh) (qMul A A)) := by
    exact qRing_eq (qenv2 Eh A)
      (RExpr.mul (RExpr.mul (rV 0) (rV 1)) (RExpr.mul (rV 0) (rV 1)))
      (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
      rfl
  have hEh2 : qEq (qMul EhD EhD) (qMul (qMul Eh Eh) (qMul A A)) :=
    qEq_trans hEE hArr
  have h5 : qEq (qMul (qOfInt 5) (qMul EhD EhD))
      (qMul (qOfInt 5) (qMul (qMul Eh Eh) (qMul A A))) :=
    qEq_congr_mul (qEq_refl (qOfInt 5)) hEh2
  have hassoc : qEq
      (qMul (qOfInt 5) (qMul (qMul Eh Eh) (qMul A A)))
      (qMul (qMul (qOfInt 5) (qMul Eh Eh)) (qMul A A)) := by
    exact qRing_eq (qenv2 Eh A)
      (RExpr.mul (rC 5)
        (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
      (RExpr.mul
        (RExpr.mul (rC 5) (RExpr.mul (rV 0) (rV 0)))
        (RExpr.mul (rV 1) (rV 1)))
      rfl
  have hmul : qEq
      (qMul (qMul (qOfInt 5) (qMul Eh Eh)) (qMul A A))
      (qMul (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml))
        (qMul A A)) :=
    qEq_congr_mul hmain (qEq_refl (qMul A A))
  exact qEq_trans h5 (qEq_trans hassoc hmul)

/-- **`T.BO.14.1`** the finite path space, the persistence/lapse certificate
and the radiative dressing covariance. -/
theorem BO14_channel_path_space_and_persistence_lapse :
    BO14_channel_path_space_and_persistence_lapse_stmt := by
  unfold BO14_channel_path_space_and_persistence_lapse_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro L Mbar Eh Ml
    exact poly_cert L Mbar Eh Ml
  · intro L Mbar Eh Ml h1 h2
    exact persist_lapse L Mbar Eh Ml h1 h2
  · intro L Mbar Eh EhD Ml del hE hmain
    exact dressing L Mbar Eh EhD Ml del hE hmain
  · decide
  · intro f
    rfl
  · decide

/-- **T.BO.14.1 saturation-span** the Rung-0 to D-minus 64-bit capacity span:
D_tau 0 = 2 (Rung-0 vacuum floor), D_tau 3 = C_q = 16, D_tau 4 = 32 (the D-minus
saturation pole), the exact factor D_tau 4 = C_q * D_tau 0, the division-free
(D_tau 0)^C_q * nPaths = (D_tau 4)^C_q, and the 64-bit count
C_q * (5 - 1) = 64 with 2^(C_q * (5 - 1)) = nPaths = C_q^C_q. -/
theorem BO14_saturation_span :
    BO14_saturation_span_stmt := by
  unfold BO14_saturation_span_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold D_tau C_q
    decide
  · unfold D_tau C_q
    decide
  · unfold D_tau C_q nPaths
    decide
  · unfold C_q nPaths
    decide

/-! ## Section 2: the SM charge-squared sum and the Landau-pole margin -/

/-- **`T.BO.14.2`** the exact charge-squared sum, the cleared horizon-log and
beta bounds, the finite-cutoff No-Landau-Pole margin, the internal
`137 < 1/alpha_0` closure (from `ln 3 < 110/100` and `pi > 314/100`),
and the BO13 to QB14.numG algebraic bridge `carrierN25(e) = 600 numG(e)`. -/
theorem BO14_sm_charge_sum_and_no_landau_pole :
    BO14_sm_charge_sum_and_no_landau_pole_stmt := by
  unfold BO14_sm_charge_sum_and_no_landau_pole_stmt
  constructor
  · intro e
    unfold carrierN25
    exact qRing_eq (qenv1 e)
      (RExpr.add
        (RExpr.sub
          (RExpr.mul (RExpr.add (RExpr.const 625) (rV 0))
            (RExpr.add (RExpr.const 676) (rV 0)))
          (RExpr.mul
            (RExpr.mul (RExpr.const 25) (RExpr.add (RExpr.const 1) (rV 0)))
            (RExpr.add (RExpr.const 676) (rV 0))))
        (RExpr.mul
          (RExpr.mul (RExpr.const 24) (RExpr.add (RExpr.const 1) (rV 0)))
          (RExpr.add (RExpr.const 625) (rV 0))))
      (RExpr.mul (RExpr.const 600) (RExpr.sub (RExpr.const 701) (rV 0)))
      rfl
  · decide

/-! ## Section 3: the perturbative self-energy and the telescoping identity -/

private theorem tele4_eq (a0 a1 a2 a3 a4 : RatV3) :
    qEq (tele4 a0 a1 a2 a3 a4) (qSub a4 a0) := by
  unfold tele4
  exact qRing_eq (qenv5 a0 a1 a2 a3 a4)
    (RExpr.add
      (RExpr.add
        (RExpr.add
          (RExpr.sub (rV 1) (rV 0))
          (RExpr.sub (rV 2) (rV 1)))
        (RExpr.sub (rV 3) (rV 2)))
      (RExpr.sub (rV 4) (rV 3)))
    (RExpr.sub (rV 4) (rV 0))
    rfl

/-- **`T.BO.14.3`** the perturbative self-energy bound, the universal
four-step telescoping identity and the strict horizon hierarchy. -/
theorem BO14_feynman_self_energy_and_telescoping_linearity :
    BO14_feynman_self_energy_and_telescoping_linearity_stmt := by
  unfold BO14_feynman_self_energy_and_telescoping_linearity_stmt
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro a0 a1 a2 a3 a4
    exact tele4_eq a0 a1 a2 a3 a4
  · decide

end BO14

end Qubiticks
