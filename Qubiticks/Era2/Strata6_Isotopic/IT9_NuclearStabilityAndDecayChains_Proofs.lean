import Qubiticks.Era2.Strata6_Isotopic.IT9_NuclearStabilityAndDecayChains_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 6 (Isotopic) - IT.9 - nuclear stability and decay chains:
PROOFS.

The surface-tension cancellation, the two beta-stability square completions,
the fusion-fission duality, the alpha-chain telescoping and the beta Q-share
asymmetries are certified by the RingKit reflection `qRing_eq`; every concrete
alpha, iron, uranium, oganesson, iron-56 and nickel-62 closure is a kernel
decision.  No choice, no division, no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT9

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-- The share equality `a = b` is the zero equality of the difference. -/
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

/-! ## Section 1: the Bohr-Wheeler fissility anchor -/

/-- The surface-tension cancellation `a_c x_crit - 2 a_s = 2 a_s (3 alpha x_crit - 1)`
under `a_c = 6 alpha a_s`. -/
private theorem bw_cancel (a_s a_c alpha x_crit : RatV3)
    (hac : qEq a_c (qMul (qOfInt 6) (qMul alpha a_s))) :
    qEq (qSub (qMul a_c x_crit) (qMul (qOfInt 2) a_s))
      (qMul (qMul (qOfInt 2) a_s)
        (qSub (qMul (qOfInt 3) (qMul alpha x_crit)) qOne)) := by
  have h1 : qEq (qMul a_c x_crit)
      (qMul (qMul (qOfInt 6) (qMul alpha a_s)) x_crit) :=
    qEq_congr_mul hac (qEq_refl x_crit)
  have h2 : qEq
      (qSub (qMul a_c x_crit) (qMul (qOfInt 2) a_s))
      (qSub (qMul (qMul (qOfInt 6) (qMul alpha a_s)) x_crit)
        (qMul (qOfInt 2) a_s)) :=
    qEq_congr_sub h1 (qEq_refl (qMul (qOfInt 2) a_s))
  have h3 : qEq
      (qSub (qMul (qMul (qOfInt 6) (qMul alpha a_s)) x_crit)
        (qMul (qOfInt 2) a_s))
      (qMul (qMul (qOfInt 2) a_s)
        (qSub (qMul (qOfInt 3) (qMul alpha x_crit)) qOne)) := by
    exact qRing_eq (qenv4 a_s a_c alpha x_crit)
      (RExpr.sub
        (RExpr.mul (RExpr.mul (rC 6) (RExpr.mul (rV 2) (rV 0))) (rV 3))
        (RExpr.mul (rC 2) (rV 0)))
      (RExpr.mul (RExpr.mul (rC 2) (rV 0))
        (RExpr.sub (RExpr.mul (rC 3) (RExpr.mul (rV 2) (rV 3))) (rC 1)))
      rfl
  exact qEq_trans h2 h3

/-- Under `3 alpha x_crit = 1` the cancellation forces `a_c x_crit = 2 a_s`. -/
private theorem bw_limit (a_s a_c alpha x_crit : RatV3)
    (hac : qEq a_c (qMul (qOfInt 6) (qMul alpha a_s)))
    (hunit : qEq (qMul (qOfInt 3) (qMul alpha x_crit)) qOne) :
    qEq (qMul a_c x_crit) (qMul (qOfInt 2) a_s) := by
  have hc := bw_cancel a_s a_c alpha x_crit hac
  have hz : qEq
      (qSub (qMul (qOfInt 3) (qMul alpha x_crit)) qOne) qZero :=
    (qEq_iff_qSub_zero _ _).mp hunit
  have hz2 : qEq
      (qMul (qMul (qOfInt 2) a_s)
        (qSub (qMul (qOfInt 3) (qMul alpha x_crit)) qOne)) qZero := by
    have hm := qEq_congr_mul (qEq_refl (qMul (qOfInt 2) a_s)) hz
    exact qEq_trans hm (qMul_zero (qMul (qOfInt 2) a_s))
  have h0 : qEq (qSub (qMul a_c x_crit) (qMul (qOfInt 2) a_s)) qZero :=
    qEq_trans hc hz2
  exact (qEq_iff_qSub_zero (qMul a_c x_crit) (qMul (qOfInt 2) a_s)).mpr h0

/-- **`T.IT.9.1`** the Bohr-Wheeler fissility cancellation and the iron,
uranium and oganesson anchors. -/
theorem IT9_bohr_wheeler_fissility_and_iron_anchor :
    IT9_bohr_wheeler_fissility_and_iron_anchor_stmt := by
  unfold IT9_bohr_wheeler_fissility_and_iron_anchor_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a_s a_c alpha x_crit hac
    exact bw_cancel a_s a_c alpha x_crit hac
  · intro a_s a_c alpha x_crit hac hunit
    exact bw_limit a_s a_c alpha x_crit hac hunit
  · decide
  · decide

/-! ## Section 2: the beta-stability valley -/

/-- The exact square completion of the isobaric penalty. -/
private theorem iso_completion (A Z aa cA : RatV3) :
    qEq
      (qMul (qAdd (qMul (qOfInt 4) aa) cA) (isoPen A Z aa cA))
      (qAdd
        (qMul
          (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A))
          (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A)))
        (qMul (qMul aa cA) (qMul A A))) := by
  unfold isoPen
  exact qRing_eq (qenv4 A Z aa cA)
    (RExpr.mul
      (RExpr.add (RExpr.mul (rC 4) (rV 2)) (rV 3))
      (RExpr.add
        (RExpr.mul (rV 2)
          (rSq (RExpr.sub (rV 0) (RExpr.mul (rC 2) (rV 1)))))
        (RExpr.mul (rV 3) (rSq (rV 1)))))
    (RExpr.add
      (rSq (RExpr.sub
        (RExpr.mul (RExpr.add (RExpr.mul (rC 4) (rV 2)) (rV 3)) (rV 1))
        (RExpr.mul (RExpr.mul (rC 2) (rV 2)) (rV 0))))
      (RExpr.mul (RExpr.mul (rV 2) (rV 3)) (rSq (rV 0))))
    rfl

/-- At the optimal charge `(4 aa + cA) Z = 2 aa A` the residual minimum is
`aa cA A^2`. -/
private theorem iso_min (A Z aa cA : RatV3)
    (hopt : qEq (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
      (qMul (qMul (qOfInt 2) aa) A)) :
    qEq (qMul (qAdd (qMul (qOfInt 4) aa) cA) (isoPen A Z aa cA))
      (qMul (qMul aa cA) (qMul A A)) := by
  have hcomp := iso_completion A Z aa cA
  have hzlin : qEq
      (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
        (qMul (qMul (qOfInt 2) aa) A)) qZero :=
    (qEq_iff_qSub_zero _ _).mp hopt
  have hsq : qEq
      (qMul
        (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
          (qMul (qMul (qOfInt 2) aa) A))
        (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
          (qMul (qMul (qOfInt 2) aa) A))) qZero := by
    have hm := qEq_congr_mul hzlin hzlin
    exact qEq_trans hm (qMul_zero qZero)
  have hrhs : qEq
      (qAdd
        (qMul
          (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A))
          (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A)))
        (qMul (qMul aa cA) (qMul A A)))
      (qAdd qZero (qMul (qMul aa cA) (qMul A A))) :=
    qEq_congr_add hsq (qEq_refl _)
  have hrhs2 : qEq (qAdd qZero (qMul (qMul aa cA) (qMul A A)))
      (qMul (qMul aa cA) (qMul A A)) := qZero_add _
  exact qEq_trans hcomp (qEq_trans hrhs hrhs2)

/-- The zero-Coulomb light-nucleus limit `(4 aa + 0) Z - 2 aa A = 2 aa (2 Z - A)`. -/
private theorem iso_zero_coulomb (A Z aa : RatV3) :
    qEq
      (qSub (qMul (qAdd (qMul (qOfInt 4) aa) qZero) Z)
        (qMul (qMul (qOfInt 2) aa) A))
      (qMul (qMul (qOfInt 2) aa) (qSub (qMul (qOfInt 2) Z) A)) := by
  exact qRing_eq (qenv3 aa A Z)
    (RExpr.sub
      (RExpr.mul
        (RExpr.add (RExpr.mul (rC 4) (rV 0)) (rC 0)) (rV 2))
      (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 1)))
    (RExpr.mul (RExpr.mul (rC 2) (rV 0))
      (RExpr.sub (RExpr.mul (rC 2) (rV 2)) (rV 1)))
    rfl

/-- The magic spin-orbit shell at `n = 2`. -/
private theorem magicSO_two : Qubiticks.QB7.magicSO 2 = 28 := by
  unfold Qubiticks.QB7.magicSO Qubiticks.QB7.shell4D
  decide

/-- The magic spin-orbit shell at `n = 4`. -/
private theorem magicSO_four : Qubiticks.QB7.magicSO 4 = 82 := by
  unfold Qubiticks.QB7.magicSO Qubiticks.QB7.shell4D
  decide

/-- **`T.IT.9.2`** the exact beta-stability valley completion and the
iron-56/nickel-62 peak reads. -/
theorem IT9_beta_stability_valley_and_iron_peak :
    IT9_beta_stability_valley_and_iron_peak_stmt := by
  unfold IT9_beta_stability_valley_and_iron_peak_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A Z aa cA
    exact iso_completion A Z aa cA
  · intro A Z aa cA hopt
    exact iso_min A Z aa cA hopt
  · intro A Z aa
    exact iso_zero_coulomb A Z aa
  · refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    exact magicSO_two.symm

/-! ## Section 3: the decay-chain Q-laws -/

/-- The exact fusion-fission duality. -/
private theorem fus_fis_duality (B1 B2 Bf : RatV3) :
    qEq (qAdd (qFus B1 B2 Bf) (qFis Bf B1 B2)) qZero := by
  unfold qFus qFis
  exact qRing_eq (qenv3 B1 B2 Bf)
    (RExpr.add
      (RExpr.sub (rV 2) (RExpr.add (rV 0) (rV 1)))
      (RExpr.sub (RExpr.add (rV 0) (rV 1)) (rV 2)))
    (rC 0)
    rfl

/-- The two-step alpha-chain telescoping. -/
private theorem alpha_telescope (B0 B1 B2 Ba : RatV3) :
    qEq (qAdd (qAlpha B0 B1 Ba) (qAlpha B1 B2 Ba))
      (qSub (qAdd B2 (qMul (qOfInt 2) Ba)) B0) := by
  unfold qAlpha
  exact qRing_eq (qenv4 B0 B1 B2 Ba)
    (RExpr.add
      (RExpr.sub (RExpr.add (rV 1) (rV 3)) (rV 0))
      (RExpr.sub (RExpr.add (rV 2) (rV 3)) (rV 1)))
    (RExpr.sub
      (RExpr.add (rV 2) (RExpr.mul (rC 2) (rV 3))) (rV 0))
    rfl

/-- The beta-minus minus beta-plus asymmetry is twice the neutron-proton excess. -/
private theorem beta_diff (Bp Bd dMnp me : RatV3) :
    qEq (qSub (qBetaM Bp Bd dMnp me) (qBetaP Bp Bd dMnp me))
      (qMul (qOfInt 2) dMnp) := by
  unfold qBetaM qBetaP
  exact qRing_eq (qenv4 Bp Bd dMnp me)
    (RExpr.sub
      (RExpr.add
        (RExpr.sub (rV 1) (rV 0)) (RExpr.sub (rV 2) (rV 3)))
      (RExpr.sub
        (RExpr.sub (rV 1) (rV 0)) (RExpr.add (rV 2) (rV 3))))
    (RExpr.mul (rC 2) (rV 2))
    rfl

/-- The beta-minus plus beta-plus sum is twice `Bd - Bp - me`. -/
private theorem beta_sum (Bp Bd dMnp me : RatV3) :
    qEq (qAdd (qBetaM Bp Bd dMnp me) (qBetaP Bp Bd dMnp me))
      (qMul (qOfInt 2) (qSub (qSub Bd Bp) me)) := by
  unfold qBetaM qBetaP
  exact qRing_eq (qenv4 Bp Bd dMnp me)
    (RExpr.add
      (RExpr.add
        (RExpr.sub (rV 1) (rV 0)) (RExpr.sub (rV 2) (rV 3)))
      (RExpr.sub
        (RExpr.sub (rV 1) (rV 0)) (RExpr.add (rV 2) (rV 3))))
    (RExpr.mul (rC 2)
      (RExpr.sub (RExpr.sub (rV 1) (rV 0)) (rV 3)))
    rfl

/-- **`T.IT.9.3`** the fusion-fission duality, alpha telescoping, the beta
asymmetries and the uranium-238 to lead-206 chain. -/
theorem IT9_fusion_fission_and_decay_chain_q_laws :
    IT9_fusion_fission_and_decay_chain_q_laws_stmt := by
  unfold IT9_fusion_fission_and_decay_chain_q_laws_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B1 B2 Bf
    exact fus_fis_duality B1 B2 Bf
  · intro B0 B1 B2 Ba
    exact alpha_telescope B0 B1 B2 Ba
  · intro Bp Bd dMnp me
    exact beta_diff Bp Bd dMnp me
  · intro Bp Bd dMnp me
    exact beta_sum Bp Bd dMnp me
  · refine ⟨by decide, by decide, ?_⟩
    exact magicSO_four.symm

end IT9

end Qubiticks
