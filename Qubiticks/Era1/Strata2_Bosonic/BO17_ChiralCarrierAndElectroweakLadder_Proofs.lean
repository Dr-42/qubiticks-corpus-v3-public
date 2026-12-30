import Qubiticks.Era1.Strata2_Bosonic.BO17_ChiralCarrierAndElectroweakLadder_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Core.OrderKit
import Qubiticks.Era1.Strata2_Bosonic.BO13_PhotonKineticSchurAndARCarrier_Proofs

/-!
# BO.17 proofs — the chiral carrier resolvent, the electroweak ladder and the alpha lock

Every statement of BO.17 is proved by kernel decide on closed integral/rational
claims (the 676-entry dark-edge attachment, the Fin 4^3 Schur-Weyl ladder, the
Burnside orbit identities and the exact alpha-MZ brackets), by qRing_eq / gRing_eq
reflection on the universal clear-pole rational / Gaussian identities, and by
matrix-level equality congruence on the BO13 chiral block.  No lemma, no Mathlib,
no qInv and no decimal literal enters; the axiom footprint stays inside
{propext, Quot.sound}.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO17

open Qubiticks
open Qubiticks.RingKit
open Qubiticks.OrderKit

private def v0 : RExpr := RExpr.var 0
private def v1 : RExpr := RExpr.var 1
private def v2 : RExpr := RExpr.var 2
private def c (k : Int) : RExpr := RExpr.const k

/-! ## Gaussian-entry congruence lemmas for the 2 by 2 chiral block -/

private theorem gEq_refl (a : GaussianRat) : gEq a a := by unfold gEq; constructor <;> exact Qubiticks.qEq_refl _
private theorem gEq_symm {a b : GaussianRat} (h : gEq a b) : gEq b a := by unfold gEq at h ⊢; constructor; exact Qubiticks.qEq_symm h.1; exact Qubiticks.qEq_symm h.2
private theorem gEq_trans {a b c : GaussianRat} (h1 : gEq a b) (h2 : gEq b c) : gEq a c := by unfold gEq at h1 h2 ⊢; constructor; exact Qubiticks.qEq_trans h1.1 h2.1; exact Qubiticks.qEq_trans h1.2 h2.2
private theorem gEq_congr_add {a b a' b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') : gEq (gAdd a b) (gAdd a' b') := by unfold gEq at h1 h2 ⊢; constructor; exact Qubiticks.qEq_congr_add h1.1 h2.1; exact Qubiticks.qEq_congr_add h1.2 h2.2
private theorem gEq_congr_mul {a b a' b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') : gEq (gMul a b) (gMul a' b') := by unfold gEq at h1 h2 ⊢; constructor; apply Qubiticks.qEq_congr_sub; exact Qubiticks.qEq_congr_mul h1.1 h2.1; exact Qubiticks.qEq_congr_mul h1.2 h2.2; apply Qubiticks.qEq_congr_add; exact Qubiticks.qEq_congr_mul h1.1 h2.2; exact Qubiticks.qEq_congr_mul h1.2 h2.1
private theorem gEq_congr_neg {a b : GaussianRat} (h : gEq a b) : gEq (gNeg a) (gNeg b) := by unfold gEq at h ⊢; constructor; exact Qubiticks.qEq_congr_neg h.1; exact Qubiticks.qEq_congr_neg h.2
private theorem gEq_congr_sub {a b a' b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') : gEq (gSub a b) (gSub a' b') := by unfold gSub; exact gEq_congr_add h1 (gEq_congr_neg h2)
private theorem gEq_congr_add_right {a b b' : GaussianRat} (h : gEq b b') : gEq (gAdd a b) (gAdd a b') := gEq_congr_add (gEq_refl a) h

private theorem gMul_oneR (x : GaussianRat) : gEq (gMul x gOne) x := by
  refine gRing_eq (fun _ => x) (RExpr.mul (RExpr.var 0) (RExpr.const 1)) (RExpr.var 0) (by decide)
private theorem gMul_zeroR (x : GaussianRat) : gEq (gMul x gZero) gZero := by
  refine gRing_eq (fun _ => x) (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.const 0) (by decide)
private theorem gSub_zeroR (x : GaussianRat) : gEq (gSub x gZero) x := by
  refine gRing_eq (fun _ => x) (RExpr.sub (RExpr.var 0) (RExpr.const 0)) (RExpr.var 0) (by decide)
private theorem gSub_gZero (x : GaussianRat) : gEq (gSub gZero x) (gNeg x) := by
  refine gRing_eq (fun _ => x) (RExpr.sub (RExpr.const 0) (RExpr.var 0)) (RExpr.neg (RExpr.var 0)) (by decide)
private theorem gNeg_mul (c s : GaussianRat) : gEq (gNeg (gMul c s)) (gMul (gNeg c) s) := by
  refine gRing_eq (fun n => if n = 0 then c else s)
    (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
    (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.var 1))
    (by decide)
private theorem gI_qNegR (b : RatV3) :
    gEq (gMul gI (gOfRat (qNeg b))) (gNeg (gMul gI (gOfRat b))) := by
  unfold gEq gMul gNeg gI gOfRat qNeg
  constructor <;> simp [qMul, qSub, qAdd, qOne, qZero, qNeg]

/-- The negated chirality coefficient against any Gaussian entry. -/
private theorem neg_mul_gI_S (b : RatV3) (S : GaussianRat) :
    gEq (gNeg (gMul (gMul gI (gOfRat b)) S)) (gMul (gMul gI (gOfRat (qNeg b))) S) := by
  have h1 := gNeg_mul (gMul gI (gOfRat b)) S
  have hc : gEq (gNeg (gMul gI (gOfRat b))) (gMul gI (gOfRat (qNeg b))) := gEq_symm (gI_qNegR b)
  have h2 := gEq_congr_mul hc (gEq_refl S)
  exact gEq_trans h1 h2

/-- Matrix multiplication congruence for Mat2 under entrywise equality. -/
private theorem mEq_congr_mul {A B C D : Mat2} (h1 : mEq A C) (h2 : mEq B D) :
    mEq (mMul A B) (mMul C D) := by
  intro i j
  rw [BO13.m2_expand A B i j]
  rw [BO13.m2_expand C D i j]
  have a0 : gEq (A i (0:Fin 2)) (C i (0:Fin 2)) := h1 i (0:Fin 2)
  have b0 : gEq (B (0:Fin 2) j) (D (0:Fin 2) j) := h2 (0:Fin 2) j
  have a1 : gEq (A i (1:Fin 2)) (C i (1:Fin 2)) := h1 i (1:Fin 2)
  have b1 : gEq (B (1:Fin 2) j) (D (1:Fin 2) j) := h2 (1:Fin 2) j
  have p0 := gEq_congr_mul a0 b0
  have p1 := gEq_congr_mul a1 b1
  have p1z : gEq (gAdd (gMul (A i (1:Fin 2)) (B (1:Fin 2) j)) gZero)
      (gAdd (gMul (C i (1:Fin 2)) (D (1:Fin 2) j)) gZero) := gEq_congr_add p1 (gEq_refl gZero)
  exact gEq_congr_add p0 p1z

private theorem mEq_symm {A B : Mat2} (h : mEq A B) : mEq B A := by intro i j; exact gEq_symm (h i j)
private theorem mEq_trans {A B C : Mat2} (h1 : mEq A B) (h2 : mEq B C) : mEq A C := by intro i j; exact gEq_trans (h1 i j) (h2 i j)

/-- MchBar(L, b) = Mch(L, qNeg b) entrywise. -/
private theorem mbar_neg (L b : RatV3) : mEq (MchBar L b) (Mch L (qNeg b)) := by
  intro i j
  change gEq (gSub (gMul (gOfRat L) (Qubiticks.I2 i j)) (gMul (gMul gI (gOfRat b)) (Qubiticks.sigma1 i j)))
      (gAdd (gMul (gOfRat L) (Qubiticks.I2 i j)) (gMul (gMul gI (gOfRat (qNeg b))) (Qubiticks.sigma1 i j)))
  rw [gSub]
  apply gEq_congr_add_right
  exact neg_mul_gI_S b (Qubiticks.sigma1 i j)

/-- qNeg (qNeg b) = b as a share. -/
private theorem qNeg_qNeg (b : RatV3) : qNeg (qNeg b) = b := by
  unfold qNeg
  simp

/-- Mch(L, b) = MchBar(L, qNeg b) entrywise: the unconjugated bulk is the
conjugate mass at negated b (mirror of mbar_neg through qNeg twice). -/
private theorem mch_negBar (L b : RatV3) : mEq (Mch L b) (MchBar L (qNeg b)) := by
  -- mbar_neg L (qNeg b) : MchBar L (qNeg b) = Mch L (qNeg(qNeg b))
  have h := mbar_neg L (qNeg b)
  -- Mch L (qNeg(qNeg b)) = Mch L b  because qNeg(qNeg b) = b
  have hb : mEq (Mch L (qNeg (qNeg b))) (Mch L b) := by
    intro i j
    unfold gEq
    rw [qNeg_qNeg b]
    constructor <;> exact Qubiticks.qEq_refl _
  have hsym := mEq_symm h  -- Mch L (qNeg(qNeg b)) = MchBar L (qNeg b)
  -- want Mch L b = MchBar L (qNeg b) : reverse hb then compose
  exact mEq_trans (mEq_symm hb) hsym

/-- (qNeg b)^2 = b^2 as shares. -/
private theorem qNeg_sq (b : RatV3) : qEq (qMul (qNeg b) (qNeg b)) (qMul b b) := by
  refine qRing_eq (fun _ => b)
    (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 0)))
    (RExpr.mul (RExpr.var 0) (RExpr.var 0))
    (by decide)

/-- gOfRat c and gOfRat d are entrywise equal when c = d. -/
private theorem gOfRat_congr {c d : RatV3} (h : qEq c d) : gEq (gOfRat c) (gOfRat d) := by
  unfold gEq gOfRat
  exact ⟨h, Qubiticks.qEq_refl qZero⟩

/-- Scaled-identity congruence under share equality: (gOfRat c) dot.c I2 = (gOfRat d) dot.c I2. -/
private theorem mEq_scale_congr {c d : RatV3} (h : qEq c d) :
    mEq (Qubiticks.mScale (gOfRat c) Qubiticks.I2) (Qubiticks.mScale (gOfRat d) Qubiticks.I2) := by
  intro i j
  unfold gEq mScale
  exact gEq_congr_mul (gOfRat_congr h) (gEq_refl _)

/-- The reverse chiral product: MchBar(L, b) dot.c Mch(L, b) = (L^2 + b^2) dot.c I2. -/
private theorem mch_bar_mul (L b : RatV3) :
    mEq (Qubiticks.mMul (MchBar L b) (Mch L b))
      (Qubiticks.mScale (gOfRat (qAdd (qMul L L) (qMul b b))) Qubiticks.I2) := by
  have h1 := mbar_neg L b
  have h2 := mch_negBar L b
  have hcong := mEq_congr_mul h1 h2
  have hfwd := BO13.mch_mul L (qNeg b)
  have htrans := mEq_trans hcong hfwd
  have hsq : mEq (Qubiticks.mScale (gOfRat (qAdd (qMul L L) (qMul (qNeg b) (qNeg b)))) Qubiticks.I2)
      (Qubiticks.mScale (gOfRat (qAdd (qMul L L) (qMul b b))) Qubiticks.I2) := by
    apply mEq_scale_congr
    apply Qubiticks.qEq_congr_add (Qubiticks.qEq_refl _)
    exact qNeg_sq b
  exact mEq_trans htrans hsq

/-! ## Dark-edge attachment, alpha-lock polynomial, positivity -/

private theorem lap_attach : ∀ i j : Fin 26,
    lap26 i j = lap25Pad i j + darkEdgeMat i j := by
  intro i j
  unfold lap26 lap25Pad cdeg25 darkEdgeMat darkEd
  unfold BO7.cls BO7.cdeg BO7.adj BO7.degOf
  decide +revert

private theorem alpha_lock_poly (b : RatV3) :
    qEq (qAdd (qSub (qMul (qAdd (qOfInt 625) (qMul b b)) (qAdd (qOfInt 676) (qMul b b))) (qMul (qOfInt 25) (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 676) (qMul b b))))) (qMul (qOfInt 24) (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 625) (qMul b b))))) (qMul (qOfInt 600) (qSub (qOfInt 701) (qMul b b))) := by
  refine qRing_eq (fun _ => b)
    (RExpr.add
      (RExpr.sub
        (RExpr.mul (RExpr.add (c 625) (RExpr.mul v0 v0)) (RExpr.add (c 676) (RExpr.mul v0 v0)))
        (RExpr.mul (c 25) (RExpr.mul (RExpr.add (c 1) (RExpr.mul v0 v0)) (RExpr.add (c 676) (RExpr.mul v0 v0)))))
      (RExpr.mul (c 24) (RExpr.mul (RExpr.add (c 1) (RExpr.mul v0 v0)) (RExpr.add (c 625) (RExpr.mul v0 v0)))))
    (RExpr.mul (c 600) (RExpr.sub (c 701) (RExpr.mul v0 v0)))
    (by decide)

private theorem mbar00_eq (L b : RatV3) :
    gEq (MchBar L b (0 : Fin 2) (0 : Fin 2)) (gOfRat L) := by
  change gEq (BO13.MchBar L b (0:Fin 2) (0:Fin 2)) (gOfRat L)
  rw [BO13.mbare00]
  have h1 : gEq (gMul (gOfRat L) gOne) (gOfRat L) := gMul_oneR (gOfRat L)
  have h2 : gEq (gMul (gMul gI (gOfRat b)) gZero) gZero := gMul_zeroR (gMul gI (gOfRat b))
  have hc : gEq (gSub (gMul (gOfRat L) gOne) (gMul (gMul gI (gOfRat b)) gZero))
      (gSub (gOfRat L) gZero) := gEq_congr_sub h1 h2
  exact gEq_trans hc (gSub_zeroR (gOfRat L))

private theorem mbar10_eq (L b : RatV3) :
    gEq (MchBar L b (1 : Fin 2) (0 : Fin 2)) (gMul gI (gOfRat (qNeg b))) := by
  change gEq (BO13.MchBar L b (1:Fin 2) (0:Fin 2)) (gMul gI (gOfRat (qNeg b)))
  rw [BO13.mbare10]
  have h1 : gEq (gMul (gOfRat L) gZero) gZero := gMul_zeroR (gOfRat L)
  have h2 : gEq (gMul (gMul gI (gOfRat b)) gOne) (gMul gI (gOfRat b)) := gMul_oneR (gMul gI (gOfRat b))
  have hc : gEq (gSub (gMul (gOfRat L) gZero) (gMul (gMul gI (gOfRat b)) gOne))
      (gSub gZero (gMul gI (gOfRat b))) := gEq_congr_sub h1 h2
  have hn : gEq (gSub gZero (gMul gI (gOfRat b))) (gNeg (gMul gI (gOfRat b))) := gSub_gZero (gMul gI (gOfRat b))
  exact gEq_trans (gEq_trans hc hn) (gEq_symm (gI_qNegR b))

private theorem pos_lsq_add (L b : RatV3) (hb : qLt qZero (qMul b b)) :
    qLt qZero (qAdd (qMul L L) (qMul b b)) := by
  rcases OrderKit.qTrichotomy (qMul L L) qZero with hlt | heq | hgt
  · exfalso
    have hsn := OrderKit.qSq_nonneg L
    have hlin : 0 ≤ (qMul L L).num := by
      unfold qLe at hsn
      simpa [qMul, qZero] using hsn
    have hltn : (qMul L L).num < 0 := by
      unfold qLt at hlt
      simp [qZero] at hlt
      exact hlt
    omega
  · have hb0 : qLt qZero (qAdd (qMul L L) (qMul b b)) := by
      have hL0 : qEq (qMul L L) qZero := heq
      have hsum : qEq (qAdd (qMul L L) (qMul b b)) (qAdd qZero (qMul b b)) :=
        Qubiticks.qEq_congr_add hL0 (Qubiticks.qEq_refl _)
      have hzero : qLt qZero (qAdd qZero (qMul b b)) := by
        have hzx : qEq (qAdd qZero (qMul b b)) (qMul b b) := by
          apply Qubiticks.qEq_trans (Qubiticks.qAdd_comm qZero (qMul b b))
          exact Qubiticks.qAdd_zero (qMul b b)
        exact (OrderKit.qLt_qZero_congr hzx).mpr hb
      exact (OrderKit.qLt_qZero_congr hsum).mpr hzero
    exact hb0
  · exact OrderKit.qAdd_pos hgt hb

private theorem mode_sum : qEq
    (qAdd (qMul (⟨1, 600, by decide⟩ : RatV3) qOne)
      (qAdd (qMul (⟨-1, 600, by decide⟩ : RatV3) (qOfInt 25))
        (qMul (⟨1, 650, by decide⟩ : RatV3) (qOfInt 26)))) qZero := by
  decide

/-- **T.BO.17.1** the operator derivation of the inverse fine-structure lock. -/
theorem BO17_chiral_carrier_resolvent_and_alpha_lock :
    BO17_chiral_carrier_resolvent_and_alpha_lock_stmt := by
  unfold BO17_chiral_carrier_resolvent_and_alpha_lock_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lap_attach
  · intro L b
    exact BO13.mch_mul L b
  · intro L b
    exact mch_bar_mul L b
  · intro L b hb
    exact pos_lsq_add L b hb
  · exact mbar00_eq
  · exact mbar10_eq
  · exact mode_sum
  · decide
  · intro b
    exact alpha_lock_poly b
  · intro b
    unfold QB14.numG
    exact alpha_lock_poly b
  · intro b
    unfold QB14.numG
    rfl
  · intro b
    unfold QB14.denG
    rfl
  · decide

/-- **T.BO.17.2** the computed Schur-Weyl / Burnside commutant ladder. -/
theorem BO17_schur_weyl_computed_ladder :
    BO17_schur_weyl_computed_ladder_stmt := by
  unfold BO17_schur_weyl_computed_ladder_stmt
  unfold dimU4Comp dimS3InvComp dimC3InvComp dimT3EvenComp dimAntisym1Comp
  unfold fixId fixSwap12 fixCycle3
  unfold bodyWeight
  decide

/-- **T.BO.17.3** the Rung-2 Born-squared mass ladder and the alpha-MZ brackets. -/
theorem BO17_rung2_born_mass_ladder_and_alpha_mz :
    BO17_rung2_born_mass_ladder_and_alpha_mz_stmt := by
  unfold BO17_rung2_born_mass_ladder_and_alpha_mz_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ml
    unfold mBorn
    exact qRing_eq (fun _ => Ml)
      (RExpr.mul (c 49) (RExpr.mul (c 256) v0))
      (RExpr.mul (c 16) (RExpr.mul (c 784) v0))
      (by decide)
  · intro Ml
    unfold mBorn
    exact qRing_eq (fun _ => Ml)
      (RExpr.mul (c 49) (RExpr.mul (c 400) v0))
      (RExpr.mul (c 25) (RExpr.mul (c 784) v0))
      (by decide)
  · intro Ml
    unfold mBorn
    exact qRing_eq (fun _ => Ml)
      (RExpr.mul (c 49) (RExpr.mul (c 576) v0))
      (RExpr.mul (c 36) (RExpr.mul (c 784) v0))
      (by decide)
  · intro Ml
    unfold mBorn
    exact qRing_eq (fun _ => Ml)
      (RExpr.mul (c 16) (RExpr.mul (c 400) v0))
      (RExpr.mul (c 25) (RExpr.mul (c 256) v0))
      (by decide)
  · decide
  · decide
  · decide
  · unfold fLo QB14.pi10Lo
    decide
  · unfold QB14.pi10Hi
    decide
  · unfold arLo arHi
    unfold QB14.pi10Lo QB14.pi10Hi QB14.denG QB14.oneG QB14.numG QB14.eps10Lo QB14.eps10Hi
    decide


/-- **S2** the one-G monotonicity over the certified epsilon interval: for
0 < x < y < 701 (so both oneG values are positive and the dressing shares are
in place), oneG(y) dot.c denG(x) < oneG(x) dot.c denG(y), certifying the full
epsilon in [eps10Lo, eps10Hi] interval for 1/alpha_EW_AR(M_Z). -/
theorem BO17_oneG_monotone :
    ∀ x y : RatV3, qLt qZero x → qLt x y → qLt y (qOfInt 701) →
    qLt (qMul (Qubiticks.QB14.oneG y) (Qubiticks.QB14.denG x))
        (qMul (Qubiticks.QB14.oneG x) (Qubiticks.QB14.denG y)) := by
  intro x y hx hxy hy
  have hng : qLt (Qubiticks.QB14.numG y) (Qubiticks.QB14.numG x) := by
    unfold Qubiticks.QB14.numG
    have hd : qLt qZero (qSub y x) := Qubiticks.qLt_qZero_qSub hxy
    have hr2 : qEq (qSub (qSub (qOfInt 701) x) (qSub (qOfInt 701) y)) (qSub y x) := by
      exact qRing_eq (fun i => if i=0 then x else y)
        (RExpr.sub (RExpr.sub (RExpr.const 701) v0) (RExpr.sub (RExpr.const 701) v1))
        (RExpr.sub v1 v0)
        (by decide)
    have hz : qLt qZero (qSub (qSub (qOfInt 701) x) (qSub (qOfInt 701) y)) :=
      (qLt_qZero_congr hr2).mpr hd
    exact Qubiticks.qLt_of_qLt_qZero_qSub hz
  have hdg : qLt (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y) := by
    unfold Qubiticks.QB14.denG
    have hf1 : qLt (qAdd x qOne) (qAdd y qOne) := Qubiticks.OrderKit.qLt_add_right hxy
    have hf2 : qLt (qAdd x (qOfInt 625)) (qAdd y (qOfInt 625)) := Qubiticks.OrderKit.qLt_add_right hxy
    have hf3 : qLt (qAdd x (qOfInt 676)) (qAdd y (qOfInt 676)) := Qubiticks.OrderKit.qLt_add_right hxy
    have hpax : qLt qZero (qAdd x (qOfInt 625)) := Qubiticks.OrderKit.qAdd_pos hx (by decide)
    have hpay : qLt qZero (qAdd y (qOfInt 625)) := Qubiticks.OrderKit.qAdd_pos (Qubiticks.OrderKit.qLt_trans hx hxy) (by decide)
    have hp1x : qLt qZero (qAdd x qOne) := Qubiticks.OrderKit.qAdd_pos hx (by decide : qLt qZero qOne)
    have hp1y : qLt qZero (qAdd y qOne) := Qubiticks.OrderKit.qAdd_pos (Qubiticks.OrderKit.qLt_trans hx hxy) (by decide : qLt qZero qOne)
    have hp3x : qLt qZero (qAdd x (qOfInt 676)) := Qubiticks.OrderKit.qAdd_pos hx (by decide)
    have hm1 : qLt (qMul (qAdd x qOne) (qAdd x (qOfInt 625)))
                   (qMul (qAdd y qOne) (qAdd y (qOfInt 625))) := by
      have h1 : qLt (qMul (qAdd x qOne) (qAdd x (qOfInt 625))) (qMul (qAdd y qOne) (qAdd x (qOfInt 625))) :=
        Qubiticks.OrderKit.qLt_mul_pos_right hf1 hpax
      have h2 : qLt (qMul (qAdd y qOne) (qAdd x (qOfInt 625))) (qMul (qAdd y qOne) (qAdd y (qOfInt 625))) :=
        Qubiticks.OrderKit.qLt_mul_pos_left hf2 hp1y
      exact Qubiticks.OrderKit.qLt_trans h1 h2
    have hp12y : qLt qZero (qMul (qAdd y qOne) (qAdd y (qOfInt 625))) := Qubiticks.OrderKit.qMul_pos hp1y hpay
    have h1 : qLt (qMul (qMul (qAdd x qOne) (qAdd x (qOfInt 625))) (qAdd x (qOfInt 676)))
                  (qMul (qMul (qAdd y qOne) (qAdd y (qOfInt 625))) (qAdd x (qOfInt 676))) :=
      Qubiticks.OrderKit.qLt_mul_pos_right hm1 hp3x
    have h2 : qLt (qMul (qMul (qAdd y qOne) (qAdd y (qOfInt 625))) (qAdd x (qOfInt 676)))
                  (qMul (qMul (qAdd y qOne) (qAdd y (qOfInt 625))) (qAdd y (qOfInt 676))) :=
      Qubiticks.OrderKit.qLt_mul_pos_left hf3 hp12y
    exact Qubiticks.OrderKit.qLt_trans h1 h2
  have hden_pos : qLt qZero (Qubiticks.QB14.denG x) := by
    unfold Qubiticks.QB14.denG
    have h1 : qLt qZero (qAdd x qOne) := Qubiticks.OrderKit.qAdd_pos hx (by decide : qLt qZero qOne)
    have h2 : qLt qZero (qAdd x (qOfInt 625)) := Qubiticks.OrderKit.qAdd_pos hx (by decide)
    have h3 : qLt qZero (qAdd x (qOfInt 676)) := Qubiticks.OrderKit.qAdd_pos hx (by decide)
    exact Qubiticks.OrderKit.qMul_pos (Qubiticks.OrderKit.qMul_pos h1 h2) h3
  have hnum_pos_x : qLt qZero (Qubiticks.QB14.numG x) := by
    unfold Qubiticks.QB14.numG
    exact Qubiticks.qLt_qZero_qSub (Qubiticks.OrderKit.qLt_trans hxy hy)
  have hcross1 : qLt (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x))
                     (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG x)) :=
    Qubiticks.OrderKit.qLt_mul_pos_right hng hden_pos
  have hcross2 : qLt (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG x))
                     (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG y)) :=
    Qubiticks.OrderKit.qLt_mul_pos_left hdg hnum_pos_x
  have hprod : qLt (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x))
                   (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG y)) :=
    Qubiticks.OrderKit.qLt_trans hcross1 hcross2
  have hL : qEq (qMul (Qubiticks.QB14.oneG y) (Qubiticks.QB14.denG x))
                (qAdd (qMul (Qubiticks.QB14.denG y) (Qubiticks.QB14.denG x))
                      (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x))) := by
    unfold Qubiticks.QB14.oneG
    exact qRing_eq (fun i => if i=0 then Qubiticks.QB14.denG y else if i=1 then Qubiticks.QB14.numG y else Qubiticks.QB14.denG x)
      (RExpr.mul (RExpr.add v0 v1) v2)
      (RExpr.add (RExpr.mul v0 v2) (RExpr.mul v1 v2))
      (by decide)
  have hR : qEq (qMul (Qubiticks.QB14.oneG x) (Qubiticks.QB14.denG y))
                (qAdd (qMul (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y))
                      (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG y))) := by
    unfold Qubiticks.QB14.oneG
    exact qRing_eq (fun i => if i=0 then Qubiticks.QB14.denG x else if i=1 then Qubiticks.QB14.numG x else Qubiticks.QB14.denG y)
      (RExpr.mul (RExpr.add v0 v1) v2)
      (RExpr.add (RExpr.mul v0 v2) (RExpr.mul v1 v2))
      (by decide)
  have hC : qEq (qMul (Qubiticks.QB14.denG y) (Qubiticks.QB14.denG x))
                (qMul (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y)) :=
    Qubiticks.qMul_comm _ _
  have h1lt : qLt (qAdd (qMul (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y))
                      (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x)))
                (qAdd (qMul (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y))
                      (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG y))) :=
    Qubiticks.OrderKit.qLt_add_left hprod
  have hC2 : qEq (qAdd (qMul (Qubiticks.QB14.denG y) (Qubiticks.QB14.denG x))
                      (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x)))
                 (qAdd (qMul (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y))
                      (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x))) :=
    Qubiticks.qEq_congr_add hC (Qubiticks.qEq_refl _)
  have hadd : qLt (qAdd (qMul (Qubiticks.QB14.denG y) (Qubiticks.QB14.denG x))
                        (qMul (Qubiticks.QB14.numG y) (Qubiticks.QB14.denG x)))
                  (qAdd (qMul (Qubiticks.QB14.denG x) (Qubiticks.QB14.denG y))
                        (qMul (Qubiticks.QB14.numG x) (Qubiticks.QB14.denG y))) := by
    exact (Qubiticks.OrderKit.qLt_congr hC2 (Qubiticks.qEq_refl _)).mpr h1lt
  exact (Qubiticks.OrderKit.qLt_congr hL hR).mpr hadd

end BO17

end Qubiticks
