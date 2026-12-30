import Qubiticks.Era1.Strata3_Leptonic.LP1_Chirality_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_W_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs

/-!
Era 1 • Strata 3 (Leptonic) — LP.1 — PROOFS.

All eight theorems of the chirality tier: the Pauli triplet and chiral
projectors, the spin-half external carrier and field, the nilpotent vertex with
causal Dyck words and Catalan counts, and the four-leg lepton register with
reversal invariance.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace LP1

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.QB2
open Qubiticks.RingKit

/-! ## Closed finite matrix and scalar theorems -/

theorem T_LP_1_1_pauli_triplet : T_LP_1_1_pauli_triplet_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (mEqB_iff _ _).mp (by decide)

theorem T_LP_1_1_chiral_proj : T_LP_1_1_chiral_proj_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (gEqB_iff _ _).mp (by decide)
  · exact (gEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · intro i
    refine Fin.cases ?_ (fun i1 => ?_) i
    · exact ⟨(gEqB_iff _ _).mp (by decide), (gEqB_iff _ _).mp (by decide),
        (gEqB_iff _ _).mp (by decide), (gEqB_iff _ _).mp (by decide)⟩
    · refine Fin.cases ?_ (fun i2 => Fin.elim0 i2) i1
      exact ⟨(gEqB_iff _ _).mp (by decide), (gEqB_iff _ _).mp (by decide),
        (gEqB_iff _ _).mp (by decide), (gEqB_iff _ _).mp (by decide)⟩
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)

theorem T_LP_1_2_spin_half : T_LP_1_2_spin_half_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i1 => ?_) i
    · exact ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩
    · refine Fin.cases ?_ (fun i2 => ?_) i1
      · exact ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩
      · refine Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2
        exact ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩
  · exact (mEqB_iff _ _).mp (by decide)
  · intro hm
    have hfalse : mEqB (mScale (gOfRat QB2.qThreeQuarters) I4)
        (mScale (gOfRat qTwo) PiR) = false := by decide
    exact absurd ((mEqB_iff _ _).mpr hm) (by rw [hfalse]; decide)

theorem T_LP_1_3_nilpotent_vertex : T_LP_1_3_nilpotent_vertex_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (mEqB_iff _ _).mp (by decide)

/-! ## Causal admissibility, Dyck words and Catalan counts -/

theorem lp1_adm_alt : ∀ m : Nat, isAdmissibleWord (altWord m) = true
  | 0 => rfl
  | m + 1 => by
      show isAdmFrom 0 (.Jp :: .Jm :: altWord m) = true
      change isAdmFrom 0 (altWord m) = true
      exact lp1_adm_alt m

theorem lp1_dyck_alt : ∀ m : Nat, isDyckWord (altWord m) = true
  | 0 => rfl
  | m + 1 => by
      show isDyckFrom 0 (.Jp :: .Jm :: altWord m) = true
      change isDyckFrom 0 (altWord m) = true
      exact lp1_dyck_alt m

theorem lp1_altWord_snoc : ∀ m : Nat,
    altWord (m + 1) = altWord m ++ [.Jp, .Jm]
  | 0 => rfl
  | m + 1 => by
      show .Jp :: .Jm :: altWord (m + 1) =
        (.Jp :: .Jm :: altWord m) ++ [.Jp, .Jm]
      change .Jp :: .Jm :: altWord (m + 1) =
        .Jp :: .Jm :: (altWord m ++ [.Jp, .Jm])
      rw [lp1_altWord_snoc m]

theorem lp1_revAltWord_snoc : ∀ m : Nat,
    revAltWord (m + 1) = revAltWord m ++ [.Jm, .Jp]
  | 0 => rfl
  | m + 1 => by
      show .Jm :: .Jp :: revAltWord (m + 1) =
        (.Jm :: .Jp :: revAltWord m) ++ [.Jm, .Jp]
      change .Jm :: .Jp :: revAltWord (m + 1) =
        .Jm :: .Jp :: (revAltWord m ++ [.Jm, .Jp])
      rw [lp1_revAltWord_snoc m]

theorem lp1_reverse_alt : ∀ m : Nat, (altWord m).reverse = revAltWord m
  | 0 => rfl
  | m + 1 => by
      rw [lp1_altWord_snoc m]
      rw [List.reverse_append]
      rw [lp1_reverse_alt m]
      rfl

theorem lp1_wordRev_alt (m : Nat) : wordRev (altWord m) = revAltWord m :=
  lp1_reverse_alt m

theorem lp1_flip_revAlt : ∀ m : Nat, wordFlip (revAltWord m) = altWord m
  | 0 => rfl
  | m + 1 => by
      show wordFlip (.Jm :: .Jp :: revAltWord m) = .Jp :: .Jm :: altWord m
      change .Jp :: .Jm :: wordFlip (revAltWord m) = .Jp :: .Jm :: altWord m
      rw [lp1_flip_revAlt m]

theorem lp1_thetaL_alt (m : Nat) : thetaLWord (altWord m) = altWord m := by
  unfold thetaLWord
  rw [lp1_wordRev_alt m]
  exact lp1_flip_revAlt m

def lp1_head : List JStep → JStep
  | [] => .Jp
  | a :: _ => a

def lp1_tail : List JStep → List JStep
  | [] => []
  | _ :: l => l

theorem lp1_adm_JpJp (rest : List JStep) :
    isAdmissibleWord (.Jp :: .Jp :: rest) = false := rfl

theorem lp1_adm_Jm (s2 : JStep) (rest : List JStep) :
    isAdmissibleWord (.Jm :: s2 :: rest) = false := rfl

theorem lp1_bool_false_ne_true : ¬ (false = true) := by decide

theorem lp1_admissible_unique (m : Nat) (w : List JStep)
    (hw : w.length = 2 * m) :
    isAdmissibleWord w = true ↔ w = altWord m := by
  induction m generalizing w with
  | zero =>
      cases w with
      | nil => decide
      | cons s rest =>
          change rest.length + 1 = 0 at hw
          omega
  | succ m ih =>
      cases w with
      | nil =>
          change 0 = 2 * (m + 1) at hw
          omega
      | cons s w1 =>
          cases w1 with
          | nil =>
              change 1 = 2 * (m + 1) at hw
              omega
          | cons s2 rest =>
              change rest.length + 2 = 2 * (m + 1) at hw
              have hrest : rest.length = 2 * m := by omega
              have ihw := ih rest hrest
              cases s <;> cases s2
              · -- Jp, Jp
                constructor
                · intro h
                  rw [lp1_adm_JpJp rest] at h
                  exact absurd h lp1_bool_false_ne_true
                · intro h
                  have h1 := congrArg lp1_tail h
                  have h12 : JStep.Jp = JStep.Jm := congrArg lp1_head h1
                  exact absurd h12 (by decide)
              · -- Jp, Jm
                constructor
                · intro h
                  have hrestAdm : isAdmissibleWord rest = true := h
                  have heq := ihw.mp hrestAdm
                  rw [heq]
                  rfl
                · intro h
                  have hrestEq : rest = altWord m := by
                    have h1 := congrArg lp1_tail h
                    exact congrArg lp1_tail h1
                  have hrestAdm := ihw.mpr hrestEq
                  exact hrestAdm
              · -- Jm, Jp
                constructor
                · intro h
                  rw [lp1_adm_Jm .Jp rest] at h
                  exact absurd h lp1_bool_false_ne_true
                · intro h
                  have h12 : JStep.Jm = JStep.Jp := congrArg lp1_head h
                  exact absurd h12 (by decide)
              · -- Jm, Jm
                constructor
                · intro h
                  rw [lp1_adm_Jm .Jm rest] at h
                  exact absurd h lp1_bool_false_ne_true
                · intro h
                  have h12 : JStep.Jm = JStep.Jp := congrArg lp1_head h
                  exact absurd h12 (by decide)

theorem T_LP_1_3_causal_dyck : T_LP_1_3_causal_dyck_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m w hw
    exact lp1_admissible_unique m w hw
  · intro m hm
    cases m with
    | zero => omega
    | succ k =>
        refine ⟨lp1_adm_alt (k + 1), lp1_dyck_alt (k + 1),
          lp1_wordRev_alt (k + 1), ?_, ?_, lp1_thetaL_alt (k + 1)⟩
        · rw [lp1_wordRev_alt (k + 1)]
          rfl
        · rw [lp1_wordRev_alt (k + 1)]
          rfl
  · decide
  · decide

/-! ## The lepton register and reversal invariance -/

theorem lp1_qNeg_neg (a : RatV3) : qNeg (qNeg a) = a := by
  cases a with
  | mk num den pos =>
      show (⟨-(-num), den, pos⟩ : RatV3) = ⟨num, den, pos⟩
      rw [Int.neg_neg]

theorem T_LP_1_4_leg_register : T_LP_1_4_leg_register_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (gEqB_iff _ _).mp (by decide)
  · exact (gEqB_iff _ _).mp (by decide)
  · intro leg
    cases leg <;> exact (qEqB_iff _ _).mp (by decide)
  · intro leg
    cases leg <;>
      exact ⟨by decide, (qEqB_iff _ _).mp (by decide),
        (qEqB_iff _ _).mp (by decide), (qEqB_iff _ _).mp (by decide),
        by decide⟩
  · intro leg
    cases leg <;> decide
  · decide

theorem T_LP_1_4_reversal_invariance : T_LP_1_4_reversal_invariance_stmt := by
  intro o
  cases o with
  | mk qEM spin mHid =>
      refine ⟨?_, qEq_refl _, qEq_refl _, qEq_refl _⟩
      show (⟨qNeg (qNeg qEM), spin, mHid⟩ : ObsTriple) = ⟨qEM, spin, mHid⟩
      rw [lp1_qNeg_neg qEM]

/-! ## External-field linearity and closed coefficient checks -/

@[reducible] def rV (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i
@[reducible] def rC (k : Int) : RingKit.RExpr := RingKit.RExpr.const k
@[reducible] def rA (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b
@[reducible] def rS (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.sub a b
@[reducible] def rM (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b

theorem lp1_mEq_refl {n : Nat} (A : GMat n) : mEq A A :=
  fun i j => bt3_gEq_refl (A i j)

theorem lp1_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem lp1_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) :
    mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem lp1_mAdd_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mAdd A B) (mAdd A' B') :=
  fun i j => bt3_gAdd_congr (hA i j) (hB i j)

theorem lp1_mAdd_assoc {n : Nat} (A B C : GMat n) :
    mEq (mAdd (mAdd A B) C) (mAdd A (mAdd B C)) :=
  fun i j => bt3_gAdd_assoc_l (A i j) (B i j) (C i j)

theorem lp1_mAdd_zero_l {n : Nat} (A : GMat n) : mEq (mAdd (mZero n) A) A :=
  fun i j => bt3_gAdd_zero_l (A i j)

theorem lp1_mAdd_zero_r {n : Nat} (A : GMat n) : mEq (mAdd A (mZero n)) A :=
  fun i j => bt3_gAdd_zero_r (A i j)

theorem lp1_mScale_congr {n : Nat} {c c' : GaussianRat} {A A' : GMat n}
    (hc : gEq c c') (hA : mEq A A') : mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

theorem lp1_mScale_mAdd {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mScale c (mAdd A B)) (mAdd (mScale c A) (mScale c B)) :=
  fun i j => bt3_gMul_distrib_l c (A i j) (B i j)

theorem lp1_mScale_zero {n : Nat} (c : GaussianRat) :
    mEq (mScale c (mZero n)) (mZero n) :=
  fun _ _ => bt3_gMul_zero_r c

theorem lp1_mScale_assoc {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mScale a (mScale b A)) (mScale (gMul a b) A) :=
  fun i j => bt3_gEq_symm (bt3_gMul_assoc_l a b (A i j))

theorem lp1_mScale_swap {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mScale a (mScale b A)) (mScale b (mScale a A)) :=
  fun i j => BO0.bo0_gMul_swap a b (A i j)

theorem lp1_mScale_mAdd4 {n : Nat} (c : GaussianRat) (A B C D : GMat n) :
    mEq (mScale c (mAdd A (mAdd B (mAdd C D))))
      (mAdd (mScale c A) (mAdd (mScale c B) (mAdd (mScale c C) (mScale c D)))) := by
  refine lp1_mEq_trans (lp1_mScale_mAdd c A (mAdd B (mAdd C D))) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl (mScale c A)) ?_
  refine lp1_mEq_trans (lp1_mScale_mAdd c B (mAdd C D)) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl (mScale c B)) ?_
  exact lp1_mScale_mAdd c C D

theorem lp1_mSum2_4 (f : Fin 4 → Mat2) :
    mEq (mSum 2 ((List.finRange 4).map f))
      (mAdd (f 0) (mAdd (f 1) (mAdd (f 2) (f 3)))) := by
  show mEq (mAdd (f 0) (mAdd (f 1) (mAdd (f 2) (mAdd (f 3) (mZero 2)))))
      (mAdd (f 0) (mAdd (f 1) (mAdd (f 2) (f 3))))
  refine lp1_mAdd_congr (lp1_mEq_refl (f 0)) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl (f 1)) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl (f 2)) ?_
  exact lp1_mAdd_zero_r (f 3)

theorem lp1_kron_congr_l (A A' B : Mat2) (h : mEq A A') :
    mEq (kron A B) (kron A' B) :=
  fun i j => bt3_gMul_congr (h (ki4 i) (ki4 j)) (bt3_gEq_refl (B (kj4 i) (kj4 j)))

theorem lp1_kron_congr_r (A B B' : Mat2) (h : mEq B B') :
    mEq (kron A B) (kron A B') :=
  fun i j => bt3_gMul_congr (bt3_gEq_refl (A (ki4 i) (ki4 j))) (h (kj4 i) (kj4 j))

theorem lp1_kron_mAdd_l (A B C : Mat2) :
    mEq (kron (mAdd A B) C) (mAdd (kron A C) (kron B C)) := by
  intro i j
  exact gRing_eq (fun k => if k = 0 then A (ki4 i) (ki4 j) else
      if k = 1 then B (ki4 i) (ki4 j) else C (kj4 i) (kj4 j))
    (rM (rA (rV 0) (rV 1)) (rV 2))
    (rA (rM (rV 0) (rV 2)) (rM (rV 1) (rV 2))) rfl

theorem lp1_kron_mAdd_r (A B C : Mat2) :
    mEq (kron A (mAdd B C)) (mAdd (kron A B) (kron A C)) := by
  intro i j
  exact gRing_eq (fun k => if k = 0 then A (ki4 i) (ki4 j) else
      if k = 1 then B (kj4 i) (kj4 j) else C (kj4 i) (kj4 j))
    (rM (rV 0) (rA (rV 1) (rV 2)))
    (rA (rM (rV 0) (rV 1)) (rM (rV 0) (rV 2))) rfl

theorem lp1_kron_mScale_l (s : GaussianRat) (A B : Mat2) :
    mEq (kron (mScale s A) B) (mScale s (kron A B)) := by
  intro i j
  exact gRing_eq (fun k => if k = 0 then s else
      if k = 1 then A (ki4 i) (ki4 j) else B (kj4 i) (kj4 j))
    (rM (rM (rV 0) (rV 1)) (rV 2))
    (rM (rV 0) (rM (rV 1) (rV 2))) rfl

theorem lp1_kron_mScale_r (s : GaussianRat) (A B : Mat2) :
    mEq (kron A (mScale s B)) (mScale s (kron A B)) := by
  intro i j
  exact gRing_eq (fun k => if k = 0 then s else
      if k = 1 then A (ki4 i) (ki4 j) else B (kj4 i) (kj4 j))
    (rM (rV 1) (rM (rV 0) (rV 2)))
    (rM (rV 0) (rM (rV 1) (rV 2))) rfl

def lp1_Mmu (mu : Fin 4) : Mat2 := mScale gHalf (sigma mu)
def lp1_Cmu (mu : Fin 4) : Mat4 := kron (lp1_Mmu mu) I2
def lp1_Cq : Mat4 := kron I2 hatKappa
def lp1_outer (X : Mat4) : Mat4 :=
  mScale gHalf (mMul (mMul (dagger matUChi) X) matUChi)
def lp1_inLR (X : Mat4) : Mat4 :=
  mMul (mMul projLExt X) projRExt

theorem lp1_vac_term (r : RatV3) (mu : Fin 4) :
    mEq (mScale gHalf (mScale (gOfRat r) (sigma mu)))
      (mScale (gOfRat r) (lp1_Mmu mu)) :=
  lp1_mScale_swap gHalf (gOfRat r) (sigma mu)

theorem lp1_vacField2_expand (c : Fin 4 → RatV3) :
    mEq (vacField2 c)
      (mAdd (mScale (gOfRat (c 0)) (lp1_Mmu 0))
        (mAdd (mScale (gOfRat (c 1)) (lp1_Mmu 1))
          (mAdd (mScale (gOfRat (c 2)) (lp1_Mmu 2))
            (mScale (gOfRat (c 3)) (lp1_Mmu 3))))) := by
  unfold vacField2
  have hsum := lp1_mScale_congr (bt3_gEq_refl gHalf)
    (lp1_mSum2_4 (fun mu => mScale (gOfRat (c mu)) (sigma mu)))
  have hdist := lp1_mScale_mAdd4 gHalf
    (mScale (gOfRat (c 0)) (sigma 0))
    (mScale (gOfRat (c 1)) (sigma 1))
    (mScale (gOfRat (c 2)) (sigma 2))
    (mScale (gOfRat (c 3)) (sigma 3))
  have hswap : mEq
      (mAdd (mScale gHalf (mScale (gOfRat (c 0)) (sigma 0)))
        (mAdd (mScale gHalf (mScale (gOfRat (c 1)) (sigma 1)))
          (mAdd (mScale gHalf (mScale (gOfRat (c 2)) (sigma 2)))
            (mScale gHalf (mScale (gOfRat (c 3)) (sigma 3))))))
      (mAdd (mScale (gOfRat (c 0)) (lp1_Mmu 0))
        (mAdd (mScale (gOfRat (c 1)) (lp1_Mmu 1))
          (mAdd (mScale (gOfRat (c 2)) (lp1_Mmu 2))
            (mScale (gOfRat (c 3)) (lp1_Mmu 3))))) := by
    refine lp1_mAdd_congr (lp1_vac_term (c 0) 0) ?_
    refine lp1_mAdd_congr (lp1_vac_term (c 1) 1) ?_
    refine lp1_mAdd_congr (lp1_vac_term (c 2) 2) ?_
    exact lp1_vac_term (c 3) 3
  exact lp1_mEq_trans hsum (lp1_mEq_trans hdist hswap)

theorem lp1_kron_vac_expand (c : Fin 4 → RatV3) :
    mEq (kron (vacField2 c) I2)
      (mAdd (mScale (gOfRat (c 0)) (lp1_Cmu 0))
        (mAdd (mScale (gOfRat (c 1)) (lp1_Cmu 1))
          (mAdd (mScale (gOfRat (c 2)) (lp1_Cmu 2))
            (mScale (gOfRat (c 3)) (lp1_Cmu 3))))) := by
  have hv := lp1_vacField2_expand c
  have hk : mEq (kron (vacField2 c) I2)
      (kron (mAdd (mScale (gOfRat (c 0)) (lp1_Mmu 0))
        (mAdd (mScale (gOfRat (c 1)) (lp1_Mmu 1))
          (mAdd (mScale (gOfRat (c 2)) (lp1_Mmu 2))
            (mScale (gOfRat (c 3)) (lp1_Mmu 3))))) I2) :=
    lp1_kron_congr_l _ _ I2 hv
  have h1 : mEq
      (kron (mAdd (mScale (gOfRat (c 0)) (lp1_Mmu 0))
        (mAdd (mScale (gOfRat (c 1)) (lp1_Mmu 1))
          (mAdd (mScale (gOfRat (c 2)) (lp1_Mmu 2))
            (mScale (gOfRat (c 3)) (lp1_Mmu 3))))) I2)
      (mAdd (kron (mScale (gOfRat (c 0)) (lp1_Mmu 0)) I2)
        (mAdd (kron (mScale (gOfRat (c 1)) (lp1_Mmu 1)) I2)
          (mAdd (kron (mScale (gOfRat (c 2)) (lp1_Mmu 2)) I2)
            (kron (mScale (gOfRat (c 3)) (lp1_Mmu 3)) I2)))) := by
    refine lp1_mEq_trans (lp1_kron_mAdd_l _ _ _) ?_
    refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
    refine lp1_mEq_trans (lp1_kron_mAdd_l _ _ _) ?_
    refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
    exact lp1_kron_mAdd_l _ _ _
  have h2 : mEq
      (mAdd (kron (mScale (gOfRat (c 0)) (lp1_Mmu 0)) I2)
        (mAdd (kron (mScale (gOfRat (c 1)) (lp1_Mmu 1)) I2)
          (mAdd (kron (mScale (gOfRat (c 2)) (lp1_Mmu 2)) I2)
            (kron (mScale (gOfRat (c 3)) (lp1_Mmu 3)) I2))))
      (mAdd (mScale (gOfRat (c 0)) (lp1_Cmu 0))
        (mAdd (mScale (gOfRat (c 1)) (lp1_Cmu 1))
          (mAdd (mScale (gOfRat (c 2)) (lp1_Cmu 2))
            (mScale (gOfRat (c 3)) (lp1_Cmu 3))))) := by
    refine lp1_mAdd_congr (lp1_kron_mScale_l _ _ I2) ?_
    refine lp1_mAdd_congr (lp1_kron_mScale_l _ _ I2) ?_
    refine lp1_mAdd_congr (lp1_kron_mScale_l _ _ I2) ?_
    exact lp1_kron_mScale_l _ _ I2
  exact lp1_mEq_trans hk (lp1_mEq_trans h1 h2)

theorem lp1_extField_expand (c : Fin 4 → RatV3) (q : RatV3) :
    mEq (extField c q)
      (mAdd
        (mAdd (mScale (gOfRat (c 0)) (lp1_Cmu 0))
          (mAdd (mScale (gOfRat (c 1)) (lp1_Cmu 1))
            (mAdd (mScale (gOfRat (c 2)) (lp1_Cmu 2))
              (mScale (gOfRat (c 3)) (lp1_Cmu 3)))))
        (mScale (gOfRat q) lp1_Cq)) := by
  unfold extField
  have hk := lp1_kron_vac_expand c
  have hq : mEq (mScale (gOfRat q) (kron I2 hatKappa))
      (mScale (gOfRat q) lp1_Cq) := lp1_mEq_refl _
  exact lp1_mAdd_congr hk hq

theorem lp1_outer_congr {X Y : Mat4} (h : mEq X Y) :
    mEq (lp1_outer X) (lp1_outer Y) :=
  lp1_mScale_congr (bt3_gEq_refl gHalf)
    (qb0_mMul_congr (qb0_mMul_congr (bt3_mEq_refl (dagger matUChi)) h)
      (bt3_mEq_refl matUChi))

theorem lp1_inLR_congr {X Y : Mat4} (h : mEq X Y) :
    mEq (lp1_inLR X) (lp1_inLR Y) :=
  qb0_mMul_congr (qb0_mMul_congr (bt3_mEq_refl projLExt) h)
    (bt3_mEq_refl projRExt)

theorem lp1_outer_add (X Y : Mat4) :
    mEq (lp1_outer (mAdd X Y)) (mAdd (lp1_outer X) (lp1_outer Y)) := by
  unfold lp1_outer
  have hinner : mEq (mMul (mMul (dagger matUChi) (mAdd X Y)) matUChi)
      (mAdd (mMul (mMul (dagger matUChi) X) matUChi)
        (mMul (mMul (dagger matUChi) Y) matUChi)) :=
    lp1_mEq_trans
      (qb0_mMul_congr (qb0_mMul_add_r (dagger matUChi) X Y)
        (bt3_mEq_refl matUChi))
      (qb0_mMul_add_l (mMul (dagger matUChi) X)
        (mMul (dagger matUChi) Y) matUChi)
  exact lp1_mEq_trans (lp1_mScale_congr (bt3_gEq_refl gHalf) hinner)
    (qb0_mScale_add gHalf
      (mMul (mMul (dagger matUChi) X) matUChi)
      (mMul (mMul (dagger matUChi) Y) matUChi))

theorem lp1_outer_scale (s : GaussianRat) (X : Mat4) :
    mEq (lp1_outer (mScale s X)) (mScale s (lp1_outer X)) := by
  unfold lp1_outer
  have h1 : mEq (mMul (mMul (dagger matUChi) (mScale s X)) matUChi)
      (mScale s (mMul (mMul (dagger matUChi) X) matUChi)) :=
    lp1_mEq_trans
      (qb0_mMul_congr (qb0_mMul_scale_m_r s (dagger matUChi) X)
        (bt3_mEq_refl matUChi))
      (qb0_mMul_scale_m_l s (mMul (dagger matUChi) X) matUChi)
  exact lp1_mEq_trans (lp1_mScale_congr (bt3_gEq_refl gHalf) h1)
    (lp1_mScale_swap gHalf s (mMul (mMul (dagger matUChi) X) matUChi))

theorem lp1_inLR_add (X Y : Mat4) :
    mEq (lp1_inLR (mAdd X Y)) (mAdd (lp1_inLR X) (lp1_inLR Y)) := by
  unfold lp1_inLR
  exact lp1_mEq_trans
    (qb0_mMul_congr (qb0_mMul_add_r projLExt X Y) (bt3_mEq_refl projRExt))
    (qb0_mMul_add_l (mMul projLExt X) (mMul projLExt Y) projRExt)

theorem lp1_inLR_scale (s : GaussianRat) (X : Mat4) :
    mEq (lp1_inLR (mScale s X)) (mScale s (lp1_inLR X)) := by
  unfold lp1_inLR
  exact lp1_mEq_trans
    (qb0_mMul_congr (qb0_mMul_scale_m_r s projLExt X) (bt3_mEq_refl projRExt))
    (qb0_mMul_scale_m_l s (mMul projLExt X) projRExt)

theorem lp1_outer_Cmu :
    ∀ mu : Fin 4, mEq (lp1_outer (lp1_Cmu mu)) (lp1_Cmu mu) := by
  have hB : ∀ mu : Fin 4, mEqB (lp1_outer (lp1_Cmu mu)) (lp1_Cmu mu) = true :=
    by decide
  intro mu
  exact (mEqB_iff _ _).mp (hB mu)

theorem lp1_outer_Cq : mEq (lp1_outer lp1_Cq) (kron I2 sigma1) :=
  (mEqB_iff _ _).mp (by decide)

theorem lp1_inLR_Cmu :
    ∀ mu : Fin 4, mEq (lp1_inLR (lp1_Cmu mu)) (mZero 4) := by
  have hB : ∀ mu : Fin 4, mEqB (lp1_inLR (lp1_Cmu mu)) (mZero 4) = true :=
    by decide
  intro mu
  exact (mEqB_iff _ _).mp (hB mu)

theorem lp1_inLR_Cq_entry : gEq (lp1_inLR lp1_Cq 0 0) gHalf :=
  (gEqB_iff _ _).mp (by decide)


def lp1_sum4 (X : Fin 4 → Mat4) : Mat4 :=
  mAdd (X 0) (mAdd (X 1) (mAdd (X 2) (X 3)))

def lp1_Term (c : Fin 4 → RatV3) (mu : Fin 4) : Mat4 :=
  mScale (gOfRat (c mu)) (lp1_Cmu mu)

theorem lp1_sum4_congr (X Y : Fin 4 → Mat4) (h : ∀ mu : Fin 4, mEq (X mu) (Y mu)) :
    mEq (lp1_sum4 X) (lp1_sum4 Y) := by
  unfold lp1_sum4
  refine lp1_mAdd_congr (h 0) ?_
  refine lp1_mAdd_congr (h 1) ?_
  exact lp1_mAdd_congr (h 2) (h 3)

theorem lp1_sum4_zero (X : Fin 4 → Mat4) (h : ∀ mu : Fin 4, mEq (X mu) (mZero 4)) :
    mEq (lp1_sum4 X) (mZero 4) := by
  have h23 : mEq (mAdd (X 2) (X 3)) (mZero 4) :=
    lp1_mEq_trans (lp1_mAdd_congr (h 2) (h 3)) (lp1_mAdd_zero_l (mZero 4))
  have h123 : mEq (mAdd (X 1) (mAdd (X 2) (X 3))) (mZero 4) :=
    lp1_mEq_trans (lp1_mAdd_congr (h 1) h23) (lp1_mAdd_zero_l (mZero 4))
  exact lp1_mEq_trans (lp1_mAdd_congr (h 0) h123) (lp1_mAdd_zero_l (mZero 4))

theorem lp1_outer_sum4 (X : Fin 4 → Mat4) :
    mEq (lp1_outer (lp1_sum4 X))
      (lp1_sum4 (fun mu => lp1_outer (X mu))) := by
  unfold lp1_sum4
  refine lp1_mEq_trans (lp1_outer_add (X 0) (mAdd (X 1) (mAdd (X 2) (X 3)))) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
  refine lp1_mEq_trans (lp1_outer_add (X 1) (mAdd (X 2) (X 3))) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
  exact lp1_outer_add (X 2) (X 3)

theorem lp1_inLR_sum4 (X : Fin 4 → Mat4) :
    mEq (lp1_inLR (lp1_sum4 X))
      (lp1_sum4 (fun mu => lp1_inLR (X mu))) := by
  unfold lp1_sum4
  refine lp1_mEq_trans (lp1_inLR_add (X 0) (mAdd (X 1) (mAdd (X 2) (X 3)))) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
  refine lp1_mEq_trans (lp1_inLR_add (X 1) (mAdd (X 2) (X 3))) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
  exact lp1_inLR_add (X 2) (X 3)

theorem lp1_extField_conj (c : Fin 4 → RatV3) (q : RatV3) :
    mEq (lp1_outer (extField c q))
      (mAdd (kron (vacField2 c) I2)
        (mScale (gOfRat q) (kron I2 sigma1))) := by
  have hE : mEq (extField c q)
      (mAdd (lp1_sum4 (lp1_Term c)) (mScale (gOfRat q) lp1_Cq)) :=
    lp1_extField_expand c q
  have hsplit : mEq (lp1_outer (mAdd (lp1_sum4 (lp1_Term c))
        (mScale (gOfRat q) lp1_Cq)))
      (mAdd (lp1_outer (lp1_sum4 (lp1_Term c)))
        (lp1_outer (mScale (gOfRat q) lp1_Cq))) :=
    lp1_outer_add _ _
  have hOuter : mEq (lp1_outer (extField c q))
      (mAdd (lp1_sum4 (fun mu => lp1_outer (lp1_Term c mu)))
        (mScale (gOfRat q) (lp1_outer lp1_Cq))) :=
    lp1_mEq_trans (lp1_mEq_trans (lp1_outer_congr hE) hsplit)
      (lp1_mAdd_congr (lp1_outer_sum4 (lp1_Term c))
        (lp1_outer_scale (gOfRat q) lp1_Cq))
  have hTerm : mEq (lp1_sum4 (fun mu => lp1_outer (lp1_Term c mu)))
      (lp1_sum4 (lp1_Term c)) :=
    lp1_sum4_congr _ _ (fun mu =>
      lp1_mEq_trans (lp1_outer_scale (gOfRat (c mu)) (lp1_Cmu mu))
        (lp1_mScale_congr (bt3_gEq_refl (gOfRat (c mu))) (lp1_outer_Cmu mu)))
  have hQ : mEq (lp1_outer lp1_Cq) (kron I2 sigma1) := lp1_outer_Cq
  have hmid : mEq
      (mAdd (lp1_sum4 (fun mu => lp1_outer (lp1_Term c mu)))
        (mScale (gOfRat q) (lp1_outer lp1_Cq)))
      (mAdd (lp1_sum4 (lp1_Term c))
        (mScale (gOfRat q) (kron I2 sigma1))) :=
    lp1_mAdd_congr hTerm (lp1_mScale_congr (bt3_gEq_refl (gOfRat q)) hQ)
  exact lp1_mEq_trans (lp1_mEq_trans hOuter hmid)
    (lp1_mAdd_congr (lp1_mEq_symm (lp1_kron_vac_expand c)) (lp1_mEq_refl _))

theorem lp1_extFieldLR_decomp (c : Fin 4 → RatV3) (q : RatV3) :
    mEq (extFieldLR c q) (mScale (gOfRat q) (lp1_inLR lp1_Cq)) := by
  have hE : mEq (extField c q)
      (mAdd (lp1_sum4 (lp1_Term c)) (mScale (gOfRat q) lp1_Cq)) :=
    lp1_extField_expand c q
  have h1 : mEq (lp1_inLR (extField c q))
      (lp1_inLR (mAdd (lp1_sum4 (lp1_Term c)) (mScale (gOfRat q) lp1_Cq))) :=
    lp1_inLR_congr hE
  have h2 : mEq (lp1_inLR (mAdd (lp1_sum4 (lp1_Term c))
        (mScale (gOfRat q) lp1_Cq)))
      (mAdd (lp1_inLR (lp1_sum4 (lp1_Term c)))
        (lp1_inLR (mScale (gOfRat q) lp1_Cq))) :=
    lp1_inLR_add _ _
  have h3 : mEq (lp1_inLR (lp1_sum4 (lp1_Term c)))
      (lp1_sum4 (fun mu => lp1_inLR (lp1_Term c mu))) :=
    lp1_inLR_sum4 _
  have hterm : ∀ mu : Fin 4, mEq (lp1_inLR (lp1_Term c mu)) (mZero 4) := by
    intro mu
    refine lp1_mEq_trans (lp1_inLR_scale (gOfRat (c mu)) (lp1_Cmu mu)) ?_
    refine lp1_mEq_trans
      (lp1_mScale_congr (bt3_gEq_refl (gOfRat (c mu))) (lp1_inLR_Cmu mu)) ?_
    exact lp1_mScale_zero (gOfRat (c mu))
  have h4 : mEq (lp1_sum4 (fun mu => lp1_inLR (lp1_Term c mu))) (mZero 4) :=
    lp1_sum4_zero _ hterm
  have h5 : mEq (lp1_inLR (mScale (gOfRat q) lp1_Cq))
      (mScale (gOfRat q) (lp1_inLR lp1_Cq)) :=
    lp1_inLR_scale (gOfRat q) lp1_Cq
  have hchain : mEq (lp1_inLR (extField c q))
      (mAdd (mZero 4) (mScale (gOfRat q) (lp1_inLR lp1_Cq))) :=
    lp1_mEq_trans h1 (lp1_mEq_trans h2
      (lp1_mEq_trans (lp1_mAdd_congr h3 h5)
        (lp1_mAdd_congr h4 (lp1_mEq_refl _))))
  exact lp1_mEq_trans (by
      show mEq (mMul (mMul projLExt (extField c q)) projRExt)
        (lp1_inLR (extField c q))
      exact lp1_mEq_refl _)
    (lp1_mEq_trans hchain (lp1_mAdd_zero_l _))

theorem lp1_mTr_add4 (A B C D : Mat4) :
    gEq (mTr (mAdd A (mAdd B (mAdd C D))))
      (gAdd (mTr A) (gAdd (mTr B) (gAdd (mTr C) (mTr D)))) := by
  refine bt3_gEq_trans (qb0_mTr_add A (mAdd B (mAdd C D))) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (mTr A)) ?_
  refine bt3_gEq_trans (qb0_mTr_add B (mAdd C D)) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (mTr B)) ?_
  exact qb0_mTr_add C D

theorem lp1_trace_Cmu_0 : gEq (mTr (lp1_Cmu 0)) (gOfRat qTwo) :=
  (gEqB_iff _ _).mp (by decide)

theorem lp1_trace_Cmu_1 : gEq (mTr (lp1_Cmu 1)) gZero :=
  (gEqB_iff _ _).mp (by decide)

theorem lp1_trace_Cmu_2 : gEq (mTr (lp1_Cmu 2)) gZero :=
  (gEqB_iff _ _).mp (by decide)

theorem lp1_trace_Cmu_3 : gEq (mTr (lp1_Cmu 3)) gZero :=
  (gEqB_iff _ _).mp (by decide)

theorem lp1_trace_Cq : gEq (mTr lp1_Cq) gZero :=
  (gEqB_iff _ _).mp (by decide)

theorem lp1_gOfRat_mul_qTwo (r : RatV3) :
    gEq (gMul (gOfRat r) (gOfRat qTwo)) (gOfRat (qMul qTwo r)) :=
  bt3_gEq_trans (bt3_gMul_comm_l (gOfRat r) (gOfRat qTwo))
    (qb2_gMul_gOfRat qTwo r)


theorem lp1_gAdd_zero_tail2 (a : GaussianRat) :
    gEq (gAdd (gAdd a (gAdd gZero (gAdd gZero gZero))) gZero) a := by
  have h1 : gEq (gAdd gZero (gAdd gZero gZero)) gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_l (gAdd gZero gZero)) (bt3_gAdd_zero_l gZero)
  have h2 : gEq (gAdd a (gAdd gZero (gAdd gZero gZero))) a :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl a) h1) (bt3_gAdd_zero_r a)
  exact bt3_gEq_trans (bt3_gAdd_congr h2 (bt3_gEq_refl gZero)) (bt3_gAdd_zero_r a)

theorem lp1_extField_trace (c : Fin 4 → RatV3) (q : RatV3) :
    gEq (tr4 (extField c q)) (gOfRat (qMul qTwo (c 0))) := by
  have hE : mEq (extField c q)
      (mAdd (lp1_sum4 (lp1_Term c)) (mScale (gOfRat q) lp1_Cq)) :=
    lp1_extField_expand c q
  have htr1 : gEq (tr4 (extField c q))
      (gAdd (mTr (lp1_sum4 (lp1_Term c)))
        (mTr (mScale (gOfRat q) lp1_Cq))) :=
    bt3_gEq_trans (qb0_mTr_congr hE)
      (qb0_mTr_add (lp1_sum4 (lp1_Term c)) (mScale (gOfRat q) lp1_Cq))
  have hsumTr : gEq (mTr (lp1_sum4 (lp1_Term c)))
      (gAdd (mTr (lp1_Term c 0)) (gAdd (mTr (lp1_Term c 1))
        (gAdd (mTr (lp1_Term c 2)) (mTr (lp1_Term c 3))))) := by
    show gEq (mTr (mAdd (lp1_Term c 0) (mAdd (lp1_Term c 1)
      (mAdd (lp1_Term c 2) (lp1_Term c 3))))) _
    exact lp1_mTr_add4 _ _ _ _
  have hT0 : gEq (mTr (lp1_Term c 0)) (gMul (gOfRat (c 0)) (gOfRat qTwo)) := by
    unfold lp1_Term
    exact bt3_gEq_trans (qb0_mTr_scale (gOfRat (c 0)) (lp1_Cmu 0))
      (bt3_gMul_congr (bt3_gEq_refl (gOfRat (c 0))) lp1_trace_Cmu_0)
  have hT1 : gEq (mTr (lp1_Term c 1)) gZero := by
    unfold lp1_Term
    exact bt3_gEq_trans (qb0_mTr_scale (gOfRat (c 1)) (lp1_Cmu 1))
      (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat (c 1))) lp1_trace_Cmu_1)
        (bt3_gMul_zero_r (gOfRat (c 1))))
  have hT2 : gEq (mTr (lp1_Term c 2)) gZero := by
    unfold lp1_Term
    exact bt3_gEq_trans (qb0_mTr_scale (gOfRat (c 2)) (lp1_Cmu 2))
      (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat (c 2))) lp1_trace_Cmu_2)
        (bt3_gMul_zero_r (gOfRat (c 2))))
  have hT3 : gEq (mTr (lp1_Term c 3)) gZero := by
    unfold lp1_Term
    exact bt3_gEq_trans (qb0_mTr_scale (gOfRat (c 3)) (lp1_Cmu 3))
      (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat (c 3))) lp1_trace_Cmu_3)
        (bt3_gMul_zero_r (gOfRat (c 3))))
  have hTq : gEq (mTr (mScale (gOfRat q) lp1_Cq)) gZero :=
    bt3_gEq_trans (qb0_mTr_scale (gOfRat q) lp1_Cq)
      (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat q)) lp1_trace_Cq)
        (bt3_gMul_zero_r (gOfRat q)))
  have hsumVal : gEq
      (gAdd (mTr (lp1_Term c 0)) (gAdd (mTr (lp1_Term c 1))
        (gAdd (mTr (lp1_Term c 2)) (mTr (lp1_Term c 3)))))
      (gAdd (gMul (gOfRat (c 0)) (gOfRat qTwo))
        (gAdd gZero (gAdd gZero gZero))) := by
    refine bt3_gAdd_congr hT0 ?_
    refine bt3_gAdd_congr hT1 ?_
    refine bt3_gAdd_congr hT2 hT3
  have hval : gEq (tr4 (extField c q))
      (gAdd (gAdd (gMul (gOfRat (c 0)) (gOfRat qTwo))
        (gAdd gZero (gAdd gZero gZero))) gZero) :=
    bt3_gEq_trans htr1
      (bt3_gEq_trans (bt3_gAdd_congr hsumTr (bt3_gEq_refl _))
        (bt3_gAdd_congr hsumVal hTq))
  exact bt3_gEq_trans hval
    (bt3_gEq_trans (lp1_gAdd_zero_tail2 (gMul (gOfRat (c 0)) (gOfRat qTwo)))
      (lp1_gOfRat_mul_qTwo (c 0)))


def lp1_A (c : Fin 4 → RatV3) : Mat4 := lp1_sum4 (lp1_Term c)
def lp1_Q (q : RatV3) : Mat4 := mScale (gOfRat q) lp1_Cq

theorem lp1_mMul_sum4_l (X : Fin 4 → Mat4) (B : Mat4) :
    mEq (mMul (lp1_sum4 X) B) (lp1_sum4 (fun mu => mMul (X mu) B)) := by
  unfold lp1_sum4
  refine lp1_mEq_trans (qb0_mMul_add_l (X 0) (mAdd (X 1) (mAdd (X 2) (X 3))) B) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
  refine lp1_mEq_trans (qb0_mMul_add_l (X 1) (mAdd (X 2) (X 3)) B) ?_
  refine lp1_mAdd_congr (lp1_mEq_refl _) ?_
  exact qb0_mMul_add_l (X 2) (X 3) B

theorem lp1_gsum4_zero (a b c d : GaussianRat)
    (ha : gEq a gZero) (hb : gEq b gZero)
    (hc : gEq c gZero) (hd : gEq d gZero) :
    gEq (gAdd a (gAdd b (gAdd c d))) gZero := by
  have hcd : gEq (gAdd c d) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hc hd) (bt3_gAdd_zero_l gZero)
  have hbcd : gEq (gAdd b (gAdd c d)) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hb hcd) (bt3_gAdd_zero_l gZero)
  exact bt3_gEq_trans (bt3_gAdd_congr ha hbcd) (bt3_gAdd_zero_l gZero)

theorem lp1_tr_Cmu_Cq :
    ∀ mu : Fin 4, gEq (mTr (mMul (lp1_Cmu mu) lp1_Cq)) gZero := by
  have hB : ∀ mu : Fin 4,
      gEqB (mTr (mMul (lp1_Cmu mu) lp1_Cq)) gZero = true := by decide
  intro mu
  exact (gEqB_iff _ _).mp (hB mu)

theorem lp1_tr_Cq_sq : gEq (mTr (mMul lp1_Cq lp1_Cq)) (gOfRat qFour) :=
  (gEqB_iff _ _).mp (by decide)

theorem lp1_qq_scale (q : RatV3) :
    gEq (gMul (gMul (gOfRat q) (gOfRat q)) (gOfRat qFour))
      (gOfRat (qMul qFour (qMul q q))) :=
  bt3_gEq_trans
    (bt3_gMul_comm_l (gMul (gOfRat q) (gOfRat q)) (gOfRat qFour))
    (bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (gOfRat qFour)) (qb2_gMul_gOfRat q q))
      (qb2_gMul_gOfRat qFour (qMul q q)))

theorem lp1_gSub_cancel_zero (a b : GaussianRat) :
    gEq (gSub (gAdd a (gAdd gZero (gAdd gZero b))) a) b :=
  gRing_eq (fun i => if i = 0 then a else b)
    (rS (rA (rV 0) (rA (rC 0) (rA (rC 0) (rV 1)))) (rV 0))
    (rV 1) rfl


theorem lp1_extField_interaction (c : Fin 4 → RatV3) (q : RatV3) :
    gEq (extInteractionStrength c q)
      (gOfRat (qMul qFour (qMul q q))) := by
  have hF : mEq (extField c q) (mAdd (lp1_A c) (lp1_Q q)) :=
    lp1_extField_expand c q
  have h0 : mEq (extField c qZero)
      (mAdd (lp1_A c) (mScale (gOfRat qZero) lp1_Cq)) :=
    lp1_extField_expand c qZero
  have hz : mEq (mScale (gOfRat qZero) lp1_Cq) (mZero 4) :=
    BO0.bo0_mScale_gofrat_zero (qEq_refl qZero) lp1_Cq
  have hF0 : mEq (extField c qZero) (lp1_A c) :=
    lp1_mEq_trans h0
      (lp1_mEq_trans (lp1_mAdd_congr (lp1_mEq_refl (lp1_A c)) hz)
        (lp1_mAdd_zero_r (lp1_A c)))
  have hFsq : mEq (mMul (extField c q) (extField c q))
      (mAdd (mMul (lp1_A c) (lp1_A c))
        (mAdd (mMul (lp1_A c) (lp1_Q q))
          (mAdd (mMul (lp1_Q q) (lp1_A c))
            (mMul (lp1_Q q) (lp1_Q q))))) := by
    have h1 : mEq (mMul (extField c q) (extField c q))
        (mMul (mAdd (lp1_A c) (lp1_Q q)) (mAdd (lp1_A c) (lp1_Q q))) :=
      qb0_mMul_congr hF hF
    have h2 : mEq (mMul (mAdd (lp1_A c) (lp1_Q q)) (mAdd (lp1_A c) (lp1_Q q)))
        (mAdd (mAdd (mMul (lp1_A c) (lp1_A c)) (mMul (lp1_A c) (lp1_Q q)))
          (mAdd (mMul (lp1_Q q) (lp1_A c)) (mMul (lp1_Q q) (lp1_Q q)))) :=
      lp1_mEq_trans (qb0_mMul_add_l (lp1_A c) (lp1_Q q)
          (mAdd (lp1_A c) (lp1_Q q)))
        (lp1_mAdd_congr (qb0_mMul_add_r (lp1_A c) (lp1_A c) (lp1_Q q))
          (qb0_mMul_add_r (lp1_Q q) (lp1_A c) (lp1_Q q)))
    have h3 : mEq
        (mAdd (mAdd (mMul (lp1_A c) (lp1_A c)) (mMul (lp1_A c) (lp1_Q q)))
          (mAdd (mMul (lp1_Q q) (lp1_A c)) (mMul (lp1_Q q) (lp1_Q q))))
        (mAdd (mMul (lp1_A c) (lp1_A c))
          (mAdd (mMul (lp1_A c) (lp1_Q q))
            (mAdd (mMul (lp1_Q q) (lp1_A c)) (mMul (lp1_Q q) (lp1_Q q))))) :=
      qb0_mAdd_assoc (mMul (lp1_A c) (lp1_A c)) (mMul (lp1_A c) (lp1_Q q))
        (mAdd (mMul (lp1_Q q) (lp1_A c)) (mMul (lp1_Q q) (lp1_Q q)))
    exact lp1_mEq_trans h1 (lp1_mEq_trans h2 h3)
  have htrF : gEq (tr4 (mMul (extField c q) (extField c q)))
      (gAdd (mTr (mMul (lp1_A c) (lp1_A c)))
        (gAdd (mTr (mMul (lp1_A c) (lp1_Q q)))
          (gAdd (mTr (mMul (lp1_Q q) (lp1_A c)))
            (mTr (mMul (lp1_Q q) (lp1_Q q)))))) :=
    bt3_gEq_trans (qb0_mTr_congr hFsq) (lp1_mTr_add4 _ _ _ _)
  have htrF0 : gEq (tr4 (mMul (extField c qZero) (extField c qZero)))
      (mTr (mMul (lp1_A c) (lp1_A c))) :=
    qb0_mTr_congr (qb0_mMul_congr hF0 hF0)
  have hAQmul : mEq (mMul (lp1_A c) (lp1_Q q))
      (lp1_sum4 (fun mu => mMul (lp1_Term c mu) (lp1_Q q))) :=
    lp1_mMul_sum4_l (lp1_Term c) (lp1_Q q)
  have hAQ1 : gEq (tr4 (mMul (lp1_A c) (lp1_Q q)))
      (mTr (lp1_sum4 (fun mu => mMul (lp1_Term c mu) (lp1_Q q)))) :=
    qb0_mTr_congr hAQmul
  have hAQ2 : gEq (mTr (lp1_sum4 (fun mu => mMul (lp1_Term c mu) (lp1_Q q))))
      (gAdd (mTr (mMul (lp1_Term c 0) (lp1_Q q)))
        (gAdd (mTr (mMul (lp1_Term c 1) (lp1_Q q)))
          (gAdd (mTr (mMul (lp1_Term c 2) (lp1_Q q)))
            (mTr (mMul (lp1_Term c 3) (lp1_Q q)))))) := by
    show gEq (mTr (mAdd (mMul (lp1_Term c 0) (lp1_Q q))
      (mAdd (mMul (lp1_Term c 1) (lp1_Q q))
        (mAdd (mMul (lp1_Term c 2) (lp1_Q q))
          (mMul (lp1_Term c 3) (lp1_Q q)))))) _
    exact lp1_mTr_add4 _ _ _ _
  have hterm : ∀ mu : Fin 4,
      gEq (mTr (mMul (lp1_Term c mu) (lp1_Q q))) gZero := by
    intro mu
    have hm : mEq (mMul (lp1_Term c mu) (lp1_Q q))
        (mScale (gMul (gOfRat (c mu)) (gOfRat q))
          (mMul (lp1_Cmu mu) lp1_Cq)) :=
      qb0_mMul_scale_scale (gOfRat (c mu)) (gOfRat q)
        (lp1_Cmu mu) lp1_Cq
    have h1 : gEq (mTr (mMul (lp1_Term c mu) (lp1_Q q)))
        (gMul (gMul (gOfRat (c mu)) (gOfRat q))
          (mTr (mMul (lp1_Cmu mu) lp1_Cq))) :=
      bt3_gEq_trans (qb0_mTr_congr hm)
        (qb0_mTr_scale (gMul (gOfRat (c mu)) (gOfRat q))
          (mMul (lp1_Cmu mu) lp1_Cq))
    exact bt3_gEq_trans h1
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (lp1_tr_Cmu_Cq mu))
        (bt3_gMul_zero_r _))
  have hAQ3 : gEq
      (gAdd (mTr (mMul (lp1_Term c 0) (lp1_Q q)))
        (gAdd (mTr (mMul (lp1_Term c 1) (lp1_Q q)))
          (gAdd (mTr (mMul (lp1_Term c 2) (lp1_Q q)))
            (mTr (mMul (lp1_Term c 3) (lp1_Q q)))))) gZero :=
    lp1_gsum4_zero _ _ _ _ (hterm 0) (hterm 1) (hterm 2) (hterm 3)
  have hAQ : gEq (tr4 (mMul (lp1_A c) (lp1_Q q))) gZero :=
    bt3_gEq_trans hAQ1 (bt3_gEq_trans hAQ2 hAQ3)
  have hQA : gEq (tr4 (mMul (lp1_Q q) (lp1_A c))) gZero :=
    bt3_gEq_trans (qb1_tr4_mMul_comm (lp1_Q q) (lp1_A c)) hAQ
  have hQmul : mEq (mMul (lp1_Q q) (lp1_Q q))
      (mScale (gMul (gOfRat q) (gOfRat q)) (mMul lp1_Cq lp1_Cq)) :=
    qb0_mMul_scale_scale (gOfRat q) (gOfRat q) lp1_Cq lp1_Cq
  have hQQ1 : gEq (tr4 (mMul (lp1_Q q) (lp1_Q q)))
      (gMul (gMul (gOfRat q) (gOfRat q))
        (mTr (mMul lp1_Cq lp1_Cq))) :=
    bt3_gEq_trans (qb0_mTr_congr hQmul)
      (qb0_mTr_scale (gMul (gOfRat q) (gOfRat q)) (mMul lp1_Cq lp1_Cq))
  have hQQ : gEq (tr4 (mMul (lp1_Q q) (lp1_Q q)))
      (gOfRat (qMul qFour (qMul q q))) :=
    bt3_gEq_trans hQQ1
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) lp1_tr_Cq_sq)
        (lp1_qq_scale q))
  have htrFval : gEq (tr4 (mMul (extField c q) (extField c q)))
      (gAdd (mTr (mMul (lp1_A c) (lp1_A c)))
        (gAdd gZero (gAdd gZero (gOfRat (qMul qFour (qMul q q)))))) :=
    bt3_gEq_trans htrF
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gAdd_congr hAQ (bt3_gAdd_congr hQA hQQ)))
  have hsub : gEq (extInteractionStrength c q)
      (gSub (gAdd (mTr (mMul (lp1_A c) (lp1_A c)))
        (gAdd gZero (gAdd gZero (gOfRat (qMul qFour (qMul q q))))))
        (mTr (mMul (lp1_A c) (lp1_A c)))) :=
    qb2_gSub_congr htrFval htrF0
  exact bt3_gEq_trans hsub
    (lp1_gSub_cancel_zero (mTr (mMul (lp1_A c) (lp1_A c)))
      (gOfRat (qMul qFour (qMul q q))))


theorem lp1_q_eq_zero_of_mul_half_zero {q : RatV3}
    (h : qEq (qMul q qHalf) qZero) : qEq q qZero := by
  have hnum : (qMul q qHalf).num = 0 := (qEq_zero_iff (qMul q qHalf)).mp h
  have hq : q.num = 0 := by
    have h' : q.num * (1 : Int) = 0 := hnum
    rw [Int.mul_one] at h'
    exact h'
  exact (qEq_zero_iff q).mpr hq

theorem T_LP_1_2_ext_field : T_LP_1_2_ext_field_stmt := by
  intro c q
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lp1_extField_conj c q
  · constructor
    · intro hm
      have h00 : gEq (extFieldLR c q 0 0) gZero := hm 0 0
      have hentry : gEq (extFieldLR c q 0 0)
          (gMul (gOfRat q) gHalf) :=
        bt3_gEq_trans (lp1_extFieldLR_decomp c q 0 0)
          (bt3_gMul_congr (bt3_gEq_refl (gOfRat q)) lp1_inLR_Cq_entry)
      have hprod : gEq (gMul (gOfRat q) gHalf) gZero :=
        bt3_gEq_trans (bt3_gEq_symm hentry) h00
      have hof : gEq (gOfRat (qMul q qHalf)) gZero :=
        bt3_gEq_trans (bt3_gEq_symm (qb2_gMul_gOfRat q qHalf)) hprod
      exact lp1_q_eq_zero_of_mul_half_zero hof.1
    · intro hq
      have hz : mEq (mScale (gOfRat q) (lp1_inLR lp1_Cq)) (mZero 4) :=
        BO0.bo0_mScale_gofrat_zero hq (lp1_inLR lp1_Cq)
      exact lp1_mEq_trans (lp1_extFieldLR_decomp c q) hz
  · exact lp1_extField_trace c q
  · exact lp1_extField_interaction c q


end LP1

end Qubiticks
