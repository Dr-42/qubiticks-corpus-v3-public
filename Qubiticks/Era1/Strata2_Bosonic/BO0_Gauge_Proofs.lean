import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.0 — PROOFS.

Every theorem of the first bosonic tier proved against the draft statements: the
permutation copy, the Gell-Mann basis and its brackets, the nine-term split of the
Hermitian algebra, the two adjoint moves, the colour invariants, the pairing count,
sealing, the quantised chain charge, the four-dimensional Maxwell trace, the
discrete conjugations and the electroweak Gram matrix.

The style is the one the corpus settled on: the finite tests are decided by the
kernel, and every symbolic share identity is closed by a chain of named lemmas
rather than by a normaliser.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO0

open Qubiticks.QB0

open Qubiticks.QB2

/-! ## Bridging the tier's finite sums to the library's folds -/

/-- The tier's Gaussian fold is the library's Gaussian fold. -/
theorem bo0_gsumL_eq (l : List GaussianRat) : gsumL l = QB1.qb1_gsum l := rfl

/-- The tier's rational fold is the library's rational fold. -/
theorem bo0_qsumL_eq (l : List RatV3) : qsumL l = QB1.qSum l := rfl

/-- The three-term Gaussian sum is a library fold. -/
theorem bo0_gsumF3_eq (f : Fin 3 -> GaussianRat) :
    gsumF3 f = QB1.qb1_gsum ((List.finRange 3).map f) := rfl

/-- The two-term Gaussian sum is a library fold. -/
theorem bo0_gsumF2_eq (f : Fin 2 -> GaussianRat) :
    gsumF2 f = QB1.qb1_gsum ((List.finRange 2).map f) := rfl

/-- The four-term rational sum is a library fold. -/
theorem bo0_qsumF4_eq (f : Fin 4 -> RatV3) :
    qsumF4 f = QB1.qSum ((List.finRange 4).map f) := rfl

/-! ## T.BO.0.1 — the permutation copy is faithful -/

theorem bo0_s3_unitary : ∀ p : Fin 6, IsUnitary3 (permMat3 p) := by
  have h : ∀ p : Fin 6,
      (mEq (mMul (dagger (permMat3 p)) (permMat3 p)) I3 ∧
        mEq (mMul (permMat3 p) (dagger (permMat3 p))) I3) := by decide
  exact h

theorem bo0_s3_identity : ∀ p : Fin 6, (mEq (permMat3 p) I3 ↔ p.val = 0) := by decide

theorem bo0_s3_closed : ∀ p q : Fin 6,
    ∃ r : Fin 6, mEq (mMul (permMat3 p) (permMat3 q)) (permMat3 r) := by decide

theorem bo0_s3_sign : ∀ p : Fin 6, gEq (det3 (permMat3 p)) (gOfRat (permSign3 p)) := by decide

theorem T_BO_0_1_s3_faithful : T_BO_0_1_s3_faithful_stmt := by
  unfold T_BO_0_1_s3_faithful_stmt
  exact ⟨fun p => ⟨bo0_s3_unitary p, bo0_s3_identity p⟩, bo0_s3_closed,
    bo0_s3_sign, rfl⟩

theorem bo0_gm_herm : ∀ a : Fin 8, IsHerm3 (gm8 a) := by
  have h : ∀ a : Fin 8, ∀ i j : Fin 3, gEq (gm8 a i j) (gConj (gm8 a j i)) := by decide
  exact h

theorem bo0_gm_traceless : ∀ a : Fin 8, gEq (tr3 (gm8 a)) gZero := by decide

theorem bo0_gm_trace_table : ∀ a b : Fin 8,
    gEq (tr3 (mMul (gm8 a) (gm8 b))) (if a = b then gOfRat (gmNorm a) else gZero) := by
  decide

theorem T_BO_0_1_gm_orth : T_BO_0_1_gm_orth_stmt := by
  unfold T_BO_0_1_gm_orth_stmt
  exact ⟨fun a => ⟨bo0_gm_herm a, bo0_gm_traceless a⟩, bo0_gm_trace_table⟩

theorem bo0_bracket_01 : mEq (su3Bracket (gm8 0) (gm8 1)) (mScale (gOfRat qTwo) (gm8 2)) := by
  decide

theorem bo0_bracket_34 : mEq (su3Bracket (gm8 3) (gm8 4)) (mAdd (gm8 2) (gm8 7)) := by decide

theorem bo0_bracket_56 : mEq (su3Bracket (gm8 5) (gm8 6)) (mSub (gm8 7) (gm8 2)) := by decide

theorem bo0_cartan_annihilates : ∀ a : Fin 3,
    mEq (su3Bracket (gm8 7) (gm8 ⟨a.val, by omega⟩)) (mZero 3) := by
  decide

theorem T_BO_0_1_su3_brackets : T_BO_0_1_su3_brackets_stmt := by
  unfold T_BO_0_1_su3_brackets_stmt
  exact ⟨bo0_bracket_01, bo0_bracket_34, bo0_bracket_56, bo0_cartan_annihilates⟩

/-! ## T.BO.0.2 — the pairing count -/

theorem T_BO_0_2_pair_counts : T_BO_0_2_pair_counts_stmt := by
  unfold T_BO_0_2_pair_counts_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## A generic matrix kit over `GMat n` -/

/-- Matrix equality is reflexive. -/
theorem bo0_mEq_refl {n : Nat} (A : GMat n) : mEq A A := fun i j => bt3_gEq_refl (A i j)

/-- Matrix equality is symmetric. -/
theorem bo0_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

/-- Matrix equality is transitive. -/
theorem bo0_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

/-- Scaling is congruent in the scalar and the matrix. -/
theorem bo0_mScale_congr {n : Nat} {c c' : GaussianRat} {A A' : GMat n}
    (hc : gEq c c') (hA : mEq A A') : mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

/-- Scaling by the zero share kills a matrix. -/
theorem bo0_mScale_gzero {n : Nat} (A : GMat n) : mEq (mScale gZero A) (mZero n) :=
  fun i j => bt3_gMul_zero_l (A i j)

/-- Scaling by the unit share is the identity. -/
theorem bo0_mScale_gone {n : Nat} (A : GMat n) : mEq (mScale gOne A) A :=
  fun i j => bt3_gMul_one_l (A i j)

/-- Scaling by a rational share that vanishes kills a matrix. -/
theorem bo0_mScale_gofrat_zero {n : Nat} {r : RatV3} (h : qEq r qZero) (A : GMat n) :
    mEq (mScale (gOfRat r) A) (mZero n) :=
  bo0_mEq_trans (bo0_mScale_congr (qb2_gEq_gOfRat_zero.mpr h) (bo0_mEq_refl A))
    (bo0_mScale_gzero A)

/-- A share with a vanishing square is absorbed on the left. -/
theorem bo0_absorb (c x : GaussianRat) (h : gEq (gMul c c) gOne) :
    gEq (gMul c (gMul c x)) x := by
  refine bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l c c x)) ?_
  refine bt3_gEq_trans (bt3_gMul_congr h (bt3_gEq_refl x)) ?_
  exact bt3_gMul_one_l x

/-- A rational share that squares to one is absorbed on the left. -/
theorem bo0_gOfRat_absorb (c : RatV3) (w : GaussianRat) (h : qEq (qMul c c) qOne) :
    gEq (gMul (gOfRat c) (gMul (gOfRat c) w)) w := by
  refine bo0_absorb (gOfRat c) w ?_
  exact bt3_gEq_trans (qb2_gMul_gOfRat c c) (bt3_gEq_trans (qb2_gOfRat_congr h)
    (bt3_gEq_refl gOne))

/-- Two scalars may be exchanged around one argument. -/
theorem bo0_gMul_swap (a b x : GaussianRat) : gEq (gMul a (gMul b x)) (gMul b (gMul a x)) := by
  refine bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l a b x)) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_comm_l a b) (bt3_gEq_refl x)) ?_
  exact bt3_gMul_assoc_l b a x

/-! ## T.BO.0.2 — sealing -/

theorem T_BO_0_2_sealing : T_BO_0_2_sealing_stmt := by
  unfold T_BO_0_2_sealing_stmt
  refine ⟨?_, ?_⟩
  · intro k F hk
    have hs : sealInd k = 0 := by rw [sealInd, ite_eq_right (by omega : ¬ k = 0)]
    show mEq (mScale (gOfRat (qOfInt ((sealInd k : Nat) : Int))) F) (mZero 3)
    rw [hs]
    exact bo0_mScale_gofrat_zero (by decide : qEq (qOfInt ((0 : Nat) : Int)) qZero) F
  · intro F
    have hs : sealInd 0 = 1 := by rw [sealInd, ite_eq_left rfl]
    show mEq (mScale (gOfRat (qOfInt ((sealInd 0 : Nat) : Int))) F) F
    rw [hs]
    refine bo0_mEq_trans (bo0_mScale_congr ?_ (bo0_mEq_refl F)) (bo0_mScale_gone F)
    exact bt3_gEq_trans (qb2_gOfRat_congr (by decide : qEq (qOfInt ((1 : Nat) : Int)) qOne))
      (bt3_gEq_refl gOne)

/-! ## T.BO.0.1 — the two adjoint moves -/

/-- The vanishing-entry obstruction test. -/
def bo0_killZero (U X : Mat3) (i j : Fin 3) : Bool :=
  gEqB (X i j) gZero && !(gEqB (ad3 U X i j) gZero)

/-- The cross-product obstruction test. -/
def bo0_killRatio (U X : Mat3) (i j k l : Fin 3) : Bool :=
  !(gEqB (gMul (ad3 U X i j) (X k l)) (gMul (ad3 U X k l) (X i j)))

/-- Both obstruction tests together. -/
def bo0_killAny (U X : Mat3) : Bool :=
  ((List.finRange 3).any (fun i => (List.finRange 3).any (fun j =>
      bo0_killZero U X i j)))
    || ((List.finRange 3).any (fun i => (List.finRange 3).any (fun j =>
        (List.finRange 3).any (fun k => (List.finRange 3).any (fun l =>
          bo0_killRatio U X i j k l)))))

/-- The first side condition of the vanishing-entry test. -/
theorem bo0_killZero_left {U X : Mat3} {i j : Fin 3} (h : bo0_killZero U X i j = true) :
    gEqB (X i j) gZero = true := by
  have h' := h
  unfold bo0_killZero at h'
  rw [Bool.and_eq_true] at h'
  exact h'.1

/-- The second side condition of the vanishing-entry test. -/
theorem bo0_killZero_right {U X : Mat3} {i j : Fin 3} (h : bo0_killZero U X i j = true) :
    gEqB (ad3 U X i j) gZero = false := by
  have h' := h
  unfold bo0_killZero at h'
  rw [Bool.and_eq_true] at h'
  have hh : (!(gEqB (ad3 U X i j) gZero)) = true := h'.2
  cases hb : (gEqB (ad3 U X i j) gZero) with
  | true => rw [hb] at hh; exact absurd hh (by decide)
  | false => rfl

/-- A vanishing entry against a non-vanishing moved entry rules out a fixed ray. -/
theorem bo0_zero_obstruction {U X : Mat3} {i j : Fin 3}
    (h1 : gEqB (X i j) gZero = true) (h2 : gEqB (ad3 U X i j) gZero = false) :
    ¬ ∃ c : RatV3, mEq (ad3 U X) (mScale (gOfRat c) X) := by
  have hX : gEq (X i j) gZero := (gEqB_iff _ _).mp h1
  have hL : ¬ gEq (ad3 U X i j) gZero := by
    intro h
    rw [(gEqB_iff _ _).mpr h] at h2
    exact absurd h2 (by decide)
  rintro ⟨c, hc⟩
  refine hL (bt3_gEq_trans (hc i j) ?_)
  show gEq (gMul (gOfRat c) (X i j)) gZero
  exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat c)) hX) (bt3_gMul_zero_r (gOfRat c))

/-- The side condition of the cross-product test. -/
theorem bo0_killRatio_right {U X : Mat3} {i j k l : Fin 3}
    (h : bo0_killRatio U X i j k l = true) :
    gEqB (gMul (ad3 U X i j) (X k l)) (gMul (ad3 U X k l) (X i j)) = false := by
  have h' := h
  unfold bo0_killRatio at h'
  have hh : (!(gEqB (gMul (ad3 U X i j) (X k l))
    (gMul (ad3 U X k l) (X i j)))) = true := h'
  cases hb : (gEqB (gMul (ad3 U X i j) (X k l))
      (gMul (ad3 U X k l) (X i j))) with
  | true => rw [hb] at hh; exact absurd hh (by decide)
  | false => rfl

/-- Two entries whose cross products disagree rule out a fixed ray. -/
theorem bo0_ratio_obstruction {U X : Mat3} {i j k l : Fin 3}
    (h : bo0_killRatio U X i j k l = true) :
    ¬ ∃ c : RatV3, mEq (ad3 U X) (mScale (gOfRat c) X) := by
  have hB := bo0_killRatio_right h
  have hneg : ¬ gEq (gMul (ad3 U X i j) (X k l)) (gMul (ad3 U X k l) (X i j)) := by
    intro hh
    rw [(gEqB_iff _ _).mpr hh] at hB
    exact absurd hB (by decide)
  rintro ⟨c, hc⟩
  refine hneg ?_
  have hij : gEq (ad3 U X i j) (gMul (gOfRat c) (X i j)) := hc i j
  have hkl : gEq (ad3 U X k l) (gMul (gOfRat c) (X k l)) := hc k l
  refine bt3_gEq_trans (bt3_gMul_congr hij (bt3_gEq_refl _)) ?_
  refine bt3_gEq_trans (bt3_gMul_assoc_l (gOfRat c) (X i j) (X k l)) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (bt3_gMul_comm_l (X i j) (X k l))) ?_
  refine bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l (gOfRat c) (X k l) (X i j))) ?_
  exact bt3_gEq_symm (bt3_gMul_congr hkl (bt3_gEq_refl _))

/-- Either obstruction test rules out a fixed ray. -/
theorem bo0_killAny_true {U X : Mat3} (h : bo0_killAny U X = true) :
    ¬ ∃ c : RatV3, mEq (ad3 U X) (mScale (gOfRat c) X) := by
  have h' := h
  unfold bo0_killAny at h'
  cases hz : ((List.finRange 3).any (fun i => (List.finRange 3).any (fun j =>
      bo0_killZero U X i j))) with
  | true =>
    obtain ⟨i, _, hi⟩ := (List.any_eq_true).mp hz
    obtain ⟨j, _, hj⟩ := (List.any_eq_true).mp hi
    exact bo0_zero_obstruction (bo0_killZero_left hj) (bo0_killZero_right hj)
  | false =>
    have hr : ((List.finRange 3).any (fun i => (List.finRange 3).any (fun j =>
        (List.finRange 3).any (fun k => (List.finRange 3).any (fun l =>
          bo0_killRatio U X i j k l))))) = true := by
      rw [hz] at h'
      exact h'
    obtain ⟨i, _, hi⟩ := (List.any_eq_true).mp hr
    obtain ⟨j, _, hj⟩ := (List.any_eq_true).mp hi
    obtain ⟨k, _, hk⟩ := (List.any_eq_true).mp hj
    obtain ⟨l, _, hl⟩ := (List.any_eq_true).mp hk
    exact bo0_ratio_obstruction hl

/-- For every generator one of the two moves fails to fix it even up to a rational
multiple. -/
theorem bo0_adjoint_search :
    ((List.finRange 8).all (fun a =>
      bo0_killAny U2_col (gm8 a) || bo0_killAny U5_col (gm8 a))) = true := by decide

theorem bo0_adjoint_third : ∀ a : Fin 8,
    (¬ ∃ c : RatV3, mEq (ad3 U2_col (gm8 a)) (mScale (gOfRat c) (gm8 a))) ∨
    (¬ ∃ c : RatV3, mEq (ad3 U5_col (gm8 a)) (mScale (gOfRat c) (gm8 a))) := by
  intro a
  have h := (List.all_eq_true).mp bo0_adjoint_search a (List.mem_finRange a)
  cases hb : bo0_killAny U2_col (gm8 a) with
  | true => exact Or.inl (bo0_killAny_true hb)
  | false =>
    have h2 : bo0_killAny U5_col (gm8 a) = true := by rw [hb] at h; exact h
    exact Or.inr (bo0_killAny_true h2)

theorem bo0_U2_col_SU3 : IsSU3 U2_col := by
  have h : (mEq (mMul (dagger U2_col) U2_col) I3 ∧ mEq (mMul U2_col (dagger U2_col)) I3) ∧
      gEq (det3 U2_col) gOne := by decide
  exact h

theorem bo0_U5_col_SU3 : IsSU3 U5_col := by
  have h : (mEq (mMul (dagger U5_col) U5_col) I3 ∧ mEq (mMul U5_col (dagger U5_col)) I3) ∧
      gEq (det3 U5_col) gOne := by decide
  exact h

theorem T_BO_0_1_adjoint_moves : T_BO_0_1_adjoint_moves_stmt := by
  unfold T_BO_0_1_adjoint_moves_stmt
  exact ⟨bo0_U2_col_SU3, bo0_U5_col_SU3, bo0_adjoint_third⟩

/-! ## T.BO.0.3 — the quantised chain charge -/

/-- A four-term regrouping of rational shares. -/
theorem bo0_qAdd_swap4 (a b c d : RatV3) :
    qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) := by
  have h1 : qEq (qAdd b (qAdd c d)) (qAdd c (qAdd b d)) :=
    qEq_trans (qEq_symm (qAdd_assoc b c d))
      (qEq_trans (qEq_congr_add (qAdd_comm b c) (qEq_refl d)) (qAdd_assoc c b d))
  exact qEq_trans (qAdd_assoc a b (qAdd c d))
    (qEq_trans (qEq_congr_add (qEq_refl a) h1) (qEq_symm (qAdd_assoc a c (qAdd b d))))

/-- An inner share and its negation cancel out of a four-term sum. -/
theorem bo0_qAdd_cancel (a b c : RatV3) :
    qEq (qAdd (qAdd a (qNeg b)) (qAdd c (qNeg a))) (qAdd c (qNeg b)) := by
  have h1 : qEq (qAdd (qAdd a (qNeg b)) (qAdd c (qNeg a)))
      (qAdd (qAdd a (qNeg b)) (qAdd (qNeg a) c)) :=
    qEq_congr_add (qEq_refl _) (qAdd_comm c (qNeg a))
  have h2 : qEq (qAdd (qAdd a (qNeg b)) (qAdd (qNeg a) c))
      (qAdd (qAdd a (qNeg a)) (qAdd (qNeg b) c)) :=
    bo0_qAdd_swap4 a (qNeg b) (qNeg a) c
  have h3 : qEq (qAdd (qAdd a (qNeg a)) (qAdd (qNeg b) c))
      (qAdd qZero (qAdd (qNeg b) c)) :=
    qEq_congr_add (qAdd_neg a) (qEq_refl _)
  have h4 : qEq (qAdd qZero (qAdd (qNeg b) c)) (qAdd (qNeg b) c) :=
    qEq_trans (qAdd_comm qZero (qAdd (qNeg b) c)) (qAdd_zero _)
  have h5 : qEq (qAdd (qNeg b) c) (qAdd c (qNeg b)) := qAdd_comm (qNeg b) c
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_trans h4 h5)))

/-- The negation of a difference is the reversed difference. -/
theorem bo0_neg_sub (a b : RatV3) : qEq (qNeg (qSub a b)) (qSub b a) := by
  show qEq (qNeg (qAdd a (qNeg b))) (qAdd b (qNeg a))
  refine qEq_trans (qNeg_add a (qNeg b)) ?_
  refine qEq_trans (qEq_congr_add (qEq_refl (qNeg a)) (qNeg_neg b)) ?_
  exact qAdd_comm (qNeg a) b

/-- The flux between two edge signs is minus the charge between them. -/
theorem bo0_charge_neg (a b : RatV3) :
    qEq (qMul qHalf (qSub b a)) (qNeg (chainCharge a b)) := by
  show qEq (qMul qHalf (qSub b a)) (qNeg (qMul qHalf (qSub a b)))
  refine qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_symm (bo0_neg_sub a b))) ?_
  exact qb0_qMul_neg_r qHalf (qSub a b)

/-- One step of the telescoping flux sum. -/
theorem bo0_flux_step (s0 t sEnd : RatV3) :
    qEq (qAdd (qMul qHalf (qSub t s0)) (qNeg (qMul qHalf (qSub t sEnd))))
      (qNeg (qMul qHalf (qSub s0 sEnd))) := by
  have hA : qEq (qNeg (qMul qHalf (qSub t sEnd))) (qMul qHalf (qSub sEnd t)) :=
    qEq_trans (qEq_symm (qb0_qMul_neg_r qHalf (qSub t sEnd)))
      (qEq_congr_mul (qEq_refl qHalf) (bo0_neg_sub t sEnd))
  have hB : qEq (qAdd (qMul qHalf (qSub t s0)) (qMul qHalf (qSub sEnd t)))
      (qMul qHalf (qAdd (qSub t s0) (qSub sEnd t))) :=
    qEq_symm (qMul_distrib qHalf (qSub t s0) (qSub sEnd t))
  have hC : qEq (qMul qHalf (qAdd (qSub t s0) (qSub sEnd t)))
      (qMul qHalf (qSub sEnd s0)) :=
    qEq_congr_mul (qEq_refl qHalf) (bo0_qAdd_cancel t s0 sEnd)
  show qEq (qAdd (qMul qHalf (qSub t s0)) (qNeg (qMul qHalf (qSub t sEnd))))
    (qNeg (qMul qHalf (qSub s0 sEnd)))
  exact qEq_trans (qEq_congr_add (qEq_refl _) hA)
    (qEq_trans hB (qEq_trans hC (bo0_charge_neg s0 sEnd)))

/-- The chain charge between two edge signs takes one of three values. -/
theorem bo0_charge_quant (s1 s2 : RatV3) (h1 : IsSign s1) (h2 : IsSign s2) :
    qEq (chainCharge s1 s2) (qNeg qOne) ∨ qEq (chainCharge s1 s2) qZero ∨
      qEq (chainCharge s1 s2) qOne := by
  unfold IsSign at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inr (Or.inl (qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_congr_sub h1 h2))
      (by decide : qEq (qMul qHalf (qSub sPlus sPlus)) qZero)))
  · exact Or.inr (Or.inr (qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_congr_sub h1 h2))
      (by decide : qEq (qMul qHalf (qSub sPlus sMinus)) qOne)))
  · exact Or.inl (qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_congr_sub h1 h2))
      (by decide : qEq (qMul qHalf (qSub sMinus sPlus)) (qNeg qOne)))
  · exact Or.inr (Or.inl (qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_congr_sub h1 h2))
      (by decide : qEq (qMul qHalf (qSub sMinus sMinus)) qZero)))

/-- The flux sum along a chain telescopes into the negative of the end charge. -/
theorem bo0_flux_telescope (s0 sEnd : RatV3) (rest : List RatV3) :
    qEq (chainFluxSum (s0 :: rest ++ [sEnd])) (qNeg (chainCharge s0 sEnd)) := by
  induction rest generalizing s0 with
  | nil =>
    show qEq (chainFluxSum [s0, sEnd]) (qNeg (chainCharge s0 sEnd))
    rw [show chainFluxSum [s0, sEnd] = qAdd (vFlux sEnd s0) qZero from rfl]
    exact qEq_trans (qAdd_zero (vFlux sEnd s0)) (bo0_charge_neg s0 sEnd)
  | cons t rest ih =>
    show qEq (chainFluxSum (s0 :: t :: (rest ++ [sEnd]))) (qNeg (chainCharge s0 sEnd))
    rw [show chainFluxSum (s0 :: t :: (rest ++ [sEnd]))
        = qAdd (vFlux t s0) (chainFluxSum (t :: rest ++ [sEnd])) from rfl]
    exact qEq_trans (qEq_congr_add (qEq_refl (vFlux t s0)) (ih t)) (bo0_flux_step s0 t sEnd)

/-- A closed chain carries no charge. -/
theorem bo0_charge_self (s : RatV3) : qEq (chainCharge s s) qZero :=
  qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qSub_self s)) (qMul_zero qHalf)

theorem T_BO_0_3_charge_quant : T_BO_0_3_charge_quant_stmt := by
  unfold T_BO_0_3_charge_quant_stmt
  exact ⟨fun s1 s2 h1 h2 => bo0_charge_quant s1 s2 h1 h2, bo0_flux_telescope,
    bo0_charge_self⟩

/-! ## T.BO.0.3 — the discrete conjugations -/

/-- The two edge signs square to one. -/
theorem bo0_signNat_sq (k : Nat) : qEq (qMul (signPowNat k) (signPowNat k)) qOne := by
  unfold signPowNat
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; decide

/-- The two winding signs square to one. -/
theorem bo0_signInt_sq (w : Int) : qEq (qMul (signPowInt w) (signPowInt w)) qOne := by
  unfold signPowInt
  by_cases h : w % 2 = 0
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; decide

/-- A real scalar passes through a conjugation. -/
theorem bo0_gConj_gMul_ofRat (c : RatV3) (w : GaussianRat) :
    gEq (gConj (gMul (gOfRat c) w)) (gMul (gOfRat c) (gConj w)) :=
  bt3_gEq_trans (qb0_gConj_mul (gOfRat c) w)
    (bt3_gMul_congr (qb2_gConj_gOfRat c) (bt3_gEq_refl (gConj w)))

theorem bo0_cOp_involution (d : ChainData) : gEq (cOp (cOp d)).weight d.weight :=
  bo0_gOfRat_absorb (signPowNat d.edges) d.weight (bo0_signNat_sq d.edges)

theorem bo0_pOp_involution (d : ChainData) : gEq (pOp (pOp d)).weight d.weight := by
  show gEq (gMul (gOfRat (signPowInt d.winding))
    (gConj (gMul (gOfRat (signPowInt d.winding)) (gConj d.weight)))) d.weight
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (bo0_gConj_gMul_ofRat (signPowInt d.winding) (gConj d.weight))) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (bt3_gMul_congr (bt3_gEq_refl _) (qb0_gConj_conj d.weight))) ?_
  exact bo0_gOfRat_absorb (signPowInt d.winding) d.weight (bo0_signInt_sq d.winding)

theorem bo0_revOp_involution (d : ChainData) : gEq (revOp (revOp d)).weight d.weight :=
  qb0_gConj_conj d.weight

theorem bo0_cOp_pOp_comm (d : ChainData) :
    gEq (cOp (pOp d)).weight (pOp (cOp d)).weight := by
  refine bt3_gEq_trans (bo0_gMul_swap (gOfRat (signPowNat d.edges))
    (gOfRat (signPowInt d.winding)) (gConj d.weight)) ?_
  exact bt3_gMul_congr (bt3_gEq_refl _)
    (bt3_gEq_symm (bo0_gConj_gMul_ofRat (signPowNat d.edges) d.weight))

theorem bo0_cOp_revOp_comm (d : ChainData) :
    gEq (cOp (revOp d)).weight (revOp (cOp d)).weight :=
  bt3_gEq_symm (bo0_gConj_gMul_ofRat (signPowNat d.edges) d.weight)

theorem bo0_pOp_revOp_comm (d : ChainData) :
    gEq (pOp (revOp d)).weight (revOp (pOp d)).weight :=
  bt3_gEq_symm (bo0_gConj_gMul_ofRat (signPowInt d.winding) (gConj d.weight))

/-- Two scalars that square to one may each be absorbed across one argument. -/
theorem bo0_double_absorb (a b w : GaussianRat)
    (ha : gEq (gMul a a) gOne) (hb : gEq (gMul b b) gOne) :
    gEq (gMul a (gMul b (gMul a (gMul b w)))) w := by
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl a)
    (bo0_gMul_swap b a (gMul b w))) ?_
  exact bt3_gEq_trans (bo0_absorb a (gMul b (gMul b w)) ha) (bo0_absorb b w hb)

theorem bo0_cpt_involution (d : ChainData) : gEq (cptOp (cptOp d)).weight d.weight := by
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_congr (bt3_gEq_refl _)
    (qb0_gConj_conj _))) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_congr (bt3_gEq_refl _)
    (bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_congr (bt3_gEq_refl _)
      (qb0_gConj_conj d.weight))))) ?_
  exact bo0_double_absorb (gOfRat (signPowNat d.edges)) (gOfRat (signPowInt d.winding))
    d.weight
    (bt3_gEq_trans (qb2_gMul_gOfRat (signPowNat d.edges) (signPowNat d.edges))
      (bt3_gEq_trans (qb2_gOfRat_congr (bo0_signNat_sq d.edges)) (bt3_gEq_refl gOne)))
    (bt3_gEq_trans (qb2_gMul_gOfRat (signPowInt d.winding) (signPowInt d.winding))
      (bt3_gEq_trans (qb2_gOfRat_congr (bo0_signInt_sq d.winding)) (bt3_gEq_refl gOne)))

/-! ## T.BO.0.3 — the Maxwell trace in four dimensions -/

/-- A rational scalar distributes over a difference. -/
theorem bo0_qMul_sub (c x y : RatV3) :
    qEq (qMul c (qSub x y)) (qSub (qMul c x) (qMul c y)) :=
  qEq_trans (qMul_distrib c x (qNeg y))
    (qEq_congr_add (qEq_refl _) (qb0_qMul_neg_r c y))

/-- Two rational scalars may be exchanged around one argument. -/
theorem bo0_qMul_swap (a b x : RatV3) : qEq (qMul a (qMul b x)) (qMul b (qMul a x)) :=
  qEq_trans (qEq_symm (qMul_assoc a b x))
    (qEq_trans (qEq_congr_mul (qMul_comm a b) (qEq_refl x)) (qMul_assoc b a x))

/-- A finite sum of differences is the difference of the sums. -/
theorem bo0_qsum_map_sub {α : Type} (L : List α) (f g : α -> RatV3) :
    qEq (QB1.qSum (L.map (fun x => qSub (f x) (g x))))
      (qSub (QB1.qSum (L.map f)) (QB1.qSum (L.map g))) := by
  induction L with
  | nil => exact qEq_symm (qSub_self qZero)
  | cons x L ih =>
    show qEq (qAdd (qSub (f x) (g x)) (QB1.qSum (L.map (fun y => qSub (f y) (g y)))))
      (qSub (qAdd (f x) (QB1.qSum (L.map f))) (qAdd (g x) (QB1.qSum (L.map g))))
    exact qEq_trans (qEq_congr_add (qEq_refl _) ih)
      (qEq_symm (qSub_add (f x) (QB1.qSum (L.map f)) (g x) (QB1.qSum (L.map g))))

/-- The four-term sum is congruent in its summand. -/
theorem bo0_qsumF4_congr (f g : Fin 4 -> RatV3) (h : ∀ a : Fin 4, qEq (f a) (g a)) :
    qEq (qsumF4 f) (qsumF4 g) :=
  QB1.qb1_qSum_congr f g (List.finRange 4) (fun a _ => h a)

/-- The four-term sum of differences is the difference of the sums. -/
theorem bo0_qsumF4_sub (f g : Fin 4 -> RatV3) :
    qEq (qsumF4 (fun a => qSub (f a) (g a))) (qSub (qsumF4 f) (qsumF4 g)) :=
  bo0_qsum_map_sub (List.finRange 4) f g

/-- A rational scalar factors out of a four-term sum. -/
theorem bo0_qsumF4_mul (c : RatV3) (f : Fin 4 -> RatV3) :
    qEq (qsumF4 (fun a => qMul c (f a))) (qMul c (qsumF4 f)) :=
  QB1.qb1_qSum_map_mul c (List.finRange 4) f

/-- The sixteen-term sum is congruent in its summand. -/
theorem bo0_qsumF44_congr (f g : Fin 4 -> Fin 4 -> RatV3)
    (h : ∀ a b : Fin 4, qEq (f a b) (g a b)) : qEq (qsumF44 f) (qsumF44 g) :=
  QB1.qb1_qSum_congr (fun a => qsumF4 (f a)) (fun a => qsumF4 (g a)) (List.finRange 4)
    (fun a _ => QB1.qb1_qSum_congr (f a) (g a) (List.finRange 4) (fun b _ => h a b))

/-- The diagonal signature squares to one. -/
theorem bo0_etaSq : ∀ mu : Fin 4, qEq (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) qOne := by decide

/-- The diagonal signature has four unit squares. -/
theorem bo0_etaSum4 :
    qEq (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (QB1.etaDiag mu))) (qOfInt (4 : Int)) := by decide

/-- A quarter of four is one. -/
theorem bo0_quarter_four : qEq (qMul qQuarter (qOfInt (4 : Int))) qOne := by decide

/-- The trace weight of one direction. -/
theorem bo0_trace_term (mu : Fin 4) (S : RatV3) :
    qEq (qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) S)))
      (qMul qQuarter (qMul (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) S)) :=
  qEq_trans (bo0_qMul_swap (QB1.etaDiag mu) qQuarter (qMul (QB1.etaDiag mu) S))
    (qEq_congr_mul (qEq_refl qQuarter)
      (qEq_symm (qMul_assoc (QB1.etaDiag mu) (QB1.etaDiag mu) S)))

/-- The trace weight sums to one on four dimensions. -/
theorem bo0_trace_weight (S : RatV3) :
    qEq (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) S)))) S := by
  have hstep1 : qEq (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) S))))
      (qsumF4 (fun mu => qMul qQuarter (qMul (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) S))) :=
    bo0_qsumF4_congr _ _ (fun mu => bo0_trace_term mu S)
  have hswap : qEq (qsumF4 (fun mu => qMul (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) S))
      (qsumF4 (fun mu => qMul S (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)))) :=
    bo0_qsumF4_congr _ _ (fun mu => qMul_comm (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) S)
  have hfac : qEq (qsumF4 (fun mu => qMul S (qMul (QB1.etaDiag mu) (QB1.etaDiag mu))))
      (qMul S (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (QB1.etaDiag mu)))) :=
    bo0_qsumF4_mul S _
  have hsum : qEq (qMul S (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (QB1.etaDiag mu))))
      (qMul S (qOfInt (4 : Int))) :=
    qEq_congr_mul (qEq_refl S) bo0_etaSum4
  have hinner : qEq (qsumF4 (fun mu => qMul (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) S))
      (qMul S (qOfInt (4 : Int))) :=
    qEq_trans hswap (qEq_trans hfac hsum)
  have hstep2 : qEq (qsumF4 (fun mu => qMul qQuarter (qMul (qMul (QB1.etaDiag mu) (QB1.etaDiag mu)) S)))
      (qMul qQuarter (qMul S (qOfInt (4 : Int)))) :=
    qEq_trans (bo0_qsumF4_mul qQuarter _) (qEq_congr_mul (qEq_refl qQuarter) hinner)
  have hfin : qEq (qMul qQuarter (qMul S (qOfInt (4 : Int)))) S :=
    qEq_trans (bo0_qMul_swap qQuarter S (qOfInt (4 : Int)))
      (qEq_trans (qEq_congr_mul (qEq_refl S) bo0_quarter_four) (qMul_one S))
  exact qEq_trans hstep1 (qEq_trans hstep2 hfin)

/-- The doubly contracted squared field strength and the folded trace agree. -/
theorem bo0_double_sum (F : Fin 4 -> Fin 4 -> RatV3) :
    qEq (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (stressTerm F mu))) (fSq F) := by
  have h1 : qEq (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (stressTerm F mu)))
      (qsumF4 (fun mu => qsumF4 (fun rho => qMul (QB1.etaDiag mu)
        (qMul (QB1.etaDiag rho) (qMul (F mu rho) (F mu rho)))))) :=
    bo0_qsumF4_congr _ _ (fun mu => qEq_symm (bo0_qsumF4_mul (QB1.etaDiag mu)
      (fun rho => qMul (QB1.etaDiag rho) (qMul (F mu rho) (F mu rho)))))
  have h2 : qEq (qsumF4 (fun mu => qsumF4 (fun rho => qMul (QB1.etaDiag mu)
        (qMul (QB1.etaDiag rho) (qMul (F mu rho) (F mu rho))))))
      (qsumF44 (fun mu rho => qMul (qMul (QB1.etaDiag mu) (QB1.etaDiag rho))
        (qMul (F mu rho) (F mu rho)))) :=
    bo0_qsumF44_congr _ _
      (fun mu rho => qEq_symm (qMul_assoc (QB1.etaDiag mu) (QB1.etaDiag rho)
        (qMul (F mu rho) (F mu rho))))
  exact qEq_trans h1 h2

theorem T_BO_0_3_maxwell_trace : T_BO_0_3_maxwell_trace_stmt := by
  unfold T_BO_0_3_maxwell_trace_stmt
  intro F
  have hsplit : qEq (maxwellTrace F)
      (qSub (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (stressTerm F mu)))
        (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) (fSq F)))))) := by
    have e1 : qEq (qsumF4 (fun mu => qMul (QB1.etaDiag mu)
        (qSub (stressTerm F mu) (qMul qQuarter (qMul (QB1.etaDiag mu) (fSq F))))))
        (qsumF4 (fun mu => qSub (qMul (QB1.etaDiag mu) (stressTerm F mu))
          (qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) (fSq F)))))) :=
      bo0_qsumF4_congr _ _ (fun mu => bo0_qMul_sub (QB1.etaDiag mu) _ _)
    have e2 : qEq (qsumF4 (fun mu => qSub (qMul (QB1.etaDiag mu) (stressTerm F mu))
          (qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) (fSq F))))))
        (qSub (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (stressTerm F mu)))
          (qsumF4 (fun mu => qMul (QB1.etaDiag mu) (qMul qQuarter (qMul (QB1.etaDiag mu) (fSq F)))))) :=
      bo0_qsumF4_sub _ _
    exact qEq_trans e1 e2
  exact qEq_trans hsplit
    (qEq_trans (qEq_congr_sub (bo0_double_sum F) (bo0_trace_weight (fSq F)))
      (qSub_self (fSq F)))

/-! ## T.BO.0.3 — the discrete conjugations, closed -/

/-- Subtracting the zero share leaves a share alone. -/
theorem bo0_qSub_zero (x : RatV3) : qEq (qSub x qZero) x :=
  qEq_trans (qEq_congr_add (qEq_refl x) bt2_qNeg_zero) (qAdd_zero x)

/-- The zero share annihilates from the left. -/
theorem bo0_qZero_mul_left (x : RatV3) : qEq (qMul qZero x) qZero :=
  qEq_trans (qMul_comm qZero x) (qMul_zero x)

/-- The unit share is a left unit. -/
theorem bo0_qMul_one_l (x : RatV3) : qEq (qMul qOne x) x :=
  qEq_trans (qMul_comm qOne x) (qMul_one x)

/-- The real component of a scaled share. -/
theorem bo0_gMul_ofRat_fst (c : RatV3) (w : GaussianRat) :
    qEq (gMul (gOfRat c) w).1 (qMul c w.1) := by
  show qEq (qSub (qMul c w.1) (qMul qZero w.2)) (qMul c w.1)
  exact qEq_trans (qEq_congr_add (qEq_refl _) (qEq_congr_neg (bo0_qZero_mul_left w.2)))
    (bo0_qSub_zero _)

/-- The imaginary component of a scaled share. -/
theorem bo0_gMul_ofRat_snd (c : RatV3) (w : GaussianRat) :
    qEq (gMul (gOfRat c) w).2 (qMul c w.2) := by
  show qEq (qAdd (qMul c w.2) (qMul qZero w.1)) (qMul c w.2)
  exact qEq_trans (qEq_congr_add (qEq_refl _) (bo0_qZero_mul_left w.1)) (qAdd_zero _)

/-- A product of two equal scaled shares is the product of the squares. -/
theorem bo0_qMul_self_scale (c x : RatV3) :
    qEq (qMul (qMul c x) (qMul c x)) (qMul (qMul c c) (qMul x x)) := by
  have s2 : qEq (qMul x (qMul c x)) (qMul (qMul x c) x) := qEq_symm (qMul_assoc x c x)
  have s3 : qEq (qMul (qMul x c) x) (qMul (qMul c x) x) :=
    qEq_congr_mul (qMul_comm x c) (qEq_refl x)
  have s4 : qEq (qMul (qMul c x) x) (qMul c (qMul x x)) := qMul_assoc c x x
  have s5 : qEq (qMul c (qMul x (qMul c x))) (qMul c (qMul c (qMul x x))) :=
    qEq_congr_mul (qEq_refl c) (qEq_trans s2 (qEq_trans s3 s4))
  exact qEq_trans (qMul_assoc c x (qMul c x))
    (qEq_trans s5 (qEq_symm (qMul_assoc c c (qMul x x))))

/-- The norm square depends only on the share. -/
theorem bo0_normSq_congr {z z' : GaussianRat} (h : gEq z z') :
    qEq (gNormSq z) (gNormSq z') :=
  qEq_congr_add (qEq_congr_mul h.1 h.1) (qEq_congr_mul h.2 h.2)

/-- Conjugation preserves the norm square. -/
theorem bo0_normSq_conj (w : GaussianRat) : qEq (gNormSq (gConj w)) (gNormSq w) :=
  qEq_congr_add (qEq_refl _) (qb0_qMul_neg_neg w.2 w.2)

/-- A share that squares to one preserves the norm square under scaling. -/
theorem bo0_normSq_ofRat (c : RatV3) (w : GaussianRat) (h : qEq (qMul c c) qOne) :
    qEq (gNormSq (gMul (gOfRat c) w)) (gNormSq w) := by
  have h1 := bo0_gMul_ofRat_fst c w
  have h2 := bo0_gMul_ofRat_snd c w
  have f1 : qEq (qMul (gMul (gOfRat c) w).1 (gMul (gOfRat c) w).1)
      (qMul (qMul c w.1) (qMul c w.1)) := qEq_congr_mul h1 h1
  have f2 : qEq (qMul (qMul c w.1) (qMul c w.1)) (qMul (qMul c c) (qMul w.1 w.1)) :=
    bo0_qMul_self_scale c w.1
  have f3 : qEq (qMul (qMul c c) (qMul w.1 w.1)) (qMul qOne (qMul w.1 w.1)) :=
    qEq_congr_mul h (qEq_refl (qMul w.1 w.1))
  have f4 : qEq (qMul qOne (qMul w.1 w.1)) (qMul w.1 w.1) :=
    bo0_qMul_one_l (qMul w.1 w.1)
  have g1 : qEq (qMul (gMul (gOfRat c) w).2 (gMul (gOfRat c) w).2)
      (qMul (qMul c w.2) (qMul c w.2)) := qEq_congr_mul h2 h2
  have g2 : qEq (qMul (qMul c w.2) (qMul c w.2)) (qMul (qMul c c) (qMul w.2 w.2)) :=
    bo0_qMul_self_scale c w.2
  have g3 : qEq (qMul (qMul c c) (qMul w.2 w.2)) (qMul qOne (qMul w.2 w.2)) :=
    qEq_congr_mul h (qEq_refl (qMul w.2 w.2))
  have g4 : qEq (qMul qOne (qMul w.2 w.2)) (qMul w.2 w.2) :=
    bo0_qMul_one_l (qMul w.2 w.2)
  have e1 : qEq (qMul (gMul (gOfRat c) w).1 (gMul (gOfRat c) w).1)
      (qMul w.1 w.1) := qEq_trans f1 (qEq_trans f2 (qEq_trans f3 f4))
  have e2 : qEq (qMul (gMul (gOfRat c) w).2 (gMul (gOfRat c) w).2)
      (qMul w.2 w.2) := qEq_trans g1 (qEq_trans g2 (qEq_trans g3 g4))
  show qEq (qAdd (qMul (gMul (gOfRat c) w).1 (gMul (gOfRat c) w).1)
      (qMul (gMul (gOfRat c) w).2 (gMul (gOfRat c) w).2))
    (qAdd (qMul w.1 w.1) (qMul w.2 w.2))
  exact qEq_congr_add e1 e2

/-- The charge-parity-time conjugation preserves the norm square. -/
theorem bo0_normSq_cpt (d : ChainData) :
    qEq (gNormSq (cptOp d).weight) (gNormSq d.weight) := by
  have hstep : gEq (gMul (gOfRat (signPowNat d.edges))
      (gMul (gOfRat (signPowInt d.winding)) (gConj (gConj d.weight))))
      (gMul (gOfRat (signPowNat d.edges))
        (gMul (gOfRat (signPowInt d.winding)) d.weight)) :=
    bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_congr (bt3_gEq_refl _)
      (qb0_gConj_conj d.weight))
  show qEq (gNormSq (gMul (gOfRat (signPowNat d.edges))
    (gMul (gOfRat (signPowInt d.winding)) (gConj (gConj d.weight))))) (gNormSq d.weight)
  have c1 : qEq (gNormSq (gMul (gOfRat (signPowNat d.edges))
      (gMul (gOfRat (signPowInt d.winding)) (gConj (gConj d.weight)))))
      (gNormSq (gMul (gOfRat (signPowNat d.edges))
        (gMul (gOfRat (signPowInt d.winding)) d.weight))) := bo0_normSq_congr hstep
  have c2 : qEq (gNormSq (gMul (gOfRat (signPowNat d.edges))
      (gMul (gOfRat (signPowInt d.winding)) d.weight)))
      (gNormSq (gMul (gOfRat (signPowInt d.winding)) d.weight)) :=
    bo0_normSq_ofRat (signPowNat d.edges) _ (bo0_signNat_sq d.edges)
  have c3 : qEq (gNormSq (gMul (gOfRat (signPowInt d.winding)) d.weight))
      (gNormSq d.weight) :=
    bo0_normSq_ofRat (signPowInt d.winding) d.weight (bo0_signInt_sq d.winding)
  exact qEq_trans c1 (qEq_trans c2 c3)

theorem T_BO_0_3_cpt_laws : T_BO_0_3_cpt_laws_stmt := by
  unfold T_BO_0_3_cpt_laws_stmt
  intro d
  exact ⟨bo0_cOp_involution d, bo0_pOp_involution d, bo0_revOp_involution d,
    bo0_cpt_involution d, bo0_cOp_pOp_comm d, bo0_cOp_revOp_comm d,
    bo0_pOp_revOp_comm d, bo0_normSq_cpt d⟩

/-! ## T.BO.0.4 — the aligned images of the electroweak generators -/

/-- The real component of the aligned image of a generator. -/
def ewActFst (g : RatV3) (_g' : RatV3) (a : Fin 4) : GaussianRat :=
  if a.val = 0 then gOfRat (qMul qHalf g)
  else if a.val = 1 then gMul (gOfRat (qMul qHalf g)) (gNeg gI)
  else gZero

/-- The imaginary component of the aligned image of a generator. -/
def ewActSnd (g g' : RatV3) (a : Fin 4) : GaussianRat :=
  if a.val = 2 then gMul (gOfRat (qMul qHalf g)) (gNeg gOne)
  else if a.val = 3 then gOfRat (qMul qHalf g')
  else gZero

/-- The aligned image is read off the second column of the generator. -/
theorem bo0_act_fst (M : Mat2) : gEq (mat2Vec M vacVec2 0) (M 0 1) := by
  show gEq (gAdd (gMul (M 0 0) gZero) (gAdd (gMul (M 0 1) gOne) gZero)) (M 0 1)
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r (M 0 0))
    (bt3_gAdd_congr (bt3_gMul_one_r (M 0 1)) (bt3_gEq_refl gZero))) ?_
  exact bt3_gEq_trans (bt3_gAdd_zero_l (gAdd (M 0 1) gZero)) (bt3_gAdd_zero_r (M 0 1))

/-- The aligned image is read off the second column of the generator. -/
theorem bo0_act_snd (M : Mat2) : gEq (mat2Vec M vacVec2 1) (M 1 1) := by
  show gEq (gAdd (gMul (M 1 0) gZero) (gAdd (gMul (M 1 1) gOne) gZero)) (M 1 1)
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r (M 1 0))
    (bt3_gAdd_congr (bt3_gMul_one_r (M 1 1)) (bt3_gEq_refl gZero))) ?_
  exact bt3_gEq_trans (bt3_gAdd_zero_l (gAdd (M 1 1) gZero)) (bt3_gAdd_zero_r (M 1 1))

theorem bo0_act_fst_form : ∀ (g g' : RatV3) (a : Fin 4),
    gEq (ewAct g g' a 0) (ewActFst g g' a) := by
  intro g g' a
  match a with
  | ⟨0, _⟩ => exact bt3_gEq_trans (bo0_act_fst (ewGen g g' 0)) (bt3_gMul_one_r _)
  | ⟨1, _⟩ => exact bt3_gEq_trans (bo0_act_fst (ewGen g g' 1)) (bt3_gEq_refl _)
  | ⟨2, _⟩ => exact bt3_gEq_trans (bo0_act_fst (ewGen g g' 2)) (bt3_gMul_zero_r _)
  | ⟨3, _⟩ => exact bt3_gEq_trans (bo0_act_fst (ewGen g g' 3)) (bt3_gMul_zero_r _)

theorem bo0_act_snd_form : ∀ (g g' : RatV3) (a : Fin 4),
    gEq (ewAct g g' a 1) (ewActSnd g g' a) := by
  intro g g' a
  match a with
  | ⟨0, _⟩ => exact bt3_gEq_trans (bo0_act_snd (ewGen g g' 0)) (bt3_gMul_zero_r _)
  | ⟨1, _⟩ => exact bt3_gEq_trans (bo0_act_snd (ewGen g g' 1)) (bt3_gMul_zero_r _)
  | ⟨2, _⟩ => exact bt3_gEq_trans (bo0_act_snd (ewGen g g' 2)) (bt3_gEq_refl _)
  | ⟨3, _⟩ => exact bt3_gEq_trans (bo0_act_snd (ewGen g g' 3)) (bt3_gMul_one_r _)

/-! ## T.BO.0.4 — the entries of the electroweak Gram matrix -/

theorem bo0_qNeg_zero_of {Y : RatV3} (h : qEq Y qZero) : qEq (qNeg Y) qZero :=
  qEq_trans (qEq_congr_neg h) bt2_qNeg_zero

theorem bo0_qMul_negZero_l (a : RatV3) : qEq (qMul (qNeg qZero) a) qZero :=
  qEq_trans (qEq_congr_mul bt2_qNeg_zero (qEq_refl a)) (bo0_qZero_mul_left a)

theorem bo0_qMul_negZero_r (a : RatV3) : qEq (qMul a (qNeg qZero)) qZero :=
  qEq_trans (qEq_congr_mul (qEq_refl a) bt2_qNeg_zero) (qMul_zero a)

theorem bo0_qSub_kill_r (X Y : RatV3) (h : qEq Y qZero) : qEq (qSub X Y) X :=
  qAdd_zero_of_qEq (bo0_qNeg_zero_of h)

theorem bo0_qSub_zero_l (Y : RatV3) : qEq (qSub qZero Y) (qNeg Y) :=
  qEq_trans (qAdd_comm qZero (qNeg Y)) (qAdd_zero (qNeg Y))

/-- The two-component pairing written out. -/
theorem bo0_inner2_expand (u v : Fin 2 -> GaussianRat) :
    gEq (inner2 u v) (gAdd (gMul (gConj (u 0)) (v 0)) (gMul (gConj (u 1)) (v 1))) := by
  show gEq (gAdd (gMul (gConj (u 0)) (v 0)) (gAdd (gMul (gConj (u 1)) (v 1)) gZero))
    (gAdd (gMul (gConj (u 0)) (v 0)) (gMul (gConj (u 1)) (v 1)))
  exact bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _)

/-- The real part of the two-component pairing splits over the two slots. -/
theorem bo0_gRe_inner2 (u v : Fin 2 -> GaussianRat) :
    qEq (gRe (inner2 u v))
      (qAdd (gRe (gMul (gConj (u 0)) (v 0))) (gRe (gMul (gConj (u 1)) (v 1)))) :=
  (bo0_inner2_expand u v).1

/-- The real part of a conjugated product, read off the four components. -/
theorem bo0_re_pair (Z W : GaussianRat) :
    qEq (gRe (gMul (gConj Z) W)) (qSub (qMul Z.1 W.1) (qMul (qNeg Z.2) W.2)) := qEq_refl _

/-- The real part of a conjugated product with a vanishing second factor. -/
theorem bo0_re_zero_r (Z : GaussianRat) : qEq (gRe (gMul (gConj Z) gZero)) qZero :=
  qEq_trans (bo0_re_pair Z gZero)
    (qEq_trans (qEq_congr_sub (qMul_zero Z.1) (qMul_zero (qNeg Z.2))) (qSub_self qZero))

/-- The real part of a conjugated product with a vanishing first factor. -/
theorem bo0_re_zero_l (W : GaussianRat) : qEq (gRe (gMul (gConj gZero) W)) qZero := by
  have h2 : qEq (qMul (qNeg (qNeg qZero)) W.2) qZero :=
    qEq_trans (qEq_congr_mul bt2_qNeg_zero (qEq_refl W.2)) (bo0_qZero_mul_left W.2)
  refine qEq_trans (bo0_re_pair gZero W) ?_
  exact qEq_trans (qEq_congr_sub (bo0_qZero_mul_left W.1) h2) (qSub_self qZero)

/-- The real part of a conjugated product, through its four components. -/
theorem bo0_re_of_comp (Z W : GaussianRat) (a b c d : RatV3)
    (h1 : qEq Z.1 a) (h2 : qEq Z.2 b) (h3 : qEq W.1 c) (h4 : qEq W.2 d) :
    qEq (gRe (gMul (gConj Z) W)) (qSub (qMul a c) (qMul (qNeg b) d)) :=
  qEq_trans (bo0_re_pair Z W)
    (qEq_congr_sub (qEq_congr_mul h1 h3) (qEq_congr_mul (qEq_congr_neg h2) h4))

/-! ### The four aligned components -/

theorem bo0_acF0_1 (g g' : RatV3) : qEq (ewActFst g g' 0).1 (qMul qHalf g) := qEq_refl _

theorem bo0_acF0_2 (g g' : RatV3) : qEq (ewActFst g g' 0).2 qZero := qEq_refl _

theorem bo0_acF1_1 (g g' : RatV3) : qEq (ewActFst g g' 1).1 qZero :=
  qEq_trans (qEq_congr_sub (bo0_qMul_negZero_r _) (bo0_qZero_mul_left _)) (qSub_self qZero)

theorem bo0_acF1_2 (g g' : RatV3) : qEq (ewActFst g g' 1).2 (qNeg (qMul qHalf g)) :=
  qEq_trans (qEq_congr_add
    (qEq_trans (qb0_qMul_neg_r (qMul qHalf g) qOne)
      (qEq_congr_neg (qMul_one (qMul qHalf g))))
    (bo0_qZero_mul_left (qNeg qZero))) (qAdd_zero _)

theorem bo0_acS2_1 (g g' : RatV3) : qEq (ewActSnd g g' 2).1 (qNeg (qMul qHalf g)) :=
  qEq_trans (qEq_congr_sub
    (qEq_trans (qb0_qMul_neg_r (qMul qHalf g) qOne)
      (qEq_congr_neg (qMul_one (qMul qHalf g))))
    (bo0_qZero_mul_left (qNeg qZero))) (bo0_qSub_zero _)

theorem bo0_acS2_2 (g g' : RatV3) : qEq (ewActSnd g g' 2).2 qZero :=
  qEq_trans (qEq_congr_add (bo0_qMul_negZero_r _) (bo0_qZero_mul_left _)) (qAdd_zero _)

theorem bo0_acS3_1 (g g' : RatV3) : qEq (ewActSnd g g' 3).1 (qMul qHalf g') := qEq_refl _

theorem bo0_acS3_2 (g g' : RatV3) : qEq (ewActSnd g g' 3).2 qZero := qEq_refl _

/-- The inner pairing of two aligned images, through the tier's act forms. -/
theorem bo0_gram_inner (g g' : RatV3) (a b : Fin 4) :
    qEq (gRe (inner2 (ewAct g g' a) (ewAct g g' b)))
      (qAdd (gRe (gMul (gConj (ewActFst g g' a)) (ewActFst g g' b)))
        (gRe (gMul (gConj (ewActSnd g g' a)) (ewActSnd g g' b)))) :=
  qEq_trans (bo0_gRe_inner2 (ewAct g g' a) (ewAct g g' b))
    (qEq_congr_add
      (bt3_gMul_congr (qb0_gConj_congr (bo0_act_fst_form g g' a))
        (bo0_act_fst_form g g' b)).1
      (bt3_gMul_congr (qb0_gConj_congr (bo0_act_snd_form g g' a))
        (bo0_act_snd_form g g' b)).1)

/-! ### The quarter identities -/

theorem bo0_half_half : qEq (qMul qHalf qHalf) qQuarter := by decide

theorem bo0_qMul_half_half (x y : RatV3) :
    qEq (qMul (qMul qHalf x) (qMul qHalf y)) (qMul qQuarter (qMul x y)) :=
  qEq_trans (qMul_assoc qHalf x (qMul qHalf y))
    (qEq_trans (qEq_congr_mul (qEq_refl qHalf) (bo0_qMul_swap x qHalf y))
      (qEq_trans (qEq_symm (qMul_assoc qHalf qHalf (qMul x y)))
        (qEq_congr_mul bo0_half_half (qEq_refl (qMul x y)))))

theorem bo0_ew_diag (muSq x : RatV3) :
    qEq (qMul muSq (qMul (qMul qHalf x) (qMul qHalf x)))
      (qMul qQuarter (qMul muSq (qMul x x))) :=
  qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_qMul_half_half x x))
    (bo0_qMul_swap muSq qQuarter (qMul x x))

theorem bo0_ew_off (muSq x y : RatV3) :
    qEq (qMul muSq (qNeg (qMul (qMul qHalf x) (qMul qHalf y))))
      (qNeg (qMul qQuarter (qMul muSq (qMul x y)))) :=
  qEq_trans (qb0_qMul_neg_r muSq (qMul (qMul qHalf x) (qMul qHalf y)))
    (qEq_congr_neg (qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_qMul_half_half x y))
      (bo0_qMul_swap muSq qQuarter (qMul x y))))

/-! ### The sixteen entries -/

theorem bo0_add_zero (X Y : RatV3) (h1 : qEq X qZero) (h2 : qEq Y qZero) :
    qEq (qAdd X Y) qZero :=
  qEq_trans (qEq_congr_add h1 h2) (qAdd_zero qZero)

theorem bo0_gram_entry (muSq g g' : RatV3) (a b : Fin 4) :
    qEq (ewGram muSq g g' a b) (ewBlock muSq g g' a b) := by
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 0 0)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (qEq_trans (qEq_congr_add
      (bo0_re_of_comp _ _ _ _ _ _ (bo0_acF0_1 g g') (bo0_acF0_2 g g')
        (bo0_acF0_1 g g') (bo0_acF0_2 g g'))
      (bo0_re_zero_l (ewActSnd g g' 0))) (qEq_trans (qAdd_zero _)
        (bo0_qSub_kill_r _ _ (bo0_qMul_negZero_l qZero))))) ?_
    exact bo0_ew_diag muSq g
  | ⟨0, _⟩, ⟨1, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 0 1)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (qEq_trans (bo0_re_of_comp _ _ _ _ _ _ (bo0_acF0_1 g g') (bo0_acF0_2 g g')
        (bo0_acF1_1 g g') (bo0_acF1_2 g g'))
        (qEq_trans (qEq_congr_sub (qMul_zero (qMul qHalf g))
          (bo0_qMul_negZero_l (qNeg (qMul qHalf g)))) (qSub_self qZero)))
      (bo0_re_zero_l (ewActSnd g g' 1)))) ?_
    exact qMul_zero muSq
  | ⟨0, _⟩, ⟨2, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 0 2)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_r (ewActFst g g' 0)) (bo0_re_zero_l (ewActSnd g g' 2)))) ?_
    exact qMul_zero muSq
  | ⟨0, _⟩, ⟨3, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 0 3)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_r (ewActFst g g' 0)) (bo0_re_zero_l (ewActSnd g g' 3)))) ?_
    exact qMul_zero muSq
  | ⟨1, _⟩, ⟨0, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 1 0)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (qEq_trans (bo0_re_of_comp _ _ _ _ _ _ (bo0_acF1_1 g g') (bo0_acF1_2 g g')
        (bo0_acF0_1 g g') (bo0_acF0_2 g g'))
        (qEq_trans (qEq_congr_sub (bo0_qZero_mul_left (qMul qHalf g))
          (qMul_zero (qNeg (qNeg (qMul qHalf g))))) (qSub_self qZero)))
      (bo0_re_zero_l (ewActSnd g g' 0)))) ?_
    exact qMul_zero muSq
  | ⟨1, _⟩, ⟨1, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 1 1)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (qEq_trans (qEq_congr_add
      (bo0_re_of_comp _ _ _ _ _ _ (bo0_acF1_1 g g') (bo0_acF1_2 g g')
        (bo0_acF1_1 g g') (bo0_acF1_2 g g'))
      (bo0_re_zero_l (ewActSnd g g' 1))) (qEq_trans (qAdd_zero _)
        (qEq_trans (qEq_congr_sub (qMul_zero qZero)
          (qEq_trans (qEq_congr_mul (qNeg_neg (qMul qHalf g)) (qEq_refl _))
            (qb0_qMul_neg_r (qMul qHalf g) (qMul qHalf g))))
          (qEq_trans (bo0_qSub_zero_l _) (qNeg_neg (qMul (qMul qHalf g) (qMul qHalf g)))))))) ?_
    exact bo0_ew_diag muSq g
  | ⟨1, _⟩, ⟨2, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 1 2)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_r (ewActFst g g' 1)) (bo0_re_zero_l (ewActSnd g g' 2)))) ?_
    exact qMul_zero muSq
  | ⟨1, _⟩, ⟨3, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 1 3)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_r (ewActFst g g' 1)) (bo0_re_zero_l (ewActSnd g g' 3)))) ?_
    exact qMul_zero muSq
  | ⟨2, _⟩, ⟨0, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 2 0)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_l (ewActFst g g' 0)) (bo0_re_zero_r (ewActSnd g g' 2)))) ?_
    exact qMul_zero muSq
  | ⟨2, _⟩, ⟨1, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 2 1)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_l (ewActFst g g' 1)) (bo0_re_zero_r (ewActSnd g g' 2)))) ?_
    exact qMul_zero muSq
  | ⟨2, _⟩, ⟨2, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 2 2)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (qEq_trans (qEq_congr_add
      (bo0_re_zero_l (ewActFst g g' 2))
      (bo0_re_of_comp _ _ _ _ _ _ (bo0_acS2_1 g g') (bo0_acS2_2 g g')
        (bo0_acS2_1 g g') (bo0_acS2_2 g g')))
      (qEq_trans (qAdd_comm qZero _) (qEq_trans (qAdd_zero _)
        (qEq_trans (qEq_congr_sub (qb0_qMul_neg_neg (qMul qHalf g) (qMul qHalf g))
          (bo0_qMul_negZero_l qZero)) (bo0_qSub_zero _)))))) ?_
    exact bo0_ew_diag muSq g
  | ⟨2, _⟩, ⟨3, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 2 3)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (qEq_trans (qEq_congr_add
      (bo0_re_zero_l (ewActFst g g' 3))
      (bo0_re_of_comp _ _ _ _ _ _ (bo0_acS2_1 g g') (bo0_acS2_2 g g')
        (bo0_acS3_1 g g') (bo0_acS3_2 g g')))
      (qEq_trans (qAdd_comm qZero _) (qEq_trans (qAdd_zero _)
        (qEq_trans (qEq_congr_sub (qb0_qMul_neg_l (qMul qHalf g) (qMul qHalf g'))
          (bo0_qMul_negZero_l qZero)) (bo0_qSub_zero _)))))) ?_
    exact bo0_ew_off muSq g g'
  | ⟨3, _⟩, ⟨0, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 3 0)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_l (ewActFst g g' 0)) (bo0_re_zero_r (ewActSnd g g' 3)))) ?_
    exact qMul_zero muSq
  | ⟨3, _⟩, ⟨1, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 3 1)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_add_zero _ _
      (bo0_re_zero_l (ewActFst g g' 1)) (bo0_re_zero_r (ewActSnd g g' 3)))) ?_
    exact qMul_zero muSq
  | ⟨3, _⟩, ⟨2, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 3 2)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (qEq_trans (qEq_congr_add
      (bo0_re_zero_l (ewActFst g g' 2))
      (bo0_re_of_comp _ _ _ _ _ _ (bo0_acS3_1 g g') (bo0_acS3_2 g g')
        (bo0_acS2_1 g g') (bo0_acS2_2 g g')))
      (qEq_trans (qAdd_comm qZero _) (qEq_trans (qAdd_zero _)
        (qEq_trans (qEq_congr_sub (qb0_qMul_neg_r (qMul qHalf g') (qMul qHalf g))
          (bo0_qMul_negZero_l qZero))
          (qEq_trans (bo0_qSub_zero _)
            (qEq_congr_neg (qMul_comm (qMul qHalf g') (qMul qHalf g))))))))) ?_
    exact bo0_ew_off muSq g g'
  | ⟨3, _⟩, ⟨3, _⟩ =>
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (bo0_gram_inner g g' 3 3)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) (qEq_trans (qEq_congr_add
      (bo0_re_zero_l (ewActFst g g' 3))
      (bo0_re_of_comp _ _ _ _ _ _ (bo0_acS3_1 g g') (bo0_acS3_2 g g')
        (bo0_acS3_1 g g') (bo0_acS3_2 g g')))
      (qEq_trans (qAdd_comm qZero _) (qEq_trans (qAdd_zero _)
        (bo0_qSub_kill_r _ _ (bo0_qMul_negZero_l qZero)))))) ?_
    exact bo0_ew_diag muSq g'
/-! ### The entry expansions -/

theorem bo0_qsumF4_expand (f : Fin 4 -> RatV3) :
    qsumF4 f = qAdd (f 0) (qAdd (f 1) (qAdd (f 2) (qAdd (f 3) qZero))) := rfl

theorem bo0_qsumF44_expand (f : Fin 4 -> Fin 4 -> RatV3) :
    qsumF44 f = qAdd (qsumF4 (f 0)) (qAdd (qsumF4 (f 1))
      (qAdd (qsumF4 (f 2)) (qAdd (qsumF4 (f 3)) qZero))) := rfl

/-- The block form is symmetric. -/
theorem bo0_ewBlock_symm (muSq g g' : RatV3) (a b : Fin 4) :
    qEq (ewBlock muSq g g' a b) (ewBlock muSq g g' b a) := by
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact qEq_refl _
  | ⟨0, _⟩, ⟨1, _⟩ => exact qEq_refl _
  | ⟨0, _⟩, ⟨2, _⟩ => exact qEq_refl _
  | ⟨0, _⟩, ⟨3, _⟩ => exact qEq_refl _
  | ⟨1, _⟩, ⟨0, _⟩ => exact qEq_refl _
  | ⟨1, _⟩, ⟨1, _⟩ => exact qEq_refl _
  | ⟨1, _⟩, ⟨2, _⟩ => exact qEq_refl _
  | ⟨1, _⟩, ⟨3, _⟩ => exact qEq_refl _
  | ⟨2, _⟩, ⟨0, _⟩ => exact qEq_refl _
  | ⟨2, _⟩, ⟨1, _⟩ => exact qEq_refl _
  | ⟨2, _⟩, ⟨2, _⟩ => exact qEq_refl _
  | ⟨2, _⟩, ⟨3, _⟩ => exact qEq_refl _
  | ⟨3, _⟩, ⟨0, _⟩ => exact qEq_refl _
  | ⟨3, _⟩, ⟨1, _⟩ => exact qEq_refl _
  | ⟨3, _⟩, ⟨2, _⟩ => exact qEq_refl _
  | ⟨3, _⟩, ⟨3, _⟩ => exact qEq_refl _

/-- The Gram matrix is symmetric. -/
theorem bo0_gram_symm (muSq g g' : RatV3) (a b : Fin 4) :
    qEq (ewGram muSq g g' a b) (ewGram muSq g g' b a) :=
  qEq_trans (bo0_gram_entry muSq g g' a b)
    (qEq_trans (bo0_ewBlock_symm muSq g g' a b) (qEq_symm (bo0_gram_entry muSq g g' b a)))

/-! ### The photon and neutral-vector directions -/

theorem bo0_zadd_l {x : RatV3} (h : qEq x qZero) : qEq (qAdd qZero x) qZero :=
  qEq_trans (qAdd_comm qZero x) (qEq_trans (qAdd_zero x) h)

theorem bo0_zsum4 (a b c d : RatV3) (h1 : qEq a qZero) (h2 : qEq b qZero)
    (h3 : qEq c qZero) (h4 : qEq d qZero) :
    qEq (qAdd a (qAdd b (qAdd c (qAdd d qZero)))) qZero :=
  qEq_trans (qEq_congr_add h1 (qEq_congr_add h2 (qEq_congr_add h3
    (qEq_congr_add h4 (qEq_refl qZero)))))
    (bo0_zadd_l (bo0_zadd_l (bo0_zadd_l (qAdd_zero qZero))))

theorem bo0_matVec4_block (muSq g g' : RatV3) (v : Fin 4 -> RatV3) (a : Fin 4) :
    qEq (matVec4 (ewGram muSq g g') v a)
      (qAdd (qMul (ewBlock muSq g g' a 0) (v 0))
        (qAdd (qMul (ewBlock muSq g g' a 1) (v 1))
          (qAdd (qMul (ewBlock muSq g g' a 2) (v 2))
            (qAdd (qMul (ewBlock muSq g g' a 3) (v 3)) qZero)))) :=
  qEq_congr_add (qEq_congr_mul (bo0_gram_entry muSq g g' a 0) (qEq_refl (v 0)))
    (qEq_congr_add (qEq_congr_mul (bo0_gram_entry muSq g g' a 1) (qEq_refl (v 1)))
      (qEq_congr_add (qEq_congr_mul (bo0_gram_entry muSq g g' a 2) (qEq_refl (v 2)))
        (qEq_congr_add (qEq_congr_mul (bo0_gram_entry muSq g g' a 3) (qEq_refl (v 3)))
          (qEq_refl qZero))))

theorem bo0_twist (g g' : RatV3) :
    qEq (qMul (qMul g g) g') (qMul (qMul g g') g) :=
  qEq_trans (qMul_assoc g g g')
    (qEq_trans (qEq_congr_mul (qEq_refl g) (qMul_comm g g')) (qEq_symm (qMul_assoc g g' g)))

theorem bo0_cancel_g (muSq g g' : RatV3) :
    qEq (qMul (mWSq muSq g) g')
      (qMul (qMul qQuarter (qMul muSq (qMul g g'))) g) :=
  qEq_trans (qMul_assoc qQuarter (qMul muSq (qMul g g)) g')
    (qEq_trans (qEq_congr_mul (qEq_refl qQuarter) (qMul_assoc muSq (qMul g g) g'))
      (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
        (qEq_congr_mul (qEq_refl muSq) (bo0_twist g g')))
        (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
          (qEq_symm (qMul_assoc muSq (qMul g g') g)))
          (qEq_symm (qMul_assoc qQuarter (qMul muSq (qMul g g')) g)))))

theorem bo0_twist' (g g' : RatV3) :
    qEq (qMul (qMul g g') g') (qMul (qMul g' g') g) :=
  qEq_trans (qMul_assoc g g' g') (qMul_comm g (qMul g' g'))

theorem bo0_cancel_g' (muSq g g' : RatV3) :
    qEq (qMul (qMul qQuarter (qMul muSq (qMul g g'))) g')
      (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) g) :=
  qEq_trans (qMul_assoc qQuarter (qMul muSq (qMul g g')) g')
    (qEq_trans (qEq_congr_mul (qEq_refl qQuarter) (qMul_assoc muSq (qMul g g') g'))
      (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
        (qEq_congr_mul (qEq_refl muSq) (bo0_twist' g g')))
        (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
          (qEq_symm (qMul_assoc muSq (qMul g' g') g)))
          (qEq_symm (qMul_assoc qQuarter (qMul muSq (qMul g' g')) g)))))

/-- A sum of two equally scaled shares is the scaled sum. -/
theorem bo0_right_distrib (X Y z : RatV3) :
    qEq (qAdd (qMul X z) (qMul Y z)) (qMul (qAdd X Y) z) :=
  qEq_trans (qEq_congr_add (qMul_comm X z) (qMul_comm Y z))
    (qEq_trans (qEq_symm (qMul_distrib z X Y)) (qMul_comm z (qAdd X Y)))

theorem bo0_zsum_g (muSq g g' : RatV3) :
    qEq (qAdd (qMul (mWSq muSq g) g)
        (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) g))
      (qMul (mZSq muSq g g') g) := by
  have t2 : qEq (qAdd (mWSq muSq g) (qMul qQuarter (qMul muSq (qMul g' g'))))
      (qMul qQuarter (qAdd (qMul muSq (qMul g g)) (qMul muSq (qMul g' g')))) :=
    qEq_symm (qMul_distrib qQuarter (qMul muSq (qMul g g)) (qMul muSq (qMul g' g')))
  have t3 : qEq (qAdd (qMul muSq (qMul g g)) (qMul muSq (qMul g' g')))
      (qMul muSq (qAdd (qMul g g) (qMul g' g'))) :=
    qEq_symm (qMul_distrib muSq (qMul g g) (qMul g' g'))
  exact qEq_trans (bo0_right_distrib (mWSq muSq g)
      (qMul qQuarter (qMul muSq (qMul g' g'))) g)
    (qEq_congr_mul (qEq_trans t2 (qEq_congr_mul (qEq_refl qQuarter) t3)) (qEq_refl g))

/-! ### The Weinberg relations -/

theorem bo0_weinberg_eq (muSq g g' : RatV3) :
    qEq (qMul (mWSq muSq g) (qAdd (qMul g g) (qMul g' g')))
      (qMul (mZSq muSq g g') (qMul g g)) := by
  have hL : qEq (qMul (mWSq muSq g) (qAdd (qMul g g) (qMul g' g')))
      (qMul qQuarter (qMul muSq
        (qMul (qMul g g) (qAdd (qMul g g) (qMul g' g'))))) :=
    qEq_trans (qMul_assoc qQuarter (qMul muSq (qMul g g))
        (qAdd (qMul g g) (qMul g' g')))
      (qEq_congr_mul (qEq_refl qQuarter)
        (qMul_assoc muSq (qMul g g) (qAdd (qMul g g) (qMul g' g'))))
  have hR : qEq (qMul (mZSq muSq g g') (qMul g g))
      (qMul qQuarter (qMul muSq
        (qMul (qAdd (qMul g g) (qMul g' g')) (qMul g g)))) :=
    qEq_trans (qMul_assoc qQuarter (qMul muSq (qAdd (qMul g g) (qMul g' g')))
        (qMul g g))
      (qEq_congr_mul (qEq_refl qQuarter)
        (qMul_assoc muSq (qAdd (qMul g g) (qMul g' g')) (qMul g g)))
  exact qEq_trans hL (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
    (qEq_congr_mul (qEq_refl muSq)
      (qMul_comm (qMul g g) (qAdd (qMul g g) (qMul g' g'))))) (qEq_symm hR))

/-- The neutral mass square exceeds the charged one by a quarter of the second square. -/
theorem bo0_mass_gap (muSq g g' : RatV3) :
    qEq (qSub (mZSq muSq g g') (mWSq muSq g))
      (qMul qQuarter (qMul muSq (qMul g' g'))) := by
  have hd : qEq (qSub (mZSq muSq g g') (mWSq muSq g))
      (qAdd (qMul qQuarter (qMul muSq (qAdd (qMul g g) (qMul g' g'))))
        (qMul qQuarter (qNeg (qMul muSq (qMul g g))))) :=
    qEq_congr_add (qEq_refl _)
      (qEq_symm (qb0_qMul_neg_r qQuarter (qMul muSq (qMul g g))))
  have hdist : qEq (qAdd (qMul qQuarter (qMul muSq (qAdd (qMul g g) (qMul g' g'))))
        (qMul qQuarter (qNeg (qMul muSq (qMul g g)))))
      (qMul qQuarter (qAdd (qMul muSq (qAdd (qMul g g) (qMul g' g')))
        (qNeg (qMul muSq (qMul g g))))) :=
    qEq_symm (qMul_distrib qQuarter _ _)
  have hneg : qEq (qAdd (qMul muSq (qAdd (qMul g g) (qMul g' g')))
        (qNeg (qMul muSq (qMul g g))))
      (qAdd (qMul muSq (qAdd (qMul g g) (qMul g' g')))
        (qMul muSq (qNeg (qMul g g)))) :=
    qEq_congr_add (qEq_refl _) (qEq_symm (qb0_qMul_neg_r muSq (qMul g g)))
  have hcomb : qEq (qAdd (qMul muSq (qAdd (qMul g g) (qMul g' g')))
        (qMul muSq (qNeg (qMul g g))))
      (qMul muSq (qAdd (qAdd (qMul g g) (qMul g' g')) (qNeg (qMul g g)))) :=
    qEq_symm (qMul_distrib muSq _ _)
  have hcancel : qEq (qAdd (qAdd (qMul g g) (qMul g' g')) (qNeg (qMul g g)))
      (qMul g' g') := by
    refine qEq_trans (qAdd_assoc (qMul g g) (qMul g' g') (qNeg (qMul g g))) ?_
    refine qEq_trans (qEq_congr_add (qEq_refl _) (qAdd_comm (qMul g' g') (qNeg (qMul g g)))) ?_
    refine qEq_trans (qEq_symm (qAdd_assoc (qMul g g) (qNeg (qMul g g)) (qMul g' g'))) ?_
    exact qEq_trans (qEq_congr_add (qAdd_neg (qMul g g)) (qEq_refl _))
      (qEq_trans (qAdd_comm qZero (qMul g' g')) (qAdd_zero _))
  have hinner : qEq (qAdd (qMul muSq (qAdd (qMul g g) (qMul g' g')))
        (qNeg (qMul muSq (qMul g g)))) (qMul muSq (qMul g' g')) :=
    qEq_trans hneg (qEq_trans hcomb (qEq_congr_mul (qEq_refl muSq) hcancel))
  exact qEq_trans hd (qEq_trans hdist (qEq_congr_mul (qEq_refl qQuarter) hinner))

theorem bo0_weinberg_pos (g g' : RatV3) (hg : qLt qZero g) (hg' : qLt qZero g')
    (muSq : RatV3) (hm : qLt qZero muSq) :
    qLt qZero (mWSq muSq g) ∧ qLt (mWSq muSq g) (mZSq muSq g g') := by
  have hgg : qLt qZero (qMul g g) := QB1.qb1_qMul_pos hg hg
  have hgg' : qLt qZero (qMul g' g') := QB1.qb1_qMul_pos hg' hg'
  have hpos : qLt qZero (qMul qQuarter (qMul muSq (qMul g' g'))) :=
    QB1.qb1_qMul_pos qb2_qQuarter_pos (QB1.qb1_qMul_pos hm hgg')
  refine ⟨QB1.qb1_qMul_pos qb2_qQuarter_pos (QB1.qb1_qMul_pos hm hgg), ?_⟩
  refine qLt_of_qLt_qZero_qSub ?_
  exact (qLt_congr (qEq_refl qZero) (bo0_mass_gap muSq g g')).mpr hpos

theorem bo0_sig_01 : gEq (gAdd (sigma3 0 1) (sigma0 0 1)) gZero :=
  (gEqB_iff (gAdd (sigma3 0 1) (sigma0 0 1)) gZero).mp (by decide)

theorem bo0_sig_11 : gEq (gAdd (sigma3 1 1) (sigma0 1 1)) gZero :=
  (gEqB_iff (gAdd (sigma3 1 1) (sigma0 1 1)) gZero).mp (by decide)

theorem bo0_emCharge_zero (i : Fin 2) : gEq (mat2Vec emChargeMat2 vacVec2 i) gZero := by
  match i with
  | ⟨0, _⟩ =>
    refine bt3_gEq_trans (bo0_act_fst emChargeMat2) ?_
    show gEq (gMul gHalf (gAdd (sigma3 0 1) (sigma0 0 1))) gZero
    exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gHalf) bo0_sig_01)
      (bt3_gMul_zero_r gHalf)
  | ⟨1, _⟩ =>
    refine bt3_gEq_trans (bo0_act_snd emChargeMat2) ?_
    show gEq (gMul gHalf (gAdd (sigma3 1 1) (sigma0 1 1))) gZero
    exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gHalf) bo0_sig_11)
      (bt3_gMul_zero_r gHalf)

theorem bo0_nPol_true : nPol true = 2 := rfl

theorem bo0_nPol_false : nPol false = 3 := rfl

theorem T_BO_0_4_weinberg : T_BO_0_4_weinberg_stmt := by
  unfold T_BO_0_4_weinberg_stmt
  exact ⟨fun muSq g g' => bo0_weinberg_eq muSq g g',
    fun g g' hg hg' muSq hm => bo0_weinberg_pos g g' hg hg' muSq hm,
    fun i => bo0_emCharge_zero i,
    bo0_nPol_true, bo0_nPol_false⟩


/-! ### The photon and neutral-vector directions -/

theorem bo0_zsum_gen (muSq g g' z : RatV3) :
    qEq (qAdd (qMul (mWSq muSq g) z)
        (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) z))
      (qMul (mZSq muSq g g') z) := by
  have t2 : qEq (qAdd (mWSq muSq g) (qMul qQuarter (qMul muSq (qMul g' g'))))
      (qMul qQuarter (qAdd (qMul muSq (qMul g g)) (qMul muSq (qMul g' g')))) :=
    qEq_symm (qMul_distrib qQuarter (qMul muSq (qMul g g)) (qMul muSq (qMul g' g')))
  have t3 : qEq (qAdd (qMul muSq (qMul g g)) (qMul muSq (qMul g' g')))
      (qMul muSq (qAdd (qMul g g) (qMul g' g'))) :=
    qEq_symm (qMul_distrib muSq (qMul g g) (qMul g' g'))
  exact qEq_trans (bo0_right_distrib (mWSq muSq g)
      (qMul qQuarter (qMul muSq (qMul g' g'))) z)
    (qEq_congr_mul (qEq_trans t2 (qEq_congr_mul (qEq_refl qQuarter) t3)) (qEq_refl z))

theorem bo0_neg_add_self (X : RatV3) : qEq (qAdd (qNeg X) X) qZero :=
  qEq_trans (qAdd_comm (qNeg X) X) (qAdd_neg X)

theorem bo0_zadd1 (X : RatV3) : qEq (qAdd qZero X) X :=
  qEq_trans (qAdd_comm qZero X) (qAdd_zero X)

theorem bo0_zadd2 (X : RatV3) : qEq (qAdd qZero (qAdd qZero X)) X :=
  qEq_trans (qAdd_comm qZero (qAdd qZero X))
    (qEq_trans (qAdd_zero (qAdd qZero X)) (bo0_zadd1 X))

/-- A four-term sum whose first two slots vanish. -/
theorem bo0_zhead (A B : RatV3) :
    qEq (qAdd qZero (qAdd qZero (qAdd A (qAdd B qZero)))) (qAdd A B) :=
  qEq_trans (bo0_zadd2 (qAdd A (qAdd B qZero))) (qEq_congr_add (qEq_refl A) (qAdd_zero B))

theorem bo0_photon_zero (muSq g g' : RatV3) (a : Fin 4) :
    qEq (matVec4 (ewGram muSq g g') (photonVec g g') a) qZero := by
  match a with
  | ⟨0, _⟩ =>
    exact qEq_trans (bo0_matVec4_block muSq g g' (photonVec g g') 0)
      (bo0_zsum4 _ _ _ _ (qMul_zero _) (qMul_zero _)
        (bo0_qZero_mul_left g') (bo0_qZero_mul_left g))
  | ⟨1, _⟩ =>
    exact qEq_trans (bo0_matVec4_block muSq g g' (photonVec g g') 1)
      (bo0_zsum4 _ _ _ _ (qMul_zero _) (qMul_zero _)
        (bo0_qZero_mul_left g') (bo0_qZero_mul_left g))
  | ⟨2, _⟩ =>
    have hz : qEq (qAdd qZero (qAdd qZero (qAdd (qMul (mWSq muSq g) g')
        (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) g) qZero))))
        (qAdd (qMul (mWSq muSq g) g')
          (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) g)) := bo0_zhead _ _
    refine qEq_trans (bo0_matVec4_block muSq g g' (photonVec g g') 2) ?_
    refine qEq_trans (qEq_congr_add (qMul_zero qZero)
      (qEq_congr_add (qMul_zero qZero) (qEq_refl _))) ?_
    refine qEq_trans hz ?_
    refine qEq_trans (qEq_congr_add (qEq_refl _)
      (qb0_qMul_neg_l (qMul qQuarter (qMul muSq (qMul g g'))) g)) ?_
    exact qEq_trans (qEq_congr_add (qEq_refl _)
      (qEq_congr_neg (qEq_symm (bo0_cancel_g muSq g g')))) (qAdd_neg _)
  | ⟨3, _⟩ =>
    have hz : qEq (qAdd qZero (qAdd qZero (qAdd
        (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) g')
        (qAdd (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) g) qZero))))
        (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) g')
          (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) g)) := bo0_zhead _ _
    refine qEq_trans (bo0_matVec4_block muSq g g' (photonVec g g') 3) ?_
    refine qEq_trans (qEq_congr_add (qMul_zero qZero)
      (qEq_congr_add (qMul_zero qZero) (qEq_refl _))) ?_
    refine qEq_trans hz ?_
    refine qEq_trans (qEq_congr_add
      (qb0_qMul_neg_l (qMul qQuarter (qMul muSq (qMul g g'))) g') (qEq_refl _)) ?_
    exact qEq_trans (qEq_congr_add
      (qEq_congr_neg (bo0_cancel_g' muSq g g')) (qEq_refl _)) (bo0_neg_add_self _)

theorem bo0_zvec (muSq g g' : RatV3) (a : Fin 4) :
    qEq (matVec4 (ewGram muSq g g') (zBosonVec g g') a)
      (qMul (mZSq muSq g g') (zBosonVec g g' a)) := by
  match a with
  | ⟨0, _⟩ =>
    refine qEq_trans (qEq_trans (bo0_matVec4_block muSq g g' (zBosonVec g g') 0)
      (bo0_zsum4 _ _ _ _ (qMul_zero _) (qMul_zero _)
        (bo0_qZero_mul_left g) (bo0_qZero_mul_left (qNeg g')))) ?_
    exact qEq_symm (qMul_zero (mZSq muSq g g'))
  | ⟨1, _⟩ =>
    refine qEq_trans (qEq_trans (bo0_matVec4_block muSq g g' (zBosonVec g g') 1)
      (bo0_zsum4 _ _ _ _ (qMul_zero _) (qMul_zero _)
        (bo0_qZero_mul_left g) (bo0_qZero_mul_left (qNeg g')))) ?_
    exact qEq_symm (qMul_zero (mZSq muSq g g'))
  | ⟨2, _⟩ =>
    have hz : qEq (qAdd qZero (qAdd qZero (qAdd (qMul (mWSq muSq g) g)
        (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (qNeg g')) qZero))))
        (qAdd (qMul (mWSq muSq g) g)
          (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (qNeg g'))) := bo0_zhead _ _
    refine qEq_trans (bo0_matVec4_block muSq g g' (zBosonVec g g') 2) ?_
    refine qEq_trans (qEq_congr_add (qMul_zero qZero)
      (qEq_congr_add (qMul_zero qZero) (qEq_refl _))) ?_
    refine qEq_trans hz ?_
    refine qEq_trans (qEq_congr_add (qEq_refl _)
      (qb0_qMul_neg_neg (qMul qQuarter (qMul muSq (qMul g g'))) g')) ?_
    exact qEq_trans (qEq_congr_add (qEq_refl _) (bo0_cancel_g' muSq g g'))
      (bo0_zsum_gen muSq g g' g)
  | ⟨3, _⟩ =>
    have hz : qEq (qAdd qZero (qAdd qZero (qAdd
        (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) g)
        (qAdd (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) (qNeg g')) qZero))))
        (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) g)
          (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) (qNeg g'))) := bo0_zhead _ _
    refine qEq_trans (bo0_matVec4_block muSq g g' (zBosonVec g g') 3) ?_
    refine qEq_trans (qEq_congr_add (qMul_zero qZero)
      (qEq_congr_add (qMul_zero qZero) (qEq_refl _))) ?_
    refine qEq_trans hz ?_
    refine qEq_trans (qEq_congr_add
      (qb0_qMul_neg_l (qMul qQuarter (qMul muSq (qMul g g'))) g)
      (qb0_qMul_neg_r (qMul qQuarter (qMul muSq (qMul g' g'))) g')) ?_
    refine qEq_trans (qEq_symm (qNeg_add _ _)) ?_
    exact qEq_trans (qEq_congr_neg (qEq_trans (qEq_congr_add
      (qEq_symm (bo0_cancel_g muSq g g')) (qEq_refl _))
      (bo0_zsum_gen muSq g g' g'))) (qEq_symm (qb0_qMul_neg_r (mZSq muSq g g') g'))

theorem T_BO_0_4_photon_Z : T_BO_0_4_photon_Z_stmt := by
  unfold T_BO_0_4_photon_Z_stmt
  intro muSq g g'
  exact ⟨fun a => bo0_photon_zero muSq g g' a, fun a => bo0_zvec muSq g g' a⟩

/-! ### The quadratic form of the Gram matrix -/

theorem bo0_ztail (X : RatV3) :
    qEq (qAdd X (qAdd qZero (qAdd qZero (qAdd qZero qZero)))) X :=
  qAdd_zero_of_qEq (bo0_zadd_l (bo0_zadd_l (bo0_zadd_l (qAdd_zero qZero))))

theorem bo0_zz : qEq (qAdd qZero (qAdd qZero qZero)) qZero :=
  bo0_zadd_l (qAdd_zero qZero)

/-- A four-term sum whose first, third and fourth slots vanish. -/
theorem bo0_zhead1 (A : RatV3) :
    qEq (qAdd qZero (qAdd A (qAdd qZero (qAdd qZero qZero)))) A :=
  qEq_trans (bo0_zadd1 (qAdd A (qAdd qZero (qAdd qZero qZero))))
    (qEq_trans (qEq_congr_add (qEq_refl A) bo0_zz) (qAdd_zero A))

theorem bo0_quad_gram (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (quadForm4 (ewGram muSq g g') v) (quadForm4 (ewBlock muSq g g') v) :=
  bo0_qsumF44_congr _ _ (fun a b => qEq_congr_mul (qEq_refl (v a))
    (qEq_congr_mul (bo0_gram_entry muSq g g' a b) (qEq_refl (v b))))

theorem bo0_quad_row (M : Fin 4 -> Fin 4 -> RatV3) (v : Fin 4 -> RatV3) :
    qEq (quadForm4 M v) (qsumF4 (fun a => qMul (v a) (matVec4 M v a))) :=
  bo0_qsumF4_congr _ _ (fun a => bo0_qsumF4_mul (v a)
    (fun b => qMul (M a b) (v b)))

theorem bo0_matVec4_blk (M : Fin 4 -> Fin 4 -> RatV3) (v : Fin 4 -> RatV3) (a : Fin 4) :
    qEq (matVec4 M v a)
      (qAdd (qMul (M a 0) (v 0)) (qAdd (qMul (M a 1) (v 1))
        (qAdd (qMul (M a 2) (v 2)) (qAdd (qMul (M a 3) (v 3)) qZero)))) :=
  qEq_refl _

theorem bo0_row0 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 0) (qMul (mWSq muSq g) (v 0)) :=
  qEq_trans (bo0_matVec4_blk (ewBlock muSq g g') v 0)
    (qEq_trans (qEq_congr_add (qEq_refl _) (qEq_congr_add
      (bo0_qZero_mul_left (v 1)) (qEq_congr_add (bo0_qZero_mul_left (v 2))
        (qEq_congr_add (bo0_qZero_mul_left (v 3)) (qEq_refl qZero)))))
      (bo0_ztail _))

theorem bo0_row1 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 1) (qMul (mWSq muSq g) (v 1)) :=
  qEq_trans (bo0_matVec4_blk (ewBlock muSq g g') v 1)
    (qEq_trans (qEq_congr_add (bo0_qZero_mul_left (v 0)) (qEq_congr_add
      (qEq_refl _) (qEq_congr_add (bo0_qZero_mul_left (v 2))
        (qEq_congr_add (bo0_qZero_mul_left (v 3)) (qEq_refl qZero)))))
      (bo0_zhead1 _))

theorem bo0_row2 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 2)
      (qAdd (qMul (mWSq muSq g) (v 2))
        (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 3))) :=
  qEq_trans (bo0_matVec4_blk (ewBlock muSq g g') v 2)
    (qEq_trans (qEq_congr_add (bo0_qZero_mul_left (v 0)) (qEq_congr_add
      (bo0_qZero_mul_left (v 1)) (qEq_refl _))) (bo0_zhead _ _))

theorem bo0_row3 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 3)
      (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 2))
        (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) (v 3))) :=
  qEq_trans (bo0_matVec4_blk (ewBlock muSq g g') v 3)
    (qEq_trans (qEq_congr_add (bo0_qZero_mul_left (v 0)) (qEq_congr_add
      (bo0_qZero_mul_left (v 1)) (qEq_refl _))) (bo0_zhead _ _))

/-- The quadratic form of the block matrix, row by row. -/
theorem bo0_quad_block (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (quadForm4 (ewBlock muSq g g') v)
      (qAdd (qMul (v 0) (qMul (mWSq muSq g) (v 0)))
        (qAdd (qMul (v 1) (qMul (mWSq muSq g) (v 1)))
          (qAdd (qMul (v 2) (qAdd (qMul (mWSq muSq g) (v 2))
              (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 3))))
            (qAdd (qMul (v 3) (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 2))
              (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) (v 3)))) qZero)))) :=
  qEq_trans (bo0_quad_row (ewBlock muSq g g') v)
    (qEq_congr_add (qEq_congr_mul (qEq_refl (v 0)) (bo0_row0 muSq g g' v))
      (qEq_congr_add (qEq_congr_mul (qEq_refl (v 1)) (bo0_row1 muSq g g' v))
        (qEq_congr_add (qEq_congr_mul (qEq_refl (v 2)) (bo0_row2 muSq g g' v))
          (qEq_congr_add (qEq_congr_mul (qEq_refl (v 3)) (bo0_row3 muSq g g' v))
            (qEq_refl qZero)))))

/-! ### The sum-of-squares form -/

/-- A middle exchange of two pairs of factors. -/
theorem bo0_mid (a b c d : RatV3) :
    qEq (qMul (qMul a b) (qMul c d)) (qMul (qMul a c) (qMul b d)) :=
  qEq_trans (qMul_assoc a b (qMul c d))
    (qEq_trans (qEq_congr_mul (qEq_refl a) (qEq_symm (qMul_assoc b c d)))
      (qEq_trans (qEq_congr_mul (qEq_refl a)
        (qEq_congr_mul (qMul_comm b c) (qEq_refl d)))
        (qEq_trans (qEq_congr_mul (qEq_refl a) (qMul_assoc c b d))
          (qEq_symm (qMul_assoc a c (qMul b d))))))

/-- A scalar moves to the front of a conjugated product. -/
theorem bo0_pull_scalar (c w z : RatV3) :
    qEq (qMul w (qMul c z)) (qMul c (qMul w z)) :=
  qEq_trans (qEq_symm (qMul_assoc w c z))
    (qEq_trans (qEq_congr_mul (qMul_comm w c) (qEq_refl z)) (qMul_assoc c w z))

/-- One diagonal entry of the block form is a quarter of a square. -/
theorem bo0_ew_sq (muSq g w : RatV3) :
    qEq (qMul w (qMul (mWSq muSq g) w))
      (qMul qQuarter (qMul muSq (qMul (qMul g w) (qMul g w)))) :=
  qEq_trans (bo0_pull_scalar (mWSq muSq g) w w)
    (qEq_trans (qMul_assoc qQuarter (qMul muSq (qMul g g)) (qMul w w))
      (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
        (qMul_assoc muSq (qMul g g) (qMul w w)))
        (qEq_congr_mul (qEq_refl qQuarter)
          (qEq_congr_mul (qEq_refl muSq) (bo0_mid g g w w)))))

/-- The third diagonal entry of the block form is a quarter of a square. -/
theorem bo0_ew_sq'' (muSq g w : RatV3) :
    qEq (qMul w (qMul (qMul qQuarter (qMul muSq (qMul g g))) w))
      (qMul qQuarter (qMul muSq (qMul (qMul g w) (qMul g w)))) :=
  bo0_ew_sq muSq g w

/-- An off-diagonal entry of the block form is minus a quarter of a cross product. -/
theorem bo0_ew_cross (muSq g g' w z : RatV3) :
    qEq (qMul w (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) z))
      (qNeg (qMul qQuarter (qMul muSq (qMul (qMul g w) (qMul g' z))))) := by
  have hA : qEq (qMul w (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) z))
      (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (qMul w z)) :=
    bo0_pull_scalar (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) w z
  have hB : qEq (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (qMul w z))
      (qNeg (qMul (qMul qQuarter (qMul muSq (qMul g g'))) (qMul w z))) :=
    qb0_qMul_neg_l (qMul qQuarter (qMul muSq (qMul g g'))) (qMul w z)
  have hC : qEq (qMul (qMul qQuarter (qMul muSq (qMul g g'))) (qMul w z))
      (qMul qQuarter (qMul muSq (qMul (qMul g w) (qMul g' z)))) :=
    qEq_trans (qMul_assoc qQuarter (qMul muSq (qMul g g')) (qMul w z))
      (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
        (qMul_assoc muSq (qMul g g') (qMul w z)))
        (qEq_congr_mul (qEq_refl qQuarter)
          (qEq_congr_mul (qEq_refl muSq) (bo0_mid g g' w z))))
  exact qEq_trans hA (qEq_trans hB (qEq_congr_neg hC))

/-! ### The assembly of the sum-of-squares form -/

/-- A negated quarter of a product is a quarter of the negated product. -/
theorem bo0_neg_shape (muSq X : RatV3) :
    qEq (qNeg (qMul qQuarter (qMul muSq X))) (qMul qQuarter (qMul muSq (qNeg X))) :=
  qEq_trans (qEq_symm (qb0_qMul_neg_r qQuarter (qMul muSq X)))
    (qEq_congr_mul (qEq_refl qQuarter) (qEq_symm (qb0_qMul_neg_r muSq X)))

/-- Four quarter-scaled shares collect into one. -/
theorem bo0_ew_sum4 (muSq X1 X2 X3 X4 : RatV3) :
    qEq (qAdd (qAdd (qMul qQuarter (qMul muSq X1)) (qMul qQuarter (qMul muSq X2)))
        (qAdd (qMul qQuarter (qMul muSq X3)) (qMul qQuarter (qMul muSq X4))))
      (qMul qQuarter (qMul muSq (qAdd (qAdd X1 X2) (qAdd X3 X4)))) := by
  have h1 : qEq (qAdd (qMul qQuarter (qMul muSq X1)) (qMul qQuarter (qMul muSq X2)))
      (qMul qQuarter (qAdd (qMul muSq X1) (qMul muSq X2))) :=
    qEq_symm (qMul_distrib qQuarter (qMul muSq X1) (qMul muSq X2))
  have h2 : qEq (qAdd (qMul qQuarter (qMul muSq X3)) (qMul qQuarter (qMul muSq X4)))
      (qMul qQuarter (qAdd (qMul muSq X3) (qMul muSq X4))) :=
    qEq_symm (qMul_distrib qQuarter (qMul muSq X3) (qMul muSq X4))
  have h3 : qEq (qMul qQuarter (qAdd (qMul muSq X1) (qMul muSq X2)))
      (qMul qQuarter (qMul muSq (qAdd X1 X2))) :=
    qEq_congr_mul (qEq_refl qQuarter) (qEq_symm (qMul_distrib muSq X1 X2))
  have h4 : qEq (qMul qQuarter (qAdd (qMul muSq X3) (qMul muSq X4)))
      (qMul qQuarter (qMul muSq (qAdd X3 X4))) :=
    qEq_congr_mul (qEq_refl qQuarter) (qEq_symm (qMul_distrib muSq X3 X4))
  refine qEq_trans (qEq_congr_add (qEq_trans h1 h3) (qEq_trans h2 h4)) ?_
  exact qEq_trans (qEq_symm (qMul_distrib qQuarter (qMul muSq (qAdd X1 X2))
      (qMul muSq (qAdd X3 X4))))
    (qEq_congr_mul (qEq_refl qQuarter)
      (qEq_symm (qMul_distrib muSq (qAdd X1 X2) (qAdd X3 X4))))

/-- A right-hand distribution. -/
theorem bo0_rdistrib (X Y z : RatV3) :
    qEq (qMul (qAdd X Y) z) (qAdd (qMul X z) (qMul Y z)) :=
  qEq_trans (qMul_comm (qAdd X Y) z)
    (qEq_trans (qMul_distrib z X Y) (qEq_congr_add (qMul_comm z X) (qMul_comm z Y)))

/-- The square of a difference. -/
theorem bo0_sq_sub (A B : RatV3) :
    qEq (qMul (qSub A B) (qSub A B))
      (qAdd (qAdd (qMul A A) (qNeg (qMul B A)))
        (qAdd (qNeg (qMul A B)) (qMul B B))) :=
  qEq_trans (qMul_distrib (qAdd A (qNeg B)) A (qNeg B))
    (qEq_congr_add
      (qEq_trans (bo0_rdistrib A (qNeg B) A)
        (qEq_congr_add (qEq_refl _) (qb0_qMul_neg_l B A)))
      (qEq_trans (bo0_rdistrib A (qNeg B) (qNeg B))
        (qEq_congr_add (qb0_qMul_neg_r A B) (qb0_qMul_neg_neg B B))))

/-! ### The four-term tail and the positive semidefinite half -/

/-- A second middle exchange of two pairs of factors. -/
theorem bo0_mid2 (a b c d : RatV3) :
    qEq (qMul (qMul a b) (qMul c d)) (qMul (qMul b c) (qMul a d)) :=
  qEq_trans (qMul_assoc a b (qMul c d))
    (qEq_trans (qEq_congr_mul (qEq_refl a) (qEq_symm (qMul_assoc b c d)))
      (qEq_trans (qEq_symm (qMul_assoc a (qMul b c) d))
        (qEq_trans (qEq_congr_mul (qMul_comm a (qMul b c)) (qEq_refl d))
          (qMul_assoc (qMul b c) a d))))

/-- The mirrored off-diagonal entry. -/
theorem bo0_ew_cross_b (muSq g g' w z : RatV3) :
    qEq (qMul z (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) w))
      (qNeg (qMul qQuarter (qMul muSq (qMul (qMul g' z) (qMul g w))))) := by
  have hA : qEq (qMul z (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) w))
      (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (qMul z w)) :=
    bo0_pull_scalar (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) z w
  have hB : qEq (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (qMul z w))
      (qNeg (qMul (qMul qQuarter (qMul muSq (qMul g g'))) (qMul z w))) :=
    qb0_qMul_neg_l (qMul qQuarter (qMul muSq (qMul g g'))) (qMul z w)
  have hC : qEq (qMul (qMul qQuarter (qMul muSq (qMul g g'))) (qMul z w))
      (qMul qQuarter (qMul muSq (qMul (qMul g' z) (qMul g w)))) :=
    qEq_trans (qMul_assoc qQuarter (qMul muSq (qMul g g')) (qMul z w))
      (qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
        (qMul_assoc muSq (qMul g g') (qMul z w)))
        (qEq_congr_mul (qEq_refl qQuarter)
          (qEq_congr_mul (qEq_refl muSq) (bo0_mid2 g g' z w))))
  exact qEq_trans hA (qEq_trans hB (qEq_congr_neg hC))

/-- The four last entries of the block form are a quarter of a squared difference. -/
theorem bo0_last4 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (qAdd (qMul (v 2) (qAdd (qMul (mWSq muSq g) (v 2))
          (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 3))))
        (qAdd (qMul (v 3) (qAdd (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 2))
          (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) (v 3)))) qZero))
      (qMul qQuarter (qMul muSq (qMul
        (qSub (qMul g (v 2)) (qMul g' (v 3)))
        (qSub (qMul g (v 2)) (qMul g' (v 3)))))) := by
  have hGG : qEq (qMul (v 2) (qMul (mWSq muSq g) (v 2)))
      (qMul qQuarter (qMul muSq (qMul (qMul g (v 2)) (qMul g (v 2))))) :=
    bo0_ew_sq muSq g (v 2)
  have hGH : qEq (qMul (v 2) (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 3)))
      (qNeg (qMul qQuarter (qMul muSq (qMul (qMul g (v 2)) (qMul g' (v 3)))))) :=
    bo0_ew_cross muSq g g' (v 2) (v 3)
  have hHG : qEq (qMul (v 3) (qMul (qNeg (qMul qQuarter (qMul muSq (qMul g g')))) (v 2)))
      (qNeg (qMul qQuarter (qMul muSq (qMul (qMul g' (v 3)) (qMul g (v 2)))))) :=
    bo0_ew_cross_b muSq g g' (v 2) (v 3)
  have hHH : qEq (qMul (v 3) (qMul (qMul qQuarter (qMul muSq (qMul g' g'))) (v 3)))
      (qMul qQuarter (qMul muSq (qMul (qMul g' (v 3)) (qMul g' (v 3))))) :=
    bo0_ew_sq muSq g' (v 3)
  have hGH' : qEq (qNeg (qMul qQuarter (qMul muSq (qMul (qMul g (v 2)) (qMul g' (v 3))))))
      (qMul qQuarter (qMul muSq (qNeg (qMul (qMul g (v 2)) (qMul g' (v 3)))))) :=
    bo0_neg_shape muSq (qMul (qMul g (v 2)) (qMul g' (v 3)))
  have hHG' : qEq (qNeg (qMul qQuarter (qMul muSq (qMul (qMul g' (v 3)) (qMul g (v 2))))))
      (qMul qQuarter (qMul muSq (qNeg (qMul (qMul g' (v 3)) (qMul g (v 2)))))) :=
    bo0_neg_shape muSq (qMul (qMul g' (v 3)) (qMul g (v 2)))
  have hsum : qEq
      (qAdd (qAdd (qMul qQuarter (qMul muSq (qMul (qMul g (v 2)) (qMul g (v 2)))))
          (qMul qQuarter (qMul muSq (qNeg (qMul (qMul g (v 2)) (qMul g' (v 3)))))))
        (qAdd (qMul qQuarter (qMul muSq (qNeg (qMul (qMul g' (v 3)) (qMul g (v 2))))))
          (qMul qQuarter (qMul muSq (qMul (qMul g' (v 3)) (qMul g' (v 3)))))))
      (qMul qQuarter (qMul muSq (qAdd
        (qAdd (qMul (qMul g (v 2)) (qMul g (v 2)))
          (qNeg (qMul (qMul g (v 2)) (qMul g' (v 3)))))
        (qAdd (qNeg (qMul (qMul g' (v 3)) (qMul g (v 2))))
          (qMul (qMul g' (v 3)) (qMul g' (v 3))))))) :=
    bo0_ew_sum4 muSq _ _ _ _
  refine qEq_trans (qEq_congr_add (qMul_distrib (v 2) _ _)
    (qEq_congr_add (qMul_distrib (v 3) _ _) (qEq_refl qZero))) ?_
  refine qEq_trans (qEq_congr_add (qEq_refl _) (qAdd_zero _)) ?_
  refine qEq_trans (qEq_congr_add (qEq_congr_add hGG (qEq_trans hGH hGH'))
    (qEq_congr_add (qEq_trans hHG hHG') hHH)) ?_
  refine qEq_trans hsum ?_
  refine qEq_congr_mul (qEq_refl qQuarter) (qEq_congr_mul (qEq_refl muSq) ?_)
  exact qEq_trans (bo0_qAdd_swap4 _ _ _ _) (qEq_symm (bo0_sq_sub _ _))

/-! ### The positive semidefinite half -/

/-- The sum-of-squares form of the Gram matrix. -/
def bo0_psdTarget (muSq g g' : RatV3) (v : Fin 4 -> RatV3) : RatV3 :=
  qAdd (qMul qQuarter (qMul muSq (qMul (qMul g (v 0)) (qMul g (v 0)))))
    (qAdd (qMul qQuarter (qMul muSq (qMul (qMul g (v 1)) (qMul g (v 1)))))
      (qAdd (qMul qQuarter (qMul muSq (qMul
          (qSub (qMul g (v 2)) (qMul g' (v 3)))
          (qSub (qMul g (v 2)) (qMul g' (v 3)))))) qZero))

theorem bo0_psd_eq (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (quadForm4 (ewGram muSq g g') v) (bo0_psdTarget muSq g g' v) :=
  qEq_trans (bo0_quad_gram muSq g g' v)
    (qEq_trans (bo0_quad_block muSq g g' v)
      (qEq_congr_add (bo0_ew_sq muSq g (v 0))
        (qEq_congr_add (bo0_ew_sq muSq g (v 1))
          (qEq_trans (bo0_last4 muSq g g' v) (qEq_symm (qAdd_zero _))))))

theorem bo0_psd_nonneg (muSq g g' : RatV3) (v : Fin 4 -> RatV3) (hm : qLe qZero muSq) :
    qLe qZero (bo0_psdTarget muSq g g' v) := by
  have hq : qLe qZero qQuarter := qLe_of_qLt qZero qQuarter qb2_qQuarter_pos
  have e0 : qLe qZero (qMul qQuarter (qMul muSq (qMul (qMul g (v 0)) (qMul g (v 0))))) :=
    qMul_nonneg _ _ hq (qMul_nonneg _ _ hm (qb2_qMul_self_nonneg _))
  have e1 : qLe qZero (qMul qQuarter (qMul muSq (qMul (qMul g (v 1)) (qMul g (v 1))))) :=
    qMul_nonneg _ _ hq (qMul_nonneg _ _ hm (qb2_qMul_self_nonneg _))
  have e2 : qLe qZero (qMul qQuarter (qMul muSq (qMul
      (qSub (qMul g (v 2)) (qMul g' (v 3)))
      (qSub (qMul g (v 2)) (qMul g' (v 3)))))) :=
    qMul_nonneg _ _ hq (qMul_nonneg _ _ hm (qb2_qMul_self_nonneg _))
  exact qAdd_nonneg e0 (qAdd_nonneg e1 (qAdd_nonneg e2 (qLe_refl qZero)))

theorem T_BO_0_4_gram_entries : T_BO_0_4_gram_entries_stmt := by
  unfold T_BO_0_4_gram_entries_stmt
  exact ⟨fun muSq g g' a b => bo0_gram_entry muSq g g' a b,
    fun muSq g g' a b => bo0_gram_symm muSq g g' a b,
    fun muSq g g' hm v =>
      (qLe_congr (qEq_refl qZero) (bo0_psd_eq muSq g g' v)).mpr
        (bo0_psd_nonneg muSq g g' v hm)⟩

theorem T_BO_0_1_family_carrier_bridge : T_BO_0_1_family_carrier_bridge_stmt := by
  unfold T_BO_0_1_family_carrier_bridge_stmt
  unfold QB2.familyTransferTrace QB2.familyTransfer QB2.transferStateWeight
    QB2.c3TransferTrace QB2.dimRotationTriple QB2.dimFamilyCarrier QB0.mpDim u3Dim
  decide

end BO0

end Qubiticks
