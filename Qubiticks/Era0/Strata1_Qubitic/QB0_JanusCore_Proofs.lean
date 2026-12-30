import Qubiticks.Era0.Strata1_Qubitic.QB0_JanusCore_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Brackets_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 Janus core: proofs.

The eight defining commutators of QB.0 are imported from the committed tier and
reused.  The identities proved here are the new Janus-current consequences in
the commutator orientations of the Janus probe, the finite Hilbert-Schmidt
totals, the rational output coordinate decompositions, the four Casimir
operators, and the star and K4 boundary-lock certificates.
-/

namespace Qubiticks
namespace QB0Janus
open Qubiticks.QB0

set_option maxHeartbeats 16000000

/-! ## Index counts and the signed trace -/

theorem T_QB0Janus_index_card : T_QB0Janus_index_card_stmt := by
  unfold T_QB0Janus_index_card_stmt qb0All
  decide

theorem T_QB0Janus_index_posCount : T_QB0Janus_index_posCount_stmt := by
  unfold T_QB0Janus_index_posCount_stmt qb0PosCount qb0All qb0IsPositive qb0Sign
  decide

theorem T_QB0Janus_index_negCount : T_QB0Janus_index_negCount_stmt := by
  unfold T_QB0Janus_index_negCount_stmt qb0NegCount qb0All qb0IsNegative qb0Sign
  decide

theorem T_QB0Janus_index_signTrace : T_QB0Janus_index_signTrace_stmt := by
  unfold T_QB0Janus_index_signTrace_stmt qb0SignTrace qb0All qb0Sign
  decide

theorem T_QB0Janus_index_trace_eq : T_QB0Janus_index_trace_eq_stmt := by
  unfold T_QB0Janus_index_trace_eq_stmt qb0SignTrace qb0PosCount qb0NegCount
    qb0All qb0IsPositive qb0IsNegative qb0Sign
  decide

/-! ## Self-contained Gaussian and bracket helper lemmas -/

theorem janus_qMul_neg_l (a b : RatV3) :
    qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  show (-a.num) * b.num * ((a.den * b.den : Nat) : Int) =
    (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem janus_qMul_neg_r (a b : RatV3) :
    qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  show a.num * (-b.num) * ((a.den * b.den : Nat) : Int) =
    (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem janus_qMul_neg_neg (a b : RatV3) :
    qEq (qMul (qNeg a) (qNeg b)) (qMul a b) := by
  show (-a.num) * (-b.num) * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem janus_qNeg_add (a b : RatV3) :
    qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) :=
  bt2m_qNeg_add a b

theorem janus_qNeg_sub (a b : RatV3) :
    qEq (qNeg (qSub a b)) (qSub (qNeg a) (qNeg b)) :=
  bt2m_qNeg_add a (qNeg b)

theorem janus_gMul_neg_r (z w : GaussianRat) :
    gEq (gMul z (gNeg w)) (gNeg (gMul z w)) := by
  refine ⟨?_, ?_⟩
  · refine bt2_qEq_trans
      (bt3_qSub_congr2 (janus_qMul_neg_r z.1 w.1) (janus_qMul_neg_r z.2 w.2)) ?_
    exact bt2_qEq_symm (janus_qNeg_sub (qMul z.1 w.1) (qMul z.2 w.2))
  · refine bt2_qEq_trans
      (bt3_qAdd_congr2 (janus_qMul_neg_r z.1 w.2) (janus_qMul_neg_r z.2 w.1)) ?_
    exact bt2_qEq_symm (janus_qNeg_add (qMul z.1 w.2) (qMul z.2 w.1))

set_option linter.unusedSimpArgs false in
theorem janus_qSub_neg_swap (a b : RatV3) :
    qEq (qSub a b) (qNeg (qSub b a)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.natCast_one, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one, Int.one_mul,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add] <;> try omega

theorem janus_gSub_neg_swap (z w : GaussianRat) :
    gEq (gSub z w) (gNeg (gSub w z)) :=
  ⟨janus_qSub_neg_swap z.1 w.1, janus_qSub_neg_swap z.2 w.2⟩

theorem janus_mScale_congr {c c' : GaussianRat} {A A' : Mat4}
    (hc : gEq c c') (hA : mEq A A') :
    mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

theorem janus_mNeg_congr {A A' : Mat4} (h : mEq A A') :
    mEq (mNeg A) (mNeg A') :=
  fun i j => bt3_gNeg_congr (h i j)

theorem janus_mScale_assoc (u v : GaussianRat) (C : Mat4) :
    mEq (mScale (gMul u v) C) (mScale u (mScale v C)) :=
  fun i j => bt3_gMul_assoc_l u v (C i j)

theorem janus_foldr_congr {α : Type} (L : List α) (f g : α → GaussianRat)
    (acc : GaussianRat) (h : ∀ x ∈ L, gEq (f x) (g x)) :
    gEq (L.foldr (fun k a => gAdd (f k) a) acc)
        (L.foldr (fun k a => gAdd (g k) a) acc) := by
  induction L with
  | nil => exact bt3_gEq_refl acc
  | cons x xs ih =>
    exact bt3_gAdd_congr (h x (List.Mem.head xs))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem janus_mTr_congr {A B : Mat4} (h : mEq A B) :
    gEq (mTr A) (mTr B) :=
  janus_foldr_congr (List.finRange 4) (fun i => A i i) (fun i => B i i) gZero
    (fun i _ => h i i)

theorem mNeg_mNeg (A : Mat4) : mEq (mNeg (mNeg A)) A :=
  fun i j => bt3_gNeg_neg_l (A i j)

theorem mNeg_mScale (c : GaussianRat) (A : Mat4) :
    mEq (mNeg (mScale c A)) (mScale c (mNeg A)) :=
  fun i j => bt3_gEq_symm (janus_gMul_neg_r c (A i j))

theorem comm4_antisymm (X Y : Mat4) :
    mEq (comm4 Y X) (mNeg (comm4 X Y)) := by
  intro i j
  exact janus_gSub_neg_swap (mMul Y X i j) (mMul X Y i j)

theorem comm4_scale_u4Bracket (X Y : Mat4) :
    mEq (comm4 X Y) (mScale gI (u4Bracket X Y)) := by
  have h1 : mEq (mScale gI (u4Bracket X Y))
      (mScale (gMul gI (gNeg gI)) (comm4 X Y)) :=
    bt3_mEq_symm (janus_mScale_assoc gI (gNeg gI) (comm4 X Y))
  have hgi : gEq (gMul gI (gNeg gI)) gOne := by decide
  have h2 : mEq (mScale (gMul gI (gNeg gI)) (comm4 X Y))
      (mScale gOne (comm4 X Y)) :=
    janus_mScale_congr hgi (bt3_mEq_refl (comm4 X Y))
  have h3 : mEq (mScale gOne (comm4 X Y)) (comm4 X Y) :=
    fun i j => bt3_gMul_one_l (comm4 X Y i j)
  exact bt3_mEq_symm (bt3_mEq_trans h1 (bt3_mEq_trans h2 h3))

theorem u4Bracket_antisymm (X Y : Mat4) :
    mEq (u4Bracket X Y) (mNeg (u4Bracket Y X)) := by
  have hc : mEq (comm4 Y X) (mNeg (comm4 X Y)) := comm4_antisymm X Y
  have hs : mEq (mScale (gNeg gI) (comm4 Y X))
      (mScale (gNeg gI) (mNeg (comm4 X Y))) :=
    janus_mScale_congr (bt3_gEq_refl (gNeg gI)) hc
  have hneg := janus_mNeg_congr hs
  have hstep1 : mEq (mNeg (mScale (gNeg gI) (mNeg (comm4 X Y))))
      (mScale (gNeg gI) (mNeg (mNeg (comm4 X Y)))) :=
    mNeg_mScale (gNeg gI) (mNeg (comm4 X Y))
  have hstep2 : mEq (mScale (gNeg gI) (mNeg (mNeg (comm4 X Y))))
      (mScale (gNeg gI) (comm4 X Y)) :=
    janus_mScale_congr (bt3_gEq_refl (gNeg gI)) (mNeg_mNeg (comm4 X Y))
  exact bt3_mEq_symm (bt3_mEq_trans hneg (bt3_mEq_trans hstep1 hstep2))

/-! ## Current identities in the Janus orientations -/

theorem epsComb_neg_swap_J (i j : Fin 3) :
    mEq (mNeg (epsComb j i J)) (epsComb i j J) := by
  revert i j
  unfold epsComb
  decide

theorem H_JW_eq (i j : Fin 3) : mEq (H_JW i j) (epsComb i j J) := by
  have h1 : mEq (H_JW i j) (mNeg (u4Bracket (W j) (J i))) :=
    u4Bracket_antisymm (J i) (W j)
  have h2 : mEq (mNeg (u4Bracket (W j) (J i))) (mNeg (epsComb j i J)) :=
    janus_mNeg_congr (T_QB_0_2_W_J j i)
  exact bt3_mEq_trans h1 (bt3_mEq_trans h2 (epsComb_neg_swap_J i j))

theorem T_QB0Janus_C_JW_identity : T_QB0Janus_C_JW_identity_stmt := by
  intro i j
  have h := comm4_scale_u4Bracket (J i) (W j)
  have h2 : mEq (mScale gI (H_JW i j)) (mScale gI (epsComb i j J)) :=
    janus_mScale_congr (bt3_gEq_refl gI) (H_JW_eq i j)
  exact bt3_mEq_trans h h2

theorem T_QB0Janus_C_JJ_identity : T_QB0Janus_C_JJ_identity_stmt := by
  intro i j
  have h := comm4_scale_u4Bracket (J i) (J j)
  have h2 : mEq (mScale gI (H_JJ i j)) (mScale gI (epsComb i j W)) :=
    janus_mScale_congr (bt3_gEq_refl gI) (T_QB_0_2_J_alg i j)
  exact bt3_mEq_trans h h2

theorem T_QB0Janus_C_JS_identity : T_QB0Janus_C_JS_identity_stmt := by
  intro i
  have h := comm4_scale_u4Bracket Sigma_op (J i)
  have h2 : mEq (mScale gI (H_JS i))
      (mScale gI (mScale (gOfRat qFour) (K i))) :=
    janus_mScale_congr (bt3_gEq_refl gI) ((T_QB_0_2_Sigma_alg).1 i)
  exact bt3_mEq_trans h h2

theorem T_QB0Janus_C_JK_identity : T_QB0Janus_C_JK_identity_stmt := by
  intro i j
  have h := comm4_scale_u4Bracket (J i) (K j)
  have h2 : mEq (mScale gI (H_JK i j))
      (mScale gI (mSub (mScale (gOfRat (dlt3 i j)) Sigma_op) (E_sym i j))) :=
    janus_mScale_congr (bt3_gEq_refl gI) (T_QB_0_2_J_K i j)
  exact bt3_mEq_trans h h2

/-! ## Hilbert-Schmidt totals -/

theorem T_QB0Janus_totalJW : T_QB0Janus_totalJW_stmt := by
  unfold T_QB0Janus_totalJW_stmt totalJW hsTotal familyList33 hsNormSq
  decide

theorem T_QB0Janus_totalJJ : T_QB0Janus_totalJJ_stmt := by
  unfold T_QB0Janus_totalJJ_stmt totalJJ hsTotal familyList33 hsNormSq
  decide

theorem T_QB0Janus_totalJS : T_QB0Janus_totalJS_stmt := by
  unfold T_QB0Janus_totalJS_stmt totalJS hsTotal familyList3 hsNormSq
  decide

theorem T_QB0Janus_totalJK : T_QB0Janus_totalJK_stmt := by
  unfold T_QB0Janus_totalJK_stmt totalJK hsTotal familyList33 hsNormSq
  decide

/-! ## Coordinates and output spans -/

theorem gen16Comb_coefJW_all :
    ∀ i j : Fin 3, mEq (gen16Comb (coefJW i j)) (epsComb i j J) := by
  unfold gen16Comb coefJW coef3 epsComb
  decide

theorem gen16Comb_coefJJ_all :
    ∀ i j : Fin 3, mEq (gen16Comb (coefJJ i j)) (epsComb i j W) := by
  unfold gen16Comb coefJJ coef3 epsComb
  decide

theorem gen16Comb_coefJS_all :
    ∀ i : Fin 3,
      mEq (gen16Comb (coefJS i)) (mScale (gOfRat qFour) (K i)) := by
  unfold gen16Comb coefJS
  decide

theorem gen16Comb_coefJK_all :
    ∀ i j : Fin 3,
      mEq (gen16Comb (coefJK i j))
        (mSub (mScale (gOfRat (dlt3 i j)) Sigma_op) (E_sym i j)) := by
  unfold gen16Comb coefJK
  decide

theorem coefJW_support_all :
    ∀ i j : Fin 3, ∀ k : Fin 16,
      (¬ qEq (coefJW i j k) qZero) → IsPositiveIndex k := by
  unfold coefJW coef3 IsPositiveIndex qb0Sign
  decide

theorem coefJJ_support_all :
    ∀ i j : Fin 3, ∀ k : Fin 16,
      (¬ qEq (coefJJ i j k) qZero) → IsNegativeIndex k := by
  unfold coefJJ coef3 IsNegativeIndex qb0Sign
  decide

theorem coefJS_support_all :
    ∀ i : Fin 3, ∀ k : Fin 16,
      (¬ qEq (coefJS i k) qZero) → IsNegativeIndex k := by
  unfold coefJS IsNegativeIndex qb0Sign
  decide

theorem coefJK_support_all :
    ∀ i j : Fin 3, ∀ k : Fin 16,
      (¬ qEq (coefJK i j k) qZero) → IsPositiveIndex k := by
  unfold coefJK IsPositiveIndex qb0Sign
  decide

theorem T_QB0Janus_H_JW_pos : T_QB0Janus_H_JW_pos_stmt := by
  intro i j
  refine ⟨coefJW i j, ?_, fun k hk => coefJW_support_all i j k hk⟩
  exact bt3_mEq_trans (H_JW_eq i j)
    (bt3_mEq_symm (gen16Comb_coefJW_all i j))

theorem T_QB0Janus_H_JJ_neg : T_QB0Janus_H_JJ_neg_stmt := by
  intro i j
  refine ⟨coefJJ i j, ?_, fun k hk => coefJJ_support_all i j k hk⟩
  exact bt3_mEq_trans (T_QB_0_2_J_alg i j)
    (bt3_mEq_symm (gen16Comb_coefJJ_all i j))

theorem T_QB0Janus_H_JS_neg : T_QB0Janus_H_JS_neg_stmt := by
  intro i
  refine ⟨coefJS i, ?_, fun k hk => coefJS_support_all i k hk⟩
  exact bt3_mEq_trans ((T_QB_0_2_Sigma_alg).1 i)
    (bt3_mEq_symm (gen16Comb_coefJS_all i))

theorem T_QB0Janus_H_JK_pos : T_QB0Janus_H_JK_pos_stmt := by
  intro i j
  refine ⟨coefJK i j, ?_, fun k hk => coefJK_support_all i j k hk⟩
  exact bt3_mEq_trans (T_QB_0_2_J_K i j)
    (bt3_mEq_symm (gen16Comb_coefJK_all i j))

/-! ## Output sign weights -/

theorem T_QB0Janus_posWeight : T_QB0Janus_posWeight_stmt := by
  have hJW : qEq totalJW.1 (qOfInt 12) := T_QB0Janus_totalJW.1
  have hJK : qEq totalJK.1 (qOfInt 36) := T_QB0Janus_totalJK.1
  have hadd : qEq (qAdd totalJW.1 totalJK.1)
      (qAdd (qOfInt 12) (qOfInt 36)) :=
    bt3_qAdd_congr2 hJW hJK
  have hsum : qEq (qAdd (qOfInt 12) (qOfInt 36)) (qOfInt 48) := by decide
  exact bt2_qEq_trans hadd hsum

theorem T_QB0Janus_negWeight : T_QB0Janus_negWeight_stmt := by
  have hJJ : qEq totalJJ.1 (qOfInt 12) := T_QB0Janus_totalJJ.1
  have hJS : qEq totalJS.1 (qOfInt 96) := T_QB0Janus_totalJS.1
  have hadd : qEq (qAdd totalJJ.1 totalJS.1)
      (qAdd (qOfInt 12) (qOfInt 96)) :=
    bt3_qAdd_congr2 hJJ hJS
  have hsum : qEq (qAdd (qOfInt 12) (qOfInt 96)) (qOfInt 108) := by decide
  exact bt2_qEq_trans hadd hsum

theorem T_QB0Janus_weights_ne : T_QB0Janus_weights_ne_stmt := by
  intro h
  have hbad : qEq (qOfInt 48) (qOfInt 108) :=
    bt2_qEq_trans (bt2_qEq_symm T_QB0Janus_posWeight)
      (bt2_qEq_trans h T_QB0Janus_negWeight)
  exact absurd hbad (by decide)

theorem T_QB0Janus_weights_not_ratio : T_QB0Janus_weights_not_ratio_stmt := by
  intro h
  have hL : qEq (qMul posWeight (qOfInt 6))
      (qMul (qOfInt 48) (qOfInt 6)) :=
    bt3_qMul_congr2 T_QB0Janus_posWeight (bt2_qEq_refl (qOfInt 6))
  have hR : qEq (qMul negWeight (qOfInt 10))
      (qMul (qOfInt 108) (qOfInt 10)) :=
    bt3_qMul_congr2 T_QB0Janus_negWeight (bt2_qEq_refl (qOfInt 10))
  have hbad : qEq (qMul (qOfInt 48) (qOfInt 6))
      (qMul (qOfInt 108) (qOfInt 10)) :=
    bt2_qEq_trans (bt2_qEq_symm hL) (bt2_qEq_trans h hR)
  exact absurd hbad (by decide)

/-! ## Casimir traces and rational diagonalizations -/

theorem T_QB0Janus_PJW_inv : T_QB0Janus_PJW_inv_stmt :=
  ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩

theorem T_QB0Janus_PJJ_inv : T_QB0Janus_PJJ_inv_stmt :=
  ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩

theorem T_QB0Janus_casimirJW_diag : T_QB0Janus_casimirJW_diag_stmt := by
  unfold T_QB0Janus_casimirJW_diag_stmt casimirJW familyList33 C_JW
  exact (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_casimirJJ_diag : T_QB0Janus_casimirJJ_diag_stmt := by
  unfold T_QB0Janus_casimirJJ_diag_stmt casimirJJ familyList33 C_JJ
  exact (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_casimirJS_diag : T_QB0Janus_casimirJS_diag_stmt := by
  unfold T_QB0Janus_casimirJS_diag_stmt casimirJS familyList3 C_JS
  exact (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_casimirJK_diag : T_QB0Janus_casimirJK_diag_stmt := by
  unfold T_QB0Janus_casimirJK_diag_stmt casimirJK familyList33 C_JK
  exact (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_casimirJW_trace : T_QB0Janus_casimirJW_trace_stmt := by
  unfold T_QB0Janus_casimirJW_trace_stmt
  exact bt3_gEq_trans (janus_mTr_congr T_QB0Janus_casimirJW_diag) (by decide)

theorem T_QB0Janus_casimirJJ_trace : T_QB0Janus_casimirJJ_trace_stmt := by
  unfold T_QB0Janus_casimirJJ_trace_stmt
  exact bt3_gEq_trans (janus_mTr_congr T_QB0Janus_casimirJJ_diag) (by decide)

theorem T_QB0Janus_casimirJS_trace : T_QB0Janus_casimirJS_trace_stmt := by
  unfold T_QB0Janus_casimirJS_trace_stmt
  exact bt3_gEq_trans (janus_mTr_congr T_QB0Janus_casimirJS_diag) (by decide)

theorem T_QB0Janus_casimirJK_trace : T_QB0Janus_casimirJK_trace_stmt := by
  unfold T_QB0Janus_casimirJK_trace_stmt
  exact bt3_gEq_trans (janus_mTr_congr T_QB0Janus_casimirJK_diag) (by decide)

/-! ## Star and K4 boundary-lock adjacencies -/

theorem T_QB0Janus_Pstar_inv : T_QB0Janus_Pstar_inv_stmt :=
  ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩

theorem T_QB0Janus_star_similar : T_QB0Janus_star_similar_stmt :=
  (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_star_block2_sq : T_QB0Janus_star_block2_sq_stmt :=
  (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_star_frob : T_QB0Janus_star_frob_stmt := by
  unfold T_QB0Janus_star_frob_stmt hsNormSq starAdj
  decide

theorem T_QB0Janus_star_trace : T_QB0Janus_star_trace_stmt := by
  unfold T_QB0Janus_star_trace_stmt mTr starAdj
  decide

theorem T_QB0Janus_star_cube : T_QB0Janus_star_cube_stmt :=
  (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_star_block2_eigen_plus :
    T_QB0Janus_star_block2_eigen_plus_stmt := by
  unfold T_QB0Janus_star_block2_eigen_plus_stmt s3MatVec2 starBlock2
    sqrt3PlusVec s3Eq s3Mul s3Add s3Sqrt s3One s3OfRat
  decide

theorem T_QB0Janus_star_block2_eigen_minus :
    T_QB0Janus_star_block2_eigen_minus_stmt := by
  unfold T_QB0Janus_star_block2_eigen_minus_stmt s3MatVec2 starBlock2
    sqrt3MinusVec s3Eq s3Mul s3Add s3Neg s3Sqrt s3One s3OfRat
  decide

theorem T_QB0Janus_k4_frob : T_QB0Janus_k4_frob_stmt := by
  unfold T_QB0Janus_k4_frob_stmt hsNormSq k4Adj
  decide

theorem T_QB0Janus_k4_diag : T_QB0Janus_k4_diag_stmt :=
  (mEqB_iff _ _).mp (by decide)

theorem T_QB0Janus_PK4_inv : T_QB0Janus_PK4_inv_stmt :=
  ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩

end QB0Janus
end Qubiticks
