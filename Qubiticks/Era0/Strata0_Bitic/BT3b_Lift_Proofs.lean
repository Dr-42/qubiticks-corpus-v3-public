import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Proofs

/-!
Era 0 - Strata 0 (Bitic) - T.BT.3 - PROOFS: the Q[i] lift (tier BT.3b).

Every matrix here is a fixed-size Fin-indexed object over the exact Gaussian
rationals, so the finite identities are closed computations (decide).  The
quantified ones -- the span statements, the two conjugations of the swap and the
twist, the twirl and the ceiling -- are proved against a small algebraic toolkit
built below out of the share laws of tier BT.2.
-/

namespace Qubiticks

theorem D_BT_3_3_gEmbed_add : D_BT_3_3_gEmbed_add_stmt := by
  intro z w
  show cEq (ofRat (qAdd z.1 w.1)) (cAdd (ofRat z.1) (ofRat w.1)) /\
    cEq (ofRat (qAdd z.2 w.2)) (cAdd (ofRat z.2) (ofRat w.2))
  exact ⟨T_BT_2_2_ofRat_add z.1 w.1, T_BT_2_2_ofRat_add z.2 w.2⟩

theorem D_BT_3_3_gEmbed_conj : D_BT_3_3_gEmbed_conj_stmt := by
  intro z
  show cEq (ofRat z.1) (ofRat z.1) /\ cEq (ofRat (qNeg z.2)) (cNeg (ofRat z.2))
  exact ⟨bt2n_cEq_refl (ofRat z.1), T_BT_2_2_ofRat_neg z.2⟩

theorem D_BT_3_3_gEmbed_mul : D_BT_3_3_gEmbed_mul_stmt := by
  intro z w
  show cEq (ofRat (qSub (qMul z.1 w.1) (qMul z.2 w.2)))
      (cSub (cMul (ofRat z.1) (ofRat w.1)) (cMul (ofRat z.2) (ofRat w.2))) /\
    cEq (ofRat (qAdd (qMul z.1 w.2) (qMul z.2 w.1)))
      (cAdd (cMul (ofRat z.1) (ofRat w.2)) (cMul (ofRat z.2) (ofRat w.1)))
  constructor
  · exact T_BT_2_2_cEq_trans _ _ _
      (T_BT_2_2_ofRat_sub (qMul z.1 w.1) (qMul z.2 w.2))
      (bt2n_cAdd_congr _ _ _ _
        (T_BT_2_2_ofRat_mul z.1 w.1)
        (bt2n_cNeg_congr _ _ (T_BT_2_2_ofRat_mul z.2 w.2)))
  · exact T_BT_2_2_cEq_trans _ _ _
      (T_BT_2_2_ofRat_add (qMul z.1 w.2) (qMul z.2 w.1))
      (bt2n_cAdd_congr _ _ _ _
        (T_BT_2_2_ofRat_mul z.1 w.2)
        (T_BT_2_2_ofRat_mul z.2 w.1))
set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_pauli_herm : T_BT_3_3_pauli_herm_stmt := by
  show ∀ mu nu : Fin 4, IsHerm4 (P mu nu)
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_pauli_trace_orth : T_BT_3_3_pauli_trace_orth_stmt := by
  show ∀ mu nu al be : Fin 4, gEq (tr4 (mMul (P mu nu) (P al be))) (gOfRat (qMul (qMul qFour (dlt mu al)) (dlt nu be)))
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_pair_dim : T_BT_3_3_pair_dim_stmt := by
  show pairDim = C_q
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_S_sq : T_BT_3_3_S_sq_stmt := by
  show mEq (mMul S_mat S_mat) I4
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_Top_eigen : T_BT_3_3_Top_eigen_stmt := by
  show ∀ mu nu : Fin 4, mEq (T_op (P mu nu)) (mScale (etaShare mu nu) (P mu nu))
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_tr_PiR : T_BT_3_3_tr_PiR_stmt := by
  show gEq (tr4 PiR) (gOfRat qThree)
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_tr_PiV : T_BT_3_3_tr_PiV_stmt := by
  show gEq (tr4 PiV) (gOfRat qOne)
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_PiR_add_PiV : T_BT_3_3_PiR_add_PiV_stmt := by
  show mEq (mAdd PiR PiV) I4
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_PiR_mul_PiV : T_BT_3_3_PiR_mul_PiV_stmt := by
  show mEq (mMul PiR PiV) (mZero 4)
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_pV_rho_circ : T_BT_3_3_pV_rho_circ_stmt := by
  show gEq (pV rho_circ) gQuarter
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_pV_PiR : T_BT_3_3_pV_PiR_stmt := by
  show gEq (pV (mScale gThird PiR)) gZero
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_3_pV_PiV : T_BT_3_3_pV_PiV_stmt := by
  show gEq (pV PiV) gOne
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_4_offdiag_witness : T_BT_3_4_offdiag_witness_stmt := by
  show ¬ mEq (comm4 (P 0 1) (P 0 2)) (mZero 4)
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_4_offdiag_count : T_BT_3_4_offdiag_count_stmt := by
  show pairDim = diagDim + 12
  decide

set_option maxHeartbeats 4000000 in
theorem T_BT_3_4_pV_strict : T_BT_3_4_pV_strict_stmt := by
  show qLt qZero (gRe (pV rho_circ)) ∧ qLt (gRe (pV rho_circ)) qOne
  decide


/-! ### The order-four expansion and the share-level laws -/

/-! ### Decidable equality on the share line -/

/-- The share line has decidable equality: compare numerator and denominator; the
positivity proof is a proposition.  This is what lets the entry lemmas of the closed
matrices be stated as equalities and therefore be used as rewrites. -/
instance bt3_decEqRatV3 : DecidableEq RatV3 := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (by
      obtain ⟨h1, h2⟩ := h
      cases a with
      | mk n1 d1 p1 =>
        cases b with
        | mk n2 d2 p2 =>
          simp only at h1 h2
          subst h1
          subst h2
          rfl)
  else
    isFalse (by
      intro he
      exact h ⟨congrArg RatV3.num he, congrArg RatV3.den he⟩)

/-- The index list of the order-four fold, in the form the kernel reduces. -/
theorem bt3_finRange4 : List.finRange 4 = [0, 1, 2, 3] := by decide

/-- The bit swap of the two-qubit index. -/
def bt3_sw (i : Fin 4) : Fin 4 := ⟨2 * (i.val % 2) + i.val / 2, by omega⟩

theorem bt3_sw_0 : bt3_sw 0 = 0 := by decide
theorem bt3_sw_1 : bt3_sw 1 = 2 := by decide
theorem bt3_sw_2 : bt3_sw 2 = 1 := by decide
theorem bt3_sw_3 : bt3_sw 3 = 3 := by decide
theorem bt3_sw_invol : ∀ i : Fin 4, bt3_sw (bt3_sw i) = i := by decide

/-- The entry of an order-four product, written out. -/
theorem bt3_mMul_expand (A B : Mat4) (i j : Fin 4) :
    mMul A B i j =
      gAdd (gMul (A i 0) (B 0 j))
        (gAdd (gMul (A i 1) (B 1 j))
          (gAdd (gMul (A i 2) (B 2 j))
            (gAdd (gMul (A i 3) (B 3 j)) gZero))) := by
  simp only [mMul, bt3_finRange4, List.foldr]

theorem bt3_Smat_0_0 : S_mat 0 0 = gOne := by decide
theorem bt3_Smat_0_1 : S_mat 0 1 = gZero := by decide
theorem bt3_Smat_0_2 : S_mat 0 2 = gZero := by decide
theorem bt3_Smat_0_3 : S_mat 0 3 = gZero := by decide
theorem bt3_Smat_1_0 : S_mat 1 0 = gZero := by decide
theorem bt3_Smat_1_1 : S_mat 1 1 = gZero := by decide
theorem bt3_Smat_1_2 : S_mat 1 2 = gOne := by decide
theorem bt3_Smat_1_3 : S_mat 1 3 = gZero := by decide
theorem bt3_Smat_2_0 : S_mat 2 0 = gZero := by decide
theorem bt3_Smat_2_1 : S_mat 2 1 = gOne := by decide
theorem bt3_Smat_2_2 : S_mat 2 2 = gZero := by decide
theorem bt3_Smat_2_3 : S_mat 2 3 = gZero := by decide
theorem bt3_Smat_3_0 : S_mat 3 0 = gZero := by decide
theorem bt3_Smat_3_1 : S_mat 3 1 = gZero := by decide
theorem bt3_Smat_3_2 : S_mat 3 2 = gZero := by decide
theorem bt3_Smat_3_3 : S_mat 3 3 = gOne := by decide

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem bt3_mMul_Smat_left_0 (X : Mat4) (j : Fin 4) :
    gEq (mMul S_mat X 0 j) (X (bt3_sw 0) j) := by
  rw [bt3_sw_0]
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_0_0, bt3_Smat_0_1, bt3_Smat_0_2, bt3_Smat_0_3]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)



/-! ### The share-level laws of the Gaussian ring -/

theorem bt3_gEq_refl (z : GaussianRat) : gEq z z :=
  ⟨bt2n_qEq_refl z.1, bt2n_qEq_refl z.2⟩

theorem bt3_gEq_symm {z w : GaussianRat} (h : gEq z w) : gEq w z :=
  ⟨bt2n_qEq_symm _ _ h.1, bt2n_qEq_symm _ _ h.2⟩

theorem bt3_gEq_trans {u v w : GaussianRat} (h1 : gEq u v) (h2 : gEq v w) : gEq u w :=
  ⟨bt2_qEq_trans h1.1 h2.1, bt2_qEq_trans h1.2 h2.2⟩

theorem bt3_qMul_congr2 {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qMul a b) (qMul a' b') :=
  bt2_qEq_trans (bt2n_qMul_congr_left a a' b h1) (bt2_qMul_congr_right (a := a') h2)

theorem bt3_gAdd_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gAdd a b) (gAdd a' b') :=
  ⟨bt2_qEq_trans (bt2_qAdd_congr_left (a := a.1) (a' := a'.1) (b := b.1) h1.1)
     (bt2_qAdd_congr_right (a := a'.1) (b := b.1) (b' := b'.1) h2.1),
   bt2_qEq_trans (bt2_qAdd_congr_left (a := a.2) (a' := a'.2) (b := b.2) h1.2)
     (bt2_qAdd_congr_right (a := a'.2) (b := b.2) (b' := b'.2) h2.2)⟩

theorem bt3_gMul_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gMul a b) (gMul a' b') :=
  ⟨bt2_qEq_trans (bt2_qAdd_congr_left (a := qMul a.1 b.1) (a' := qMul a'.1 b'.1)
     (b := qNeg (qMul a.2 b.2)) (bt3_qMul_congr2 h1.1 h2.1))
     (bt2_qAdd_congr_right (a := qMul a'.1 b'.1) (b := qNeg (qMul a.2 b.2))
       (b' := qNeg (qMul a'.2 b'.2)) (bt2m_qNeg_congr (bt3_qMul_congr2 h1.2 h2.2))),
   bt2_qEq_trans (bt2_qAdd_congr_left (a := qMul a.1 b.2) (a' := qMul a'.1 b'.2)
     (b := qMul a.2 b.1) (bt3_qMul_congr2 h1.1 h2.2))
     (bt2_qAdd_congr_right (a := qMul a'.1 b'.2) (b := qMul a.2 b.1)
       (b' := qMul a'.2 b'.1) (bt3_qMul_congr2 h1.2 h2.1))⟩

set_option linter.unusedSimpArgs false in
theorem bt3_gAdd_zero_l (z : GaussianRat) : gEq (gAdd gZero z) z := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gAdd_zero_r (z : GaussianRat) : gEq (gAdd z gZero) z := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_zero_l (z : GaussianRat) : gEq (gMul gZero z) gZero := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_zero_r (z : GaussianRat) : gEq (gMul z gZero) gZero := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_one_l (z : GaussianRat) : gEq (gMul gOne z) z := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_one_r (z : GaussianRat) : gEq (gMul z gOne) z := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

theorem bt3_gAdd_comm_l (x y : GaussianRat) : gEq (gAdd x y) (gAdd y x) :=
  ⟨bt2_qAdd_comm x.1 y.1, bt2_qAdd_comm x.2 y.2⟩

theorem bt3_gAdd_assoc_l (x y z : GaussianRat) :
    gEq (gAdd (gAdd x y) z) (gAdd x (gAdd y z)) :=
  ⟨bt2_qAdd_assoc x.1 y.1 z.1, bt2_qAdd_assoc x.2 y.2 z.2⟩

/-! ### Multiplication by the swap matrix, entry by entry -/

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LS_0 (X : Mat4) (j : Fin 4) :
    gEq (mMul S_mat X 0 j) (X 0 j) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_0_0, bt3_Smat_0_1, bt3_Smat_0_2, bt3_Smat_0_3]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LS_1 (X : Mat4) (j : Fin 4) :
    gEq (mMul S_mat X 1 j) (X 2 j) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_1_0, bt3_Smat_1_1, bt3_Smat_1_2, bt3_Smat_1_3]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LS_2 (X : Mat4) (j : Fin 4) :
    gEq (mMul S_mat X 2 j) (X 1 j) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_2_0, bt3_Smat_2_1, bt3_Smat_2_2, bt3_Smat_2_3]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LS_3 (X : Mat4) (j : Fin 4) :
    gEq (mMul S_mat X 3 j) (X 3 j) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_3_0, bt3_Smat_3_1, bt3_Smat_3_2, bt3_Smat_3_3]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RS_0 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y S_mat i 0) (Y i 0) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_0_0, bt3_Smat_1_0, bt3_Smat_2_0, bt3_Smat_3_0]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RS_1 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y S_mat i 1) (Y i 2) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_0_1, bt3_Smat_1_1, bt3_Smat_2_1, bt3_Smat_3_1]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RS_2 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y S_mat i 2) (Y i 1) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_0_2, bt3_Smat_1_2, bt3_Smat_2_2, bt3_Smat_3_2]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RS_3 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y S_mat i 3) (Y i 3) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Smat_0_3, bt3_Smat_1_3, bt3_Smat_2_3, bt3_Smat_3_3]
  refine ⟨?_, ?_⟩
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option maxHeartbeats 800000 in
theorem bt3_LS (X : Mat4) (i j : Fin 4) : gEq (mMul S_mat X i j) (X (bt3_sw i) j) :=
  Fin.cases (motive := fun i => gEq (mMul S_mat X i j) (X (bt3_sw i) j))
    (bt3_LS_0 X j)
    (fun i1 => Fin.cases
      (motive := fun i1 => gEq (mMul S_mat X i1.succ j) (X (bt3_sw i1.succ) j))
      (bt3_LS_1 X j)
      (fun i2 => Fin.cases
        (motive := fun i2 => gEq (mMul S_mat X i2.succ.succ j) (X (bt3_sw i2.succ.succ) j))
        (bt3_LS_2 X j)
        (fun i3 => Fin.cases
          (motive := fun i3 => gEq (mMul S_mat X i3.succ.succ.succ j) (X (bt3_sw i3.succ.succ.succ) j))
          (bt3_LS_3 X j) (fun i4 => Fin.elim0 i4) i3) i2) i1) i

theorem bt3_RS (Y : Mat4) (i j : Fin 4) : gEq (mMul Y S_mat i j) (Y i (bt3_sw j)) :=
  Fin.cases (motive := fun j => gEq (mMul Y S_mat i j) (Y i (bt3_sw j)))
    (bt3_RS_0 Y i)
    (fun j1 => Fin.cases
      (motive := fun j1 => gEq (mMul Y S_mat i j1.succ) (Y i (bt3_sw j1.succ)))
      (bt3_RS_1 Y i)
      (fun j2 => Fin.cases
        (motive := fun j2 => gEq (mMul Y S_mat i j2.succ.succ) (Y i (bt3_sw (j2.succ.succ))))
        (bt3_RS_2 Y i)
        (fun j3 => Fin.cases
          (motive := fun j3 => gEq (mMul Y S_mat i j3.succ.succ.succ) (Y i (bt3_sw j3.succ.succ.succ)))
          (bt3_RS_3 Y i) (fun j4 => Fin.elim0 j4) j3) j2) j1) j

theorem bt3_Sop_apply (X : Mat4) (i j : Fin 4) :
    gEq (S_op X i j) (X (bt3_sw i) (bt3_sw j)) := by
  refine bt3_gEq_trans (bt3_RS (mMul S_mat X) i j) ?_
  exact bt3_LS X i (bt3_sw j)

theorem T_BT_3_3_Sop_invol : T_BT_3_3_Sop_invol_stmt := by
  intro X i j
  refine bt3_gEq_trans (bt3_Sop_apply (S_op X) i j) ?_
  refine bt3_gEq_trans (bt3_Sop_apply X (bt3_sw i) (bt3_sw j)) ?_
  rw [bt3_sw_invol, bt3_sw_invol]
  exact bt3_gEq_refl (X i j)


/-! ### The Kronecker square of sigma 2, entry by entry -/

theorem bt3_Q_0_0 : qTwist4 0 0 = gZero := by decide
theorem bt3_Q_0_1 : qTwist4 0 1 = gZero := by decide
theorem bt3_Q_0_2 : qTwist4 0 2 = gZero := by decide
theorem bt3_Q_0_3 : qTwist4 0 3 = gNeg gOne := by decide
theorem bt3_Q_1_0 : qTwist4 1 0 = gZero := by decide
theorem bt3_Q_1_1 : qTwist4 1 1 = gZero := by decide
theorem bt3_Q_1_2 : qTwist4 1 2 = gOne := by decide
theorem bt3_Q_1_3 : qTwist4 1 3 = gZero := by decide
theorem bt3_Q_2_0 : qTwist4 2 0 = gZero := by decide
theorem bt3_Q_2_1 : qTwist4 2 1 = gOne := by decide
theorem bt3_Q_2_2 : qTwist4 2 2 = gZero := by decide
theorem bt3_Q_2_3 : qTwist4 2 3 = gZero := by decide
theorem bt3_Q_3_0 : qTwist4 3 0 = gNeg gOne := by decide
theorem bt3_Q_3_1 : qTwist4 3 1 = gZero := by decide
theorem bt3_Q_3_2 : qTwist4 3 2 = gZero := by decide
theorem bt3_Q_3_3 : qTwist4 3 3 = gZero := by decide


/-! ### Diagonal matrices: the product picks the diagonal entry -/

set_option linter.unusedSimpArgs false in
theorem bt3_gNeg_zero : gEq (gNeg gZero) gZero := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gSub_self (z : GaussianRat) : gEq (gSub z z) gZero := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gSub_zero : gEq (gSub gZero gZero) gZero := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_comm_l (x y : GaussianRat) : gEq (gMul x y) (gMul y x) := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)


set_option linter.unusedSimpArgs false in
theorem bt3_diagmul_0 (A B : Mat4) (hA : IsDiag4 A) (j : Fin 4) :
    gEq (mMul A B 0 j) (gMul (A 0 0) (B 0 j)) := by
  rw [bt3_mMul_expand]
  have hk1 : gEq (gMul (A 0 1) (B 1 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 0 1 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk2 : gEq (gMul (A 0 2) (B 2 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 0 2 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk3 : gEq (gMul (A 0 3) (B 3 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 0 3 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hL := (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 0 0) (B 0 j))) (bt3_gAdd_congr hk1 (bt3_gAdd_congr hk2 (bt3_gAdd_congr hk3 (bt3_gEq_refl gZero)))))
  refine bt3_gEq_trans hL ?_
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_diagmul_1 (A B : Mat4) (hA : IsDiag4 A) (j : Fin 4) :
    gEq (mMul A B 1 j) (gMul (A 1 1) (B 1 j)) := by
  rw [bt3_mMul_expand]
  have hk0 : gEq (gMul (A 1 0) (B 0 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 1 0 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk2 : gEq (gMul (A 1 2) (B 2 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 1 2 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk3 : gEq (gMul (A 1 3) (B 3 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 1 3 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hL := (bt3_gAdd_congr hk0 (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 1 1) (B 1 j))) (bt3_gAdd_congr hk2 (bt3_gAdd_congr hk3 (bt3_gEq_refl gZero)))))
  refine bt3_gEq_trans hL ?_
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_diagmul_2 (A B : Mat4) (hA : IsDiag4 A) (j : Fin 4) :
    gEq (mMul A B 2 j) (gMul (A 2 2) (B 2 j)) := by
  rw [bt3_mMul_expand]
  have hk0 : gEq (gMul (A 2 0) (B 0 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 2 0 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk1 : gEq (gMul (A 2 1) (B 1 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 2 1 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk3 : gEq (gMul (A 2 3) (B 3 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 2 3 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hL := (bt3_gAdd_congr hk0 (bt3_gAdd_congr hk1 (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 2 2) (B 2 j))) (bt3_gAdd_congr hk3 (bt3_gEq_refl gZero)))))
  refine bt3_gEq_trans hL ?_
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_diagmul_3 (A B : Mat4) (hA : IsDiag4 A) (j : Fin 4) :
    gEq (mMul A B 3 j) (gMul (A 3 3) (B 3 j)) := by
  rw [bt3_mMul_expand]
  have hk0 : gEq (gMul (A 3 0) (B 0 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 3 0 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk1 : gEq (gMul (A 3 1) (B 1 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 3 1 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hk2 : gEq (gMul (A 3 2) (B 2 j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (hA 3 2 (by decide)) (bt3_gEq_refl _))
      (bt3_gMul_zero_l _)
  have hL := (bt3_gAdd_congr hk0 (bt3_gAdd_congr hk1 (bt3_gAdd_congr hk2 (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 3 3) (B 3 j))) (bt3_gEq_refl gZero)))))
  refine bt3_gEq_trans hL ?_
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)


set_option linter.unusedSimpArgs false in
theorem bt3_gNeg_congr {z w : GaussianRat} (h : gEq z w) : gEq (gNeg z) (gNeg w) := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, gEq] <;> try omega)

theorem bt3_diagmul (A B : Mat4) (hA : IsDiag4 A) (i j : Fin 4) :
    gEq (mMul A B i j) (gMul (A i i) (B i j)) :=
  Fin.cases (motive := fun i => gEq (mMul A B i j) (gMul (A i i) (B i j)))
    (bt3_diagmul_0 A B hA j)
    (fun i1 => Fin.cases
      (motive := fun i1 => gEq (mMul A B i1.succ j) (gMul (A i1.succ i1.succ) (B i1.succ j)))
      (bt3_diagmul_1 A B hA j)
      (fun i2 => Fin.cases
        (motive := fun i2 => gEq (mMul A B i2.succ.succ j) (gMul (A i2.succ.succ i2.succ.succ) (B i2.succ.succ j)))
        (bt3_diagmul_2 A B hA j)
        (fun i3 => Fin.cases
          (motive := fun i3 => gEq (mMul A B i3.succ.succ.succ j) (gMul (A i3.succ.succ.succ i3.succ.succ.succ) (B i3.succ.succ.succ j)))
          (bt3_diagmul_3 A B hA j) (fun i4 => Fin.elim0 i4) i3) i2) i1) i

theorem T_BT_3_4_classical_comm : T_BT_3_4_classical_comm_stmt := by
  intro A B hA hB i j
  have h1 := bt3_diagmul A B hA i j
  have h2 := bt3_diagmul B A hB i j
  show gEq (gAdd (mMul A B i j) (gNeg (mMul B A i j))) gZero
  by_cases hij : i = j
  · rcases hij with rfl
    refine bt3_gEq_trans (bt3_gAdd_congr h1
      (bt3_gNeg_congr (bt3_gEq_trans h2 (bt3_gMul_comm_l (B i i) (A i i))))) ?_
    exact bt3_gSub_self (gMul (A i i) (B i i))
  · have hz1 : gEq (gMul (A i i) (B i j)) gZero :=
      bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB i j hij)) (bt3_gMul_zero_r _)
    have hz2 : gEq (gMul (B i i) (A i j)) gZero :=
      bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hA i j hij)) (bt3_gMul_zero_r _)
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_trans h1 hz1)
      (bt3_gNeg_congr (bt3_gEq_trans h2 hz2))) ?_
    exact bt3_gSub_zero


/-! ### The matrix units and the no-retraction argument -/

def bt3_E (a b : Fin 4) : Mat4 := fun i j => if i = a ∧ j = b then gOne else gZero

abbrev bt3_E01 : Mat4 := bt3_E 0 1
abbrev bt3_E10 : Mat4 := bt3_E 1 0
abbrev bt3_E00 : Mat4 := bt3_E 0 0
abbrev bt3_E11 : Mat4 := bt3_E 1 1

theorem bt3_mEq_refl (A : Mat4) : mEq A A := fun _ _ => bt3_gEq_refl _

theorem bt3_mEq_symm {A B : Mat4} (h : mEq A B) : mEq B A := fun i j => bt3_gEq_symm (h i j)

theorem bt3_mEq_trans {A B C : Mat4} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

set_option linter.unusedSimpArgs false in
theorem bt3_gSub_eq_of_zero (x y : GaussianRat) (h : gEq (gAdd x (gNeg y)) gZero) :
    gEq x y := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] at h ⊢ <;> try omega)

set_option maxHeartbeats 2000000 in
theorem bt3_sq_E (A B : Mat4) (hA : IsDiag4 A) (hB : IsDiag4 B) :
    mEq (mMul A B) (mMul B A) := by
  have h := T_BT_3_4_classical_comm A B hA hB
  intro i j
  exact bt3_gSub_eq_of_zero (mMul A B i j) (mMul B A i j) (h i j)

theorem T_BT_3_4_scalar_ceiling : T_BT_3_4_scalar_ceiling_stmt := by
  rintro ⟨r, hdiag, hfix, hmul⟩
  have hE1 : mEq (mMul bt3_E01 bt3_E10) bt3_E00 := by decide
  have hE2 : mEq (mMul bt3_E10 bt3_E01) bt3_E11 := by decide
  have hd1 : IsDiag4 (mMul bt3_E01 bt3_E10) := by decide
  have hd2 : IsDiag4 (mMul bt3_E10 bt3_E01) := by decide
  have hd00 : IsDiag4 bt3_E00 := by decide
  have hd11 : IsDiag4 bt3_E11 := by decide
  have hne : ¬ mEq bt3_E00 bt3_E11 := by decide
  have f1 : mEq (r (mMul bt3_E01 bt3_E10)) (mMul bt3_E01 bt3_E10) := hfix _ hd1
  have f2 : mEq (r (mMul bt3_E10 bt3_E01)) (mMul bt3_E10 bt3_E01) := hfix _ hd2
  have c1 : mEq bt3_E00 (mMul (r bt3_E01) (r bt3_E10)) :=
    bt3_mEq_trans (bt3_mEq_symm hE1) (bt3_mEq_trans (bt3_mEq_symm f1) (hmul _ _))
  have c2 : mEq (mMul (r bt3_E10) (r bt3_E01)) bt3_E11 :=
    bt3_mEq_trans (bt3_mEq_symm (hmul _ _)) (bt3_mEq_trans f2 hE2)
  have hcom : mEq (mMul (r bt3_E01) (r bt3_E10)) (mMul (r bt3_E10) (r bt3_E01)) :=
    bt3_sq_E (r bt3_E01) (r bt3_E10) (hdiag _) (hdiag _)
  exact hne (bt3_mEq_trans c1 (bt3_mEq_trans hcom c2))


/-! ### Multiplication by the twist, entry by entry -/

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LQ_0 (X : Mat4) (j : Fin 4) :
    gEq (mMul qTwist4 X 0 j) (gMul (gNeg gOne) (X 3 j)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_0_0, bt3_Q_0_1, bt3_Q_0_2, bt3_Q_0_3]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LQ_1 (X : Mat4) (j : Fin 4) :
    gEq (mMul qTwist4 X 1 j) (gMul (gOne) (X 2 j)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_1_0, bt3_Q_1_1, bt3_Q_1_2, bt3_Q_1_3]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LQ_2 (X : Mat4) (j : Fin 4) :
    gEq (mMul qTwist4 X 2 j) (gMul (gOne) (X 1 j)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_2_0, bt3_Q_2_1, bt3_Q_2_2, bt3_Q_2_3]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_LQ_3 (X : Mat4) (j : Fin 4) :
    gEq (mMul qTwist4 X 3 j) (gMul (gNeg gOne) (X 0 j)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_3_0, bt3_Q_3_1, bt3_Q_3_2, bt3_Q_3_3]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RQ_0 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y qTwist4 i 0) (gMul (Y i 3) (gNeg gOne)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_0_0, bt3_Q_1_0, bt3_Q_2_0, bt3_Q_3_0]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RQ_1 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y qTwist4 i 1) (gMul (Y i 2) (gOne)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_0_1, bt3_Q_1_1, bt3_Q_2_1, bt3_Q_3_1]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RQ_2 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y qTwist4 i 2) (gMul (Y i 1) (gOne)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_0_2, bt3_Q_1_2, bt3_Q_2_2, bt3_Q_3_2]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem bt3_RQ_3 (Y : Mat4) (i : Fin 4) :
    gEq (mMul Y qTwist4 i 3) (gMul (Y i 0) (gNeg gOne)) := by
  rw [bt3_mMul_expand]
  simp only [bt3_Q_0_3, bt3_Q_1_3, bt3_Q_2_3, bt3_Q_3_3]
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)


def bt3_cm (i : Fin 4) : Fin 4 := ⟨3 - i.val, by omega⟩

def bt3_cst (i : Fin 4) : GaussianRat := if i.val = 0 ∨ i.val = 3 then gNeg gOne else gOne

theorem bt3_LQ (X : Mat4) (i j : Fin 4) :
    gEq (mMul qTwist4 X i j) (gMul (bt3_cst i) (X (bt3_cm i) j)) :=
  Fin.cases (motive := fun i => gEq (mMul qTwist4 X i j) (gMul (bt3_cst i) (X (bt3_cm i) j)))
    (bt3_LQ_0 X j)
    (fun i1 => Fin.cases
      (motive := fun i1 => gEq (mMul qTwist4 X i1.succ j) (gMul (bt3_cst i1.succ) (X (bt3_cm i1.succ) j)))
      (bt3_LQ_1 X j)
      (fun i2 => Fin.cases
        (motive := fun i2 => gEq (mMul qTwist4 X i2.succ.succ j) (gMul (bt3_cst i2.succ.succ) (X (bt3_cm i2.succ.succ) j)))
        (bt3_LQ_2 X j)
        (fun i3 => Fin.cases
          (motive := fun i3 => gEq (mMul qTwist4 X i3.succ.succ.succ j) (gMul (bt3_cst i3.succ.succ.succ) (X (bt3_cm i3.succ.succ.succ) j)))
          (bt3_LQ_3 X j) (fun i4 => Fin.elim0 i4) i3) i2) i1) i

theorem bt3_RQ (Y : Mat4) (i j : Fin 4) :
    gEq (mMul Y qTwist4 i j) (gMul (Y i (bt3_cm j)) (bt3_cst j)) :=
  Fin.cases (motive := fun j => gEq (mMul Y qTwist4 i j) (gMul (Y i (bt3_cm j)) (bt3_cst j)))
    (bt3_RQ_0 Y i)
    (fun j1 => Fin.cases
      (motive := fun j1 => gEq (mMul Y qTwist4 i j1.succ) (gMul (Y i (bt3_cm j1.succ)) (bt3_cst j1.succ)))
      (bt3_RQ_1 Y i)
      (fun j2 => Fin.cases
        (motive := fun j2 => gEq (mMul Y qTwist4 i j2.succ.succ) (gMul (Y i (bt3_cm j2.succ.succ)) (bt3_cst j2.succ.succ)))
        (bt3_RQ_2 Y i)
        (fun j3 => Fin.cases
          (motive := fun j3 => gEq (mMul Y qTwist4 i j3.succ.succ.succ) (gMul (Y i (bt3_cm j3.succ.succ.succ)) (bt3_cst j3.succ.succ.succ)))
          (bt3_RQ_3 Y i) (fun j4 => Fin.elim0 j4) j3) j2) j1) j

theorem bt3_Top_apply (X : Mat4) (i j : Fin 4) :
    gEq (T_op X i j) (gMul (gMul (bt3_cst i) (X (bt3_cm j) (bt3_cm i))) (bt3_cst j)) := by
  refine bt3_gEq_trans (bt3_RQ (mMul qTwist4 (mTranspose X)) i j) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_LQ (mTranspose X) i (bt3_cm j)) (bt3_gEq_refl _)) ?_
  exact bt3_gEq_refl _

/-! ### The Gaussian ring laws the twist, the twirl and the spans consume -/

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_neg_one_l (z : GaussianRat) : gEq (gMul (gNeg gOne) z) (gNeg z) := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

set_option linter.unusedSimpArgs false in
theorem bt3_gMul_neg_one_r (z : GaussianRat) : gEq (gMul z (gNeg gOne)) (gNeg z) := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega)

/-- Double negation on the Gaussian rationals. -/
theorem bt3_gNeg_neg_l (z : GaussianRat) : gEq (gNeg (gNeg z)) z :=
  ⟨bt2_qNeg_neg z.1, bt2_qNeg_neg z.2⟩

/-- The four-term reassociation of the share line. -/
theorem bt3_qAdd_quad (a b c d : RatV3) :
    qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) := by
  refine bt2_qEq_trans (bt2_qAdd_assoc a b (qAdd c d)) ?_
  refine bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qEq_symm (bt2_qAdd_assoc b c d))) ?_
  refine bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_congr_left (bt2_qAdd_comm b c))) ?_
  refine bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_assoc c b d)) ?_
  exact bt2_qEq_symm (bt2_qAdd_assoc a c (qAdd b d))

/-- The difference of two sums is the sum of the differences. -/
theorem bt3_qSub_quad (a b c d : RatV3) :
    qEq (qSub (qAdd a b) (qAdd c d)) (qAdd (qSub a c) (qSub b d)) := by
  show qEq (qAdd (qAdd a b) (qNeg (qAdd c d))) (qAdd (qAdd a (qNeg c)) (qAdd b (qNeg d)))
  refine bt2_qEq_trans (bt2_qAdd_congr_right (bt2m_qNeg_add c d)) ?_
  exact bt3_qAdd_quad a b (qNeg c) (qNeg d)

theorem bt3_qAdd_congr2 {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') :=
  bt2_qEq_trans (bt2_qAdd_congr_left h1) (bt2_qAdd_congr_right h2)

theorem bt3_qSub_congr2 {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by
  show qEq (qAdd a (qNeg b)) (qAdd a' (qNeg b'))
  exact bt3_qAdd_congr2 h1 (bt2m_qNeg_congr h2)

/-- Multiplication distributes over addition on the left. -/
theorem bt3_gMul_distrib_l (c z w : GaussianRat) :
    gEq (gMul c (gAdd z w)) (gAdd (gMul c z) (gMul c w)) :=
  ⟨bt2_qEq_trans (bt3_qSub_congr2 (bt2_qMul_distrib c.1 z.1 w.1) (bt2_qMul_distrib c.2 z.2 w.2))
     (bt3_qSub_quad _ _ _ _),
   bt2_qEq_trans (bt3_qAdd_congr2 (bt2_qMul_distrib c.1 z.2 w.2) (bt2_qMul_distrib c.2 z.1 w.1))
     (bt3_qAdd_quad _ _ _ _)⟩

/-- Multiplication distributes over addition on the right. -/
theorem bt3_gMul_distrib_r (c z w : GaussianRat) :
    gEq (gMul (gAdd z w) c) (gAdd (gMul z c) (gMul w c)) :=
  ⟨bt2_qEq_trans (bt3_qSub_congr2 (bt2m_qAdd_mul z.1 w.1 c.1) (bt2m_qAdd_mul z.2 w.2 c.2))
     (bt3_qSub_quad _ _ _ _),
   bt2_qEq_trans (bt3_qAdd_congr2 (bt2m_qAdd_mul z.1 w.1 c.2) (bt2m_qAdd_mul z.2 w.2 c.1))
     (bt3_qAdd_quad _ _ _ _)⟩

/-! ### The sign of the twist index -/

/-- The handedness map is an involution. -/
theorem bt3_cm_cm : ∀ i : Fin 4, bt3_cm (bt3_cm i) = i := by decide

theorem bt3_cst_0 : bt3_cst 0 = gNeg gOne := by decide
theorem bt3_cst_1 : bt3_cst 1 = gOne := by decide
theorem bt3_cst_2 : bt3_cst 2 = gOne := by decide
theorem bt3_cst_3 : bt3_cst 3 = gNeg gOne := by decide

/-- The sign of the twist is unchanged by the handedness map. -/
theorem bt3_cst_cm : ∀ i : Fin 4, bt3_cst (bt3_cm i) = bt3_cst i := by decide

/-- Every twist sign is plus or minus one. -/
theorem bt3_cst_sign : ∀ i : Fin 4, gEq (bt3_cst i) gOne ∨ gEq (bt3_cst i) (gNeg gOne) := by
  decide

/-- The sign of the twist is unchanged by the bit swap. -/
theorem bt3_cst_sw : ∀ i : Fin 4, bt3_cst (bt3_sw i) = bt3_cst i := by decide

/-- The handedness map and the bit swap commute. -/
theorem bt3_cm_sw : ∀ i : Fin 4, bt3_cm (bt3_sw i) = bt3_sw (bt3_cm i) := by decide

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
/-- The sign sandwich: two plus-or-minus-one factors in front of and behind a
share cancel.  This is the whole scalar content of the twist involution: no
six-factor reassociation is involved, only the four concrete sign cases that
`split` separates on the two `if` tests of `bt3_cst`. -/
theorem bt3_sign_sandwich (i j : Fin 4) (z : GaussianRat) :
    gEq (gMul (gMul (bt3_cst i) (gMul (gMul (bt3_cst j) z) (bt3_cst i))) (bt3_cst j)) z := by
  simp only [bt3_cst]
  split <;> split <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> simp)

set_option maxHeartbeats 400000 in
/-- The twist conjugation is an involution. -/
theorem T_BT_3_3_Top_invol : T_BT_3_3_Top_invol_stmt := by
  intro X i j
  refine bt3_gEq_trans (bt3_Top_apply (T_op X) i j) ?_
  refine bt3_gEq_trans (bt3_gMul_congr
    (bt3_gMul_congr (bt3_gEq_refl (bt3_cst i)) (bt3_Top_apply X (bt3_cm j) (bt3_cm i)))
    (bt3_gEq_refl (bt3_cst j))) ?_
  rw [bt3_cm_cm, bt3_cm_cm, bt3_cst_cm, bt3_cst_cm]
  exact bt3_sign_sandwich i j (X i j)

set_option maxHeartbeats 400000 in
/-- The swap and the twist commute. -/
theorem T_BT_3_3_Sop_Top_comm : T_BT_3_3_Sop_Top_comm_stmt := by
  intro X i j
  have e1 : gEq (S_op (T_op X) i j)
      (gMul (gMul (bt3_cst (bt3_sw i)) (X (bt3_cm (bt3_sw j)) (bt3_cm (bt3_sw i))))
        (bt3_cst (bt3_sw j))) :=
    bt3_gEq_trans (bt3_Sop_apply (T_op X) i j) (bt3_Top_apply X (bt3_sw i) (bt3_sw j))
  have e2 : gEq (T_op (S_op X) i j)
      (gMul (gMul (bt3_cst i) (X (bt3_sw (bt3_cm j)) (bt3_sw (bt3_cm i)))) (bt3_cst j)) :=
    bt3_gEq_trans (bt3_Top_apply (S_op X) i j)
      (bt3_gMul_congr
        (bt3_gMul_congr (bt3_gEq_refl (bt3_cst i)) (bt3_Sop_apply X (bt3_cm j) (bt3_cm i)))
        (bt3_gEq_refl (bt3_cst j)))
  refine bt3_gEq_trans e1 (bt3_gEq_trans ?_ (bt3_gEq_symm e2))
  rw [bt3_cst_sw, bt3_cst_sw, bt3_cm_sw, bt3_cm_sw]
  exact bt3_gEq_refl _

/-- Multiplication distributes over a difference on the left. -/
theorem bt3_qMul_sub_l (a b c : RatV3) :
    qEq (qMul (qSub a b) c) (qSub (qMul a c) (qMul b c)) :=
  bt2_qEq_trans (bt2m_qAdd_mul a (qNeg b) c) (bt2_qAdd_congr_right (bt2m_qMul_neg_left b c))

/-- Multiplication distributes over a difference on the right. -/
theorem bt3_qMul_sub_r (a b c : RatV3) :
    qEq (qMul a (qSub b c)) (qSub (qMul a b) (qMul a c)) :=
  bt2_qEq_trans (bt2_qMul_distrib a b (qNeg c)) (bt2_qAdd_congr_right (bt2m_qMul_neg_right a c))

/-- (a - b) - (c + d) = (a - c) - (d + b) on the share line. -/
theorem bt3_qSub_swap4 (a b c d : RatV3) :
    qEq (qSub (qSub a b) (qAdd c d)) (qSub (qSub a c) (qAdd d b)) := by
  refine bt2_qEq_trans (bt2_qAdd_congr_right (bt2m_qNeg_add c d)) ?_
  refine bt2_qEq_trans (bt3_qAdd_quad a (qNeg b) (qNeg c) (qNeg d)) ?_
  exact bt2_qAdd_congr_right (bt2_qEq_trans (bt2_qAdd_comm (qNeg b) (qNeg d))
    (bt2_qEq_symm (bt2m_qNeg_add d b)))

/-- (a - d) + (b + c) = (a + b) + (c - d) on the share line. -/
theorem bt3_qAdd_swap4 (a b c d : RatV3) :
    qEq (qAdd (qSub a d) (qAdd b c)) (qAdd (qAdd a b) (qSub c d)) := by
  refine bt2_qEq_trans (bt3_qAdd_quad a (qNeg d) b c) ?_
  exact bt2_qAdd_congr_right (bt2_qAdd_comm (qNeg d) c)

/-- Multiplication of the Gaussian rationals is ASSOCIATIVE.  This is the lemma the
twist, the twirl and the span statements all need: without it the reorganisation of
literal scalars around a share cannot be expressed at all, and the `simp` route that
unfolds everything times out in the A/C normaliser (`Lean.Meta.acLt`) as soon as a
product has three factors.  Sixteen lines of component chains, no associativity of
`gMul` was proved before this one. -/
theorem bt3_gMul_assoc_l (x y z : GaussianRat) :
    gEq (gMul (gMul x y) z) (gMul x (gMul y z)) := by
  refine ⟨?_, ?_⟩
  · refine bt2_qEq_trans (bt3_qSub_congr2
      (bt3_qMul_sub_l (qMul x.1 y.1) (qMul x.2 y.2) z.1)
      (bt2m_qAdd_mul (qMul x.1 y.2) (qMul x.2 y.1) z.2)) ?_
    refine bt2_qEq_trans (bt3_qSub_congr2
      (bt3_qSub_congr2 (bt2_qMul_assoc x.1 y.1 z.1) (bt2_qMul_assoc x.2 y.2 z.1))
      (bt3_qAdd_congr2 (bt2_qMul_assoc x.1 y.2 z.2) (bt2_qMul_assoc x.2 y.1 z.2))) ?_
    refine bt2_qEq_trans (bt3_qSub_swap4 (qMul x.1 (qMul y.1 z.1)) (qMul x.2 (qMul y.2 z.1))
      (qMul x.1 (qMul y.2 z.2)) (qMul x.2 (qMul y.1 z.2))) ?_
    exact bt3_qSub_congr2
      (bt2_qEq_symm (bt3_qMul_sub_r x.1 (qMul y.1 z.1) (qMul y.2 z.2)))
      (bt2_qEq_symm (bt2_qMul_distrib x.2 (qMul y.1 z.2) (qMul y.2 z.1)))
  · refine bt2_qEq_trans (bt3_qAdd_congr2
      (bt3_qMul_sub_l (qMul x.1 y.1) (qMul x.2 y.2) z.2)
      (bt2m_qAdd_mul (qMul x.1 y.2) (qMul x.2 y.1) z.1)) ?_
    refine bt2_qEq_trans (bt3_qAdd_congr2
      (bt3_qSub_congr2 (bt2_qMul_assoc x.1 y.1 z.2) (bt2_qMul_assoc x.2 y.2 z.2))
      (bt3_qAdd_congr2 (bt2_qMul_assoc x.1 y.2 z.1) (bt2_qMul_assoc x.2 y.1 z.1))) ?_
    refine bt2_qEq_trans (bt3_qAdd_swap4 (qMul x.1 (qMul y.1 z.2)) (qMul x.1 (qMul y.2 z.1))
      (qMul x.2 (qMul y.1 z.1)) (qMul x.2 (qMul y.2 z.2))) ?_
    exact bt3_qAdd_congr2
      (bt2_qEq_symm (bt2_qMul_distrib x.1 (qMul y.1 z.2) (qMul y.2 z.1)))
      (bt2_qEq_symm (bt3_qMul_sub_r x.2 (qMul y.1 z.1) (qMul y.2 z.2)))

/-- Sixteenth times four is the quarter. -/
theorem bt3_gMul_sixteenth_four : gEq (gMul gSixteenth (gOfRat qFour)) gQuarter := by
  decide

/-- The constant reconciliation every twirl leaf needs: (1/16) * (4 * x) = x * (1/4).
With `bt3_gMul_assoc_l` this is three steps, and it is exactly the shape that made
the fully unfolded `simp` route time out. -/
theorem bt3_gMul_sixteenth_four_mul (x : GaussianRat) :
    gEq (gMul gSixteenth (gMul (gOfRat qFour) x)) (gMul x gQuarter) :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l gSixteenth (gOfRat qFour) x))
    (bt3_gEq_trans (bt3_gMul_congr bt3_gMul_sixteenth_four (bt3_gEq_refl x))
      (bt3_gMul_comm_l gQuarter x))

set_option linter.unusedSimpArgs false in
/-- A scalar passes through a finite sum of matrices. -/
theorem bt3_mScale_mSum (c : GaussianRat) (L : List Mat4) :
    mEq (mScale c (mSum 4 L)) (mSum 4 (L.map (mScale c))) := by
  induction L with
  | nil =>
    intro i j
    show gEq (gMul c gZero) gZero
    exact bt3_gMul_zero_r c
  | cons A L ih =>
    intro i j
    show gEq (gMul c (gAdd (A i j) (mSum 4 L i j)))
      (gAdd (gMul c (A i j)) (mSum 4 (L.map (mScale c)) i j))
    exact bt3_gEq_trans (bt3_gMul_distrib_l c (A i j) (mSum 4 L i j))
      (bt3_gAdd_congr (bt3_gEq_refl _) (ih i j))

/-! ### One survivor in a four-term sum -/

set_option maxHeartbeats 800000 in
/-- A four-term sum whose first summand is `x` and whose other three vanish is `x`. -/
theorem bt3_sel_0 (x u v w : GaussianRat) (hu : gEq u gZero) (hv : gEq v gZero)
    (hw : gEq w gZero) :
    gEq (gAdd x (gAdd u (gAdd v (gAdd w gZero)))) x := by
  have h3 : gEq (gAdd u (gAdd v (gAdd w gZero))) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hu (bt3_gAdd_congr hv (bt3_gAdd_congr hw (bt3_gEq_refl _))))
      (bt3_gEq_trans
        (bt3_gAdd_congr (bt3_gEq_refl _)
          (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r gZero)))
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r gZero))
          (bt3_gAdd_zero_l gZero)))
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) h3) (bt3_gAdd_zero_r x)

set_option maxHeartbeats 800000 in
/-- The same with the survivor in the second position. -/
theorem bt3_sel_1 (u x v w : GaussianRat) (hu : gEq u gZero) (hv : gEq v gZero)
    (hw : gEq w gZero) :
    gEq (gAdd u (gAdd x (gAdd v (gAdd w gZero)))) x := by
  have h2 : gEq (gAdd x (gAdd v (gAdd w gZero))) x :=
    bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gEq_trans (bt3_gAdd_congr hv (bt3_gAdd_congr hw (bt3_gEq_refl _)))
          (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r gZero))
            (bt3_gAdd_zero_l gZero))))
      (bt3_gAdd_zero_r x)
  exact bt3_gEq_trans (bt3_gAdd_congr hu h2) (bt3_gAdd_zero_l x)

set_option maxHeartbeats 800000 in
/-- The same with the survivor in the third position. -/
theorem bt3_sel_2 (u v x w : GaussianRat) (hu : gEq u gZero) (hv : gEq v gZero)
    (hw : gEq w gZero) :
    gEq (gAdd u (gAdd v (gAdd x (gAdd w gZero)))) x := by
  have hz : gEq (gAdd w gZero) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hw (bt3_gEq_refl _)) (bt3_gAdd_zero_l gZero)
  have h1 : gEq (gAdd x (gAdd w gZero)) x :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) hz) (bt3_gAdd_zero_r x)
  have h2 : gEq (gAdd v (gAdd x (gAdd w gZero))) x :=
    bt3_gEq_trans (bt3_gAdd_congr hv h1) (bt3_gAdd_zero_l x)
  exact bt3_gEq_trans (bt3_gAdd_congr hu h2) (bt3_gAdd_zero_l x)

set_option maxHeartbeats 800000 in
/-- The same with the survivor in the fourth position. -/
theorem bt3_sel_3 (u v w x : GaussianRat) (hu : gEq u gZero) (hv : gEq v gZero)
    (hw : gEq w gZero) :
    gEq (gAdd u (gAdd v (gAdd w (gAdd x gZero)))) x := by
  have h1 : gEq (gAdd x gZero) x := bt3_gAdd_zero_r x
  have h2 : gEq (gAdd w (gAdd x gZero)) x :=
    bt3_gEq_trans (bt3_gAdd_congr hw h1) (bt3_gAdd_zero_l x)
  have h3 : gEq (gAdd v (gAdd w (gAdd x gZero))) x :=
    bt3_gEq_trans (bt3_gAdd_congr hv h2) (bt3_gAdd_zero_l x)
  exact bt3_gEq_trans (bt3_gAdd_congr hu h3) (bt3_gAdd_zero_l x)



/-! ### The row device: one nonzero entry per row collapses a product -/

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_row_0 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (A i 0) c) (hz : ∀ k, k ≠ 0 → gEq (A i k) gZero) :
    gEq (mMul A B i j) (gMul c (B 0 j)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_0 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (hz 1 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 2 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 3 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)))
    (bt3_gMul_congr h0 (bt3_gEq_refl _))

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_row_1 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (A i 1) c) (hz : ∀ k, k ≠ 1 → gEq (A i k) gZero) :
    gEq (mMul A B i j) (gMul c (B 1 j)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_1 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (hz 0 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 2 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 3 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)))
    (bt3_gMul_congr h0 (bt3_gEq_refl _))

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_row_2 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (A i 2) c) (hz : ∀ k, k ≠ 2 → gEq (A i k) gZero) :
    gEq (mMul A B i j) (gMul c (B 2 j)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_2 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (hz 0 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 1 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 3 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)))
    (bt3_gMul_congr h0 (bt3_gEq_refl _))

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_row_3 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (A i 3) c) (hz : ∀ k, k ≠ 3 → gEq (A i k) gZero) :
    gEq (mMul A B i j) (gMul c (B 3 j)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_3 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (hz 0 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 1 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)) (bt3_gEq_trans (bt3_gMul_congr (hz 2 (by decide)) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)))
    (bt3_gMul_congr h0 (bt3_gEq_refl _))


/-! ### The column device -/

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_col_0 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (B 0 j) c) (hz : ∀ l, l ≠ 0 → gEq (B l j) gZero) :
    gEq (mMul A B i j) (gMul (A i 0) c) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_0 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 1 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 2 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 3 (by decide))) (bt3_gMul_zero_r _)))
    (bt3_gMul_congr (bt3_gEq_refl _) h0)

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_col_1 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (B 1 j) c) (hz : ∀ l, l ≠ 1 → gEq (B l j) gZero) :
    gEq (mMul A B i j) (gMul (A i 1) c) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_1 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 0 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 2 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 3 (by decide))) (bt3_gMul_zero_r _)))
    (bt3_gMul_congr (bt3_gEq_refl _) h0)

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_col_2 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (B 2 j) c) (hz : ∀ l, l ≠ 2 → gEq (B l j) gZero) :
    gEq (mMul A B i j) (gMul (A i 2) c) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_2 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 0 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 1 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 3 (by decide))) (bt3_gMul_zero_r _)))
    (bt3_gMul_congr (bt3_gEq_refl _) h0)

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_col_3 (A B : Mat4) (i j : Fin 4) (c : GaussianRat)
    (h0 : gEq (B 3 j) c) (hz : ∀ l, l ≠ 3 → gEq (B l j) gZero) :
    gEq (mMul A B i j) (gMul (A i 3) c) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (bt3_sel_3 (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j)) (gMul (A i 2) (B 2 j)) (gMul (A i 3) (B 3 j)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 0 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 1 (by decide))) (bt3_gMul_zero_r _)) (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hz 2 (by decide))) (bt3_gMul_zero_r _)))
    (bt3_gMul_congr (bt3_gEq_refl _) h0)


/-! ### The devices at a symbolic position -/

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_row (A B : Mat4) (i j : Fin 4) (k0 : Fin 4) (c : GaussianRat)
    (h0 : gEq (A i k0) c) (hz : ∀ k, k ≠ k0 → gEq (A i k) gZero) :
    gEq (mMul A B i j) (gMul c (B k0 j)) := by
  match k0 with
  | ⟨0, _⟩ => exact bt3_mMul_one_row_0 A B i j c h0 hz
  | ⟨1, _⟩ => exact bt3_mMul_one_row_1 A B i j c h0 hz
  | ⟨2, _⟩ => exact bt3_mMul_one_row_2 A B i j c h0 hz
  | ⟨3, _⟩ => exact bt3_mMul_one_row_3 A B i j c h0 hz

set_option maxHeartbeats 800000 in
theorem bt3_mMul_one_col (A B : Mat4) (i j : Fin 4) (l0 : Fin 4) (c : GaussianRat)
    (h0 : gEq (B l0 j) c) (hz : ∀ l, l ≠ l0 → gEq (B l j) gZero) :
    gEq (mMul A B i j) (gMul (A i l0) c) := by
  match l0 with
  | ⟨0, _⟩ => exact bt3_mMul_one_col_0 A B i j c h0 hz
  | ⟨1, _⟩ => exact bt3_mMul_one_col_1 A B i j c h0 hz
  | ⟨2, _⟩ => exact bt3_mMul_one_col_2 A B i j c h0 hz
  | ⟨3, _⟩ => exact bt3_mMul_one_col_3 A B i j c h0 hz
set_option linter.unusedSimpArgs false in
theorem bt3_qAdd_self (a : RatV3) : qEq (qAdd a a) (qMul qTwo a) :=
  bt2_qEq_trans
    (bt3_qAdd_congr2 (bt2n_qEq_symm _ _ (bt2m_v_one_mul a))
      (bt2n_qEq_symm _ _ (bt2m_v_one_mul a)))
    (bt2_qEq_trans
      (bt2n_qEq_symm _ _ (bt2m_qAdd_mul qOne qOne a))
      (bt3_qMul_congr2 (by decide : qEq (qAdd qOne qOne) qTwo) (bt2n_qEq_refl a)))

set_option linter.unusedSimpArgs false in
theorem bt3_gAdd_self (x : GaussianRat) : gEq (gAdd x x) (gMul (gOfRat qTwo) x) := by
  have h1 : qEq (qSub (qMul qTwo x.1) (qMul qZero x.2)) (qMul qTwo x.1) :=
    bt2_qEq_trans
      (bt2_qAdd_congr_right (a := qMul qTwo x.1)
        (bt2m_qNeg_congr (bt2m_qMul_zero_left x.2)))
      (bt2_qEq_trans
        (bt2_qAdd_congr_right (a := qMul qTwo x.1) (bt2n_qNeg_qZero))
        (bt2_qAdd_zero (qMul qTwo x.1)))
  have h2 : qEq (qAdd (qMul qTwo x.2) (qMul qZero x.1)) (qMul qTwo x.2) :=
    bt2_qEq_trans
      (bt2_qAdd_congr_right (a := qMul qTwo x.2) (bt2m_qMul_zero_left x.1))
      (bt2_qAdd_zero (qMul qTwo x.2))
  refine ⟨?_, ?_⟩
  · exact bt2_qEq_trans (bt3_qAdd_self x.1) (bt2n_qEq_symm _ _ h1)
  · exact bt2_qEq_trans (bt3_qAdd_self x.2) (bt2n_qEq_symm _ _ h2)

/-- The right-nested sum of a list of Gaussian shares: bt3_gs [a, b, c] is
definitionally gAdd a (gAdd b (gAdd c gZero)), which is exactly the nesting the
twirl entry has, so every list computation below is one rfl away. -/
def bt3_gs (L : List GaussianRat) : GaussianRat := L.foldr gAdd gZero

set_option maxHeartbeats 800000 in
/-- A common scalar factors out of such a sum. -/
theorem bt3_gs_fac (c : GaussianRat) (L : List GaussianRat) :
    gEq (bt3_gs (L.map (fun z => gMul c z))) (gMul c (bt3_gs L)) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gMul_zero_r c)
  | cons z L ih =>
    show gEq (gAdd (gMul c z) (bt3_gs (L.map (fun z => gMul c z))))
      (gMul c (gAdd z (bt3_gs L)))
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih)
      (bt3_gEq_symm (bt3_gMul_distrib_l c z (bt3_gs L)))

set_option maxHeartbeats 800000 in
/-- The sum of a concatenated list is the sum of the two sums. -/
theorem bt3_gs_cat (L M : List GaussianRat) :
    gEq (bt3_gs (L ++ M)) (gAdd (bt3_gs L) (bt3_gs M)) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gAdd_zero_l (bt3_gs M))
  | cons z L ih =>
    show gEq (gAdd z (bt3_gs (L ++ M))) (gAdd (gAdd z (bt3_gs L)) (bt3_gs M))
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih)
      (bt3_gEq_symm (bt3_gAdd_assoc_l z (bt3_gs L) (bt3_gs M)))
end Qubiticks

