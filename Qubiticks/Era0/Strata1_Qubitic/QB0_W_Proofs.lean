import Qubiticks.Era0.Strata1_Qubitic.QB0_Twist_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Ext_Span

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 9: the obstruction of the boosts.

T.QB.0.3 asks that no combination of the two projectors be at once an involution and
traceless.  A combination a PiR + b PiV squares to a squared PiR plus b squared PiV,
because the two projectors are orthogonal idempotents; the square being the identity
then pins the squared real part at the two fixed points of the share square, and the
trace pins the squared imaginary part the same way.  A vanishing trace would force b
to be minus three times a, and squaring that would read one as nine.

The proof is entirely exact and entrywise; no test here is decided on a variable.
-/

namespace Qubiticks

namespace QB0


/-! ### Scalar and concrete kit -/

theorem qb0_mScale_zero (k : GaussianRat) : mEq (mScale k (mZero 4)) (mZero 4) :=
  fun _ _ => bt3_gMul_zero_r k

theorem qb0_mMul_scale_scale (u v : GaussianRat) (A B : Mat4) :
    mEq (mMul (mScale u A) (mScale v B)) (mScale (gMul u v) (mMul A B)) :=
  bt3_mEq_trans (qb0_mMul_scale_m_l u A (mScale v B))
    (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl u) (qb0_mMul_scale_m_r v A B))
      (bt3_mEq_symm (qb0_mScale_assoc u v (mMul A B))))

theorem qb0_PiR_sq : mEq (mMul PiR PiR) PiR := (mEqB_iff _ _).mp (by decide)
theorem qb0_PiV_sq : mEq (mMul PiV PiV) PiV := (mEqB_iff _ _).mp (by decide)
theorem qb0_PiV_PiR : mEq (mMul PiV PiR) (mZero 4) := (mEqB_iff _ _).mp (by decide)
theorem qb0_tr_I4 : gEq (tr4 I4) (gOfRat qFour) := by decide

theorem qb0_PiR_00 : gEq (PiR (0 : Fin 4) (0 : Fin 4)) gOne := by decide
theorem qb0_PiV_00 : gEq (PiV (0 : Fin 4) (0 : Fin 4)) gZero := by decide

theorem qb0_scale_zero_l (u v : GaussianRat) :
    mEq (mScale (gMul u v) (mMul PiR PiV)) (mZero 4) :=
  bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) T_BT_3_3_PiR_mul_PiV) (qb0_mScale_zero _)

theorem qb0_scale_zero_r (u v : GaussianRat) :
    mEq (mScale (gMul u v) (mMul PiV PiR)) (mZero 4) :=
  bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) qb0_PiV_PiR) (qb0_mScale_zero _)

/-! ### The square of a combination of the two projectors -/

theorem qb0_projComb_sq (a b : GaussianRat) :
    mEq (mMul (projComb a b) (projComb a b))
      (mAdd (mScale (gMul a a) PiR) (mAdd (mScale (gMul b b) PiV) (mZero 4))) := by
  have s1 : mEq (mMul (projComb a b) (projComb a b))
      (mAdd (mMul (mScale a PiR) (projComb a b)) (mMul (mScale b PiV) (projComb a b))) :=
    qb0_mMul_add_l (mScale a PiR) (mScale b PiV) (projComb a b)
  have s2 : mEq
      (mAdd (mMul (mScale a PiR) (projComb a b)) (mMul (mScale b PiV) (projComb a b)))
      (mAdd (mAdd (mMul (mScale a PiR) (mScale a PiR)) (mMul (mScale a PiR) (mScale b PiV)))
        (mAdd (mMul (mScale b PiV) (mScale a PiR)) (mMul (mScale b PiV) (mScale b PiV)))) :=
    qb0_mAdd_congr
      (qb0_mMul_add_r (mScale a PiR) (mScale a PiR) (mScale b PiV))
      (qb0_mMul_add_r (mScale b PiV) (mScale a PiR) (mScale b PiV))
  have s3 : mEq
      (mAdd (mAdd (mMul (mScale a PiR) (mScale a PiR)) (mMul (mScale a PiR) (mScale b PiV)))
        (mAdd (mMul (mScale b PiV) (mScale a PiR)) (mMul (mScale b PiV) (mScale b PiV))))
      (mAdd (mAdd (mScale (gMul a a) (mMul PiR PiR)) (mScale (gMul a b) (mMul PiR PiV)))
        (mAdd (mScale (gMul b a) (mMul PiV PiR)) (mScale (gMul b b) (mMul PiV PiV)))) :=
    qb0_mAdd_congr
      (qb0_mAdd_congr (qb0_mMul_scale_scale a a PiR PiR) (qb0_mMul_scale_scale a b PiR PiV))
      (qb0_mAdd_congr (qb0_mMul_scale_scale b a PiV PiR) (qb0_mMul_scale_scale b b PiV PiV))
  have s4 : mEq
      (mAdd (mAdd (mScale (gMul a a) (mMul PiR PiR)) (mScale (gMul a b) (mMul PiR PiV)))
        (mAdd (mScale (gMul b a) (mMul PiV PiR)) (mScale (gMul b b) (mMul PiV PiV))))
      (mAdd (mAdd (mScale (gMul a a) PiR) (mZero 4)) (mAdd (mZero 4) (mScale (gMul b b) PiV))) :=
    qb0_mAdd_congr
      (qb0_mAdd_congr (qb0_mScale_congr (bt3_gEq_refl _) qb0_PiR_sq) (qb0_scale_zero_l a b))
      (qb0_mAdd_congr (qb0_scale_zero_r b a) (qb0_mScale_congr (bt3_gEq_refl _) qb0_PiV_sq))
  have s5 : mEq
      (mAdd (mAdd (mScale (gMul a a) PiR) (mZero 4)) (mAdd (mZero 4) (mScale (gMul b b) PiV)))
      (mAdd (mScale (gMul a a) PiR) (mAdd (mScale (gMul b b) PiV) (mZero 4))) :=
    bt3_mEq_trans
      (qb0_mAdd_congr (qb0_mAdd_m_zero (mScale (gMul a a) PiR))
        (qb0_mAdd_zero_m (mScale (gMul b b) PiV)))
      (qb0_mAdd_congr (bt3_mEq_refl (mScale (gMul a a) PiR))
        (bt3_mEq_symm (qb0_mAdd_m_zero (mScale (gMul b b) PiV))))
  exact bt3_mEq_trans s1 (bt3_mEq_trans s2 (bt3_mEq_trans s3 (bt3_mEq_trans s4 s5)))

/-! ### The trace of that square, and of the combination itself -/

theorem qb0_tr_projComb_sq (a b : GaussianRat) :
    gEq (tr4 (mAdd (mScale (gMul a a) PiR) (mAdd (mScale (gMul b b) PiV) (mZero 4))))
      (gAdd (gMul (gMul a a) (gOfRat qThree)) (gAdd (gMul (gMul b b) (gOfRat qOne)) gZero)) :=
  bt3_gEq_trans
    (qb0_mTr_add (mScale (gMul a a) PiR) (mAdd (mScale (gMul b b) PiV) (mZero 4)))
    (bt3_gAdd_congr
      (bt3_gEq_trans (qb0_mTr_scale (gMul a a) PiR)
        (bt3_gMul_congr (bt3_gEq_refl _) T_BT_3_3_tr_PiR))
      (bt3_gEq_trans
        (qb0_mTr_add (mScale (gMul b b) PiV) (mZero 4))
        (bt3_gAdd_congr
          (bt3_gEq_trans (qb0_mTr_scale (gMul b b) PiV)
            (bt3_gMul_congr (bt3_gEq_refl _) T_BT_3_3_tr_PiV))
          qb0_mTr_zero)))

theorem qb0_tr_projComb (a b : GaussianRat) :
    gEq (tr4 (projComb a b)) (gAdd (gMul a (gOfRat qThree)) b) :=
  bt3_gEq_trans
    (qb0_mTr_add (mScale a PiR) (mScale b PiV))
    (bt3_gAdd_congr
      (bt3_gEq_trans (qb0_mTr_scale a PiR)
        (bt3_gMul_congr (bt3_gEq_refl _) T_BT_3_3_tr_PiR))
      (bt3_gEq_trans (qb0_mTr_scale b PiV)
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) T_BT_3_3_tr_PiV)
          (bt3_gMul_one_r b))))

/-! ### The two scalar steps -/

set_option linter.unusedSimpArgs false in
theorem qb0_add_three_four {z : GaussianRat}
    (h : gEq (gAdd (gOfRat qThree) z) (gOfRat qFour)) : gEq z (gOfRat qOne) := by
  have h1 := h.1
  have h2 := h.2
  refine ⟨?_, ?_⟩
  · simp only [gEq, gAdd, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qThree, qFour,
      Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero,
      Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
      Int.add_comm, Int.add_left_comm] at h1 ⊢
    omega
  · simp only [gEq, gAdd, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qThree, qFour,
      Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero,
      Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
      Int.add_comm, Int.add_left_comm] at h2 ⊢
    omega

theorem qb0_gMul_neg_neg (u v : GaussianRat) :
    gEq (gMul (gNeg u) (gNeg v)) (gMul u v) :=
  bt3_gEq_trans (qb0_gMul_neg_l u (gNeg v))
    (bt3_gEq_trans (bt3_gNeg_congr (qb0_gMul_neg_r u v)) (bt3_gNeg_neg_l (gMul u v)))

theorem qb0_gMul_three_three (a : GaussianRat) :
    gEq (gMul (gMul a (gOfRat qThree)) (gMul a (gOfRat qThree)))
      (gMul (gMul a a) (gMul (gOfRat qThree) (gOfRat qThree))) :=
  bt3_gEq_trans (bt3_gMul_assoc_l a (gOfRat qThree) (gMul a (gOfRat qThree)))
    (bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl a)
        (bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l (gOfRat qThree) a (gOfRat qThree)))
          (bt3_gEq_trans
            (bt3_gMul_congr (bt3_gMul_comm_l (gOfRat qThree) a) (bt3_gEq_refl _))
            (bt3_gMul_assoc_l a (gOfRat qThree) (gOfRat qThree)))))
      (bt3_gEq_symm (bt3_gMul_assoc_l a a (gMul (gOfRat qThree) (gOfRat qThree)))))

theorem T_QB_0_3_W_obstruction : T_QB_0_3_W_obstruction_stmt := by
  intro a b hsq htr
  have hs : mEq (mAdd (mScale (gMul a a) PiR) (mAdd (mScale (gMul b b) PiV) (mZero 4))) I4 :=
    bt3_mEq_trans (bt3_mEq_symm (qb0_projComb_sq a b)) hsq
  have haa : gEq (gMul a a) gOne := by
    have h00 : gEq (gAdd (gMul (gMul a a) (PiR (0 : Fin 4) (0 : Fin 4)))
        (gAdd (gMul (gMul b b) (PiV (0 : Fin 4) (0 : Fin 4))) gZero)) gOne :=
      hs (0 : Fin 4) (0 : Fin 4)
    have hstep : gEq (gAdd (gMul (gMul a a) (PiR 0 0)) (gAdd (gMul (gMul b b) (PiV 0 0)) gZero))
        (gAdd (gMul (gMul a a) gOne) (gAdd (gMul (gMul b b) gZero) gZero)) :=
      bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) qb0_PiR_00)
        (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) qb0_PiV_00) (bt3_gEq_refl gZero))
    have hz : gEq (gAdd (gMul (gMul b b) gZero) gZero) gZero :=
      bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r (gMul b b)) (bt3_gEq_refl gZero))
        (bt3_gAdd_zero_l gZero)
    have h1 : gEq (gAdd (gMul (gMul a a) gOne) (gAdd (gMul (gMul b b) gZero) gZero))
        (gMul (gMul a a) gOne) :=
      bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) hz) (bt3_gAdd_zero_r _)
    have h2 : gEq (gMul (gMul a a) gOne) (gMul a a) := bt3_gMul_one_r _
    exact bt3_gEq_trans (bt3_gEq_symm h2)
      (bt3_gEq_trans (bt3_gEq_symm h1) (bt3_gEq_trans (bt3_gEq_symm hstep) h00))
  have hbb : gEq (gMul b b) gOne := by
    have ht : gEq (tr4 (mAdd (mScale (gMul a a) PiR) (mAdd (mScale (gMul b b) PiV) (mZero 4))))
        (gOfRat qFour) :=
      bt3_gEq_trans (qb0_mTr_congr hs) qb0_tr_I4
    have h3 : gEq (gAdd (gMul (gMul a a) (gOfRat qThree))
          (gAdd (gMul (gMul b b) (gOfRat qOne)) gZero)) (gOfRat qFour) :=
      bt3_gEq_trans (bt3_gEq_symm (qb0_tr_projComb_sq a b)) ht
    have h4 : gEq (gAdd (gMul (gMul a a) (gOfRat qThree))
          (gAdd (gMul (gMul b b) (gOfRat qOne)) gZero))
        (gAdd (gOfRat qThree) (gMul b b)) :=
      bt3_gAdd_congr
        (bt3_gEq_trans (bt3_gMul_congr haa (bt3_gEq_refl _)) (bt3_gMul_one_l (gOfRat qThree)))
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_one_r (gMul b b)) (bt3_gEq_refl gZero))
          (bt3_gAdd_zero_r (gMul b b)))
    exact qb0_add_three_four (bt3_gEq_trans (bt3_gEq_symm h4) h3)
  have h0 : gEq (gAdd (gMul a (gOfRat qThree)) b) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (qb0_tr_projComb a b)) htr
  have h0' : gEq (gAdd (gMul a (gOfRat qThree)) (gNeg (gNeg b))) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gNeg_neg_l b)) h0
  have hb1 : gEq (gMul a (gOfRat qThree)) (gNeg b) :=
    bt3_gSub_eq_of_zero (gMul a (gOfRat qThree)) (gNeg b) h0'
  have hsq2 : gEq (gMul (gMul a (gOfRat qThree)) (gMul a (gOfRat qThree)))
      (gMul (gNeg b) (gNeg b)) := bt3_gMul_congr hb1 hb1
  have hY : gEq (gMul (gMul a (gOfRat qThree)) (gMul a (gOfRat qThree)))
      (gMul (gOfRat qThree) (gOfRat qThree)) :=
    bt3_gEq_trans (qb0_gMul_three_three a)
      (bt3_gEq_trans (bt3_gMul_congr haa (bt3_gEq_refl _))
        (bt3_gMul_one_l (gMul (gOfRat qThree) (gOfRat qThree))))
  have hfinal : gEq (gMul b b) (gMul (gOfRat qThree) (gOfRat qThree)) :=
    bt3_gEq_trans (bt3_gEq_symm (qb0_gMul_neg_neg b b))
      (bt3_gEq_trans (bt3_gEq_symm hsq2) hY)
  exact (by decide : ¬ gEq gOne (gMul (gOfRat qThree) (gOfRat qThree)))
    (bt3_gEq_trans (bt3_gEq_symm hbb) hfinal)

/-! ### Commutators against a sum and a scalar -/

theorem qb0_mScale_add (k : GaussianRat) (A B : Mat4) :
    mEq (mScale k (mAdd A B)) (mAdd (mScale k A) (mScale k B)) :=
  fun i j => bt3_gMul_distrib_l k (A i j) (B i j)

/-- Negation passes into a sum of Gaussian shares. -/
theorem qb0_gNeg_add (x y : GaussianRat) :
    gEq (gNeg (gAdd x y)) (gAdd (gNeg x) (gNeg y)) :=
  ⟨qNeg_add x.1 y.1, qNeg_add x.2 y.2⟩

theorem qb0_mSub_add (A B C D : Mat4) :
    mEq (mSub (mAdd A B) (mAdd C D)) (mAdd (mSub A C) (mSub B D)) := by
  intro i j
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (qb0_gNeg_add (C i j) (D i j)))
    (qb0_gAdd_mid (A i j) (B i j) (gNeg (C i j)) (gNeg (D i j)))

theorem qb0_mScale_neg (k : GaussianRat) (A : Mat4) :
    mEq (mScale k (mNeg A)) (mNeg (mScale k A)) :=
  fun i j => qb0_gMul_neg_r k (A i j)

theorem qb0_comm_congr_r (M X Y : Mat4) (h : mEq X Y) : mEq (comm4 M X) (comm4 M Y) :=
  qb0_mSub_congr (qb0_mMul_congr (bt3_mEq_refl M) h) (qb0_mMul_congr h (bt3_mEq_refl M))

theorem qb0_comm_add_r (M X Y : Mat4) :
    mEq (comm4 M (mAdd X Y)) (mAdd (comm4 M X) (comm4 M Y)) :=
  bt3_mEq_trans
    (qb0_mSub_congr (qb0_mMul_add_r M X Y) (qb0_mMul_add_l X Y M))
    (qb0_mSub_add (mMul M X) (mMul M Y) (mMul X M) (mMul Y M))

theorem qb0_comm_scale_r (k : GaussianRat) (M X : Mat4) :
    mEq (comm4 M (mScale k X)) (mScale k (comm4 M X)) :=
  bt3_mEq_trans
    (qb0_mSub_congr (qb0_mMul_scale_m_r k M X) (qb0_mMul_scale_m_l k X M))
    (bt3_mEq_symm (bt3_mEq_trans (qb0_mScale_add k (mMul M X) (mNeg (mMul X M)))
      (qb0_mAdd_congr (bt3_mEq_refl (mScale k (mMul M X))) (qb0_mScale_neg k (mMul X M)))))

theorem qb0_comm_I4 (M : Mat4) : mEq (comm4 M I4) (mZero 4) := by
  refine bt3_mEq_trans (qb0_mSub_congr (qb0_mMul_I4_r M) (qb0_mMul_I4_l M)) ?_
  intro i j
  exact bt3_gSub_self (M i j)

/-! ### The third boost itself, with literal entries -/

/-- The third boost, written with literal entries in the computational basis. -/
def qb0_W2m : Mat4 :=
  fun i j => if i.val = 0 ∧ j.val = 0 then gOne
    else if i.val = 3 ∧ j.val = 3 then gNeg gOne else gZero

theorem qb0_W2m_diag : IsDiag4 qb0_W2m := by
  intro i j hij
  show gEq (if i.val = 0 ∧ j.val = 0 then gOne
    else if i.val = 3 ∧ j.val = 3 then gNeg gOne else gZero) gZero
  by_cases h : i.val = 0 ∧ j.val = 0
  · rw [ite_eq_left h]
    exact absurd (Fin.ext (by rw [h.1, h.2])) hij
  · rw [ite_eq_right h]
    by_cases h3 : i.val = 3 ∧ j.val = 3
    · rw [ite_eq_left h3]
      exact absurd (Fin.ext (by rw [h3.1, h3.2])) hij
    · rw [ite_eq_right h3]
      exact bt3_gEq_refl gZero

theorem qb0_W2m_eq : mEq qb0_W2m (W 2) := (mEqB_iff _ _).mp (by decide)

theorem qb0_comm_W2m (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) :
    mEq (comm4 M qb0_W2m) (mZero 4) :=
  bt3_mEq_trans (qb0_comm_congr_r M qb0_W2m (W 2) qb0_W2m_eq) h2

/-! ### A matrix with a literal diagonal multiplies one column at a time -/

theorem qb0_mMul_diag_r_0 (M C : Mat4) (hC : IsDiag4 C) (a : Fin 4) :
    gEq (mMul M C a 0) (gMul (M a 0) (C 0 0)) := by
  rw [bt3_mMul_expand]
  exact bt3_sel_0 _ _ _ _
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 1 0 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 2 0 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 3 0 (by decide)))
      (bt3_gMul_zero_r _))

theorem qb0_mMul_diag_r_1 (M C : Mat4) (hC : IsDiag4 C) (a : Fin 4) :
    gEq (mMul M C a 1) (gMul (M a 1) (C 1 1)) := by
  rw [bt3_mMul_expand]
  exact bt3_sel_1 _ _ _ _
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 0 1 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 2 1 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 3 1 (by decide)))
      (bt3_gMul_zero_r _))

theorem qb0_mMul_diag_r_2 (M C : Mat4) (hC : IsDiag4 C) (a : Fin 4) :
    gEq (mMul M C a 2) (gMul (M a 2) (C 2 2)) := by
  rw [bt3_mMul_expand]
  exact bt3_sel_2 _ _ _ _
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 0 2 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 1 2 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 3 2 (by decide)))
      (bt3_gMul_zero_r _))

theorem qb0_mMul_diag_r_3 (M C : Mat4) (hC : IsDiag4 C) (a : Fin 4) :
    gEq (mMul M C a 3) (gMul (M a 3) (C 3 3)) := by
  rw [bt3_mMul_expand]
  exact bt3_sel_3 _ _ _ _
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 0 3 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 1 3 (by decide)))
      (bt3_gMul_zero_r _))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hC 2 3 (by decide)))
      (bt3_gMul_zero_r _))

/-- A right diagonal matrix reads out one column. -/
theorem qb0_mMul_diag_r (M C : Mat4) (hC : IsDiag4 C) (j : Fin 4) :
    ∀ a, gEq (mMul M C a j) (gMul (M a j) (C j j)) := by
  match j with
  | ⟨0, _⟩ => exact qb0_mMul_diag_r_0 M C hC
  | ⟨1, _⟩ => exact qb0_mMul_diag_r_1 M C hC
  | ⟨2, _⟩ => exact qb0_mMul_diag_r_2 M C hC
  | ⟨3, _⟩ => exact qb0_mMul_diag_r_3 M C hC

/-! ### Six coefficient shapes, and the entries they kill -/

set_option linter.unusedSimpArgs false in
/-- A share whose double vanishes is zero. -/
theorem qb0_gAdd_self_zero {x : GaussianRat} (h : gEq (gAdd x x) gZero) : gEq x gZero := by
  have h1 : qEq x.1 (qNeg x.1) := by
    have hh : x.1.num * (x.1.den : Int) + x.1.num * (x.1.den : Int) = 0 := by
      have h0 : qEq (qAdd x.1 x.1) qZero := h.1
      simp only [qEq, qAdd, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] at h0
      exact h0
    show x.1.num * (x.1.den : Int) = (-x.1.num) * (x.1.den : Int)
    rw [Int.neg_mul]
    omega
  have h2 : qEq x.2 (qNeg x.2) := by
    have hh : x.2.num * (x.2.den : Int) + x.2.num * (x.2.den : Int) = 0 := by
      have h0 : qEq (qAdd x.2 x.2) qZero := h.2
      simp only [qEq, qAdd, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] at h0
      exact h0
    show x.2.num * (x.2.den : Int) = (-x.2.num) * (x.2.den : Int)
    rw [Int.neg_mul]
    omega
  exact ⟨sp_imag_self_zero x.1 h1, sp_imag_self_zero x.2 h2⟩

/-- The coefficient minus one, with the zero on the right. -/
theorem qb0_kill_neg {x : GaussianRat}
    (h : gEq (gSub (gMul x gZero) (gMul gOne x)) gZero) : gEq x gZero :=
  gNeg_zero (bt3_gEq_trans (bt3_gEq_symm (gSub_zero_l x))
    (bt3_gEq_trans (bt3_gEq_symm (gSub_congr (bt3_gMul_zero_r x) (bt3_gMul_one_l x))) h))

/-- The coefficient plus one, with the zero on the right. -/
theorem qb0_kill_pos {x : GaussianRat}
    (h : gEq (gSub (gMul x gOne) (gMul gZero x)) gZero) : gEq x gZero :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_zero_r x))
    (bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr (bt3_gEq_refl x) bt3_gNeg_zero))
      (bt3_gEq_trans
        (bt3_gEq_symm (gSub_congr (bt3_gMul_one_r x) (bt3_gMul_zero_l x))) h))

/-- The coefficient minus two. -/
theorem qb0_kill_neg2 {x : GaussianRat}
    (h : gEq (gSub (gMul x (gNeg gOne)) (gMul gOne x)) gZero) : gEq x gZero :=
  qb0_gAdd_self_zero (gNeg_zero (bt3_gEq_trans
    (bt3_gEq_symm (bt3_gEq_symm (qb0_gNeg_add x x)))
    (bt3_gEq_trans (bt3_gEq_symm (gSub_congr (bt3_gMul_neg_one_r x) (bt3_gMul_one_l x))) h)))

/-- The coefficient plus two. -/
theorem qb0_kill_pos2 {x : GaussianRat}
    (h : gEq (gSub (gMul x gOne) (gMul (gNeg gOne) x)) gZero) : gEq x gZero :=
  qb0_gAdd_self_zero (bt3_gEq_trans
    (bt3_gEq_symm (bt3_gAdd_congr (bt3_gEq_refl x) (bt3_gNeg_neg_l x)))
    (bt3_gEq_trans (bt3_gEq_symm (gSub_congr (bt3_gMul_one_r x) (bt3_gMul_neg_one_l x))) h))

/-- The coefficient minus one, with the zero on the left. -/
theorem qb0_kill_neg' {x : GaussianRat}
    (h : gEq (gSub (gMul x (gNeg gOne)) (gMul gZero x)) gZero) : gEq x gZero :=
  gNeg_zero (bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_zero_r (gNeg x)))
    (bt3_gEq_trans
      (bt3_gEq_symm (bt3_gAdd_congr (bt3_gEq_refl (gNeg x)) bt3_gNeg_zero))
      (bt3_gEq_trans
        (bt3_gEq_symm (gSub_congr (bt3_gMul_neg_one_r x) (bt3_gMul_zero_l x))) h)))

/-- The coefficient plus one, with the zero on the left. -/
theorem qb0_kill_pos' {x : GaussianRat}
    (h : gEq (gSub (gMul x gZero) (gMul (gNeg gOne) x)) gZero) : gEq x gZero :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gNeg_neg_l x))
    (bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_zero_l (gNeg (gNeg x))))
      (bt3_gEq_trans
        (bt3_gEq_symm (gSub_congr (bt3_gMul_zero_r x) (bt3_gMul_neg_one_l x))) h))

/-- The commutator against the third boost, read at one entry. -/
theorem qb0_w2_comm_entry (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) (a b : Fin 4) :
    gEq (gSub (gMul (M a b) (qb0_W2m b b)) (gMul (qb0_W2m a a) (M a b))) gZero :=
  bt3_gEq_trans (bt3_gEq_symm (gSub_congr
    (qb0_mMul_diag_r M qb0_W2m qb0_W2m_diag b a)
    (bt3_diagmul qb0_W2m M qb0_W2m_diag a b))) (qb0_comm_W2m M h2 a b)

theorem qb0_W2m_zero_01 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 0 1) gZero :=
  qb0_kill_neg (qb0_w2_comm_entry M h2 0 1)

theorem qb0_W2m_zero_02 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 0 2) gZero :=
  qb0_kill_neg (qb0_w2_comm_entry M h2 0 2)

theorem qb0_W2m_zero_03 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 0 3) gZero :=
  qb0_kill_neg2 (qb0_w2_comm_entry M h2 0 3)

theorem qb0_W2m_zero_10 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 1 0) gZero :=
  qb0_kill_pos (qb0_w2_comm_entry M h2 1 0)

theorem qb0_W2m_zero_20 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 2 0) gZero :=
  qb0_kill_pos (qb0_w2_comm_entry M h2 2 0)

theorem qb0_W2m_zero_30 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 3 0) gZero :=
  qb0_kill_pos2 (qb0_w2_comm_entry M h2 3 0)

theorem qb0_W2m_zero_13 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 1 3) gZero :=
  qb0_kill_neg' (qb0_w2_comm_entry M h2 1 3)

theorem qb0_W2m_zero_23 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 2 3) gZero :=
  qb0_kill_neg' (qb0_w2_comm_entry M h2 2 3)

theorem qb0_W2m_zero_31 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 3 1) gZero :=
  qb0_kill_pos' (qb0_w2_comm_entry M h2 3 1)

theorem qb0_W2m_zero_32 (M : Mat4) (h2 : mEq (comm4 M (W 2)) (mZero 4)) : gEq (M 3 2) gZero :=
  qb0_kill_pos' (qb0_w2_comm_entry M h2 3 2)

/-! ### The share arithmetic of the assembly -/

set_option linter.unusedSimpArgs false in
/-- (x + y) + (x - y) = x + x. -/
theorem qb0_gAdd_sub_self (y z : GaussianRat) :
    gEq (gAdd (gAdd y z) (gSub y z)) (gAdd y y) :=
  ⟨sp_sum_sub y.1 z.1, sp_sum_sub y.2 z.2⟩

set_option linter.unusedSimpArgs false in
/-- (x + y) - (x - y) = y + y. -/
theorem qb0_gSub_sub_self (y z : GaussianRat) :
    gEq (gSub (gAdd y z) (gSub y z)) (gAdd z z) := by
  (refine ⟨?_, ?_⟩)
  all_goals (simp only [gAdd, gSub, gNeg, qEq, qAdd, qSub, qNeg, qOne, qZero,
      Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero,
      Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
      Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

/-- Twice a share is the share against the doubled unit. -/
theorem qb0_gAdd_self_eq (y : GaussianRat) : gEq (gAdd y y) (gMul y (gAdd gOne gOne)) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_symm (bt3_gMul_one_r y)) (bt3_gEq_symm (bt3_gMul_one_r y)))
    (bt3_gEq_symm (bt3_gMul_distrib_l y gOne gOne))

/-- The doubled unit against the half is the unit. -/
theorem qb0_two_half : gEq (gMul (gAdd gOne gOne) gHalf) gOne := by decide

/-- Half of a double is the share itself. -/
theorem qb0_gMul_half_double (y : GaussianRat) : gEq (gMul (gAdd y y) gHalf) y :=
  bt3_gEq_trans (bt3_gMul_congr (qb0_gAdd_self_eq y) (bt3_gEq_refl gHalf))
    (bt3_gEq_trans (bt3_gMul_assoc_l y (gAdd gOne gOne) gHalf)
      (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl y) qb0_two_half) (bt3_gMul_one_r y)))

theorem qb0_gMul_add_half (u v : GaussianRat) :
    gEq (gAdd (gMul u gHalf) (gMul v gHalf)) (gMul (gAdd u v) gHalf) :=
  bt3_gEq_symm (bt3_gMul_distrib_r gHalf u v)

theorem qb0_gMul_sub_half (u v : GaussianRat) :
    gEq (gAdd (gMul u gHalf) (gMul v (gNeg gHalf))) (gMul (gSub u v) gHalf) :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (qb0_gMul_neg_r v gHalf))
    (bt3_gEq_symm (bt3_gEq_trans (bt3_gMul_distrib_r gHalf u (gNeg v))
      (bt3_gAdd_congr (bt3_gEq_refl _) (qb0_gMul_neg_l v gHalf))))

/-! ### The four entries of the two projectors that the assembly reads -/

theorem qb0_s_PiR_33 : gEq (PiR 3 3) gOne := by decide
theorem qb0_s_PiV_33 : gEq (PiV 3 3) gZero := by decide
theorem qb0_s_PiR_11 : gEq (PiR 1 1) gHalf := by decide
theorem qb0_s_PiV_11 : gEq (PiV 1 1) gHalf := by decide
theorem qb0_s_PiR_12 : gEq (PiR 1 2) gHalf := by decide
theorem qb0_s_PiV_12 : gEq (PiV 1 2) (gNeg gHalf) := by decide
theorem qb0_s_PiR_22 : gEq (PiR 2 2) gHalf := by decide
theorem qb0_s_PiV_22 : gEq (PiV 2 2) gHalf := by decide
theorem qb0_s_PiR_21 : gEq (PiR 2 1) gHalf := by decide
theorem qb0_s_PiV_21 : gEq (PiV 2 1) (gNeg gHalf) := by decide

/-- An entry where both projectors vanish. -/
theorem qb0_shape_zero (a b : GaussianRat) (i j : Fin 4)
    (h1 : gEq (PiR i j) gZero) (h2 : gEq (PiV i j) gZero) :
    gEq (mAdd (mScale a PiR) (mScale b PiV) i j) gZero :=
  bt3_gEq_trans (bt3_gAdd_congr
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl a) h1) (bt3_gMul_zero_r a))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl b) h2) (bt3_gMul_zero_r b)))
    (bt3_gAdd_zero_l gZero)

/-- The corner entries of a combination of the two projectors. -/
theorem qb0_shape_corner (a b : GaussianRat) (i j : Fin 4)
    (h1 : gEq (PiR i j) gOne) (h2 : gEq (PiV i j) gZero) :
    gEq (mAdd (mScale a PiR) (mScale b PiV) i j) a :=
  bt3_gEq_trans (bt3_gAdd_congr
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl a) h1) (bt3_gMul_one_r a))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl b) h2) (bt3_gMul_zero_r b)))
    (bt3_gAdd_zero_r a)

/-! ### The doubled first boost, and the four relations it yields -/

/-- Twice the first boost, written with literal entries. -/
def qb0_D0 : Mat4 :=
  fun i j => if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 2)
    ∨ (i.val = 2 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1)
    ∨ (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then gOne else gZero

theorem qb0_D0_eq : mEq qb0_D0 (mScale (gOfRat qTwo) (W 0)) := (mEqB_iff _ _).mp (by decide)

theorem qb0_comm_D0 (M : Mat4) (h0 : mEq (comm4 M (W 0)) (mZero 4)) :
    mEq (comm4 M qb0_D0) (mZero 4) :=
  bt3_mEq_trans (qb0_comm_congr_r M qb0_D0 (mScale (gOfRat qTwo) (W 0)) qb0_D0_eq)
    (bt3_mEq_trans (qb0_comm_scale_r (gOfRat qTwo) M (W 0))
      (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) h0)
        (qb0_mScale_zero (gOfRat qTwo))))

/-- A four-term sum with two survivors at the corners. -/
theorem qb0_sel_A (x y : GaussianRat) :
    gEq (gAdd x (gAdd gZero (gAdd gZero (gAdd y gZero)))) (gAdd x y) :=
  bt3_gAdd_congr (bt3_gEq_refl x)
    (bt3_gEq_trans (bt3_gAdd_zero_l (gAdd gZero (gAdd y gZero)))
      (bt3_gEq_trans (bt3_gAdd_zero_l (gAdd y gZero)) (bt3_gAdd_zero_r y)))

/-- A four-term sum with two survivors in the middle. -/
theorem qb0_sel_B (x y : GaussianRat) :
    gEq (gAdd gZero (gAdd x (gAdd y (gAdd gZero gZero)))) (gAdd x y) :=
  bt3_gEq_trans (bt3_gAdd_zero_l (gAdd x (gAdd y (gAdd gZero gZero))))
    (bt3_gAdd_congr (bt3_gEq_refl x)
      (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl y) (bt3_gAdd_zero_l gZero))
        (bt3_gAdd_zero_r y)))

theorem qb0_mMul_D0_01 (M : Mat4) :
    gEq (mMul M qb0_D0 0 1) (gAdd (M 0 0) (M 0 3)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_one_r (M 0 0)) (bt3_gMul_zero_r (M 0 1))
    (bt3_gMul_zero_r (M 0 2)) (bt3_gMul_one_r (M 0 3))) (qb0_sel_A (M 0 0) (M 0 3))

theorem qb0_D0_mMul_01 (M : Mat4) :
    gEq (mMul qb0_D0 M 0 1) (gAdd (M 1 1) (M 2 1)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_zero_l (M 0 1)) (bt3_gMul_one_l (M 1 1))
    (bt3_gMul_one_l (M 2 1)) (bt3_gMul_zero_l (M 3 1)))
    (qb0_sel_B (M 1 1) (M 2 1))

theorem qb0_mMul_D0_02 (M : Mat4) :
    gEq (mMul M qb0_D0 0 2) (gAdd (M 0 0) (M 0 3)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_one_r (M 0 0)) (bt3_gMul_zero_r (M 0 1))
    (bt3_gMul_zero_r (M 0 2)) (bt3_gMul_one_r (M 0 3))) (qb0_sel_A (M 0 0) (M 0 3))

theorem qb0_D0_mMul_02 (M : Mat4) :
    gEq (mMul qb0_D0 M 0 2) (gAdd (M 1 2) (M 2 2)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_zero_l (M 0 2)) (bt3_gMul_one_l (M 1 2))
    (bt3_gMul_one_l (M 2 2)) (bt3_gMul_zero_l (M 3 2)))
    (qb0_sel_B (M 1 2) (M 2 2))

theorem qb0_mMul_D0_10 (M : Mat4) :
    gEq (mMul M qb0_D0 1 0) (gAdd (M 1 1) (M 1 2)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_zero_r (M 1 0)) (bt3_gMul_one_r (M 1 1))
    (bt3_gMul_one_r (M 1 2)) (bt3_gMul_zero_r (M 1 3)))
    (qb0_sel_B (M 1 1) (M 1 2))

theorem qb0_D0_mMul_10 (M : Mat4) :
    gEq (mMul qb0_D0 M 1 0) (gAdd (M 0 0) (M 3 0)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_one_l (M 0 0)) (bt3_gMul_zero_l (M 1 0))
    (bt3_gMul_zero_l (M 2 0)) (bt3_gMul_one_l (M 3 0)))
    (qb0_sel_A (M 0 0) (M 3 0))

theorem qb0_mMul_D0_13 (M : Mat4) :
    gEq (mMul M qb0_D0 1 3) (gAdd (M 1 1) (M 1 2)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_zero_r (M 1 0)) (bt3_gMul_one_r (M 1 1))
    (bt3_gMul_one_r (M 1 2)) (bt3_gMul_zero_r (M 1 3)))
    (qb0_sel_B (M 1 1) (M 1 2))

theorem qb0_D0_mMul_13 (M : Mat4) :
    gEq (mMul qb0_D0 M 1 3) (gAdd (M 0 3) (M 3 3)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans (gs4_congr (bt3_gMul_one_l (M 0 3)) (bt3_gMul_zero_l (M 1 3))
    (bt3_gMul_zero_l (M 2 3)) (bt3_gMul_one_l (M 3 3)))
    (qb0_sel_A (M 0 3) (M 3 3))

/-- The first relation: the origin entry is the sum of the two central ones. -/
theorem qb0_rel_01 (M : Mat4) (hD : mEq (comm4 M qb0_D0) (mZero 4))
    (hz : gEq (M 0 3) gZero) : gEq (M 0 0) (gAdd (M 1 1) (M 2 1)) := by
  have h : gEq (gSub (mMul M qb0_D0 0 1) (mMul qb0_D0 M 0 1)) gZero := hD 0 1
  have A : gEq (gSub (M 0 0) (gAdd (M 1 1) (M 2 1)))
      (gSub (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1))) :=
    gSub_congr (bt3_gEq_symm (bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl (M 0 0)) hz) (bt3_gAdd_zero_r (M 0 0))))
      (bt3_gEq_refl (gAdd (M 1 1) (M 2 1)))
  have B : gEq (gSub (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1)))
      (gSub (mMul M qb0_D0 0 1) (mMul qb0_D0 M 0 1)) :=
    bt3_gEq_symm (gSub_congr (qb0_mMul_D0_01 M) (qb0_D0_mMul_01 M))
  exact bt3_gSub_eq_of_zero (M 0 0) (gAdd (M 1 1) (M 2 1))
    (bt3_gEq_trans A (bt3_gEq_trans B h))

/-- The second relation. -/
theorem qb0_rel_02 (M : Mat4) (hD : mEq (comm4 M qb0_D0) (mZero 4))
    (hz : gEq (M 0 3) gZero) : gEq (M 0 0) (gAdd (M 1 2) (M 2 2)) := by
  have h : gEq (gSub (mMul M qb0_D0 0 2) (mMul qb0_D0 M 0 2)) gZero := hD 0 2
  have A : gEq (gSub (M 0 0) (gAdd (M 1 2) (M 2 2)))
      (gSub (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 2) (M 2 2))) :=
    gSub_congr (bt3_gEq_symm (bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl (M 0 0)) hz) (bt3_gAdd_zero_r (M 0 0))))
      (bt3_gEq_refl (gAdd (M 1 2) (M 2 2)))
  have B : gEq (gSub (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 2) (M 2 2)))
      (gSub (mMul M qb0_D0 0 2) (mMul qb0_D0 M 0 2)) :=
    bt3_gEq_symm (gSub_congr (qb0_mMul_D0_02 M) (qb0_D0_mMul_02 M))
  exact bt3_gSub_eq_of_zero (M 0 0) (gAdd (M 1 2) (M 2 2))
    (bt3_gEq_trans A (bt3_gEq_trans B h))

/-- The third relation: the central sum is the origin entry. -/
theorem qb0_rel_10 (M : Mat4) (hD : mEq (comm4 M qb0_D0) (mZero 4))
    (hz : gEq (M 3 0) gZero) : gEq (gAdd (M 1 1) (M 1 2)) (M 0 0) := by
  have h : gEq (gSub (mMul M qb0_D0 1 0) (mMul qb0_D0 M 1 0)) gZero := hD 1 0
  have A : gEq (gSub (gAdd (M 1 1) (M 1 2)) (M 0 0))
      (gSub (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 0) (M 3 0))) :=
    gSub_congr (bt3_gEq_refl (gAdd (M 1 1) (M 1 2)))
      (bt3_gEq_symm (bt3_gEq_trans
        (bt3_gAdd_congr (bt3_gEq_refl (M 0 0)) hz) (bt3_gAdd_zero_r (M 0 0))))
  have B : gEq (gSub (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 0) (M 3 0)))
      (gSub (mMul M qb0_D0 1 0) (mMul qb0_D0 M 1 0)) :=
    bt3_gEq_symm (gSub_congr (qb0_mMul_D0_10 M) (qb0_D0_mMul_10 M))
  exact bt3_gSub_eq_of_zero (gAdd (M 1 1) (M 1 2)) (M 0 0)
    (bt3_gEq_trans A (bt3_gEq_trans B h))

/-- The fourth relation: the central sum is the far corner. -/
theorem qb0_rel_13 (M : Mat4) (hD : mEq (comm4 M qb0_D0) (mZero 4))
    (hz : gEq (M 0 3) gZero) : gEq (gAdd (M 1 1) (M 1 2)) (M 3 3) := by
  have h : gEq (gSub (mMul M qb0_D0 1 3) (mMul qb0_D0 M 1 3)) gZero := hD 1 3
  have A : gEq (gSub (gAdd (M 1 1) (M 1 2)) (M 3 3))
      (gSub (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 3) (M 3 3))) :=
    gSub_congr (bt3_gEq_refl (gAdd (M 1 1) (M 1 2)))
      (bt3_gEq_symm (bt3_gEq_trans
        (bt3_gAdd_congr hz (bt3_gEq_refl (M 3 3))) (bt3_gAdd_zero_l (M 3 3))))
  have B : gEq (gSub (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 3) (M 3 3)))
      (gSub (mMul M qb0_D0 1 3) (mMul qb0_D0 M 1 3)) :=
    bt3_gEq_symm (gSub_congr (qb0_mMul_D0_13 M) (qb0_D0_mMul_13 M))
  exact bt3_gSub_eq_of_zero (gAdd (M 1 1) (M 1 2)) (M 3 3)
    (bt3_gEq_trans A (bt3_gEq_trans B h))

/-! ### Cancelling a common summand, and the two halves of the assembly -/

/-- A common left summand cancels. -/
theorem qb0_gAdd_cancel_l {x y z : GaussianRat}
    (h : gEq (gAdd x y) (gAdd x z)) : gEq y z := by
  have h1 : gEq (gAdd (gAdd x y) (gNeg x)) (gAdd (gAdd x z) (gNeg x)) :=
    bt3_gAdd_congr h (bt3_gEq_refl (gNeg x))
  have hy : gEq (gAdd (gAdd x y) (gNeg x)) y :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_comm_l x y) (bt3_gEq_refl (gNeg x)))
      (bt3_gEq_trans (bt3_gAdd_assoc_l y x (gNeg x))
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl y) (bt3_gSub_self x))
          (bt3_gAdd_zero_r y)))
  have hz : gEq (gAdd (gAdd x z) (gNeg x)) z :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_comm_l x z) (bt3_gEq_refl (gNeg x)))
      (bt3_gEq_trans (bt3_gAdd_assoc_l z x (gNeg x))
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl z) (bt3_gSub_self x))
          (bt3_gAdd_zero_r z)))
  exact bt3_gEq_trans (bt3_gEq_symm hy) (bt3_gEq_trans h1 hz)

/-- A central entry of a combination of the two projectors. -/
theorem qb0_shape_mid (a b : GaussianRat) (i j : Fin 4) (h1 : gEq (PiR i j) gHalf)
    (h2 : gEq (PiV i j) gHalf) :
    gEq (mAdd (mScale a PiR) (mScale b PiV) i j) (gMul (gAdd a b) gHalf) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl a) h1)
      (bt3_gMul_congr (bt3_gEq_refl b) h2))
    (qb0_gMul_add_half a b)

/-- An off-diagonal entry of a combination of the two projectors. -/
theorem qb0_shape_off (a b : GaussianRat) (i j : Fin 4) (h1 : gEq (PiR i j) gHalf)
    (h2 : gEq (PiV i j) (gNeg gHalf)) :
    gEq (mAdd (mScale a PiR) (mScale b PiV) i j) (gMul (gSub a b) gHalf) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl a) h1)
      (bt3_gMul_congr (bt3_gEq_refl b) h2))
    (qb0_gMul_sub_half a b)

/-- The central entry evaluates to the central share. -/
theorem qb0_mid_value (M : Mat4) (R3 : gEq (gAdd (M 1 1) (M 1 2)) (M 0 0)) :
    gEq (gMul (gAdd (M 0 0) (gSub (M 1 1) (M 1 2))) gHalf) (M 1 1) :=
  bt3_gEq_trans
    (bt3_gMul_congr
      (bt3_gAdd_congr (bt3_gEq_symm R3) (bt3_gEq_refl (gSub (M 1 1) (M 1 2))))
      (bt3_gEq_refl gHalf))
    (bt3_gEq_trans (bt3_gMul_congr (qb0_gAdd_sub_self (M 1 1) (M 1 2)) (bt3_gEq_refl gHalf))
      (qb0_gMul_half_double (M 1 1)))

/-- The off-diagonal entry evaluates to the off-diagonal share. -/
theorem qb0_off_value (M : Mat4) (R3 : gEq (gAdd (M 1 1) (M 1 2)) (M 0 0)) :
    gEq (gMul (gSub (M 0 0) (gSub (M 1 1) (M 1 2))) gHalf) (M 1 2) :=
  bt3_gEq_trans
    (bt3_gMul_congr
      (gSub_congr (bt3_gEq_symm R3) (bt3_gEq_refl (gSub (M 1 1) (M 1 2))))
      (bt3_gEq_refl gHalf))
    (bt3_gEq_trans
      (bt3_gMul_congr (qb0_gSub_sub_self (M 1 1) (M 1 2)) (bt3_gEq_refl gHalf))
      (qb0_gMul_half_double (M 1 2)))

/-! ### The commutant of the three boosts -/

theorem qb0_comm_congr_l (X Y Z : Mat4) (h : mEq X Y) : mEq (comm4 X Z) (comm4 Y Z) :=
  qb0_mSub_congr (qb0_mMul_congr h (bt3_mEq_refl Z)) (qb0_mMul_congr (bt3_mEq_refl Z) h)

theorem qb0_comm_add_l (X Y Z : Mat4) :
    mEq (comm4 (mAdd X Y) Z) (mAdd (comm4 X Z) (comm4 Y Z)) :=
  bt3_mEq_trans (qb0_mSub_congr (qb0_mMul_add_l X Y Z) (qb0_mMul_add_r Z X Y))
    (qb0_mSub_add (mMul X Z) (mMul Y Z) (mMul Z X) (mMul Z Y))

theorem qb0_comm_scale_l (k : GaussianRat) (X Z : Mat4) :
    mEq (comm4 (mScale k X) Z) (mScale k (comm4 X Z)) :=
  bt3_mEq_trans (qb0_mSub_congr (qb0_mMul_scale_m_l k X Z) (qb0_mMul_scale_m_r k Z X))
    (bt3_mEq_symm (bt3_mEq_trans (qb0_mScale_add k (mMul X Z) (mNeg (mMul Z X)))
      (qb0_mAdd_congr (bt3_mEq_refl (mScale k (mMul X Z))) (qb0_mScale_neg k (mMul Z X)))))

theorem qb0_comm_W_forward (M : Mat4) (h : ∀ i : Fin 3, mEq (comm4 M (W i)) (mZero 4)) :
    ∃ a b : GaussianRat, mEq M (mAdd (mScale a PiR) (mScale b PiV)) := by
  have h2 : mEq (comm4 M (W 2)) (mZero 4) := h 2
  have h0 : mEq (comm4 M (W 0)) (mZero 4) := h 0
  have z01 : gEq (M 0 1) gZero := qb0_W2m_zero_01 M h2
  have z02 : gEq (M 0 2) gZero := qb0_W2m_zero_02 M h2
  have z03 : gEq (M 0 3) gZero := qb0_W2m_zero_03 M h2
  have z10 : gEq (M 1 0) gZero := qb0_W2m_zero_10 M h2
  have z20 : gEq (M 2 0) gZero := qb0_W2m_zero_20 M h2
  have z30 : gEq (M 3 0) gZero := qb0_W2m_zero_30 M h2
  have z13 : gEq (M 1 3) gZero := qb0_W2m_zero_13 M h2
  have z23 : gEq (M 2 3) gZero := qb0_W2m_zero_23 M h2
  have z31 : gEq (M 3 1) gZero := qb0_W2m_zero_31 M h2
  have z32 : gEq (M 3 2) gZero := qb0_W2m_zero_32 M h2
  have hD : mEq (comm4 M qb0_D0) (mZero 4) := qb0_comm_D0 M h0
  have R1 : gEq (M 0 0) (gAdd (M 1 1) (M 2 1)) := qb0_rel_01 M hD z03
  have R2 : gEq (M 0 0) (gAdd (M 1 2) (M 2 2)) := qb0_rel_02 M hD z03
  have R3 : gEq (gAdd (M 1 1) (M 1 2)) (M 0 0) := qb0_rel_10 M hD z30
  have R4 : gEq (gAdd (M 1 1) (M 1 2)) (M 3 3) := qb0_rel_13 M hD z03
  have e21 : gEq (M 2 1) (M 1 2) :=
    qb0_gAdd_cancel_l (bt3_gEq_trans (bt3_gEq_symm R1) (bt3_gEq_symm R3))
  have e22 : gEq (M 2 2) (M 1 1) :=
    qb0_gAdd_cancel_l (bt3_gEq_trans (bt3_gEq_symm R2)
      (bt3_gEq_trans (bt3_gEq_symm R3) (bt3_gAdd_comm_l (M 1 1) (M 1 2))))
  have e33 : gEq (M 3 3) (M 0 0) := bt3_gEq_trans (bt3_gEq_symm R4) R3
  refine ⟨M 0 0, gSub (M 1 1) (M 1 2), ?_⟩
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans (bt3_gEq_refl (M 0 0))
      (bt3_gEq_symm (qb0_shape_corner _ _ 0 0 qb0_PiR_00 qb0_PiV_00))
  | ⟨0, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans z01 (bt3_gEq_symm (qb0_shape_zero _ _ 0 1 (by decide) (by decide)))
  | ⟨0, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans z02 (bt3_gEq_symm (qb0_shape_zero _ _ 0 2 (by decide) (by decide)))
  | ⟨0, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans z03 (bt3_gEq_symm (qb0_shape_zero _ _ 0 3 (by decide) (by decide)))
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans z10 (bt3_gEq_symm (qb0_shape_zero _ _ 1 0 (by decide) (by decide)))
  | ⟨1, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans (bt3_gEq_refl (M 1 1)) (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_mid _ _ 1 1 qb0_s_PiR_11 qb0_s_PiV_11) (qb0_mid_value M R3)))
  | ⟨1, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans (bt3_gEq_refl (M 1 2)) (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_off _ _ 1 2 qb0_s_PiR_12 qb0_s_PiV_12) (qb0_off_value M R3)))
  | ⟨1, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans z13 (bt3_gEq_symm (qb0_shape_zero _ _ 1 3 (by decide) (by decide)))
  | ⟨2, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans z20 (bt3_gEq_symm (qb0_shape_zero _ _ 2 0 (by decide) (by decide)))
  | ⟨2, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans e21 (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_off _ _ 2 1 qb0_s_PiR_21 qb0_s_PiV_21) (qb0_off_value M R3)))
  | ⟨2, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans e22 (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_mid _ _ 2 2 qb0_s_PiR_22 qb0_s_PiV_22) (qb0_mid_value M R3)))
  | ⟨2, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans z23 (bt3_gEq_symm (qb0_shape_zero _ _ 2 3 (by decide) (by decide)))
  | ⟨3, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans z30 (bt3_gEq_symm (qb0_shape_zero _ _ 3 0 (by decide) (by decide)))
  | ⟨3, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans z31 (bt3_gEq_symm (qb0_shape_zero _ _ 3 1 (by decide) (by decide)))
  | ⟨3, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans z32 (bt3_gEq_symm (qb0_shape_zero _ _ 3 2 (by decide) (by decide)))
  | ⟨3, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans e33 (bt3_gEq_trans (bt3_gEq_refl (M 0 0))
      (bt3_gEq_symm (qb0_shape_corner _ _ 3 3 qb0_s_PiR_33 qb0_s_PiV_33)))

theorem qb0_comm_PiR_W_0 : mEq (comm4 PiR (W 0)) (mZero 4) := (mEqB_iff _ _).mp (by decide)
theorem qb0_comm_PiR_W_1 : mEq (comm4 PiR (W 1)) (mZero 4) := (mEqB_iff _ _).mp (by decide)
theorem qb0_comm_PiR_W_2 : mEq (comm4 PiR (W 2)) (mZero 4) := (mEqB_iff _ _).mp (by decide)
theorem qb0_comm_PiV_W_0 : mEq (comm4 PiV (W 0)) (mZero 4) := (mEqB_iff _ _).mp (by decide)
theorem qb0_comm_PiV_W_1 : mEq (comm4 PiV (W 1)) (mZero 4) := (mEqB_iff _ _).mp (by decide)
theorem qb0_comm_PiV_W_2 : mEq (comm4 PiV (W 2)) (mZero 4) := (mEqB_iff _ _).mp (by decide)

/-- The symmetric projector commutes with every boost. -/
theorem qb0_comm_PiR_W (i : Fin 3) : mEq (comm4 PiR (W i)) (mZero 4) := by
  match i with
  | ⟨0, _⟩ => exact qb0_comm_PiR_W_0
  | ⟨1, _⟩ => exact qb0_comm_PiR_W_1
  | ⟨2, _⟩ => exact qb0_comm_PiR_W_2

/-- The antisymmetric projector commutes with every boost. -/
theorem qb0_comm_PiV_W (i : Fin 3) : mEq (comm4 PiV (W i)) (mZero 4) := by
  match i with
  | ⟨0, _⟩ => exact qb0_comm_PiV_W_0
  | ⟨1, _⟩ => exact qb0_comm_PiV_W_1
  | ⟨2, _⟩ => exact qb0_comm_PiV_W_2

theorem qb0_comm_W_backward (M : Mat4) (a b : GaussianRat)
    (h : mEq M (mAdd (mScale a PiR) (mScale b PiV))) :
    ∀ i : Fin 3, mEq (comm4 M (W i)) (mZero 4) := by
  intro i
  have hp : mEq (comm4 PiR (W i)) (mZero 4) := qb0_comm_PiR_W i
  have hv : mEq (comm4 PiV (W i)) (mZero 4) := qb0_comm_PiV_W i
  have h1 : mEq (comm4 (mScale a PiR) (W i)) (mZero 4) :=
    bt3_mEq_trans (qb0_comm_scale_l a PiR (W i))
      (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl a) hp) (qb0_mScale_zero a))
  have h2 : mEq (comm4 (mScale b PiV) (W i)) (mZero 4) :=
    bt3_mEq_trans (qb0_comm_scale_l b PiV (W i))
      (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl b) hv) (qb0_mScale_zero b))
  exact bt3_mEq_trans (qb0_comm_congr_l M (mAdd (mScale a PiR) (mScale b PiV)) (W i) h)
    (bt3_mEq_trans (qb0_comm_add_l (mScale a PiR) (mScale b PiV) (W i))
      (bt3_mEq_trans (qb0_mAdd_congr h1 h2) (qb0_mAdd_zero_m (mZero 4))))

theorem T_QB_0_3_W_commutant : T_QB_0_3_W_commutant_stmt := by
  intro M
  constructor
  · intro h
    exact qb0_comm_W_forward M h
  · rintro ⟨a, b, h⟩
    exact qb0_comm_W_backward M a b h

/-! ### The anticommutator against the third boost -/

theorem qb0_anti_congr_r (M X Y : Mat4) (h : mEq X Y) :
    mEq (mAdd (mMul M X) (mMul X M)) (mAdd (mMul M Y) (mMul Y M)) :=
  qb0_mAdd_congr (qb0_mMul_congr (bt3_mEq_refl M) h) (qb0_mMul_congr h (bt3_mEq_refl M))

theorem qb0_anti_W2m (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) :
    mEq (mAdd (mMul M qb0_W2m) (mMul qb0_W2m M)) (mZero 4) :=
  bt3_mEq_trans (qb0_anti_congr_r M qb0_W2m (W 2) qb0_W2m_eq) h2

theorem qb0_anti_entry (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) (a b : Fin 4) :
    gEq (gAdd (gMul (M a b) (qb0_W2m b b)) (gMul (qb0_W2m a a) (M a b))) gZero :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr
    (qb0_mMul_diag_r M qb0_W2m qb0_W2m_diag b a)
    (bt3_diagmul qb0_W2m M qb0_W2m_diag a b))) (qb0_anti_W2m M h2 a b)

theorem qb0_ac_zero_l {x : GaussianRat}
    (h : gEq (gAdd (gMul x gZero) (gMul gOne x)) gZero) : gEq x gZero :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_zero_r x) (bt3_gMul_one_l x)) (bt3_gAdd_zero_l x))) h

theorem qb0_ac_zero_r {x : GaussianRat}
    (h : gEq (gAdd (gMul x gOne) (gMul gZero x)) gZero) : gEq x gZero :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_one_r x) (bt3_gMul_zero_l x)) (bt3_gAdd_zero_r x))) h

theorem qb0_ac_neg_l {x : GaussianRat}
    (h : gEq (gAdd (gMul x (gNeg gOne)) (gMul gZero x)) gZero) : gEq x gZero :=
  gNeg_zero (bt3_gEq_trans (bt3_gEq_symm (bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_neg_one_r x) (bt3_gMul_zero_l x))
    (bt3_gAdd_zero_r (gNeg x)))) h)

theorem qb0_ac_neg_r {x : GaussianRat}
    (h : gEq (gAdd (gMul x gZero) (gMul (gNeg gOne) x)) gZero) : gEq x gZero :=
  gNeg_zero (bt3_gEq_trans (bt3_gEq_symm (bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_zero_r x) (bt3_gMul_neg_one_l x))
    (bt3_gAdd_zero_l (gNeg x)))) h)

theorem qb0_ac_two {x : GaussianRat}
    (h : gEq (gAdd (gMul x gOne) (gMul gOne x)) gZero) : gEq x gZero :=
  qb0_gAdd_self_zero (bt3_gEq_trans (bt3_gEq_symm
    (bt3_gAdd_congr (bt3_gMul_one_r x) (bt3_gMul_one_l x))) h)

theorem qb0_ac_two_neg {x : GaussianRat}
    (h : gEq (gAdd (gMul x (gNeg gOne)) (gMul (gNeg gOne) x)) gZero) : gEq x gZero := by
  have h1 : gEq (gAdd (gMul x (gNeg gOne)) (gMul (gNeg gOne) x))
      (gAdd (gNeg x) (gNeg x)) :=
    bt3_gAdd_congr (bt3_gMul_neg_one_r x) (bt3_gMul_neg_one_l x)
  have h2 : gEq (gAdd (gNeg x) (gNeg x)) (gNeg (gAdd x x)) :=
    bt3_gEq_symm (qb0_gNeg_add x x)
  have h3 : gEq (gNeg (gAdd x x)) gZero :=
    bt3_gEq_trans (bt3_gEq_symm h2) (bt3_gEq_trans (bt3_gEq_symm h1) h)
  exact qb0_gAdd_self_zero (gNeg_zero h3)

theorem qb0_ac_zero_00 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 0 0) gZero :=
  qb0_ac_two (qb0_anti_entry M h2 0 0)

theorem qb0_ac_zero_01 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 0 1) gZero :=
  qb0_ac_zero_l (qb0_anti_entry M h2 0 1)

theorem qb0_ac_zero_02 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 0 2) gZero :=
  qb0_ac_zero_l (qb0_anti_entry M h2 0 2)

theorem qb0_ac_zero_10 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 1 0) gZero :=
  qb0_ac_zero_r (qb0_anti_entry M h2 1 0)

theorem qb0_ac_zero_20 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 2 0) gZero :=
  qb0_ac_zero_r (qb0_anti_entry M h2 2 0)

theorem qb0_ac_zero_13 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 1 3) gZero :=
  qb0_ac_neg_l (qb0_anti_entry M h2 1 3)

theorem qb0_ac_zero_23 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 2 3) gZero :=
  qb0_ac_neg_l (qb0_anti_entry M h2 2 3)

theorem qb0_ac_zero_31 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 3 1) gZero :=
  qb0_ac_neg_r (qb0_anti_entry M h2 3 1)

theorem qb0_ac_zero_32 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 3 2) gZero :=
  qb0_ac_neg_r (qb0_anti_entry M h2 3 2)

theorem qb0_ac_zero_33 (M : Mat4)
    (h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4)) : gEq (M 3 3) gZero :=
  qb0_ac_two_neg (qb0_anti_entry M h2 3 3)

/-! ### The doubled second boost and its two imaginary relations -/

/-- Twice the second boost, with literal entries. -/
def qb0_E0 : Mat4 :=
  fun i j => if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3)
    ∨ (i.val = 2 ∧ j.val = 3) then gNeg gI
  else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 1)
    ∨ (i.val = 3 ∧ j.val = 2) then gI else gZero

theorem qb0_E0_eq : mEq qb0_E0 (mScale (gOfRat qTwo) (W 1)) := (mEqB_iff _ _).mp (by decide)

theorem qb0_anti_scale_r (k : GaussianRat) (M X : Mat4) :
    mEq (mAdd (mMul M (mScale k X)) (mMul (mScale k X) M))
      (mScale k (mAdd (mMul M X) (mMul X M))) :=
  bt3_mEq_trans
    (qb0_mAdd_congr (qb0_mMul_scale_m_r k M X) (qb0_mMul_scale_m_l k X M))
    (bt3_mEq_symm (qb0_mScale_add k (mMul M X) (mMul X M)))

theorem qb0_anti_E0 (M : Mat4)
    (h1 : mEq (mAdd (mMul M (W 1)) (mMul (W 1) M)) (mZero 4)) :
    mEq (mAdd (mMul M qb0_E0) (mMul qb0_E0 M)) (mZero 4) :=
  bt3_mEq_trans (qb0_anti_congr_r M qb0_E0 (mScale (gOfRat qTwo) (W 1)) qb0_E0_eq)
    (bt3_mEq_trans (qb0_anti_scale_r (gOfRat qTwo) M (W 1))
      (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) h1)
        (qb0_mScale_zero (gOfRat qTwo))))

/-- An imaginary unit on the right is the negative imaginary unit on the negated share. -/
theorem qb0_flip_negI (v : GaussianRat) :
    gEq (gMul v gI) (gMul (gNeg gI) (gNeg v)) :=
  bt3_gEq_symm (bt3_gEq_trans (qb0_gMul_neg_r (gNeg gI) v)
    (bt3_gEq_trans (bt3_gNeg_congr (bt3_gMul_comm_l (gNeg gI) v))
      (bt3_gEq_trans (bt3_gNeg_congr (qb0_gMul_neg_r v gI)) (bt3_gNeg_neg_l (gMul v gI)))))

/-- A mixed pair against the imaginary units factors. -/
theorem qb0_negI_pair (u v : GaussianRat) :
    gEq (gAdd (gMul u (gNeg gI)) (gMul v gI)) (gMul (gNeg gI) (gSub u v)) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_comm_l u (gNeg gI)) (qb0_flip_negI v))
    (bt3_gEq_symm (bt3_gMul_distrib_l (gNeg gI) u (gNeg v)))

/-- Three shares against the negative imaginary unit factor. -/
theorem qb0_negI_three (u v w : GaussianRat) :
    gEq (gAdd (gMul (gNeg gI) u) (gAdd (gMul (gNeg gI) v) (gMul (gNeg gI) w)))
      (gMul (gNeg gI) (gAdd u (gAdd v w))) :=
  bt3_gEq_symm (bt3_gEq_trans (bt3_gMul_distrib_l (gNeg gI) u (gAdd v w))
    (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gMul_distrib_l (gNeg gI) v w)))

/-- A mixed pair against the imaginary unit factors. -/
theorem qb0_I_pair (u v : GaussianRat) :
    gEq (gAdd (gMul gI u) (gMul (gNeg gI) v)) (gMul gI (gSub u v)) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gEq_trans (qb0_gMul_neg_l gI v) (bt3_gEq_symm (qb0_gMul_neg_r gI v))))
    (bt3_gEq_symm (bt3_gMul_distrib_l gI u (gNeg v)))

/-- Three shares against the imaginary unit factor. -/
theorem qb0_I_three (u v w : GaussianRat) :
    gEq (gAdd (gMul gI u) (gAdd (gMul gI v) (gMul gI w)))
      (gMul gI (gAdd u (gAdd v w))) :=
  bt3_gEq_symm (bt3_gEq_trans (bt3_gMul_distrib_l gI u (gAdd v w))
    (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gMul_distrib_l gI v w)))

/-- A share against the negative imaginary unit, with the unit absorbed. -/
theorem qb0_negI_absorb (y : GaussianRat) :
    gEq (gMul (gNeg gI) (gMul gI y)) y :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l (gNeg gI) gI y))
    (bt3_gEq_trans (bt3_gMul_congr (by decide : gEq (gMul (gNeg gI) gI) gOne)
      (bt3_gEq_refl y)) (bt3_gMul_one_l y))

/-- A share against the imaginary unit, with the unit absorbed. -/
theorem qb0_I_absorb (y : GaussianRat) :
    gEq (gMul gI (gMul (gNeg gI) y)) y :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l gI (gNeg gI) y))
    (bt3_gEq_trans (bt3_gMul_congr (by decide : gEq (gMul gI (gNeg gI)) gOne)
      (bt3_gEq_refl y)) (bt3_gMul_one_l y))

theorem qb0_negI_cancel {y : GaussianRat} (h : gEq (gMul (gNeg gI) y) gZero) : gEq y gZero :=
  bt3_gEq_trans (bt3_gEq_symm (qb0_I_absorb y))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gI) h) (bt3_gMul_zero_r gI))

theorem qb0_I_cancel {y : GaussianRat} (h : gEq (gMul gI y) gZero) : gEq y gZero :=
  bt3_gEq_trans (bt3_gEq_symm (qb0_negI_absorb y))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gNeg gI)) h) (bt3_gMul_zero_r (gNeg gI)))

theorem qb0_mMul_E0_01 (M : Mat4) :
    gEq (mMul M qb0_E0 0 1) (gAdd (gMul (M 0 0) (gNeg gI)) (gMul (M 0 3) gI)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (gs4_congr (bt3_gEq_refl _) (bt3_gMul_zero_r (M 0 1)) (bt3_gMul_zero_r (M 0 2))
      (bt3_gEq_refl _)) (qb0_sel_A (gMul (M 0 0) (gNeg gI)) (gMul (M 0 3) gI))

theorem qb0_E0_mMul_01 (M : Mat4) :
    gEq (mMul qb0_E0 M 0 1) (gAdd (gMul (gNeg gI) (M 1 1)) (gMul (gNeg gI) (M 2 1))) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (gs4_congr (bt3_gMul_zero_l (M 0 1)) (bt3_gEq_refl _) (bt3_gEq_refl _)
      (bt3_gMul_zero_l (M 3 1))) (qb0_sel_B (gMul (gNeg gI) (M 1 1)) (gMul (gNeg gI) (M 2 1)))

theorem qb0_anti_E0_01 (M : Mat4)
    (h1 : mEq (mAdd (mMul M (W 1)) (mMul (W 1) M)) (mZero 4)) :
    gEq (gMul (gNeg gI) (gAdd (gSub (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1)))) gZero := by
  have e1 : gEq (mAdd (mMul M qb0_E0) (mMul qb0_E0 M) 0 1)
      (gAdd (gAdd (gMul (M 0 0) (gNeg gI)) (gMul (M 0 3) gI))
        (gAdd (gMul (gNeg gI) (M 1 1)) (gMul (gNeg gI) (M 2 1)))) :=
    bt3_gAdd_congr (qb0_mMul_E0_01 M) (qb0_E0_mMul_01 M)
  have e2 : gEq (gAdd (gAdd (gMul (M 0 0) (gNeg gI)) (gMul (M 0 3) gI))
        (gAdd (gMul (gNeg gI) (M 1 1)) (gMul (gNeg gI) (M 2 1))))
      (gAdd (gMul (gNeg gI) (gSub (M 0 0) (M 0 3)))
        (gAdd (gMul (gNeg gI) (M 1 1)) (gMul (gNeg gI) (M 2 1)))) :=
    bt3_gAdd_congr (qb0_negI_pair (M 0 0) (M 0 3)) (bt3_gEq_refl _)
  have e3 : gEq (gAdd (gMul (gNeg gI) (gSub (M 0 0) (M 0 3)))
        (gAdd (gMul (gNeg gI) (M 1 1)) (gMul (gNeg gI) (M 2 1))))
      (gMul (gNeg gI) (gAdd (gSub (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1)))) :=
    qb0_negI_three (gSub (M 0 0) (M 0 3)) (M 1 1) (M 2 1)
  exact bt3_gEq_trans (bt3_gEq_symm e3) (bt3_gEq_trans (bt3_gEq_symm e2)
    (bt3_gEq_trans (bt3_gEq_symm e1) (qb0_anti_E0 M h1 0 1)))

/-- A four-term matrix sum may be regrouped as the sum of its two pairs, swapped. -/
theorem qb0_mAdd_mid (A B C D : Mat4) :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd (mAdd A C) (mAdd B D)) :=
  fun i j => qb0_gAdd_mid (A i j) (B i j) (C i j) (D i j)

theorem qb0_mMul_E0_10 (M : Mat4) :
    gEq (mMul M qb0_E0 1 0) (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI)) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (gs4_congr (bt3_gMul_zero_r (M 1 0)) (bt3_gEq_refl _) (bt3_gEq_refl _)
      (bt3_gMul_zero_r (M 1 3))) (qb0_sel_B (gMul (M 1 1) gI) (gMul (M 1 2) gI))

theorem qb0_E0_mMul_10 (M : Mat4) :
    gEq (mMul qb0_E0 M 1 0) (gAdd (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0))) := by
  rw [bt3_mMul_expand]
  exact bt3_gEq_trans
    (gs4_congr (bt3_gEq_refl _) (bt3_gMul_zero_l (M 1 0)) (bt3_gMul_zero_l (M 2 0))
      (bt3_gEq_refl _)) (qb0_sel_A (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0)))

theorem qb0_anti_E0_10 (M : Mat4)
    (h1 : mEq (mAdd (mMul M (W 1)) (mMul (W 1) M)) (mZero 4)) :
    gEq (gMul gI (gAdd (gSub (M 0 0) (M 3 0)) (gAdd (M 1 1) (M 1 2)))) gZero := by
  have e1 : gEq (mAdd (mMul M qb0_E0) (mMul qb0_E0 M) 1 0)
      (gAdd (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI))
        (gAdd (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0)))) :=
    bt3_gAdd_congr (qb0_mMul_E0_10 M) (qb0_E0_mMul_10 M)
  have e2 : gEq (gAdd (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI))
        (gAdd (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0))))
      (gAdd (gAdd (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0)))
        (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI))) :=
    bt3_gAdd_comm_l (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI))
      (gAdd (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0)))
  have e3 : gEq (gAdd (gAdd (gMul gI (M 0 0)) (gMul (gNeg gI) (M 3 0)))
        (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI)))
      (gAdd (gMul gI (gSub (M 0 0) (M 3 0)))
        (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI))) :=
    bt3_gAdd_congr (qb0_I_pair (M 0 0) (M 3 0)) (bt3_gEq_refl _)
  have e4 : gEq (gAdd (gMul gI (gSub (M 0 0) (M 3 0)))
        (gAdd (gMul (M 1 1) gI) (gMul (M 1 2) gI)))
      (gAdd (gMul gI (gSub (M 0 0) (M 3 0)))
        (gAdd (gMul gI (M 1 1)) (gMul gI (M 1 2)))) :=
    bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gAdd_congr (bt3_gMul_comm_l (M 1 1) gI) (bt3_gMul_comm_l (M 1 2) gI))
  have e5 : gEq (gAdd (gMul gI (gSub (M 0 0) (M 3 0)))
        (gAdd (gMul gI (M 1 1)) (gMul gI (M 1 2))))
      (gMul gI (gAdd (gSub (M 0 0) (M 3 0)) (gAdd (M 1 1) (M 1 2)))) :=
    qb0_I_three (gSub (M 0 0) (M 3 0)) (M 1 1) (M 1 2)
  exact bt3_gEq_trans (bt3_gEq_symm e5) (bt3_gEq_trans (bt3_gEq_symm e4)
    (bt3_gEq_trans (bt3_gEq_symm e3) (bt3_gEq_trans (bt3_gEq_symm e2)
      (bt3_gEq_trans (bt3_gEq_symm e1) (qb0_anti_E0 M h1 1 0)))))

/-! ### The two cancellations the anticommutant needs -/

/-- A common right summand cancels. -/
theorem qb0_gAdd_cancel_r {x y z : GaussianRat}
    (h : gEq (gAdd y x) (gAdd z x)) : gEq y z :=
  qb0_gAdd_cancel_l (bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_comm_l y x))
    (bt3_gEq_trans h (bt3_gAdd_comm_l z x)))

/-- The two sides of an equation against a negation swap. -/
theorem qb0_eq_neg_swap {x y : GaussianRat} (h : gEq x (gNeg y)) : gEq y (gNeg x) :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gNeg_neg_l y)) (bt3_gNeg_congr (bt3_gEq_symm h))

/-- A matrix entry equal to its own negation vanishes. -/
theorem qb0_self_neg_zero {x : GaussianRat} (h : gEq x (gNeg x)) : gEq x gZero :=
  ⟨sp_imag_self_zero x.1 h.1, sp_imag_self_zero x.2 h.2⟩

/-- The two boost equations at the first entry kill the far corner. -/
theorem qb0_anti_z03 (M : Mat4)
    (d01 : gEq (gAdd (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1))) gZero)
    (e01 : gEq (gAdd (gAdd (M 0 0) (gNeg (M 0 3))) (gAdd (M 1 1) (M 2 1))) gZero) :
    gEq (M 0 3) gZero := by
  have h : gEq (gAdd (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1)))
      (gAdd (gAdd (M 0 0) (gNeg (M 0 3))) (gAdd (M 1 1) (M 2 1))) :=
    bt3_gEq_trans d01 (bt3_gEq_symm e01)
  exact qb0_self_neg_zero (qb0_gAdd_cancel_l (qb0_gAdd_cancel_r h))

/-- The third diagonal equation reads the central sum against the origin entry. -/
theorem qb0_anti_zerocentral (M : Mat4)
    (d13 : gEq (gAdd (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 3) (M 3 3))) gZero)
    (z03 : gEq (M 0 3) gZero) (z33 : gEq (M 3 3) gZero) :
    gEq (gAdd (M 1 1) (M 1 2)) gZero := by
  have h1 : gEq (gAdd (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 3) (M 3 3)))
      (gAdd (gAdd (M 1 1) (M 1 2)) gZero) :=
    bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gEq_trans (bt3_gAdd_congr z03 z33) (bt3_gAdd_zero_l gZero))
  have h2 : gEq (gAdd (gAdd (M 1 1) (M 1 2)) gZero) (gAdd (M 1 1) (M 1 2)) :=
    bt3_gAdd_zero_r _
  exact bt3_gEq_trans (bt3_gEq_symm h2) (bt3_gEq_trans (bt3_gEq_symm h1) d13)

/-- A vanishing central sum against its first entry. -/
theorem qb0_anti_e12 (M : Mat4) (hc : gEq (gAdd (M 1 1) (M 1 2)) gZero) :
    gEq (M 1 2) (gNeg (M 1 1)) := by
  have hn : gEq (gNeg (gNeg (M 1 2))) (M 1 2) := bt3_gNeg_neg_l (M 1 2)
  have hh : gEq (gAdd (M 1 1) (gNeg (gNeg (M 1 2)))) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) hn) hc
  exact qb0_eq_neg_swap (bt3_gSub_eq_of_zero (M 1 1) (gNeg (M 1 2)) hh)

/-- The central sum in terms of the first entry. -/
theorem qb0_anti_central_neg (M : Mat4) (e12 : gEq (M 1 2) (gNeg (M 1 1))) :
    gEq (gAdd (M 1 1) (M 1 2)) gZero :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) e12) (bt3_gSub_self (M 1 1))

/-! ### The anticommutant of the three boosts -/

theorem qb0_gNeg_inj {u v : GaussianRat} (h : gEq (gNeg u) (gNeg v)) : gEq u v :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gNeg_neg_l u))
    (bt3_gEq_trans (bt3_gNeg_congr h) (bt3_gNeg_neg_l v))

theorem qb0_gMul_two_half (y : GaussianRat) :
    gEq (gMul (gMul (gOfRat qTwo) y) gHalf) y :=
  bt3_gEq_trans (bt3_gMul_assoc_l (gOfRat qTwo) y gHalf)
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_comm_l y gHalf))
      (bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l (gOfRat qTwo) gHalf y))
        (bt3_gEq_trans (bt3_gMul_congr (by decide : gEq (gMul (gOfRat qTwo) gHalf) gOne)
          (bt3_gEq_refl y)) (bt3_gMul_one_l y))))

theorem qb0_gMul_two_neghalf (y : GaussianRat) :
    gEq (gMul (gMul (gOfRat qTwo) y) (gNeg gHalf)) (gNeg y) :=
  bt3_gEq_trans (qb0_gMul_neg_r (gMul (gOfRat qTwo) y) gHalf)
    (bt3_gNeg_congr (qb0_gMul_two_half y))

theorem qb0_shape_piV_half (c : GaussianRat) (i j : Fin 4) (h : gEq (PiV i j) gHalf) :
    gEq (mScale c PiV i j) (gMul c gHalf) :=
  bt3_gMul_congr (bt3_gEq_refl c) h

theorem qb0_shape_piV_neghalf (c : GaussianRat) (i j : Fin 4)
    (h : gEq (PiV i j) (gNeg gHalf)) :
    gEq (mScale c PiV i j) (gMul c (gNeg gHalf)) :=
  bt3_gMul_congr (bt3_gEq_refl c) h

theorem qb0_shape_piV_zero (c : GaussianRat) (i j : Fin 4) (h : gEq (PiV i j) gZero) :
    gEq (mScale c PiV i j) gZero :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl c) h) (bt3_gMul_zero_r c)

theorem qb0_anti_D0 (M : Mat4)
    (h0 : mEq (mAdd (mMul M (W 0)) (mMul (W 0) M)) (mZero 4)) :
    mEq (mAdd (mMul M qb0_D0) (mMul qb0_D0 M)) (mZero 4) :=
  bt3_mEq_trans (qb0_anti_congr_r M qb0_D0 (mScale (gOfRat qTwo) (W 0)) qb0_D0_eq)
    (bt3_mEq_trans (qb0_anti_scale_r (gOfRat qTwo) M (W 0))
      (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) h0)
        (qb0_mScale_zero (gOfRat qTwo))))

theorem qb0_anti_congr_l (X Y Z : Mat4) (h : mEq X Y) :
    mEq (mAdd (mMul X Z) (mMul Z X)) (mAdd (mMul Y Z) (mMul Z Y)) :=
  qb0_mAdd_congr (qb0_mMul_congr h (bt3_mEq_refl Z)) (qb0_mMul_congr (bt3_mEq_refl Z) h)

theorem qb0_anti_add_l (X Y Z : Mat4) :
    mEq (mAdd (mMul (mAdd X Y) Z) (mMul Z (mAdd X Y)))
      (mAdd (mAdd (mMul X Z) (mMul Z X)) (mAdd (mMul Y Z) (mMul Z Y))) :=
  bt3_mEq_trans (qb0_mAdd_congr (qb0_mMul_add_l X Y Z) (qb0_mMul_add_r Z X Y))
    (qb0_mAdd_mid (mMul X Z) (mMul Y Z) (mMul Z X) (mMul Z Y))

theorem qb0_anti_scale_l (k : GaussianRat) (X Z : Mat4) :
    mEq (mAdd (mMul (mScale k X) Z) (mMul Z (mScale k X)))
      (mScale k (mAdd (mMul X Z) (mMul Z X))) :=
  bt3_mEq_trans (qb0_mAdd_congr (qb0_mMul_scale_m_l k X Z) (qb0_mMul_scale_m_r k Z X))
    (bt3_mEq_symm (qb0_mScale_add k (mMul X Z) (mMul Z X)))

theorem qb0_anti_PiV_W_0 : mEq (mAdd (mMul PiV (W 0)) (mMul (W 0) PiV)) (mZero 4) :=
  (mEqB_iff _ _).mp (by decide)
theorem qb0_anti_PiV_W_1 : mEq (mAdd (mMul PiV (W 1)) (mMul (W 1) PiV)) (mZero 4) :=
  (mEqB_iff _ _).mp (by decide)
theorem qb0_anti_PiV_W_2 : mEq (mAdd (mMul PiV (W 2)) (mMul (W 2) PiV)) (mZero 4) :=
  (mEqB_iff _ _).mp (by decide)

theorem qb0_anti_PiV_W (i : Fin 3) :
    mEq (mAdd (mMul PiV (W i)) (mMul (W i) PiV)) (mZero 4) := by
  match i with
  | ⟨0, _⟩ => exact qb0_anti_PiV_W_0
  | ⟨1, _⟩ => exact qb0_anti_PiV_W_1
  | ⟨2, _⟩ => exact qb0_anti_PiV_W_2

/-- A vanishing sum of two shares reads the second as the negative of the first. -/
theorem qb0_neg_of_sum (x y : GaussianRat) (h : gEq (gAdd x y) gZero) : gEq y (gNeg x) := by
  have hh : gEq (gAdd x (gNeg (gNeg y))) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x) (bt3_gNeg_neg_l y)) h
  exact qb0_eq_neg_swap (bt3_gSub_eq_of_zero x (gNeg y) hh)

/-- A vanishing share entering a sum disappears. -/
theorem qb0_add_zero_g {a b : GaussianRat} (h : gEq a gZero) : gEq (gAdd a b) b :=
  bt3_gEq_trans (bt3_gAdd_congr h (bt3_gEq_refl b)) (bt3_gAdd_zero_l b)

theorem qb0_anti_forward (M : Mat4)
    (h : ∀ i : Fin 3, mEq (mAdd (mMul M (W i)) (mMul (W i) M)) (mZero 4)) :
    ∃ c : GaussianRat, mEq M (mScale c PiV) := by
  have h0 : mEq (mAdd (mMul M (W 0)) (mMul (W 0) M)) (mZero 4) := h 0
  have h1 : mEq (mAdd (mMul M (W 1)) (mMul (W 1) M)) (mZero 4) := h 1
  have h2 : mEq (mAdd (mMul M (W 2)) (mMul (W 2) M)) (mZero 4) := h 2
  have az00 : gEq (M 0 0) gZero := qb0_ac_zero_00 M h2
  have az01 : gEq (M 0 1) gZero := qb0_ac_zero_01 M h2
  have az02 : gEq (M 0 2) gZero := qb0_ac_zero_02 M h2
  have az10 : gEq (M 1 0) gZero := qb0_ac_zero_10 M h2
  have az20 : gEq (M 2 0) gZero := qb0_ac_zero_20 M h2
  have az13 : gEq (M 1 3) gZero := qb0_ac_zero_13 M h2
  have az23 : gEq (M 2 3) gZero := qb0_ac_zero_23 M h2
  have az31 : gEq (M 3 1) gZero := qb0_ac_zero_31 M h2
  have az32 : gEq (M 3 2) gZero := qb0_ac_zero_32 M h2
  have az33 : gEq (M 3 3) gZero := qb0_ac_zero_33 M h2
  have hD : mEq (mAdd (mMul M qb0_D0) (mMul qb0_D0 M)) (mZero 4) := qb0_anti_D0 M h0
  have d01 : gEq (gAdd (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1))) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr (qb0_mMul_D0_01 M) (qb0_D0_mMul_01 M)))
      (hD 0 1)
  have d02 : gEq (gAdd (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 2) (M 2 2))) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr (qb0_mMul_D0_02 M) (qb0_D0_mMul_02 M)))
      (hD 0 2)
  have d10 : gEq (gAdd (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 0) (M 3 0))) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr (qb0_mMul_D0_10 M) (qb0_D0_mMul_10 M)))
      (hD 1 0)
  have d13 : gEq (gAdd (gAdd (M 1 1) (M 1 2)) (gAdd (M 0 3) (M 3 3))) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr (qb0_mMul_D0_13 M) (qb0_D0_mMul_13 M)))
      (hD 1 3)
  have e01c : gEq (gAdd (gSub (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1))) gZero :=
    qb0_negI_cancel (qb0_anti_E0_01 M h1)
  have e10c : gEq (gAdd (gSub (M 0 0) (M 3 0)) (gAdd (M 1 1) (M 1 2))) gZero :=
    qb0_I_cancel (qb0_anti_E0_10 M h1)
  have z03 : gEq (M 0 3) gZero := qb0_anti_z03 M d01 e01c
  have hc : gEq (gAdd (M 1 1) (M 1 2)) gZero := qb0_anti_zerocentral M d13 z03 az33
  have e12 : gEq (M 1 2) (gNeg (M 1 1)) := qb0_anti_e12 M hc
  have hcn : gEq (gAdd (M 1 1) (M 1 2)) gZero := qb0_anti_central_neg M e12
  have d10a : gEq (gAdd (M 0 0) (M 3 0)) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (qb0_add_zero_g hcn)) d10
  have e10a : gEq (gSub (M 0 0) (M 3 0)) gZero := by
    have b1 : gEq (gAdd (gSub (M 0 0) (M 3 0)) (gAdd (M 1 1) (M 1 2)))
        (gAdd (gSub (M 0 0) (M 3 0)) gZero) :=
      bt3_gAdd_congr (bt3_gEq_refl _) hcn
    have b2 : gEq (gAdd (gSub (M 0 0) (M 3 0)) gZero) (gSub (M 0 0) (M 3 0)) :=
      bt3_gAdd_zero_r _
    exact bt3_gEq_trans (bt3_gEq_symm b2) (bt3_gEq_trans (bt3_gEq_symm b1) e10c)
  have m0 : gEq (M 0 0) (M 3 0) := bt3_gSub_eq_of_zero (M 0 0) (M 3 0) e10a
  have z00 : gEq (M 0 0) gZero :=
    qb0_gAdd_self_zero (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) m0) d10a)
  have z30 : gEq (M 3 0) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_zero_l (M 3 0)))
      (bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_congr z00 (bt3_gEq_refl (M 3 0)))) d10a)
  have e01z : gEq (gAdd (M 0 0) (gAdd (M 1 1) (M 2 1))) gZero := by
    have b1 : gEq (gAdd (gSub (M 0 0) (M 0 3)) (gAdd (M 1 1) (M 2 1)))
        (gAdd (gSub (M 0 0) gZero) (gAdd (M 1 1) (M 2 1))) :=
      bt3_gAdd_congr (gSub_congr (bt3_gEq_refl _) z03) (bt3_gEq_refl _)
    have b2 : gEq (gSub (M 0 0) gZero) (M 0 0) :=
      bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) bt3_gNeg_zero)
        (bt3_gAdd_zero_r (M 0 0))
    have b3 : gEq (gAdd (gSub (M 0 0) gZero) (gAdd (M 1 1) (M 2 1)))
        (gAdd (M 0 0) (gAdd (M 1 1) (M 2 1))) :=
      bt3_gAdd_congr b2 (bt3_gEq_refl _)
    exact bt3_gEq_trans (bt3_gEq_symm b3) (bt3_gEq_trans (bt3_gEq_symm b1) e01c)
  have hT : gEq (gAdd (M 1 1) (M 2 1)) gZero := by
    have b1 : gEq (gAdd (M 0 0) (gAdd (M 1 1) (M 2 1)))
        (gAdd gZero (gAdd (M 1 1) (M 2 1))) :=
      bt3_gAdd_congr z00 (bt3_gEq_refl _)
    have b2 : gEq (gAdd gZero (gAdd (M 1 1) (M 2 1))) (gAdd (M 1 1) (M 2 1)) :=
      bt3_gAdd_zero_l _
    exact bt3_gEq_trans (bt3_gEq_symm b2) (bt3_gEq_trans (bt3_gEq_symm b1) e01z)
  have e21 : gEq (M 2 1) (gNeg (M 1 1)) := qb0_neg_of_sum (M 1 1) (M 2 1) hT
  have hS : gEq (gAdd (M 1 2) (M 2 2)) gZero := by
    have b1 : gEq (gAdd (gAdd (M 0 0) (M 0 3)) (gAdd (M 1 2) (M 2 2)))
        (gAdd (gAdd gZero gZero) (gAdd (M 1 2) (M 2 2))) :=
      bt3_gAdd_congr (bt3_gAdd_congr z00 z03) (bt3_gEq_refl _)
    have b2 : gEq (gAdd (gAdd gZero gZero) (gAdd (M 1 2) (M 2 2)))
        (gAdd gZero (gAdd (M 1 2) (M 2 2))) :=
      bt3_gAdd_congr (bt3_gAdd_zero_l gZero) (bt3_gEq_refl _)
    have b3 : gEq (gAdd gZero (gAdd (M 1 2) (M 2 2))) (gAdd (M 1 2) (M 2 2)) :=
      bt3_gAdd_zero_l _
    exact bt3_gEq_trans (bt3_gEq_symm b3) (bt3_gEq_trans (bt3_gEq_symm b2)
      (bt3_gEq_trans (bt3_gEq_symm b1) d02))
  have e22 : gEq (M 2 2) (M 1 1) :=
    bt3_gEq_trans (qb0_neg_of_sum (M 1 2) (M 2 2) hS)
      (bt3_gEq_trans (bt3_gNeg_congr e12) (bt3_gNeg_neg_l (M 1 1)))
  refine ⟨gMul (gOfRat qTwo) (M 1 1), ?_⟩
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans az00 (bt3_gEq_symm (qb0_shape_piV_zero _ 0 0 (by decide)))
  | ⟨0, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans az01 (bt3_gEq_symm (qb0_shape_piV_zero _ 0 1 (by decide)))
  | ⟨0, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans az02 (bt3_gEq_symm (qb0_shape_piV_zero _ 0 2 (by decide)))
  | ⟨0, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans z03 (bt3_gEq_symm (qb0_shape_piV_zero _ 0 3 (by decide)))
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans az10 (bt3_gEq_symm (qb0_shape_piV_zero _ 1 0 (by decide)))
  | ⟨1, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans (bt3_gEq_refl (M 1 1)) (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_piV_half _ 1 1 qb0_s_PiV_11) (qb0_gMul_two_half (M 1 1))))
  | ⟨1, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans e12 (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_piV_neghalf _ 1 2 qb0_s_PiV_12) (qb0_gMul_two_neghalf (M 1 1))))
  | ⟨1, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans az13 (bt3_gEq_symm (qb0_shape_piV_zero _ 1 3 (by decide)))
  | ⟨2, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans az20 (bt3_gEq_symm (qb0_shape_piV_zero _ 2 0 (by decide)))
  | ⟨2, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans e21 (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_piV_neghalf _ 2 1 qb0_s_PiV_21) (qb0_gMul_two_neghalf (M 1 1))))
  | ⟨2, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans e22 (bt3_gEq_symm (bt3_gEq_trans
      (qb0_shape_piV_half _ 2 2 qb0_s_PiV_22) (qb0_gMul_two_half (M 1 1))))
  | ⟨2, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans az23 (bt3_gEq_symm (qb0_shape_piV_zero _ 2 3 (by decide)))
  | ⟨3, _⟩, ⟨0, _⟩ =>
    exact bt3_gEq_trans z30 (bt3_gEq_symm (qb0_shape_piV_zero _ 3 0 (by decide)))
  | ⟨3, _⟩, ⟨1, _⟩ =>
    exact bt3_gEq_trans az31 (bt3_gEq_symm (qb0_shape_piV_zero _ 3 1 (by decide)))
  | ⟨3, _⟩, ⟨2, _⟩ =>
    exact bt3_gEq_trans az32 (bt3_gEq_symm (qb0_shape_piV_zero _ 3 2 (by decide)))
  | ⟨3, _⟩, ⟨3, _⟩ =>
    exact bt3_gEq_trans az33 (bt3_gEq_symm (qb0_shape_piV_zero _ 3 3 (by decide)))

theorem qb0_anti_backward (M : Mat4) (c : GaussianRat) (h : mEq M (mScale c PiV)) :
    ∀ i : Fin 3, mEq (mAdd (mMul M (W i)) (mMul (W i) M)) (mZero 4) := by
  intro i
  have hp : mEq (mAdd (mMul PiV (W i)) (mMul (W i) PiV)) (mZero 4) := qb0_anti_PiV_W i
  have h1 : mEq (mAdd (mMul (mScale c PiV) (W i)) (mMul (W i) (mScale c PiV)))
      (mZero 4) :=
    bt3_mEq_trans (qb0_anti_scale_l c PiV (W i))
      (bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl c) hp) (qb0_mScale_zero c))
  exact bt3_mEq_trans (qb0_anti_congr_l M (mScale c PiV) (W i) h) h1

theorem T_QB_0_3_W_anticommutant : T_QB_0_3_W_anticommutant_stmt := by
  intro M
  constructor
  · intro h
    exact qb0_anti_forward M h
  · rintro ⟨c, h⟩
    exact qb0_anti_backward M c h

end QB0

end Qubiticks