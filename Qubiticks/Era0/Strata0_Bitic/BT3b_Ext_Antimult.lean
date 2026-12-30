import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-!
Era 0 - Strata 0 (Bitic) - T.BT.3: the twist reverses products.

The twist is the signed permutation C = qTwist4, so T_op X = C * X^T * C, and the
anti-multiplicativity C * (X Y)^T * C = (C * Y^T * C) * (C * X^T * C) is, after the
four sums are expanded entry by entry, the cancellation of the two middle signs
cst k * cst k = 1 together with a four-factor reassociation.  Every step of the
reorganisation is a lemma application (associativity, commutativity, the sign laws
and the distributive law) so no product of three or more symbolic factors is ever
handed to the normaliser, and the two four-term sums are matched by the index
mirror k |-> bt3_cm k.
-/

namespace Qubiticks

set_option maxHeartbeats 200000 in
/-- Negation in front of the left factor of a product. -/
theorem bt3_gMul_neg_l (a b : GaussianRat) : gEq (gMul (gNeg a) b) (gNeg (gMul a b)) :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_symm (bt3_gMul_neg_one_l a)) (bt3_gEq_refl b))
    (bt3_gEq_trans (bt3_gMul_assoc_l (gNeg gOne) a b) (bt3_gMul_neg_one_l (gMul a b)))

set_option maxHeartbeats 200000 in
/-- Negation in front of the right factor of a product. -/
theorem bt3_gMul_neg_r (a b : GaussianRat) : gEq (gMul a (gNeg b)) (gNeg (gMul a b)) :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl a) (bt3_gEq_symm (bt3_gMul_neg_one_r b)))
    (bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l a b (gNeg gOne)))
      (bt3_gMul_neg_one_r (gMul a b)))

set_option maxHeartbeats 200000 in
/-- The two negations of a product cancel. -/
theorem bt3_gMul_neg_neg (a b : GaussianRat) : gEq (gMul (gNeg a) (gNeg b)) (gMul a b) :=
  bt3_gEq_trans (bt3_gMul_neg_l a (gNeg b))
    (bt3_gEq_trans (bt3_gNeg_congr (bt3_gMul_neg_r a b)) (bt3_gNeg_neg_l (gMul a b)))

set_option maxHeartbeats 200000 in
/-- The four-factor reassociation: the outer scalars can be moved past the middle
pair, which is what lets the two signs of the twist product sit next to each other. -/
theorem bt3_swap_mid (c d x y : GaussianRat) :
    gEq (gMul (gMul c y) (gMul x d)) (gMul (gMul c (gMul x y)) d) :=
  bt3_gEq_trans (bt3_gMul_assoc_l c y (gMul x d))
    (bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl c) (bt3_gEq_symm (bt3_gMul_assoc_l y x d)))
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl c)
          (bt3_gMul_congr (bt3_gMul_comm_l y x) (bt3_gEq_refl d)))
        (bt3_gEq_symm (bt3_gMul_assoc_l c (gMul x y) d))))

set_option maxHeartbeats 400000 in
/-- One summand of the twist product: a plus-or-minus-one factor standing between
the two matrix entries collapses, and the two outer scalars close up again.  This
is the whole scalar content of anti-multiplicativity. -/
theorem bt3_term_gen (c d w x y : GaussianRat) (hw : gEq w gOne ∨ gEq w (gNeg gOne)) :
    gEq (gMul (gMul (gMul c y) w) (gMul (gMul w x) d)) (gMul (gMul c (gMul x y)) d) := by
  rcases hw with hw | hw
  · refine bt3_gEq_trans (bt3_gMul_congr
      (bt3_gMul_congr (bt3_gEq_refl (gMul c y)) hw)
      (bt3_gMul_congr (bt3_gMul_congr hw (bt3_gEq_refl x)) (bt3_gEq_refl d))) ?_
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_one_r (gMul c y))
      (bt3_gMul_congr (bt3_gMul_one_l x) (bt3_gEq_refl d))) ?_
    exact bt3_swap_mid c d x y
  · refine bt3_gEq_trans (bt3_gMul_congr
      (bt3_gMul_congr (bt3_gEq_refl (gMul c y)) hw)
      (bt3_gMul_congr (bt3_gMul_congr hw (bt3_gEq_refl x)) (bt3_gEq_refl d))) ?_
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_neg_one_r (gMul c y))
      (bt3_gMul_congr (bt3_gMul_neg_one_l x) (bt3_gEq_refl d))) ?_
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gNeg (gMul c y)))
      (bt3_gMul_neg_l x d)) ?_
    refine bt3_gEq_trans (bt3_gMul_neg_neg (gMul c y) (gMul x d)) ?_
    exact bt3_swap_mid c d x y

set_option maxHeartbeats 400000 in
/-- Multiplication distributes over a four-term sum on the left. -/
theorem bt3_gMul_dist4_l (c a0 a1 a2 a3 : GaussianRat) :
    gEq (gMul c (gAdd a0 (gAdd a1 (gAdd a2 (gAdd a3 gZero)))))
      (gAdd (gMul c a0)
        (gAdd (gMul c a1) (gAdd (gMul c a2) (gAdd (gMul c a3) gZero)))) := by
  refine bt3_gEq_trans (bt3_gMul_distrib_l c a0 (gAdd a1 (gAdd a2 (gAdd a3 gZero)))) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (gMul c a0)) ?_
  refine bt3_gEq_trans (bt3_gMul_distrib_l c a1 (gAdd a2 (gAdd a3 gZero))) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (gMul c a1)) ?_
  refine bt3_gEq_trans (bt3_gMul_distrib_l c a2 (gAdd a3 gZero)) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (gMul c a2)) ?_
  refine bt3_gEq_trans (bt3_gMul_distrib_l c a3 gZero) ?_
  exact bt3_gAdd_congr (bt3_gEq_refl (gMul c a3)) (bt3_gMul_zero_r c)

set_option maxHeartbeats 400000 in
/-- Multiplication distributes over a four-term sum on the right. -/
theorem bt3_gMul_dist4_d (d a0 a1 a2 a3 : GaussianRat) :
    gEq (gMul (gAdd a0 (gAdd a1 (gAdd a2 (gAdd a3 gZero)))) d)
      (gAdd (gMul a0 d)
        (gAdd (gMul a1 d) (gAdd (gMul a2 d) (gAdd (gMul a3 d) gZero)))) := by
  refine bt3_gEq_trans (bt3_gMul_distrib_r d a0 (gAdd a1 (gAdd a2 (gAdd a3 gZero)))) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (gMul a0 d)) ?_
  refine bt3_gEq_trans (bt3_gMul_distrib_r d a1 (gAdd a2 (gAdd a3 gZero))) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (gMul a1 d)) ?_
  refine bt3_gEq_trans (bt3_gMul_distrib_r d a2 (gAdd a3 gZero)) ?_
  refine bt3_gAdd_congr (bt3_gEq_refl (gMul a2 d)) ?_
  refine bt3_gEq_trans (bt3_gMul_distrib_r d a3 gZero) ?_
  exact bt3_gAdd_congr (bt3_gEq_refl (gMul a3 d)) (bt3_gMul_zero_l d)

set_option maxHeartbeats 400000 in
/-- The scalar pair (c, d) can be pushed into a four-term sum and pulled out again. -/
theorem bt3_dist4 (c d a0 a1 a2 a3 : GaussianRat) :
    gEq (gMul (gMul c (gAdd a0 (gAdd a1 (gAdd a2 (gAdd a3 gZero))))) d)
      (gAdd (gMul (gMul c a0) d)
        (gAdd (gMul (gMul c a1) d)
          (gAdd (gMul (gMul c a2) d) (gAdd (gMul (gMul c a3) d) gZero)))) :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_dist4_l c a0 a1 a2 a3) (bt3_gEq_refl d))
    (bt3_gMul_dist4_d d (gMul c a0) (gMul c a1) (gMul c a2) (gMul c a3))

set_option maxHeartbeats 400000 in
/-- The two heads of a two-term sum swap places above a common tail. -/
theorem bt3_gAdd_swap_l (x y t : GaussianRat) :
    gEq (gAdd x (gAdd y t)) (gAdd y (gAdd x t)) :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_assoc_l x y t))
    (bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_comm_l x y) (bt3_gEq_refl t))
      (bt3_gAdd_assoc_l y x t))

set_option maxHeartbeats 400000 in
/-- The four-term sum with a zero tail, read backwards. -/
theorem bt3_gAdd_rev4 (a b c d : GaussianRat) :
    gEq (gAdd a (gAdd b (gAdd c (gAdd d gZero))))
      (gAdd d (gAdd c (gAdd b (gAdd a gZero)))) :=
  bt3_gEq_trans (bt3_gAdd_swap_l a b (gAdd c (gAdd d gZero)))
    (bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl b) (bt3_gAdd_swap_l a c (gAdd d gZero)))
      (bt3_gEq_trans
        (bt3_gAdd_congr (bt3_gEq_refl b)
          (bt3_gAdd_congr (bt3_gEq_refl c) (bt3_gAdd_swap_l a d gZero)))
        (bt3_gEq_trans (bt3_gAdd_swap_l b c (gAdd d (gAdd a gZero)))
          (bt3_gEq_trans
            (bt3_gAdd_congr (bt3_gEq_refl c) (bt3_gAdd_swap_l b d (gAdd a gZero)))
            (bt3_gAdd_swap_l c d (gAdd b (gAdd a gZero)))))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
/-- The twist reverses products. -/
theorem T_BT_3_3_Top_antimult : T_BT_3_3_Top_antimult_stmt := by
  intro X Y i j
  let A : Fin 4 → GaussianRat := fun m => gMul (X (bt3_cm j) m) (Y m (bt3_cm i))
  let S : GaussianRat := gAdd (A 0) (gAdd (A 1) (gAdd (A 2) (gAdd (A 3) gZero)))
  let RT : Fin 4 → GaussianRat := fun k =>
    gMul (gMul (gMul (bt3_cst i) (Y (bt3_cm k) (bt3_cm i))) (bt3_cst k))
      (gMul (gMul (bt3_cst k) (X (bt3_cm j) (bt3_cm k))) (bt3_cst j))
  let R : GaussianRat := gAdd (RT 0) (gAdd (RT 1) (gAdd (RT 2) (gAdd (RT 3) gZero)))
  have hL : gEq (T_op (mMul X Y) i j) (gMul (gMul (bt3_cst i) S) (bt3_cst j)) := by
    refine bt3_gEq_trans (bt3_Top_apply (mMul X Y) i j) ?_
    refine bt3_gMul_congr
      (bt3_gMul_congr (bt3_gEq_refl (bt3_cst i)) ?_) (bt3_gEq_refl (bt3_cst j))
    rw [bt3_mMul_expand]
    exact bt3_gEq_refl _
  have hR : gEq (mMul (T_op Y) (T_op X) i j) R := by
    rw [bt3_mMul_expand]
    refine bt3_gAdd_congr (bt3_gMul_congr (bt3_Top_apply Y i 0) (bt3_Top_apply X 0 j)) ?_
    refine bt3_gAdd_congr (bt3_gMul_congr (bt3_Top_apply Y i 1) (bt3_Top_apply X 1 j)) ?_
    refine bt3_gAdd_congr (bt3_gMul_congr (bt3_Top_apply Y i 2) (bt3_Top_apply X 2 j)) ?_
    refine bt3_gAdd_congr (bt3_gMul_congr (bt3_Top_apply Y i 3) (bt3_Top_apply X 3 j)) ?_
    exact bt3_gEq_refl gZero
  have hdist : gEq (gMul (gMul (bt3_cst i) S) (bt3_cst j))
      (gAdd (gMul (gMul (bt3_cst i) (A 0)) (bt3_cst j))
        (gAdd (gMul (gMul (bt3_cst i) (A 1)) (bt3_cst j))
          (gAdd (gMul (gMul (bt3_cst i) (A 2)) (bt3_cst j))
            (gAdd (gMul (gMul (bt3_cst i) (A 3)) (bt3_cst j)) gZero)))) :=
    bt3_dist4 (bt3_cst i) (bt3_cst j) (A 0) (A 1) (A 2) (A 3)
  have hterm : gEq R
      (gAdd (gMul (gMul (bt3_cst i) (A (bt3_cm 0))) (bt3_cst j))
        (gAdd (gMul (gMul (bt3_cst i) (A (bt3_cm 1))) (bt3_cst j))
          (gAdd (gMul (gMul (bt3_cst i) (A (bt3_cm 2))) (bt3_cst j))
            (gAdd (gMul (gMul (bt3_cst i) (A (bt3_cm 3))) (bt3_cst j)) gZero)))) :=
    bt3_gAdd_congr
      (bt3_term_gen (bt3_cst i) (bt3_cst j) (bt3_cst 0) (X (bt3_cm j) (bt3_cm 0))
        (Y (bt3_cm 0) (bt3_cm i)) (bt3_cst_sign 0))
      (bt3_gAdd_congr
        (bt3_term_gen (bt3_cst i) (bt3_cst j) (bt3_cst 1) (X (bt3_cm j) (bt3_cm 1))
          (Y (bt3_cm 1) (bt3_cm i)) (bt3_cst_sign 1))
        (bt3_gAdd_congr
          (bt3_term_gen (bt3_cst i) (bt3_cst j) (bt3_cst 2) (X (bt3_cm j) (bt3_cm 2))
            (Y (bt3_cm 2) (bt3_cm i)) (bt3_cst_sign 2))
          (bt3_gAdd_congr
            (bt3_term_gen (bt3_cst i) (bt3_cst j) (bt3_cst 3) (X (bt3_cm j) (bt3_cm 3))
              (Y (bt3_cm 3) (bt3_cm i)) (bt3_cst_sign 3))
            (bt3_gEq_refl gZero))))
  refine bt3_gEq_trans hL ?_
  refine bt3_gEq_trans hdist ?_
  refine bt3_gEq_trans
    (bt3_gAdd_rev4 (gMul (gMul (bt3_cst i) (A 0)) (bt3_cst j))
      (gMul (gMul (bt3_cst i) (A 1)) (bt3_cst j))
      (gMul (gMul (bt3_cst i) (A 2)) (bt3_cst j))
      (gMul (gMul (bt3_cst i) (A 3)) (bt3_cst j))) ?_
  exact bt3_gEq_trans (bt3_gEq_symm hterm) (bt3_gEq_symm hR)

end Qubiticks
