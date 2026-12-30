import Qubiticks.Era0.Strata1_Qubitic.QB0_Expand_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 7: the linear maps of the tier.

The twist of D.QB.0.4 is written through the coefficient expansion, and a statement
about an arbitrary matrix cannot be decided: the sixteen entries are variables.  The
elementary-unit layer of part 6 turns such a statement into sixteen decided rows,
provided both sides are additive and homogeneous in the matrix.  This file provides
exactly that: the additive kit of the matrix algebra, the list kit that pushes a map
through a finite sum, and the linearity of the coefficient map, of the recombination
of the sixteen pair operators, of the twist, of the cyclic conjugation and of the
twist family itself.

Every lemma here is a congruence or a rearrangement of finite sums of exact shares;
none of them needs a decision procedure on a variable.
-/

namespace Qubiticks

namespace QB0

/-! ### The additive group of the matrix algebra -/

theorem qb0_mAdd_comm (A B : Mat4) : mEq (mAdd A B) (mAdd B A) :=
  fun i j => bt3_gAdd_comm_l (A i j) (B i j)

theorem qb0_mAdd_assoc (A B C : Mat4) : mEq (mAdd (mAdd A B) C) (mAdd A (mAdd B C)) :=
  fun i j => bt3_gAdd_assoc_l (A i j) (B i j) (C i j)

theorem qb0_mAdd_zero_m (A : Mat4) : mEq (mAdd (mZero 4) A) A :=
  fun i j => bt3_gAdd_zero_l (A i j)

theorem qb0_mAdd_m_zero (A : Mat4) : mEq (mAdd A (mZero 4)) A :=
  fun i j => bt3_gAdd_zero_r (A i j)

/-- The middle-four rearrangement: the two inner summands swap places. -/
theorem qb0_gAdd_swap_mid (b c d : GaussianRat) :
    gEq (gAdd b (gAdd c d)) (gAdd c (gAdd b d)) :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_assoc_l b c d))
    (bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_comm_l b c) (bt3_gEq_refl d))
      (bt3_gAdd_assoc_l c b d))

/-- A four-term sum may be regrouped as the sum of its two pairs, swapped. -/
theorem qb0_gAdd_mid (a b c d : GaussianRat) :
    gEq (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd a c) (gAdd b d)) :=
  bt3_gEq_trans (bt3_gAdd_assoc_l a b (gAdd c d))
    (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl a) (qb0_gAdd_swap_mid b c d))
      (bt3_gEq_symm (bt3_gAdd_assoc_l a c (gAdd b d))))

/-! ### Pushing a sum through a right-nested fold -/

/-- The sum of pointwise sums is the sum of the two sums, at share level. -/
theorem qb0_foldr_distrib (L : List (Fin 4)) (f g : Fin 4 → GaussianRat) :
    gEq (L.foldr (fun k acc => gAdd (gAdd (f k) (g k)) acc) gZero)
      (gAdd (L.foldr (fun k acc => gAdd (f k) acc) gZero)
        (L.foldr (fun k acc => gAdd (g k) acc) gZero)) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gAdd_zero_l gZero)
  | cons x xs ih =>
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih) ?_
    exact qb0_gAdd_mid (f x) (g x) (xs.foldr (fun k acc => gAdd (f k) acc) gZero)
      (xs.foldr (fun k acc => gAdd (g k) acc) gZero)

/-- A fold of vanishing summands vanishes. -/
theorem qb0_foldr_zero (L : List (Fin 4)) :
    gEq (L.foldr (fun _ acc => gAdd gZero acc) gZero) gZero := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih => exact bt3_gEq_trans (bt3_gAdd_zero_l _) ih

/-! ### The product against a sum, on either side -/

/-- The product distributes over a sum in its left factor. -/
theorem qb0_gMul_distrib_r (u v w : GaussianRat) :
    gEq (gMul (gAdd u v) w) (gAdd (gMul u w) (gMul v w)) :=
  bt3_gEq_trans (bt3_gMul_comm_l (gAdd u v) w)
    (bt3_gEq_trans (bt3_gMul_distrib_l w u v)
      (bt3_gAdd_congr (bt3_gMul_comm_l w u) (bt3_gMul_comm_l w v)))

/-- A scalar against a sum of matrices. -/
theorem qb0_mScale_distrib (u v : GaussianRat) (C : Mat4) :
    mEq (mScale (gAdd u v) C) (mAdd (mScale u C) (mScale v C)) :=
  fun i j => qb0_gMul_distrib_r u v (C i j)

/-- Two scalars against a matrix multiply through. -/
theorem qb0_mScale_assoc (u v : GaussianRat) (C : Mat4) :
    mEq (mScale (gMul u v) C) (mScale u (mScale v C)) :=
  fun i j => bt3_gMul_assoc_l u v (C i j)

/-! ### Finite sums of matrices -/

theorem qb0_mSum_map_congr {b : Type} (L : List b) (F G : b → Mat4)
    (h : ∀ x, mEq (F x) (G x)) : mEq (mSum 4 (L.map F)) (mSum 4 (L.map G)) := by
  induction L with
  | nil => intro i j; exact bt3_gEq_refl gZero
  | cons x xs ih => intro i j; exact bt3_gAdd_congr (h x i j) (ih i j)

/-- A map whose every value vanishes sums to zero. -/
theorem qb0_mSum_map_zero {b : Type} (L : List b) (F : b → Mat4)
    (h : ∀ x, mEq (F x) (mZero 4)) : mEq (mSum 4 (L.map F)) (mZero 4) := by
  induction L with
  | nil => intro i j; exact bt3_gEq_refl gZero
  | cons x xs ih =>
    intro i j
    exact bt3_gEq_trans (bt3_gAdd_congr (h x i j) (ih i j)) (bt3_gAdd_zero_l gZero)

/-- The sum of a pointwise sum is the sum of the two sums. -/
theorem qb0_mSum_map2_add {b : Type} (L : List b) (F G : b → Mat4) :
    mEq (mSum 4 (L.map (fun x => mAdd (F x) (G x))))
      (mAdd (mSum 4 (L.map F)) (mSum 4 (L.map G))) := by
  induction L with
  | nil => intro i j; exact bt3_gEq_symm (bt3_gAdd_zero_l gZero)
  | cons x xs ih =>
    intro i j
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (ih i j)) ?_
    exact qb0_gAdd_mid (F x i j) (G x i j) (mSum 4 (xs.map F) i j) (mSum 4 (xs.map G) i j)

/-- Two nested maps are one map of the composite. -/
theorem qb0_map_map {b : Type} (L : List b) (F : b → Mat4) (g : Mat4 → Mat4) :
    (L.map F).map g = L.map (fun x => g (F x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    show g (F x) :: (xs.map F).map g = g (F x) :: xs.map (fun x => g (F x))
    rw [ih]

/-! ### The trace is additive and homogeneous -/

theorem qb0_mTr_add (A B : Mat4) :
    gEq (mTr (mAdd A B)) (gAdd (mTr A) (mTr B)) :=
  qb0_foldr_distrib (List.finRange 4) (fun i => A i i) (fun i => B i i)

theorem qb0_mTr_scale (k : GaussianRat) (A : Mat4) :
    gEq (mTr (mScale k A)) (gMul k (mTr A)) :=
  foldr_fac' k (List.finRange 4) (fun i => A i i)

theorem qb0_mTr_zero : gEq (mTr (mZero 4)) gZero :=
  bt3_gEq_refl gZero

theorem qb0_mTr_congr {A B : Mat4} (h : mEq A B) : gEq (mTr A) (mTr B) :=
  qb0_foldr_congr (List.finRange 4) (fun i => A i i) (fun i => B i i) gZero
    (fun i _ => h i i)

/-! ### Multiplication is linear on either side -/

theorem qb0_mMul_add_r (A B C : Mat4) : mEq (mMul A (mAdd B C)) (mAdd (mMul A B) (mMul A C)) := by
  intro i j
  exact bt3_gEq_trans
    (qb0_foldr_congr (List.finRange 4)
      (fun k => gMul (A i k) (gAdd (B k j) (C k j)))
      (fun k => gAdd (gMul (A i k) (B k j)) (gMul (A i k) (C k j))) gZero
      (fun k _ => bt3_gMul_distrib_l (A i k) (B k j) (C k j)))
    (qb0_foldr_distrib (List.finRange 4) (fun k => gMul (A i k) (B k j))
      (fun k => gMul (A i k) (C k j)))

theorem qb0_mMul_add_l (A B C : Mat4) : mEq (mMul (mAdd A B) C) (mAdd (mMul A C) (mMul B C)) := by
  intro i j
  exact bt3_gEq_trans
    (qb0_foldr_congr (List.finRange 4)
      (fun k => gMul (gAdd (A i k) (B i k)) (C k j))
      (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j))) gZero
      (fun k _ => qb0_gMul_distrib_r (A i k) (B i k) (C k j)))
    (qb0_foldr_distrib (List.finRange 4) (fun k => gMul (A i k) (C k j))
      (fun k => gMul (B i k) (C k j)))

theorem qb0_mMul_zero_r (A : Mat4) : mEq (mMul A (mZero 4)) (mZero 4) := by
  intro i j
  exact bt3_gEq_trans
    (qb0_foldr_congr (List.finRange 4) (fun k => gMul (A i k) gZero)
      (fun _ => gZero) gZero (fun k _ => bt3_gMul_zero_r (A i k)))
    (qb0_foldr_zero (List.finRange 4))

theorem qb0_mMul_zero_l (A : Mat4) : mEq (mMul (mZero 4) A) (mZero 4) := by
  intro i j
  exact bt3_gEq_trans
    (qb0_foldr_congr (List.finRange 4) (fun k => gMul gZero (A k j))
      (fun _ => gZero) gZero (fun k _ => bt3_gMul_zero_l (A k j)))
    (qb0_foldr_zero (List.finRange 4))

theorem qb0_mMul_scale_m_l (k : GaussianRat) (A B : Mat4) :
    mEq (mMul (mScale k A) B) (mScale k (mMul A B)) :=
  mMul_scale_l k A B

theorem qb0_mMul_scale_m_r (k : GaussianRat) (A B : Mat4) :
    mEq (mMul A (mScale k B)) (mScale k (mMul A B)) :=
  mMul_scale_r k A B

/-! ### The sixteen-term recombination and the coefficient map -/

/-- The sixteen pairs of directions, in the order the recombination reads them. -/
def qb0_pairs : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
    (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]

/-- The same sixteen terms as an explicit list. -/
def qb0_pList (c : Fin 4 → Fin 4 → GaussianRat) : List Mat4 :=
  qb0_pairs.map (fun p => mScale (c p.1 p.2) (P p.1 p.2))

set_option linter.unusedSimpArgs false in
/-- The recombination reads its sixteen terms in that order. -/
theorem qb0_pCombG_eq (c : Fin 4 → Fin 4 → GaussianRat) :
    mEq (pCombG c) (mSum 4 (qb0_pList c)) := by
  intro i j
  simp only [pCombG, qb0_pList, qb0_pairs, bt3_finRange4, mSum, mAdd, mScale, mZero,
    List.foldr, List.map, List.append]
  exact bt3_gEq_refl _

theorem qb0_pCombG_congr (f g : Fin 4 → Fin 4 → GaussianRat)
    (h : ∀ mu nu, gEq (f mu nu) (g mu nu)) : mEq (pCombG f) (pCombG g) :=
  bt3_mEq_trans (qb0_pCombG_eq f)
    (bt3_mEq_trans
      (qb0_mSum_map_congr qb0_pairs (fun p => mScale (f p.1 p.2) (P p.1 p.2))
        (fun p => mScale (g p.1 p.2) (P p.1 p.2))
        (fun p => qb0_mScale_congr (h p.1 p.2) (bt3_mEq_refl _)))
      (bt3_mEq_symm (qb0_pCombG_eq g)))

theorem qb0_pCombG_add (f g : Fin 4 → Fin 4 → GaussianRat) :
    mEq (pCombG (fun mu nu => gAdd (f mu nu) (g mu nu))) (mAdd (pCombG f) (pCombG g)) :=
  bt3_mEq_trans (qb0_pCombG_eq _)
    (bt3_mEq_trans
      (qb0_mSum_map_congr qb0_pairs
        (fun p => mScale (gAdd (f p.1 p.2) (g p.1 p.2)) (P p.1 p.2))
        (fun p => mAdd (mScale (f p.1 p.2) (P p.1 p.2)) (mScale (g p.1 p.2) (P p.1 p.2)))
        (fun p => qb0_mScale_distrib (f p.1 p.2) (g p.1 p.2) (P p.1 p.2)))
      (bt3_mEq_trans
        (qb0_mSum_map2_add qb0_pairs
          (fun p => mScale (f p.1 p.2) (P p.1 p.2))
          (fun p => mScale (g p.1 p.2) (P p.1 p.2)))
        (qb0_mAdd_congr (bt3_mEq_symm (qb0_pCombG_eq f))
          (bt3_mEq_symm (qb0_pCombG_eq g)))))

theorem qb0_pCombG_scale (k : GaussianRat) (f : Fin 4 → Fin 4 → GaussianRat) :
    mEq (pCombG (fun mu nu => gMul k (f mu nu))) (mScale k (pCombG f)) := by
  have hmm : qb0_pairs.map (fun p => mScale k (mScale (f p.1 p.2) (P p.1 p.2)))
      = (qb0_pList f).map (mScale k) :=
    (qb0_map_map qb0_pairs (fun p => mScale (f p.1 p.2) (P p.1 p.2)) (mScale k)).symm
  refine bt3_mEq_trans (qb0_pCombG_eq _) ?_
  refine bt3_mEq_trans
    (qb0_mSum_map_congr qb0_pairs
      (fun p => mScale (gMul k (f p.1 p.2)) (P p.1 p.2))
      (fun p => mScale k (mScale (f p.1 p.2) (P p.1 p.2)))
      (fun p => qb0_mScale_assoc k (f p.1 p.2) (P p.1 p.2))) ?_
  rw [hmm]
  exact bt3_mEq_trans (bt3_mEq_symm (bt3_mScale_mSum k (qb0_pList f)))
    (qb0_mScale_congr (bt3_gEq_refl k) (bt3_mEq_symm (qb0_pCombG_eq f)))

theorem qb0_pCombG_zero : mEq (pCombG (fun _ _ => gZero)) (mZero 4) :=
  bt3_mEq_trans (qb0_pCombG_eq _)
    (qb0_mSum_map_zero qb0_pairs (fun p => mScale gZero (P p.1 p.2))
      (fun p i j => bt3_gMul_zero_l (P p.1 p.2 i j)))

/-- A scalar passes through a product with a swap of the two constants. -/
theorem qb0_gMul_swap_assoc (u v w : GaussianRat) :
    gEq (gMul u (gMul v w)) (gMul v (gMul u w)) :=
  bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l u v w))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_comm_l u v) (bt3_gEq_refl w))
      (bt3_gMul_assoc_l v u w))

theorem qb0_pauliCoef_add (A B : Mat4) (mu nu : Fin 4) :
    gEq (pauliCoef (mAdd A B) mu nu) (gAdd (pauliCoef A mu nu) (pauliCoef B mu nu)) := by
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (qb0_mTr_congr (qb0_mMul_add_r (P mu nu) A B))) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (qb0_mTr_add (mMul (P mu nu) A) (mMul (P mu nu) B))) ?_
  exact bt3_gMul_distrib_l gQuarter (mTr (mMul (P mu nu) A)) (mTr (mMul (P mu nu) B))

theorem qb0_pauliCoef_scale (k : GaussianRat) (A : Mat4) (mu nu : Fin 4) :
    gEq (pauliCoef (mScale k A) mu nu) (gMul k (pauliCoef A mu nu)) := by
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (qb0_mTr_congr (qb0_mMul_scale_m_r k (P mu nu) A))) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (qb0_mTr_scale k (mMul (P mu nu) A))) ?_
  exact qb0_gMul_swap_assoc gQuarter k (mTr (mMul (P mu nu) A))

theorem qb0_pauliCoef_zero (mu nu : Fin 4) : gEq (pauliCoef (mZero 4) mu nu) gZero :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _)
    (qb0_mTr_congr (qb0_mMul_zero_r (P mu nu))))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) qb0_mTr_zero)
      (bt3_gMul_zero_r gQuarter))

theorem qb0_pauliCoef_congr {A B : Mat4} (h : mEq A B) (mu nu : Fin 4) :
    gEq (pauliCoef A mu nu) (pauliCoef B mu nu) :=
  bt3_gMul_congr (bt3_gEq_refl _) (qb0_mTr_congr (qb0_mMul_congr (bt3_mEq_refl _) h))

/-! ### The twist is linear in the matrix -/

theorem qb0_T_eta_add (o : Fin 4) (A B : Mat4) :
    mEq (T_eta o (mAdd A B)) (mAdd (T_eta o A) (T_eta o B)) :=
  bt3_mEq_trans
    (qb0_pCombG_congr
      (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef (mAdd A B) mu nu))
      (fun mu nu => gAdd (gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef A mu nu))
        (gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef B mu nu)))
      (fun mu nu => bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_add A B mu nu))
        (bt3_gMul_distrib_l (gOfRat (etaOfPair o mu nu)) (pauliCoef A mu nu)
          (pauliCoef B mu nu))))
    (qb0_pCombG_add (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef A mu nu))
      (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef B mu nu)))

theorem qb0_T_eta_scale (o : Fin 4) (k : GaussianRat) (A : Mat4) :
    mEq (T_eta o (mScale k A)) (mScale k (T_eta o A)) :=
  bt3_mEq_trans
    (qb0_pCombG_congr
      (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef (mScale k A) mu nu))
      (fun mu nu => gMul k (gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef A mu nu)))
      (fun mu nu => bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_scale k A mu nu))
        (qb0_gMul_swap_assoc (gOfRat (etaOfPair o mu nu)) k (pauliCoef A mu nu))))
    (qb0_pCombG_scale k (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef A mu nu)))

theorem qb0_T_eta_zero_m (o : Fin 4) : mEq (T_eta o (mZero 4)) (mZero 4) :=
  bt3_mEq_trans
    (qb0_pCombG_congr
      (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef (mZero 4) mu nu))
      (fun _ _ => gZero)
      (fun mu nu => bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_zero mu nu))
        (bt3_gMul_zero_r (gOfRat (etaOfPair o mu nu)))))
    qb0_pCombG_zero

theorem qb0_T_eta_congr (o : Fin 4) {A B : Mat4} (h : mEq A B) : mEq (T_eta o A) (T_eta o B) :=
  qb0_pCombG_congr _ _ (fun mu nu => bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_congr h mu nu))

/-! ### The twist of BT.3b is linear in the matrix -/

theorem qb0_T_op_add (A B : Mat4) : mEq (T_op (mAdd A B)) (mAdd (T_op A) (T_op B)) := by
  intro i j
  have h1 : gEq (T_op (mAdd A B) i j)
      (gMul (gMul (bt3_cst i)
        (gAdd (A (bt3_cm j) (bt3_cm i)) (B (bt3_cm j) (bt3_cm i)))) (bt3_cst j)) :=
    bt3_Top_apply (mAdd A B) i j
  have h2 : gEq (gMul (gMul (bt3_cst i)
        (gAdd (A (bt3_cm j) (bt3_cm i)) (B (bt3_cm j) (bt3_cm i)))) (bt3_cst j))
      (gMul (gAdd (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i)))
        (gMul (bt3_cst i) (B (bt3_cm j) (bt3_cm i)))) (bt3_cst j)) :=
    bt3_gMul_congr
      (bt3_gMul_distrib_l (bt3_cst i) (A (bt3_cm j) (bt3_cm i)) (B (bt3_cm j) (bt3_cm i)))
      (bt3_gEq_refl (bt3_cst j))
  have h3 : gEq (gMul (gAdd (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i)))
        (gMul (bt3_cst i) (B (bt3_cm j) (bt3_cm i)))) (bt3_cst j))
      (gAdd (gMul (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i))) (bt3_cst j))
        (gMul (gMul (bt3_cst i) (B (bt3_cm j) (bt3_cm i))) (bt3_cst j))) :=
    qb0_gMul_distrib_r (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i)))
      (gMul (bt3_cst i) (B (bt3_cm j) (bt3_cm i))) (bt3_cst j)
  have h4 : gEq (gAdd (gMul (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i))) (bt3_cst j))
        (gMul (gMul (bt3_cst i) (B (bt3_cm j) (bt3_cm i))) (bt3_cst j)))
      (gAdd (T_op A i j) (T_op B i j)) :=
    bt3_gAdd_congr (bt3_gEq_symm (bt3_Top_apply A i j)) (bt3_gEq_symm (bt3_Top_apply B i j))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4))

theorem qb0_T_op_scale (k : GaussianRat) (A : Mat4) :
    mEq (T_op (mScale k A)) (mScale k (T_op A)) := by
  intro i j
  have h1 : gEq (T_op (mScale k A) i j)
      (gMul (gMul (bt3_cst i) (gMul k (A (bt3_cm j) (bt3_cm i)))) (bt3_cst j)) :=
    bt3_Top_apply (mScale k A) i j
  have h2 : gEq (gMul (gMul (bt3_cst i) (gMul k (A (bt3_cm j) (bt3_cm i)))) (bt3_cst j))
      (gMul (gMul k (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i)))) (bt3_cst j)) :=
    bt3_gMul_congr (qb0_gMul_swap_assoc (bt3_cst i) k (A (bt3_cm j) (bt3_cm i)))
      (bt3_gEq_refl (bt3_cst j))
  have h3 : gEq (gMul (gMul k (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i)))) (bt3_cst j))
      (gMul k (gMul (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i))) (bt3_cst j))) :=
    bt3_gMul_assoc_l k (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i))) (bt3_cst j)
  have h4 : gEq (gMul k (gMul (gMul (bt3_cst i) (A (bt3_cm j) (bt3_cm i))) (bt3_cst j)))
      (mScale k (T_op A) i j) :=
    bt3_gMul_congr (bt3_gEq_refl k) (bt3_gEq_symm (bt3_Top_apply A i j))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4))

theorem qb0_T_op_zero : mEq (T_op (mZero 4)) (mZero 4) := by
  intro i j
  refine bt3_gEq_trans (bt3_Top_apply (mZero 4) i j) ?_
  exact bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_zero_r (bt3_cst i)) (bt3_gEq_refl _))
    (bt3_gMul_zero_l (bt3_cst j))

theorem qb0_T_op_congr {A B : Mat4} (h : mEq A B) : mEq (T_op A) (T_op B) := by
  intro i j
  refine bt3_gEq_trans (bt3_Top_apply A i j) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_congr (bt3_gEq_refl _) (h _ _)) (bt3_gEq_refl _)) ?_
  exact bt3_gEq_symm (bt3_Top_apply B i j)

/-! ### The cyclic conjugation is linear in the matrix -/

theorem qb0_Ad_Uc_add (A B : Mat4) : mEq (Ad_Uc (mAdd A B)) (mAdd (Ad_Uc A) (Ad_Uc B)) := by
  refine bt3_mEq_trans
    (qb0_mMul_congr (qb0_mMul_add_r (kronSq U_c) A B) (bt3_mEq_refl _)) ?_
  exact qb0_mMul_add_l (mMul (kronSq U_c) A) (mMul (kronSq U_c) B) (dagger (kronSq U_c))

theorem qb0_Ad_Uc_scale (k : GaussianRat) (A : Mat4) :
    mEq (Ad_Uc (mScale k A)) (mScale k (Ad_Uc A)) := by
  refine bt3_mEq_trans
    (qb0_mMul_congr (qb0_mMul_scale_m_r k (kronSq U_c) A) (bt3_mEq_refl _)) ?_
  exact qb0_mMul_scale_m_l k (mMul (kronSq U_c) A) (dagger (kronSq U_c))

theorem qb0_Ad_Uc_zero : mEq (Ad_Uc (mZero 4)) (mZero 4) := by
  refine bt3_mEq_trans
    (qb0_mMul_congr (qb0_mMul_zero_r (kronSq U_c)) (bt3_mEq_refl _)) ?_
  exact qb0_mMul_zero_l (dagger (kronSq U_c))

theorem qb0_Ad_Uc_congr {A B : Mat4} (h : mEq A B) : mEq (Ad_Uc A) (Ad_Uc B) :=
  qb0_mMul_congr (qb0_mMul_congr (bt3_mEq_refl _) h) (bt3_mEq_refl _)

/-! ### A composite of two linear maps is linear -/

theorem qb0_lin_comp_add {L1 L2 : Mat4 → Mat4}
    (c1 : ∀ {A B : Mat4}, mEq A B → mEq (L1 A) (L1 B))
    (a1 : ∀ A B, mEq (L1 (mAdd A B)) (mAdd (L1 A) (L1 B)))
    (a2 : ∀ A B, mEq (L2 (mAdd A B)) (mAdd (L2 A) (L2 B))) (A B : Mat4) :
    mEq (L1 (L2 (mAdd A B))) (mAdd (L1 (L2 A)) (L1 (L2 B))) :=
  bt3_mEq_trans (c1 (a2 A B)) (a1 (L2 A) (L2 B))

theorem qb0_lin_comp_scale {L1 L2 : Mat4 → Mat4}
    (c1 : ∀ {A B : Mat4}, mEq A B → mEq (L1 A) (L1 B))
    (s1 : ∀ (k : GaussianRat) A, mEq (L1 (mScale k A)) (mScale k (L1 A)))
    (s2 : ∀ (k : GaussianRat) A, mEq (L2 (mScale k A)) (mScale k (L2 A)))
    (k : GaussianRat) (A : Mat4) :
    mEq (L1 (L2 (mScale k A))) (mScale k (L1 (L2 A))) :=
  bt3_mEq_trans (c1 (s2 k A)) (s1 k (L2 A))

theorem qb0_lin_comp_zero {L1 L2 : Mat4 → Mat4}
    (c1 : ∀ {A B : Mat4}, mEq A B → mEq (L1 A) (L1 B))
    (z1 : mEq (L1 (mZero 4)) (mZero 4)) (z2 : mEq (L2 (mZero 4)) (mZero 4)) :
    mEq (L1 (L2 (mZero 4))) (mZero 4) :=
  bt3_mEq_trans (c1 z2) z1

theorem qb0_lin_comp_congr {L1 L2 : Mat4 → Mat4}
    (c1 : ∀ {A B : Mat4}, mEq A B → mEq (L1 A) (L1 B))
    (c2 : ∀ {A B : Mat4}, mEq A B → mEq (L2 A) (L2 B)) {A B : Mat4} (h : mEq A B) :
    mEq (L1 (L2 A)) (L1 (L2 B)) :=
  c1 (c2 h)

end QB0

end Qubiticks