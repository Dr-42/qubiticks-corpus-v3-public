import Qubiticks.Era0.Strata1_Qubitic.QB0_LinAlg_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 6: the elementary-unit layer.

A Weyl matrix identity is a statement about an arbitrary matrix, so it cannot be
decided: the sixteen entries are variables.  The tier closes such statements by
decomposing the matrix in the elementary-unit basis instead of the Pauli basis,
because in that basis the coefficients are the entries themselves and so need no
linearity of their own:

    X = the sum over (k, l) of X k l times the unit matrix at (k, l),

which is a sixteen-term sum whose every entry is a delta.  The collapse of that
delta sum is the whole content of this file; once it is available, two maps that
are additive and homogeneous and agree on the sixteen unit matrices agree on every
matrix, and each such agreement is one decided row.

The four survivors are stated as four lemmas with canonical index literals, so the
if-conditions are concrete terms and reduce by ite_eq_left / ite_eq_right, the
current names for the rewriting forms of if_pos / if_neg (which are deprecated and
would put a warning into the gate).
-/

namespace Qubiticks

namespace QB0

/-! ### The unit matrix -/

/-- The elementary unit matrix: one in a single position, nested ifs so that the
outer branch can be rewritten for every column at once. -/
def E_unit (k l : Fin 4) : Mat4 :=
  fun i j => if i = k then (if j = l then gOne else gZero) else gZero

theorem E_unit_diag (k l : Fin 4) : gEq (E_unit k l k l) gOne := by
  show gEq (if k = k then (if l = l then gOne else gZero) else gZero) gOne
  rw [ite_eq_left rfl, ite_eq_left rfl]
  exact bt3_gEq_refl gOne

theorem E_unit_off (k l m j : Fin 4) (h : m ≠ k) : gEq (E_unit k l m j) gZero := by
  show gEq (if m = k then (if j = l then gOne else gZero) else gZero) gZero
  rw [ite_eq_right h]
  exact bt3_gEq_refl gZero

/-- A scalar against a delta: it passes to the surviving branch. -/
theorem gMul_delta (c : GaussianRat) (b l : Fin 4) :
    gEq (gMul c (if b = l then gOne else gZero)) (if b = l then c else gZero) := by
  by_cases h : b = l
  · rw [ite_eq_left h, ite_eq_left h]
    exact bt3_gMul_one_r c
  · rw [ite_eq_right h, ite_eq_right h]
    exact bt3_gMul_zero_r c

/-! ### Congruence of a four-term sum -/

/-- Congruence of a four-term right-nested share sum. -/
theorem gs4_congr {u u' v v' w w' z z' : GaussianRat}
    (hu : gEq u u') (hv : gEq v v') (hw : gEq w w') (hz : gEq z z') :
    gEq (gAdd u (gAdd v (gAdd w (gAdd z gZero))))
      (gAdd u' (gAdd v' (gAdd w' (gAdd z' gZero)))) :=
  bt3_gAdd_congr hu (bt3_gAdd_congr hv (bt3_gAdd_congr hw (bt3_gAdd_congr hz (bt3_gEq_refl gZero))))

/-- Four vanishing terms sum to zero. -/
theorem gs_zero4 (u v w z : GaussianRat) (hu : gEq u gZero) (hv : gEq v gZero)
    (hw : gEq w gZero) (hz : gEq z gZero) :
    gEq (gAdd u (gAdd v (gAdd w (gAdd z gZero)))) gZero :=
  bt3_gEq_trans
    (bt3_gAdd_congr hu (bt3_gAdd_congr hv (bt3_gAdd_congr hw (bt3_gAdd_congr hz (bt3_gEq_refl gZero)))))
    (by decide)

/-! ### The four survivors -/

theorem gs_single_0 (f : Fin 4 → GaussianRat) :
    gEq (gAdd (if (0 : Fin 4) = 0 then f 0 else gZero)
          (gAdd (if (0 : Fin 4) = 1 then f 1 else gZero)
            (gAdd (if (0 : Fin 4) = 2 then f 2 else gZero)
              (gAdd (if (0 : Fin 4) = 3 then f 3 else gZero) gZero)))) (f 0) := by
  have e1 : (if (0 : Fin 4) = 1 then f 1 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e2 : (if (0 : Fin 4) = 2 then f 2 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e3 : (if (0 : Fin 4) = 3 then f 3 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, e1, e2, e3]
  exact bt3_sel_0 (f 0) gZero gZero gZero (bt3_gEq_refl gZero) (bt3_gEq_refl gZero) (bt3_gEq_refl gZero)

theorem gs_single_1 (f : Fin 4 → GaussianRat) :
    gEq (gAdd (if (1 : Fin 4) = 0 then f 0 else gZero)
          (gAdd (if (1 : Fin 4) = 1 then f 1 else gZero)
            (gAdd (if (1 : Fin 4) = 2 then f 2 else gZero)
              (gAdd (if (1 : Fin 4) = 3 then f 3 else gZero) gZero)))) (f 1) := by
  have e0 : (if (1 : Fin 4) = 0 then f 0 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e2 : (if (1 : Fin 4) = 2 then f 2 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e3 : (if (1 : Fin 4) = 3 then f 3 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  rw [e0, ite_eq_left rfl, e2, e3]
  exact bt3_sel_1 gZero (f 1) gZero gZero (bt3_gEq_refl gZero) (bt3_gEq_refl gZero) (bt3_gEq_refl gZero)

theorem gs_single_2 (f : Fin 4 → GaussianRat) :
    gEq (gAdd (if (2 : Fin 4) = 0 then f 0 else gZero)
          (gAdd (if (2 : Fin 4) = 1 then f 1 else gZero)
            (gAdd (if (2 : Fin 4) = 2 then f 2 else gZero)
              (gAdd (if (2 : Fin 4) = 3 then f 3 else gZero) gZero)))) (f 2) := by
  have e0 : (if (2 : Fin 4) = 0 then f 0 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e1 : (if (2 : Fin 4) = 1 then f 1 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e3 : (if (2 : Fin 4) = 3 then f 3 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  rw [e0, e1, ite_eq_left rfl, e3]
  exact bt3_sel_2 gZero gZero (f 2) gZero (bt3_gEq_refl gZero) (bt3_gEq_refl gZero) (bt3_gEq_refl gZero)

theorem gs_single_3 (f : Fin 4 → GaussianRat) :
    gEq (gAdd (if (3 : Fin 4) = 0 then f 0 else gZero)
          (gAdd (if (3 : Fin 4) = 1 then f 1 else gZero)
            (gAdd (if (3 : Fin 4) = 2 then f 2 else gZero)
              (gAdd (if (3 : Fin 4) = 3 then f 3 else gZero) gZero)))) (f 3) := by
  have e0 : (if (3 : Fin 4) = 0 then f 0 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e1 : (if (3 : Fin 4) = 1 then f 1 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  have e2 : (if (3 : Fin 4) = 2 then f 2 else gZero) = gZero := by rw [ite_eq_right (by decide)]
  rw [e0, e1, e2, ite_eq_left rfl]
  exact bt3_sel_3 gZero gZero gZero (f 3) (bt3_gEq_refl gZero) (bt3_gEq_refl gZero) (bt3_gEq_refl gZero)

/-- One survivor among four delta terms: the sum is the term the index selects. -/
theorem gs_single (f : Fin 4 → GaussianRat) (j : Fin 4) :
    gEq (gAdd (if j = 0 then f 0 else gZero)
          (gAdd (if j = 1 then f 1 else gZero)
            (gAdd (if j = 2 then f 2 else gZero)
              (gAdd (if j = 3 then f 3 else gZero) gZero)))) (f j) := by
  match j with
  | ⟨0, _⟩ => exact gs_single_0 f
  | ⟨1, _⟩ => exact gs_single_1 f
  | ⟨2, _⟩ => exact gs_single_2 f
  | ⟨3, _⟩ => exact gs_single_3 f

/-- The same collapse with the coefficient already multiplied by a delta. -/
theorem gs_single_mul (f : Fin 4 → GaussianRat) (j : Fin 4) :
    gEq (gAdd (gMul (f 0) (if j = 0 then gOne else gZero))
          (gAdd (gMul (f 1) (if j = 1 then gOne else gZero))
            (gAdd (gMul (f 2) (if j = 2 then gOne else gZero))
              (gAdd (gMul (f 3) (if j = 3 then gOne else gZero)) gZero)))) (f j) :=
  bt3_gEq_trans
    (gs4_congr (gMul_delta (f 0) j 0) (gMul_delta (f 1) j 1)
      (gMul_delta (f 2) j 2) (gMul_delta (f 3) j 3))
    (gs_single f j)


/-! ### The rows of a matrix and their reconstruction -/

/-- The i-th row of X, placed at its own row and zero elsewhere. -/
def rowMat (i : Fin 4) (X : Mat4) : Mat4 := fun a b => if a = i then X i b else gZero

/-- The i-th row, read as a four-term sum of unit matrices. -/
theorem rowSum_eq (X : Mat4) (i : Fin 4) :
    mEq (rowMat i X)
      (mAdd (mScale (X i 0) (E_unit i 0))
        (mAdd (mScale (X i 1) (E_unit i 1))
          (mAdd (mScale (X i 2) (E_unit i 2))
            (mAdd (mScale (X i 3) (E_unit i 3)) (mZero 4))))) := by
  intro a b
  show gEq (if a = i then X i b else gZero)
    (gAdd (gMul (X i 0) (if a = i then (if b = 0 then gOne else gZero) else gZero))
      (gAdd (gMul (X i 1) (if a = i then (if b = 1 then gOne else gZero) else gZero))
        (gAdd (gMul (X i 2) (if a = i then (if b = 2 then gOne else gZero) else gZero))
          (gAdd (gMul (X i 3) (if a = i then (if b = 3 then gOne else gZero) else gZero)) gZero))))
  by_cases h : a = i
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    exact bt3_gEq_symm (bt3_gEq_trans
      (gs4_congr (gMul_delta (X i 0) b 0) (gMul_delta (X i 1) b 1)
        (gMul_delta (X i 2) b 2) (gMul_delta (X i 3) b 3))
      (gs_single (fun l => X i l) b))
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]
    exact bt3_gEq_symm (bt3_gEq_trans
      (gs4_congr (bt3_gMul_zero_r (X i 0)) (bt3_gMul_zero_r (X i 1))
        (bt3_gMul_zero_r (X i 2)) (bt3_gMul_zero_r (X i 3)))
      (gs_zero4 gZero gZero gZero gZero (bt3_gEq_refl gZero) (bt3_gEq_refl gZero)
        (bt3_gEq_refl gZero) (bt3_gEq_refl gZero)))

/-- A matrix is the four-term sum of its rows. -/
theorem rowSum_total (X : Mat4) :
    mEq X (mAdd (rowMat 0 X) (mAdd (rowMat 1 X) (mAdd (rowMat 2 X) (mAdd (rowMat 3 X) (mZero 4))))) := by
  intro a b
  show gEq (X a b)
    (gAdd (if a = 0 then X 0 b else gZero)
      (gAdd (if a = 1 then X 1 b else gZero)
        (gAdd (if a = 2 then X 2 b else gZero)
          (gAdd (if a = 3 then X 3 b else gZero) gZero))))
  exact bt3_gEq_symm (gs_single (fun k => X k b) a)

/-- Congruence of a four-term matrix sum. -/
theorem mAdd4_congr {A A' B B' C C' D D' : Mat4}
    (hA : mEq A A') (hB : mEq B B') (hC : mEq C C') (hD : mEq D D') :
    mEq (mAdd A (mAdd B (mAdd C (mAdd D (mZero 4)))))
      (mAdd A' (mAdd B' (mAdd C' (mAdd D' (mZero 4))))) :=
  qb0_mAdd_congr hA (qb0_mAdd_congr hB (qb0_mAdd_congr hC
    (qb0_mAdd_congr hD (bt3_mEq_refl (mZero 4)))))

/-! ### Pushing a linear map through a four-term sum -/

theorem lin_sum4 {L : Mat4 → Mat4}
    (ha : ∀ A B, mEq (L (mAdd A B)) (mAdd (L A) (L B)))
    (h0 : mEq (L (mZero 4)) (mZero 4)) (A B C D : Mat4) :
    mEq (L (mAdd A (mAdd B (mAdd C (mAdd D (mZero 4))))))
      (mAdd (L A) (mAdd (L B) (mAdd (L C) (mAdd (L D) (mZero 4))))) := by
  refine bt3_mEq_trans (ha A (mAdd B (mAdd C (mAdd D (mZero 4))))) ?_
  refine bt3_mEq_trans (qb0_mAdd_congr (bt3_mEq_refl (L A))
    (ha B (mAdd C (mAdd D (mZero 4))))) ?_
  refine bt3_mEq_trans (qb0_mAdd_congr (bt3_mEq_refl (L A))
    (qb0_mAdd_congr (bt3_mEq_refl (L B)) (ha C (mAdd D (mZero 4))))) ?_
  refine bt3_mEq_trans (qb0_mAdd_congr (bt3_mEq_refl (L A)) (qb0_mAdd_congr (bt3_mEq_refl (L B))
    (qb0_mAdd_congr (bt3_mEq_refl (L C)) (ha D (mZero 4))))) ?_
  exact qb0_mAdd_congr (bt3_mEq_refl (L A)) (qb0_mAdd_congr (bt3_mEq_refl (L B))
    (qb0_mAdd_congr (bt3_mEq_refl (L C)) (qb0_mAdd_congr (bt3_mEq_refl (L D)) h0)))

/-- The image of the i-th row under a linear map, in unit coordinates. -/
def rowPush (L : Mat4 → Mat4) (X : Mat4) (i : Fin 4) : Mat4 :=
  mAdd (mScale (X i 0) (L (E_unit i 0)))
    (mAdd (mScale (X i 1) (L (E_unit i 1)))
      (mAdd (mScale (X i 2) (L (E_unit i 2)))
        (mAdd (mScale (X i 3) (L (E_unit i 3))) (mZero 4))))

theorem rowPush_eq {L : Mat4 → Mat4}
    (hc : ∀ {A B : Mat4}, mEq A B → mEq (L A) (L B))
    (ha : ∀ A B, mEq (L (mAdd A B)) (mAdd (L A) (L B)))
    (hs : ∀ (k : GaussianRat) A, mEq (L (mScale k A)) (mScale k (L A)))
    (h0 : mEq (L (mZero 4)) (mZero 4)) (X : Mat4) (i : Fin 4) :
    mEq (L (rowMat i X)) (rowPush L X i) := by
  refine bt3_mEq_trans (hc (rowSum_eq X i)) ?_
  refine bt3_mEq_trans (lin_sum4 ha h0 _ _ _ _) ?_
  exact mAdd4_congr (hs (X i 0) (E_unit i 0)) (hs (X i 1) (E_unit i 1))
    (hs (X i 2) (E_unit i 2)) (hs (X i 3) (E_unit i 3))

theorem rowPush_congr {L1 L2 : Mat4 → Mat4}
    (hu : ∀ k l : Fin 4, mEq (L1 (E_unit k l)) (L2 (E_unit k l))) (X : Mat4) (i : Fin 4) :
    mEq (rowPush L1 X i) (rowPush L2 X i) :=
  mAdd4_congr (qb0_mScale_congr (bt3_gEq_refl (X i 0)) (hu i 0))
    (qb0_mScale_congr (bt3_gEq_refl (X i 1)) (hu i 1))
    (qb0_mScale_congr (bt3_gEq_refl (X i 2)) (hu i 2))
    (qb0_mScale_congr (bt3_gEq_refl (X i 3)) (hu i 3))

/-! ### Two linear maps that agree on the sixteen units agree everywhere -/

theorem lin_ext {L1 L2 : Mat4 → Mat4}
    (c1 : ∀ {A B : Mat4}, mEq A B → mEq (L1 A) (L1 B))
    (c2 : ∀ {A B : Mat4}, mEq A B → mEq (L2 A) (L2 B))
    (a1 : ∀ A B, mEq (L1 (mAdd A B)) (mAdd (L1 A) (L1 B)))
    (a2 : ∀ A B, mEq (L2 (mAdd A B)) (mAdd (L2 A) (L2 B)))
    (s1 : ∀ (k : GaussianRat) A, mEq (L1 (mScale k A)) (mScale k (L1 A)))
    (s2 : ∀ (k : GaussianRat) A, mEq (L2 (mScale k A)) (mScale k (L2 A)))
    (z1 : mEq (L1 (mZero 4)) (mZero 4))
    (z2 : mEq (L2 (mZero 4)) (mZero 4))
    (hu : ∀ k l : Fin 4, mEq (L1 (E_unit k l)) (L2 (E_unit k l))) :
    ∀ X : Mat4, mEq (L1 X) (L2 X) := by
  intro X
  have e1 : mEq (L1 X)
      (mAdd (rowPush L1 X 0) (mAdd (rowPush L1 X 1)
        (mAdd (rowPush L1 X 2) (mAdd (rowPush L1 X 3) (mZero 4))))) :=
    bt3_mEq_trans (c1 (rowSum_total X))
      (bt3_mEq_trans (lin_sum4 a1 z1 _ _ _ _)
        (mAdd4_congr (rowPush_eq c1 a1 s1 z1 X 0) (rowPush_eq c1 a1 s1 z1 X 1)
          (rowPush_eq c1 a1 s1 z1 X 2) (rowPush_eq c1 a1 s1 z1 X 3)))
  have e2 : mEq (L2 X)
      (mAdd (rowPush L2 X 0) (mAdd (rowPush L2 X 1)
        (mAdd (rowPush L2 X 2) (mAdd (rowPush L2 X 3) (mZero 4))))) :=
    bt3_mEq_trans (c2 (rowSum_total X))
      (bt3_mEq_trans (lin_sum4 a2 z2 _ _ _ _)
        (mAdd4_congr (rowPush_eq c2 a2 s2 z2 X 0) (rowPush_eq c2 a2 s2 z2 X 1)
          (rowPush_eq c2 a2 s2 z2 X 2) (rowPush_eq c2 a2 s2 z2 X 3)))
  exact bt3_mEq_trans e1 (bt3_mEq_trans
    (mAdd4_congr (rowPush_congr hu X 0) (rowPush_congr hu X 1)
      (rowPush_congr hu X 2) (rowPush_congr hu X 3))
    (bt3_mEq_symm e2))


/-! ### A delta on the left of a product -/

theorem delta_gMul (c : GaussianRat) (b k : Fin 4) :
    gEq (gMul (if b = k then gOne else gZero) c) (if b = k then c else gZero) := by
  by_cases h : b = k
  · rw [ite_eq_left h, ite_eq_left h]
    exact bt3_gMul_one_l c
  · rw [ite_eq_right h, ite_eq_right h]
    exact bt3_gMul_zero_l c

/-! ### Multiplying by a unit matrix -/

/-- A unit matrix on the right selects one column. -/
theorem mMul_E_col (A : Mat4) (k l : Fin 4) (i j : Fin 4) :
    gEq (mMul A (E_unit k l) i j) (if j = l then A i k else gZero) := by
  have h0 : gEq (E_unit k l k j) (if j = l then gOne else gZero) := by
    show gEq (if k = k then (if j = l then gOne else gZero) else gZero)
      (if j = l then gOne else gZero)
    rw [ite_eq_left rfl]
    exact bt3_gEq_refl _
  exact bt3_gEq_trans
    (bt3_mMul_one_col A (E_unit k l) i j k (if j = l then gOne else gZero) h0
      (fun m hm => E_unit_off k l m j hm))
    (gMul_delta (A i k) j l)

/-- A unit matrix on the left selects one row. -/
theorem mMul_E_row (A : Mat4) (k l : Fin 4) (i j : Fin 4) :
    gEq (mMul (E_unit k l) A i j) (if i = k then A l j else gZero) := by
  have h0 : gEq (E_unit k l i l) (if i = k then gOne else gZero) := by
    show gEq (if i = k then (if l = l then gOne else gZero) else gZero)
      (if i = k then gOne else gZero)
    rw [ite_eq_left rfl]
    exact bt3_gEq_refl _
  have hz : ∀ m, m ≠ l → gEq (E_unit k l i m) gZero := by
    intro m hm
    show gEq (if i = k then (if m = l then gOne else gZero) else gZero) gZero
    by_cases hi : i = k
    · rw [ite_eq_left hi, ite_eq_right hm]
      exact bt3_gEq_refl gZero
    · rw [ite_eq_right hi]
      exact bt3_gEq_refl gZero
  exact bt3_gEq_trans
    (bt3_mMul_one_row (E_unit k l) A i j l (if i = k then gOne else gZero) h0 hz)
    (delta_gMul (A l j) i k)

/-! ### Subtraction and negation at the Gaussian level -/

theorem gSub_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gSub a b) (gSub a' b') :=
  bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

theorem gSub_zero_l (z : GaussianRat) : gEq (gSub gZero z) (gNeg z) :=
  bt3_gAdd_zero_l (gNeg z)

theorem gNeg_zero {z : GaussianRat} (h : gEq (gNeg z) gZero) : gEq z gZero := by
  have h1 : (-z.1.num) = 0 := (qEq_zero_iff (qNeg { z.1 with num := z.1.num })).mp h.1
  have h2 : (-z.2.num) = 0 := (qEq_zero_iff (qNeg { z.2 with num := z.2.num })).mp h.2
  exact ⟨(qEq_zero_iff z.1).mpr (by omega), (qEq_zero_iff z.2).mpr (by omega)⟩

/-! ### A scalar factors out of a product -/

theorem foldr_fac' (c : GaussianRat) (L : List (Fin 4)) (f : Fin 4 → GaussianRat) :
    gEq (L.foldr (fun k acc => gAdd (gMul c (f k)) acc) gZero)
      (gMul c (L.foldr (fun k acc => gAdd (f k) acc) gZero)) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gMul_zero_r c)
  | cons z L ih =>
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih)
      (bt3_gEq_symm (bt3_gMul_distrib_l c (f z) (L.foldr (fun k acc => gAdd (f k) acc) gZero)))

theorem mMul_scale_l (c : GaussianRat) (A B : Mat4) :
    mEq (mMul (mScale c A) B) (mScale c (mMul A B)) := by
  intro i j
  refine bt3_gEq_trans (qb0_foldr_congr (List.finRange 4)
    (fun k => gMul (gMul c (A i k)) (B k j))
    (fun k => gMul c (gMul (A i k) (B k j))) gZero
    (fun k _ => bt3_gMul_assoc_l c (A i k) (B k j))) ?_
  exact foldr_fac' c (List.finRange 4) (fun k => gMul (A i k) (B k j))

theorem mMul_scale_r (c : GaussianRat) (A B : Mat4) :
    mEq (mMul A (mScale c B)) (mScale c (mMul A B)) := by
  intro i j
  refine bt3_gEq_trans (qb0_foldr_congr (List.finRange 4)
    (fun k => gMul (A i k) (gMul c (B k j)))
    (fun k => gMul (gMul c (A i k)) (B k j)) gZero
    (fun k _ => ?_)) ?_
  · refine bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l (A i k) c (B k j))) ?_
    exact bt3_gMul_congr (bt3_gMul_comm_l (A i k) c) (bt3_gEq_refl (B k j))
  · refine bt3_gEq_trans (qb0_foldr_congr (List.finRange 4)
      (fun k => gMul (gMul c (A i k)) (B k j))
      (fun k => gMul c (gMul (A i k) (B k j))) gZero
      (fun k _ => bt3_gMul_assoc_l c (A i k) (B k j))) ?_
    exact foldr_fac' c (List.finRange 4) (fun k => gMul (A i k) (B k j))

/-! ### T.QB.0.2 — the center of the algebra is exactly the identity direction -/

theorem T_QB_0_2_center : T_QB_0_2_center_stmt := by
  intro X
  constructor
  · intro hcomm
    have hoff : ∀ k l : Fin 4, k ≠ l → gEq (X k l) gZero := by
      intro k l hkl
      have h := hcomm (E_unit k k) k l
      have e1 : gEq (mMul X (E_unit k k) k l) gZero :=
        bt3_gEq_trans (mMul_E_col X k k k l)
          (by rw [ite_eq_right (Ne.symm hkl)]; exact bt3_gEq_refl gZero)
      have e2 : gEq (mMul (E_unit k k) X k l) (X k l) :=
        bt3_gEq_trans (mMul_E_row X k k k l)
          (by rw [ite_eq_left rfl]; exact bt3_gEq_refl _)
      have hAB : gEq (gSub (mMul X (E_unit k k) k l) (mMul (E_unit k k) X k l))
          (gSub gZero (X k l)) :=
        gSub_congr e1 e2
      exact gNeg_zero (bt3_gEq_trans (bt3_gEq_symm (gSub_zero_l (X k l)))
        (bt3_gEq_trans (bt3_gEq_symm hAB) h))
    have hdiag : ∀ k : Fin 4, gEq (X k k) (X 0 0) := by
      intro k
      by_cases hk : k = 0
      · rw [hk]
        exact bt3_gEq_refl _
      · have h := hcomm (E_unit 0 k) 0 k
        have e1 : gEq (mMul X (E_unit 0 k) 0 k) (X 0 0) :=
          bt3_gEq_trans (mMul_E_col X 0 k 0 k)
            (by rw [ite_eq_left rfl]; exact bt3_gEq_refl _)
        have e2 : gEq (mMul (E_unit 0 k) X 0 k) (X k k) :=
          bt3_gEq_trans (mMul_E_row X 0 k 0 k)
            (by rw [ite_eq_left rfl]; exact bt3_gEq_refl _)
        have hab : gEq (X 0 0) (X k k) :=
          bt3_gEq_trans (bt3_gEq_symm e1)
            (bt3_gEq_trans (bt3_gSub_eq_of_zero (mMul X (E_unit 0 k) 0 k)
              (mMul (E_unit 0 k) X 0 k) h) e2)
        exact bt3_gEq_symm hab
    refine ⟨X 0 0, ?_⟩
    intro i j
    by_cases hij : i = j
    · rcases hij with rfl
      have hE : gEq (E0 i i) gOne := bt3_gEq_trans (qb0_E0_I4 i i) (qb0_I4_self i)
      exact bt3_gEq_trans (hdiag i)
        (bt3_gEq_symm (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hE)
          (bt3_gMul_one_r (X 0 0))))
    · have hE : gEq (E0 i j) gZero := bt3_gEq_trans (qb0_E0_I4 i j) (qb0_I4_diag i j hij)
      exact bt3_gEq_trans (hoff i j hij)
        (bt3_gEq_symm (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hE)
          (bt3_gMul_zero_r (X 0 0))))
  · rintro ⟨c, hc⟩ Y i j
    have hEY : mEq (mMul E0 Y) Y :=
      bt3_mEq_trans (qb0_mMul_congr qb0_E0_I4 (bt3_mEq_refl Y)) (qb0_mMul_I4_l Y)
    have hYE : mEq (mMul Y E0) Y :=
      bt3_mEq_trans (qb0_mMul_congr (bt3_mEq_refl Y) qb0_E0_I4) (qb0_mMul_I4_r Y)
    have h1' : mEq (mMul X Y) (mScale c Y) :=
      bt3_mEq_trans (bt3_mEq_trans (qb0_mMul_congr hc (bt3_mEq_refl Y)) (mMul_scale_l c E0 Y))
        (qb0_mScale_congr (bt3_gEq_refl c) hEY)
    have h2' : mEq (mMul Y X) (mScale c Y) :=
      bt3_mEq_trans (bt3_mEq_trans (qb0_mMul_congr (bt3_mEq_refl Y) hc) (mMul_scale_r c Y E0))
        (qb0_mScale_congr (bt3_gEq_refl c) hYE)
    exact bt3_gEq_trans ((qb0_mSub_congr h1' h2') i j) (bt3_gSub_self (gMul c (Y i j)))

end QB0

end Qubiticks