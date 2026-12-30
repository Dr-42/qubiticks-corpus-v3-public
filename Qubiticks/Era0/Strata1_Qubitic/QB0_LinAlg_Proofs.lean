import Qubiticks.Era0.Strata1_Qubitic.QB0_Arith_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 5: the linear-algebra kit.

Every statement of T.QB.0.2 and T.QB.0.3 that quantifies over an arbitrary matrix
needs the same three ingredients: congruence of the matrix operations, conju-
gation as a ring map against the product, and the fact that the identity direction
is the identity of the algebra.  They are collected here, once.

The share identities avoid the A/C normaliser: as recorded in tier BT.3b that
normaliser times out as soon as a product has three factors, so each identity is
reduced to its two-factor form and then closed by the linear procedure.
-/

namespace Qubiticks

namespace QB0

/-! ### Negation and multiplication on the share line -/

theorem qb0_qMul_neg_l (a b : RatV3) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  show (-a.num) * b.num * ((a.den * b.den : Nat) : Int) =
    (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem qb0_qMul_neg_r (a b : RatV3) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  show a.num * (-b.num) * ((a.den * b.den : Nat) : Int) =
    (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem qb0_qMul_neg_neg (a b : RatV3) : qEq (qMul (qNeg a) (qNeg b)) (qMul a b) := by
  show (-a.num) * (-b.num) * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-! ### Conjugation is a ring map -/

theorem qb0_gConj_add (z w : GaussianRat) :
    gEq (gConj (gAdd z w)) (gAdd (gConj z) (gConj w)) :=
  ⟨qEq_refl _, qNeg_add z.2 w.2⟩

theorem qb0_gConj_mul (z w : GaussianRat) :
    gEq (gConj (gMul z w)) (gMul (gConj z) (gConj w)) := by
  refine ⟨?_, ?_⟩
  · exact bt3_qSub_congr2 (qEq_refl _) (qEq_symm (qb0_qMul_neg_neg z.2 w.2))
  · refine bt2_qEq_trans (qNeg_add (qMul z.1 w.2) (qMul z.2 w.1)) ?_
    exact bt3_qAdd_congr2 (qEq_symm (qb0_qMul_neg_r z.1 w.2))
      (qEq_symm (qb0_qMul_neg_l z.2 w.1))

theorem qb0_gConj_neg (z : GaussianRat) : gEq (gConj (gNeg z)) (gNeg (gConj z)) :=
  ⟨qEq_refl _, qEq_refl _⟩

theorem qb0_gConj_conj (z : GaussianRat) : gEq (gConj (gConj z)) z :=
  ⟨qEq_refl _, qNeg_neg z.2⟩

theorem qb0_gConj_gZero : gEq (gConj gZero) gZero := by decide

theorem qb0_gConj_gOne : gEq (gConj gOne) gOne := by decide

theorem qb0_gConj_gI : gEq (gConj gI) (gNeg gI) := by decide

/-! ### Congruence of the matrix operations -/

theorem qb0_mAdd_congr {A A' B B' : Mat4} (hA : mEq A A') (hB : mEq B B') :
    mEq (mAdd A B) (mAdd A' B') := fun i j => bt3_gAdd_congr (hA i j) (hB i j)

theorem qb0_mSub_congr {A A' B B' : Mat4} (hA : mEq A A') (hB : mEq B B') :
    mEq (mSub A B) (mSub A' B') :=
  fun i j => bt3_gAdd_congr (hA i j) (bt3_gNeg_congr (hB i j))

theorem qb0_mScale_congr {c c' : GaussianRat} {A A' : Mat4} (hc : gEq c c') (hA : mEq A A') :
    mEq (mScale c A) (mScale c' A') := fun i j => bt3_gMul_congr hc (hA i j)

theorem qb0_mNeg_congr {A A' : Mat4} (hA : mEq A A') : mEq (mNeg A) (mNeg A') :=
  fun i j => bt3_gNeg_congr (hA i j)

/-- Congruence of a right-nested n-ary share sum. -/
theorem qb0_foldr_congr {α : Type} (L : List α) (f g : α → GaussianRat) (acc : GaussianRat)
    (h : ∀ x ∈ L, gEq (f x) (g x)) :
    gEq (L.foldr (fun k a => gAdd (f k) a) acc) (L.foldr (fun k a => gAdd (g k) a) acc) := by
  induction L with
  | nil => exact bt3_gEq_refl acc
  | cons x xs ih =>
    exact bt3_gAdd_congr (h x (List.Mem.head xs))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem qb0_mMul_congr {A A' B B' : Mat4} (hA : mEq A A') (hB : mEq B B') :
    mEq (mMul A B) (mMul A' B') :=
  fun i j => qb0_foldr_congr (List.finRange 4) (fun k => gMul (A i k) (B k j))
    (fun k => gMul (A' i k) (B' k j)) gZero (fun k _ => bt3_gMul_congr (hA i k) (hB k j))

/-- Conjugation through a right-nested n-ary share sum. -/
theorem qb0_foldr_conj (L : List (Fin 4)) (f : Fin 4 → GaussianRat) :
    gEq (gConj (L.foldr (fun k a => gAdd (f k) a) gZero))
        (L.foldr (fun k a => gAdd (gConj (f k)) a) gZero) := by
  induction L with
  | nil => exact qb0_gConj_gZero
  | cons x xs ih =>
    exact bt3_gEq_trans
      (qb0_gConj_add (f x) (xs.foldr (fun k a => gAdd (f k) a) gZero))
      (bt3_gAdd_congr (bt3_gEq_refl (gConj (f x))) ih)

/-- The conjugate transpose of a product is the reversed product of conjugates. -/
theorem dagger_mMul (A B : Mat4) : mEq (dagger (mMul A B)) (mMul (dagger B) (dagger A)) := by
  intro i j
  refine bt3_gEq_trans (qb0_foldr_conj (List.finRange 4) (fun k => gMul (A j k) (B k i))) ?_
  exact qb0_foldr_congr (List.finRange 4) (fun k => gConj (gMul (A j k) (B k i)))
    (fun k => gMul (gConj (B k i)) (gConj (A j k))) gZero
    (fun k _ => bt3_gEq_trans (qb0_gConj_mul (A j k) (B k i))
      (bt3_gMul_comm_l (gConj (A j k)) (gConj (B k i))))

/-! ### The identity direction is the identity matrix -/

theorem qb0_E0_I4 : mEq E0 I4 := (mEqB_iff E0 I4).mp (by decide)

theorem qb0_I4_diag (a b : Fin 4) (h : a ≠ b) : gEq (I4 a b) gZero := by
  show gEq (if a = b then gOne else gZero) gZero
  split
  next hc => exact absurd hc h
  next _ => exact bt3_gEq_refl gZero

theorem qb0_I4_self (i : Fin 4) : gEq (I4 i i) gOne := by
  show gEq (if i = i then gOne else gZero) gOne
  split
  next _ => exact bt3_gEq_refl gOne
  next hc => exact absurd rfl hc

theorem qb0_I4_row (i : Fin 4) : ∀ k, k ≠ i → gEq (I4 i k) gZero :=
  fun k hk => qb0_I4_diag i k (Ne.symm hk)

theorem qb0_I4_col (j : Fin 4) : ∀ l, l ≠ j → gEq (I4 l j) gZero :=
  fun l hl => qb0_I4_diag l j hl

theorem qb0_mMul_I4_l (X : Mat4) : mEq (mMul I4 X) X := by
  intro i j
  refine bt3_gEq_trans (bt3_mMul_one_row I4 X i j i gOne (qb0_I4_self i) (qb0_I4_row i)) ?_
  exact bt3_gMul_one_l (X i j)

theorem qb0_mMul_I4_r (X : Mat4) : mEq (mMul X I4) X := by
  intro i j
  refine bt3_gEq_trans (bt3_mMul_one_col X I4 i j j gOne (qb0_I4_self j) (qb0_I4_col j)) ?_
  exact bt3_gMul_one_r (X i j)

/-! ### T.QB.0.2 — the identity direction is central -/

/-- The identity direction is central. -/
theorem T_QB_0_2_center_E0 : T_QB_0_2_center_E0_stmt := by
  intro X i j
  have h1 : mEq (mMul E0 X) X :=
    bt3_mEq_trans (qb0_mMul_congr qb0_E0_I4 (bt3_mEq_refl X)) (qb0_mMul_I4_l X)
  have h2 : mEq (mMul X E0) X :=
    bt3_mEq_trans (qb0_mMul_congr (bt3_mEq_refl X) qb0_E0_I4) (qb0_mMul_I4_r X)
  have hz : gEq (mSub (mMul E0 X) (mMul X E0) i j) gZero :=
    bt3_gEq_trans ((qb0_mSub_congr h1 h2) i j) (bt3_gSub_self (X i j))
  exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hz) (bt3_gMul_zero_r _)


/-! ### The sign and difference laws of the Gaussian product -/

theorem qb0_qNeg_sub (a b : RatV3) : qEq (qNeg (qSub a b)) (qSub (qNeg a) (qNeg b)) :=
  qNeg_add a (qNeg b)

theorem qb0_gMul_neg_l (z w : GaussianRat) : gEq (gMul (gNeg z) w) (gNeg (gMul z w)) := by
  refine ⟨?_, ?_⟩
  · refine bt2_qEq_trans
      (bt3_qSub_congr2 (qb0_qMul_neg_l z.1 w.1) (qb0_qMul_neg_l z.2 w.2)) ?_
    exact qEq_symm (qb0_qNeg_sub (qMul z.1 w.1) (qMul z.2 w.2))
  · refine bt2_qEq_trans
      (bt3_qAdd_congr2 (qb0_qMul_neg_l z.1 w.2) (qb0_qMul_neg_l z.2 w.1)) ?_
    exact qEq_symm (qNeg_add (qMul z.1 w.2) (qMul z.2 w.1))

theorem qb0_gMul_neg_r (z w : GaussianRat) : gEq (gMul z (gNeg w)) (gNeg (gMul z w)) := by
  refine ⟨?_, ?_⟩
  · refine bt2_qEq_trans
      (bt3_qSub_congr2 (qb0_qMul_neg_r z.1 w.1) (qb0_qMul_neg_r z.2 w.2)) ?_
    exact qEq_symm (qb0_qNeg_sub (qMul z.1 w.1) (qMul z.2 w.2))
  · refine bt2_qEq_trans
      (bt3_qAdd_congr2 (qb0_qMul_neg_r z.1 w.2) (qb0_qMul_neg_r z.2 w.1)) ?_
    exact qEq_symm (qNeg_add (qMul z.1 w.2) (qMul z.2 w.1))

theorem qb0_gConj_sub (z w : GaussianRat) :
    gEq (gConj (gSub z w)) (gSub (gConj z) (gConj w)) :=
  bt3_gEq_trans (qb0_gConj_add z (gNeg w))
    (bt3_gAdd_congr (bt3_gEq_refl (gConj z)) (qb0_gConj_neg w))

set_option linter.unusedSimpArgs false in
/-- A difference is minus the reversed difference. -/
theorem qb0_qSub_neg_swap (a b : RatV3) : qEq (qSub a b) (qNeg (qSub b a)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.natCast_one, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one, Int.one_mul,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add] <;> try omega

theorem qb0_gSub_neg_swap (z w : GaussianRat) : gEq (gSub z w) (gNeg (gSub w z)) :=
  ⟨qb0_qSub_neg_swap z.1 w.1, qb0_qSub_neg_swap z.2 w.2⟩

/-- The imaginary unit commutes with the sign: i times minus x is minus i times x. -/
theorem qb0_gI_neg (D : GaussianRat) : gEq (gMul gI (gNeg D)) (gMul (gNeg gI) D) :=
  bt3_gEq_trans (qb0_gMul_neg_r gI D) (bt3_gEq_symm (qb0_gMul_neg_l gI D))

/-! ### The conjugate transpose of a Hermitian matrix -/

theorem qb0_gConj_congr {z w : GaussianRat} (h : gEq z w) : gEq (gConj z) (gConj w) :=
  ⟨h.1, qEq_congr_neg h.2⟩

theorem qb0_dagger_congr {A B : Mat4} (h : mEq A B) : mEq (dagger A) (dagger B) :=
  fun i j => qb0_gConj_congr (h j i)

theorem qb0_dagger_herm {X : Mat4} (hx : IsHerm4 X) : mEq (dagger X) X :=
  fun i j => bt3_gEq_symm (hx i j)

/-- The conjugate transpose of a product of Hermitian matrices is the reversed
product. -/
theorem qb0_dagger_mMul_herm {X Y : Mat4} (hx : IsHerm4 X) (hy : IsHerm4 Y) :
    mEq (dagger (mMul X Y)) (mMul Y X) :=
  bt3_mEq_trans (dagger_mMul X Y)
    (qb0_mMul_congr (qb0_dagger_herm hy) (qb0_dagger_herm hx))

/-! ### T.QB.0.2 — the bracket of two Hermitian matrices is Hermitian -/

/-- The bracket of two Hermitian matrices is Hermitian: the algebra is real. -/
theorem T_QB_0_2_herm : T_QB_0_2_herm_stmt := by
  intro X Y hx hy i j
  have hXY : mEq (dagger (mMul X Y)) (mMul Y X) := qb0_dagger_mMul_herm hx hy
  have hYX : mEq (dagger (mMul Y X)) (mMul X Y) := qb0_dagger_mMul_herm hy hx
  show gEq (gMul (gNeg gI) (gSub (mMul X Y i j) (mMul Y X i j)))
           (gConj (gMul (gNeg gI) (gSub (mMul X Y j i) (mMul Y X j i))))
  refine bt3_gEq_symm ?_
  refine bt3_gEq_trans (qb0_gConj_mul (gNeg gI) (gSub (mMul X Y j i) (mMul Y X j i))) ?_
  refine bt3_gEq_trans (bt3_gMul_congr
    (bt3_gEq_trans (qb0_gConj_neg gI) (bt3_gNeg_congr qb0_gConj_gI))
    (qb0_gConj_sub (mMul X Y j i) (mMul Y X j i))) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) ((qb0_mSub_congr hXY hYX) i j)) ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gNeg_neg_l gI) (bt3_gEq_refl _)) ?_
  exact bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl gI)
      (qb0_gSub_neg_swap (mMul Y X i j) (mMul X Y i j)))
    (qb0_gI_neg (gSub (mMul X Y i j) (mMul Y X i j)))

end QB0

end Qubiticks