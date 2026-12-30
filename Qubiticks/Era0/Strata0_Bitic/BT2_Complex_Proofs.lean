import Qubiticks.Era0.Strata0_Bitic.BT2_CutMul_Proofs

/-!
Era 0 • Strata 0 (Bitic) — T.BT.2 — PROOFS, module 4 of 4: chiral complex numbers.

The T.BT.2.3 chirality material, on the located cuts of the chiral complex carrier:
rational interpolation and the cut arithmetic up to the four-quadrant product
(helpers bt2n_), and the located search that makes the negation an involution
(bt2n_cNeg_cNeg) and additive (bt2n_cNeg_cAdd) on located cuts.

Theorems proved here: T_BT_2_3_i_sq, T_BT_2_3_conj_involutive, T_BT_2_3_conj_add,
T_BT_2_3_conj_fixes_reals, T_BT_2_3_sign_char, T_BT_2_3_normsq_conj.  The two
remaining statements (T_BT_2_3_conj_mul, T_BT_2_3_chirality) need locatedness of
the quadrant products, i.e. the Located-closure layer of BT2_CutMul_Proofs.

Axiom ceiling for this tier: {propext, Quot.sound}.
-/

namespace Qubiticks

/-! ### RatV3: Int-level helper facts -/

set_option linter.unusedSimpArgs false in
theorem bt2n_int_dup (a b : Int) : a * (2 * b) = a * b + a * b := by
  rw [show (2 : Int) * b = b + b from Int.two_mul b, Int.mul_add]

set_option linter.unusedSimpArgs false in
theorem bt2n_int_mid_left (A B C D : Int) (_hB : 0 < B) (_hD : 0 < D)
    (h : A * D < C * B) :
    A * ((2 : Int) * B * D) < (A * D + C * B) * B := by
  have h3 : A * D * B < C * B * B := Int.mul_lt_mul_of_pos_right h _hB
  have h4 : A * B * D < C * B * B := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h3 ⊢
    exact h3
  have h2 : A * ((2 : Int) * B * D) = A * B * D + A * B * D := by
    rw [show (2 : Int) * B * D = 2 * (B * D) from by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]]
    rw [bt2n_int_dup A (B * D)]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hExp : A * B * D + C * B * B = (A * D + C * B) * B := by
    rw [Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h2, ← hExp]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_int_mid_right (A B C D : Int) (_hD : 0 < D) (h : A * D < C * B) :
    (A * D + C * B) * D < C * ((2 : Int) * B * D) := by
  have h3 : A * D * D < C * B * D := Int.mul_lt_mul_of_pos_right h _hD
  have h4 : A * D * D < C * D * B := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h3 ⊢
    exact h3
  have h2 : C * ((2 : Int) * B * D) = C * D * B + C * D * B := by
    rw [show (2 : Int) * B * D = 2 * (B * D) from by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]]
    rw [bt2n_int_dup C (B * D)]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hExp : A * D * D + C * D * B = (A * D + C * B) * D := by
    rw [Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h2, ← hExp]
  omega

theorem bt2n_int_mid_pos (A B : Int) (hA : 0 ≤ A) (_hB : 0 < B) : 0 < A + B := by
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_int_mid_sq (A B : Int) (_hA : 0 ≤ A) (hB : 0 < B) (h : A < B) :
    A * ((2 : Int) * B * (2 * B)) < (A + B) * (A + B) * B := by
  have hE : 0 < B - A := by omega
  have hsq : 0 < (B - A) * (B - A) := Int.mul_pos hE hE
  have h44 : (2 : Int) * 2 = 4 := by decide
  have e4 : (4 : Int) * (A * B) = A * B + A * B + A * B + A * B := by omega
  have e : (A + B) * (A + B) = 4 * (A * B) + (B - A) * (B - A) := by
    have eL : (A + B) * (A + B) = A * A + A * B + A * B + B * B := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
        Int.add_comm, Int.add_left_comm]
    have eR : 4 * (A * B) + (B - A) * (B - A) = A * A + A * B + A * B + B * B := by
      rw [e4, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
        Int.add_comm, Int.add_left_comm]
      omega
    rw [eL, ← eR]
  have hlt : 4 * (A * B) < (A + B) * (A + B) := by
    rw [e]
    omega
  have hfin : 4 * (A * B) * B < (A + B) * (A + B) * B :=
    Int.mul_lt_mul_of_pos_right hlt hB
  have eL2 : A * ((2 : Int) * B * (2 * B)) = 4 * (A * B) * B := by
    rw [show (2 : Int) * B * (2 * B) = ((2 : Int) * 2) * (B * B) from by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]]
    rw [h44]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [eL2]
  exact hfin

set_option linter.unusedSimpArgs false in
theorem bt2n_int_add_lt (A B C D E F : Int) (_hB : 0 < B) (_hD : 0 < D) (hF : 0 < F)
    (h : A * D < C * B) : (A * F + E * B) * (D * F) < (C * F + E * D) * (B * F) := by
  have h2 : A * D * (F * F) < C * B * (F * F) :=
    Int.mul_lt_mul_of_pos_right h (Int.mul_pos hF hF)
  have hL : (A * F + E * B) * (D * F) = A * D * (F * F) + E * B * D * F := by
    rw [Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
      Int.add_comm, Int.add_left_comm]
  have hR : (C * F + E * D) * (B * F) = C * B * (F * F) + E * D * B * F := by
    rw [Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
      Int.add_comm, Int.add_left_comm]
  rw [hL, hR]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm,
    Int.add_left_comm] at h2 ⊢
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_int_add_neg (A B E F : Int) (hB : 0 < B) (hE : E < 0) :
    (A * F + E * B) * B < A * (B * F) := by
  have h1 : E * (B * B) < 0 := Int.mul_neg_of_neg_of_pos hE (Int.mul_pos hB hB)
  have e1 : (A * F + E * B) * B = A * (F * B) + E * (B * B) := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have e2 : A * (B * F) = A * (F * B) := by rw [Int.mul_comm B F]
  rw [e1, e2]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_int_pos_add (A B E F : Int) (hB : 0 < B) (hE : 0 < E) :
    A * (B * F) < (A * F + E * B) * B := by
  have h1 : 0 < E * (B * B) := Int.mul_pos hE (Int.mul_pos hB hB)
  have e1 : (A * F + E * B) * B = A * (F * B) + E * (B * B) := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have e2 : A * (B * F) = A * (F * B) := by rw [Int.mul_comm B F]
  rw [e1, e2]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_int_sub_lt (A B C D E F : Int) (_hB : 0 < B) (_hD : 0 < D) (_hF : 0 < F)
    (h : A * (D * F) < (C * F + E * D) * B) :
    (A * F + (-E) * B) * D < C * (B * F) := by
  have h1 : A * (D * F) < C * (F * B) + E * (D * B) := by
    have hExp : (C * F + E * D) * B = C * (F * B) + E * (D * B) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    rw [hExp] at h
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have hneg : (-E) * (B * D) = -(E * (D * B)) := by
    rw [Int.neg_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have eL : (A * F + (-E) * B) * D = A * (F * D) + (-E) * (B * D) := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [eL, hneg]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h1 ⊢
  omega

/-! ### RatV3: order lemmas -/

theorem bt2n_qLt_irrefl (a : RatV3) : ¬ qLt a a := fun h => Int.lt_irrefl _ h

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_trans (a b c : RatV3) : qLt a b → qLt b c → qLt a c := by
  intro h1 h2
  have hB : (0 : Int) < (a.den : Int) := by exact_mod_cast a.den_pos
  have hD : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
  have hF : (0 : Int) < (c.den : Int) := by exact_mod_cast c.den_pos
  have h1' : a.num * (b.den : Int) < b.num * (a.den : Int) := h1
  have h2' : b.num * (c.den : Int) < c.num * (b.den : Int) := h2
  have k1 : a.num * (c.den : Int) * (b.den : Int)
      < b.num * (c.den : Int) * (a.den : Int) := by
    have h := Int.mul_lt_mul_of_pos_right h1' hF
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have k2 : b.num * (c.den : Int) * (a.den : Int)
      < c.num * (a.den : Int) * (b.den : Int) := by
    have h := Int.mul_lt_mul_of_pos_right h2' hB
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have k3 : a.num * (c.den : Int) * (b.den : Int)
      < c.num * (a.den : Int) * (b.den : Int) := Int.lt_trans k1 k2
  exact Int.lt_of_mul_lt_mul_right k3 (Int.le_of_lt hD)

theorem bt2n_qLt_asymm (a b : RatV3) : qLt a b → ¬ qLt b a :=
  fun h1 h2 => bt2n_qLt_irrefl a (bt2n_qLt_trans a b a h1 h2)

theorem bt2n_qEq_refl (a : RatV3) : qEq a a := rfl

theorem bt2n_qEq_symm (a b : RatV3) : qEq a b → qEq b a := fun h => h.symm

theorem bt2n_qEq_trans (a b c : RatV3) : qEq a b → qEq b c → qEq a c := by
  intro h1 h2
  have hB : (b.den : Int) ≠ 0 := by
    have hpos : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
    intro h0
    rw [h0] at hpos
    exact Int.lt_irrefl 0 hpos
  have h1' : a.num * (b.den : Int) = b.num * (a.den : Int) := h1
  have h2' : b.num * (c.den : Int) = c.num * (b.den : Int) := h2
  have e1 : a.num * (c.den : Int) * (b.den : Int)
      = b.num * (c.den : Int) * (a.den : Int) := by
    have h := congrArg (fun t => t * (c.den : Int)) h1'
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have e2 : b.num * (c.den : Int) * (a.den : Int)
      = c.num * (a.den : Int) * (b.den : Int) := by
    have h := congrArg (fun t => t * (a.den : Int)) h2'
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  exact Int.eq_of_mul_eq_mul_right hB (Eq.trans e1 e2)

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_congr_left (p q r : RatV3) : qEq p q → (qLt p r ↔ qLt q r) := by
  intro h
  have hB : (0 : Int) < (p.den : Int) := by exact_mod_cast p.den_pos
  have hD : (0 : Int) < (q.den : Int) := by exact_mod_cast q.den_pos
  have h1 : p.num * (r.den : Int) * (q.den : Int)
      = q.num * (r.den : Int) * (p.den : Int) := by
    have h' : p.num * (q.den : Int) = q.num * (p.den : Int) := h
    have e : p.num * (q.den : Int) * (r.den : Int)
        = q.num * (p.den : Int) * (r.den : Int) := congrArg (fun t => t * (r.den : Int)) h'
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at e ⊢
    exact e
  constructor
  · intro hlt
    have k : p.num * (r.den : Int) * (q.den : Int) < r.num * (p.den : Int) * (q.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hD
    rw [h1] at k
    have k' : q.num * (r.den : Int) * (p.den : Int) < r.num * (q.den : Int) * (p.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at k ⊢
      exact k
    exact Int.lt_of_mul_lt_mul_right k' (Int.le_of_lt hB)
  · intro hlt
    have k : q.num * (r.den : Int) * (p.den : Int) < r.num * (q.den : Int) * (p.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hB
    have h1' : q.num * (r.den : Int) * (p.den : Int)
        = p.num * (r.den : Int) * (q.den : Int) := h1.symm
    rw [h1'] at k
    have k' : p.num * (r.den : Int) * (q.den : Int) < r.num * (p.den : Int) * (q.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at k ⊢
      exact k
    exact Int.lt_of_mul_lt_mul_right k' (Int.le_of_lt hD)

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_congr_right (p q r : RatV3) : qEq p q → (qLt r p ↔ qLt r q) := by
  intro h
  have hB : (0 : Int) < (p.den : Int) := by exact_mod_cast p.den_pos
  have hD : (0 : Int) < (q.den : Int) := by exact_mod_cast q.den_pos
  have h1 : r.num * (p.den : Int) * (q.den : Int) = r.num * (q.den : Int) * (p.den : Int) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h2 : p.num * (r.den : Int) * (q.den : Int)
      = q.num * (r.den : Int) * (p.den : Int) := by
    have h' : p.num * (q.den : Int) = q.num * (p.den : Int) := h
    have e : p.num * (q.den : Int) * (r.den : Int)
        = q.num * (p.den : Int) * (r.den : Int) := congrArg (fun t => t * (r.den : Int)) h'
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at e ⊢
    exact e
  constructor
  · intro hlt
    have k : r.num * (p.den : Int) * (q.den : Int) < p.num * (r.den : Int) * (q.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hD
    rw [h1, h2] at k
    have k' : r.num * (q.den : Int) * (p.den : Int) < q.num * (r.den : Int) * (p.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at k ⊢
      exact k
    exact Int.lt_of_mul_lt_mul_right k' (Int.le_of_lt hB)
  · intro hlt
    have k : r.num * (q.den : Int) * (p.den : Int) < q.num * (r.den : Int) * (p.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hB
    rw [← h1, ← h2] at k
    have k' : r.num * (p.den : Int) * (q.den : Int) < p.num * (r.den : Int) * (q.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at k ⊢
      exact k
    exact Int.lt_of_mul_lt_mul_right k' (Int.le_of_lt hD)

theorem bt2n_qLe_of_qLt (a b : RatV3) : qLt a b → qLe a b := fun h => Int.le_of_lt h

theorem bt2n_qLe_of_not_qLt (a b : RatV3) : ¬ qLt a b → qLe b a := by
  intro h
  have h' : ¬ a.num * (b.den : Int) < b.num * (a.den : Int) := h
  exact (Int.not_lt).mp h'

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_of_qLe_of_qLt (a b c : RatV3) : qLe a b → qLt b c → qLt a c := by
  intro h1 h2
  have hB : (0 : Int) < (c.den : Int) := by exact_mod_cast c.den_pos
  have hA : (0 : Int) < (a.den : Int) := by exact_mod_cast a.den_pos
  have hD : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
  have h1' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h1
  have h2' : b.num * (c.den : Int) < c.num * (b.den : Int) := h2
  have k1 : a.num * (c.den : Int) * (b.den : Int)
      ≤ b.num * (c.den : Int) * (a.den : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt hB)
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have k2 : b.num * (c.den : Int) * (a.den : Int)
      < c.num * (a.den : Int) * (b.den : Int) := by
    have h := Int.mul_lt_mul_of_pos_right h2' hA
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have k3 : a.num * (c.den : Int) * (b.den : Int)
      < c.num * (a.den : Int) * (b.den : Int) := Int.lt_of_le_of_lt k1 k2
  exact Int.lt_of_mul_lt_mul_right k3 (Int.le_of_lt hD)

theorem bt2n_qLt_qZero (a : RatV3) : qLt qZero a ↔ 0 < a.num := by simp [qLt, qZero]

theorem bt2n_qLt_qZero' (a : RatV3) : qLt a qZero ↔ a.num < 0 := by simp [qLt, qZero]

theorem bt2n_qLt_qOne (a : RatV3) : qLt a qOne ↔ a.num < (a.den : Int) := by simp [qLt, qOne]

theorem bt2n_qZero_lt_qOne : qLt qZero qOne := by decide

theorem bt2n_qLe_refl (a : RatV3) : qLe a a := Int.le_refl _

theorem bt2n_qEq_qLe (a b : RatV3) : qEq a b → qLe a b := Int.le_of_eq

/-! ### RatV3: addition -/

set_option linter.unusedSimpArgs false in
theorem bt2n_qEq_qAdd_congr (p p' q q' : RatV3) : qEq p p' → qEq q q' →
    qEq (qAdd p q) (qAdd p' q') := by
  intro h1 h2
  have e1 : p.num * (p'.den : Int) * ((q.den : Int) * (q'.den : Int))
      = p'.num * (p.den : Int) * ((q.den : Int) * (q'.den : Int)) := by
    have h := congrArg (fun t => t * ((q.den : Int) * (q'.den : Int))) h1
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have e2 : q.num * (q'.den : Int) * ((p.den : Int) * (p'.den : Int))
      = q'.num * (q.den : Int) * ((p.den : Int) * (p'.den : Int)) := by
    have h := congrArg (fun t => t * ((p.den : Int) * (p'.den : Int))) h2
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have e1' : p.num * (q.den : Int) * (p'.den : Int) * (q'.den : Int)
      = p'.num * (q'.den : Int) * (p.den : Int) * (q.den : Int) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at e1 ⊢
    exact e1
  have e2' : q.num * (p.den : Int) * (p'.den : Int) * (q'.den : Int)
      = q'.num * (p'.den : Int) * (q.den : Int) * (p.den : Int) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at e2 ⊢
    exact e2
  have hsum : p.num * (q.den : Int) * (p'.den : Int) * (q'.den : Int)
        + q.num * (p.den : Int) * (p'.den : Int) * (q'.den : Int)
      = p'.num * (q'.den : Int) * (p.den : Int) * (q.den : Int)
        + q'.num * (p'.den : Int) * (q.den : Int) * (p.den : Int) := by
    rw [e1', e2']
  simp only [qEq, qAdd, Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hsum ⊢
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_comm (a b : RatV3) : qEq (qAdd a b) (qAdd b a) := by
  simp only [qEq, qAdd, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.add_comm]

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_assoc (a b c : RatV3) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  simp only [qEq, qAdd, Int.natCast_mul]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.add_assoc, Int.add_comm, Int.add_left_comm]

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_zero (a : RatV3) : qEq (qAdd a qZero) a := by
  simp only [qEq, qAdd, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul,
    Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_neg (a : RatV3) : qEq (qAdd a (qNeg a)) qZero := by
  simp only [qEq, qAdd, qNeg, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_neg,
    Int.neg_mul, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_lt_mono_right (a b c : RatV3) : qLt a b → qLt (qAdd a c) (qAdd b c) := by
  intro h
  have hB : (0 : Int) < (a.den : Int) := by exact_mod_cast a.den_pos
  have hD : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
  have hF : (0 : Int) < (c.den : Int) := by exact_mod_cast c.den_pos
  have h' : a.num * (b.den : Int) < b.num * (a.den : Int) := h
  have key := bt2n_int_add_lt a.num (a.den : Int) b.num (b.den : Int) c.num (c.den : Int)
    hB hD hF h'
  simp only [qLt, qAdd, Int.natCast_mul]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_lt_self (x y : RatV3) : qLt y qZero → qLt (qAdd x y) x := by
  intro h
  have hE : y.num < 0 := by
    have h' : y.num * (qZero.den : Int) < qZero.num * (y.den : Int) := h
    simpa only [qZero, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.mul_zero] using h'
  have hB : (0 : Int) < (x.den : Int) := by exact_mod_cast x.den_pos
  have key := bt2n_int_add_neg x.num (x.den : Int) y.num (y.den : Int) hB hE
  simp only [qLt, qAdd, Int.natCast_mul]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_qAdd_of_pos (x y : RatV3) : qLt qZero y → qLt x (qAdd x y) := by
  intro h
  have hE : 0 < y.num := by
    have h' : qZero.num * (y.den : Int) < y.num * (qZero.den : Int) := h
    simpa only [qZero, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.mul_zero] using h'
  have hB : (0 : Int) < (x.den : Int) := by exact_mod_cast x.den_pos
  have key := bt2n_int_pos_add x.num (x.den : Int) y.num (y.den : Int) hB hE
  simp only [qLt, qAdd, Int.natCast_mul]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qSub_lt_of_qLt_qAdd (a b c : RatV3) : qLt a (qAdd b c) →
    qLt (qSub a c) b := by
  intro h
  have hB : (0 : Int) < (a.den : Int) := by exact_mod_cast a.den_pos
  have hD : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
  have hF : (0 : Int) < (c.den : Int) := by exact_mod_cast c.den_pos
  have h' : a.num * ((qAdd b c).den : Int) < (qAdd b c).num * (a.den : Int) := h
  have h'' : a.num * ((b.den : Int) * (c.den : Int))
      < (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    simpa only [qAdd, Int.natCast_mul] using h'
  have key := bt2n_int_sub_lt a.num (a.den : Int) b.num (b.den : Int) c.num (c.den : Int)
    hB hD hF h''
  simp only [qLt, qSub, qAdd, qNeg, Int.natCast_mul]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_qSub_cancel (a b : RatV3) : qEq (qAdd (qSub a b) b) a := by
  have h1 : qEq (qAdd (qSub a b) b) (qAdd (qAdd a (qNeg b)) b) :=
    bt2n_qEq_qAdd_congr (qSub a b) (qAdd a (qNeg b)) b b rfl (bt2n_qEq_refl b)
  have h2 : qEq (qAdd (qAdd a (qNeg b)) b) (qAdd a (qAdd (qNeg b) b)) :=
    bt2n_qAdd_assoc a (qNeg b) b
  have h3 : qEq (qAdd (qNeg b) b) qZero :=
    bt2n_qEq_trans (qAdd (qNeg b) b) (qAdd b (qNeg b)) qZero
      (bt2n_qAdd_comm (qNeg b) b) (bt2n_qAdd_neg b)
  have h4 : qEq (qAdd a (qAdd (qNeg b) b)) (qAdd a qZero) :=
    bt2n_qEq_qAdd_congr a a (qAdd (qNeg b) b) qZero (bt2n_qEq_refl a) h3
  have h5 : qEq (qAdd a qZero) a := bt2n_qAdd_zero a
  exact bt2n_qEq_trans _ _ _ h1 (bt2n_qEq_trans _ _ _ h2 (bt2n_qEq_trans _ _ _ h4 h5))

set_option linter.unusedSimpArgs false in
theorem bt2n_qNeg_lt_iff (p r : RatV3) : qLt p (qNeg r) ↔ qLt r (qNeg p) := by
  simp only [qLt, qNeg, Int.neg_mul, Int.mul_neg]
  constructor <;> intro h <;> omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qNeg_lt (a b : RatV3) : qLt a b → qLt (qNeg b) (qNeg a) := by
  intro h
  simp only [qLt, qNeg, Int.neg_mul, Int.mul_neg]
  simp only [qLt] at h
  omega

theorem bt2n_qNeg_qZero : qEq (qNeg qZero) qZero := by decide
theorem bt2n_qLt_of_qLt_of_qLe (a b c : RatV3) : qLt a b → qLe b c → qLt a c := by
  intro h1 h2
  have hB : (0 : Int) < (c.den : Int) := by exact_mod_cast c.den_pos
  have hA : (0 : Int) < (a.den : Int) := by exact_mod_cast a.den_pos
  have hD : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
  have h1' : a.num * (b.den : Int) < b.num * (a.den : Int) := h1
  have h2' : b.num * (c.den : Int) ≤ c.num * (b.den : Int) := h2
  have k1 : a.num * (c.den : Int) * (b.den : Int)
      < b.num * (c.den : Int) * (a.den : Int) := by
    have h := Int.mul_lt_mul_of_pos_right h1' hB
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have k2 : b.num * (c.den : Int) * (a.den : Int)
      ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right h2' (Int.le_of_lt hA)
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
    exact h
  have k3 : a.num * (c.den : Int) * (b.den : Int)
      < c.num * (a.den : Int) * (b.den : Int) := Int.lt_of_lt_of_le k1 k2
  exact Int.lt_of_mul_lt_mul_right k3 (Int.le_of_lt hD)

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_lt_mono_left (u v x : RatV3) : qLt u v → qLt (qAdd x u) (qAdd x v) := by
  intro h
  have h1 : qLt (qAdd u x) (qAdd v x) := bt2n_qAdd_lt_mono_right u v x h
  have e1 : qEq (qAdd x u) (qAdd u x) := bt2n_qAdd_comm x u
  have e2 : qEq (qAdd v x) (qAdd x v) := bt2n_qAdd_comm v x
  exact (bt2n_qLt_congr_left (qAdd x u) (qAdd u x) (qAdd x v) e1).mpr
    ((bt2n_qLt_congr_right (qAdd v x) (qAdd x v) (qAdd u x) e2).mp h1)

set_option linter.unusedSimpArgs false in
theorem bt2n_qLe_neg (a b : RatV3) : qLe a b → qLe (qNeg b) (qNeg a) := by
  intro h
  simp only [qLe, qNeg, Int.neg_mul, Int.mul_neg] at h ⊢
  omega


/-! ### RatV3: multiplication -/

set_option linter.unusedSimpArgs false in
theorem bt2n_qMul_pos (a b : RatV3) : qLt qZero a → qLt qZero b → qLt qZero (qMul a b) := by
  intro h1 h2
  have h1' : 0 < a.num := by
    have h := h1
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using h
  have h2' : 0 < b.num := by
    have h := h2
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using h
  have hkey : 0 < a.num * b.num := Int.mul_pos h1' h2'
  simpa only [qLt, qMul, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.zero_mul] using hkey

set_option linter.unusedSimpArgs false in
theorem bt2n_qMul_lt_self_right (a b : RatV3) : qLt a qOne → qLt qZero b →
    qLt (qMul a b) b := by
  intro h1 h2
  have h1' : a.num < (a.den : Int) := by
    have h := h1
    simpa only [qLt, qOne, Int.natCast_one, Int.mul_one, Int.one_mul] using h
  have h2' : 0 < b.num := by
    have h := h2
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using h
  have hD : (0 : Int) < (b.den : Int) := by exact_mod_cast b.den_pos
  have k1 : a.num * b.num < (a.den : Int) * b.num := Int.mul_lt_mul_of_pos_right h1' h2'
  have k2 : a.num * b.num < b.num * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num] at k1
    exact k1
  have k3 : a.num * b.num * (b.den : Int) < (b.num * (a.den : Int)) * (b.den : Int) :=
    Int.mul_lt_mul_of_pos_right k2 hD
  have k4 : (b.num * (a.den : Int)) * (b.den : Int) = b.num * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_assoc (b.num) (a.den : Int) (b.den : Int)
  rw [k4] at k3
  simpa only [qLt, qMul, Int.natCast_mul] using k3

/-! ### RatV3: strict between-ness (density of the shares) -/

/-- The share strictly halfway between two shares. -/
def bt2n_qMid (p q : RatV3) : RatV3 :=
  ⟨p.num * (q.den : Int) + q.num * (p.den : Int), 2 * p.den * q.den,
    Nat.mul_pos (Nat.mul_pos (by decide) p.den_pos) q.den_pos⟩

set_option linter.unusedSimpArgs false in
theorem bt2n_qMid_lt_left (p q : RatV3) : qLt p q → qLt p (bt2n_qMid p q) := by
  intro h
  have h' : p.num * (q.den : Int) < q.num * (p.den : Int) := h
  have hB : (0 : Int) < (p.den : Int) := by exact_mod_cast p.den_pos
  have hD : (0 : Int) < (q.den : Int) := by exact_mod_cast q.den_pos
  have key := bt2n_int_mid_left p.num (p.den : Int) q.num (q.den : Int) hB hD h'
  simp only [qLt, bt2n_qMid, Int.natCast_mul, Int.natCast_one]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qMid_lt_right (p q : RatV3) : qLt p q → qLt (bt2n_qMid p q) q := by
  intro h
  have h' : p.num * (q.den : Int) < q.num * (p.den : Int) := h
  have hD : (0 : Int) < (q.den : Int) := by exact_mod_cast q.den_pos
  have key := bt2n_int_mid_right p.num (p.den : Int) q.num (q.den : Int) hD h'
  simp only [qLt, bt2n_qMid, Int.natCast_mul, Int.natCast_one]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qMid_qZero_lt (q : RatV3) : qLe qZero q → qLt qZero (bt2n_qMid q qOne) := by
  intro h
  have h' : (0 : Int) ≤ q.num := by
    have hh : (0 : Int) * (q.den : Int) ≤ q.num * (qZero.den : Int) := h
    simpa only [qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hh
  have hB : (0 : Int) < (q.den : Int) := by exact_mod_cast q.den_pos
  have key := bt2n_int_mid_pos q.num (q.den : Int) h' hB
  simp only [qLt, bt2n_qMid, qZero, qOne, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.one_mul, Int.zero_mul]
  exact key

set_option linter.unusedSimpArgs false in
theorem bt2n_qMid_sq_gt (q : RatV3) : qLe qZero q → qLt q qOne →
    qLt q (qMul (bt2n_qMid q qOne) (bt2n_qMid q qOne)) := by
  intro h0 h1
  have h0' : (0 : Int) ≤ q.num := by
    have hh : (0 : Int) * (q.den : Int) ≤ q.num * (qZero.den : Int) := h0
    simpa only [qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hh
  have h1' : q.num < (q.den : Int) := by
    have hh : q.num * (qOne.den : Int) < qOne.num * (q.den : Int) := h1
    simpa only [qOne, Int.natCast_one, Int.mul_one, Int.one_mul] using hh
  have hB : (0 : Int) < (q.den : Int) := by exact_mod_cast q.den_pos
  have key := bt2n_int_mid_sq q.num (q.den : Int) h0' hB h1'
  simp only [qLt, qMul, bt2n_qMid, qZero, qOne, Int.natCast_mul, Int.natCast_one,
    Int.mul_one, Int.one_mul]
  exact key

/-- The shares are dense: strictly between any two shares lies another. -/
theorem bt2n_qLt_dense (p q : RatV3) : qLt p q → ∃ r, qLt p r ∧ qLt r q :=
  fun h => ⟨bt2n_qMid p q, bt2n_qMid_lt_left p q h, bt2n_qMid_lt_right p q h⟩
/-! ### Cuts: equality, congruence, cut conditions -/

theorem bt2n_cEq_refl (a : Cut) : cEq a a := fun _ => Iff.rfl

theorem bt2n_cEq_symm (a b : Cut) : cEq a b → cEq b a := fun h q => (h q).symm

theorem bt2n_cEq_trans (a b c : Cut) : cEq a b → cEq b c → cEq a c :=
  fun h1 h2 q => (h1 q).trans (h2 q)

theorem bt2n_cAdd_congr (a a' b b' : Cut) (ha : cEq a a') (hb : cEq b b') :
    cEq (cAdd a b) (cAdd a' b') := by
  intro q
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨x, y, (ha x).mp hx, (hb y).mp hy, hq⟩
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨x, y, (ha x).mpr hx, (hb y).mpr hy, hq⟩

theorem bt2n_cNeg_congr (a a' : Cut) (h : cEq a a') : cEq (cNeg a) (cNeg a') := by
  intro q
  constructor
  · rintro ⟨r, hr, hq⟩
    exact ⟨r, fun s hs => hr s ((h s).mpr hs), hq⟩
  · rintro ⟨r, hr, hq⟩
    exact ⟨r, fun s hs => hr s ((h s).mp hs), hq⟩

theorem bt2n_cPosPart_congr (a a' : Cut) (h : cEq a a') :
    cEq (cPosPart a) (cPosPart a') := by
  intro q
  constructor
  · rintro (⟨x, hx, h0, hq⟩ | hneg)
    · exact Or.inl ⟨x, (h x).mp hx, h0, hq⟩
    · exact Or.inr hneg
  · rintro (⟨x, hx, h0, hq⟩ | hneg)
    · exact Or.inl ⟨x, (h x).mpr hx, h0, hq⟩
    · exact Or.inr hneg

theorem bt2n_cMulNonneg_congr (a a' b b' : Cut) (ha : cEq a a') (hb : cEq b b') :
    cEq (cMulNonneg a b) (cMulNonneg a' b') := by
  intro q
  constructor
  · rintro (hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩)
    · exact Or.inl hneg
    · exact Or.inr ⟨x, y, (ha x).mp hx, (hb y).mp hy, h0x, h0y, hq⟩
  · rintro (hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩)
    · exact Or.inl hneg
    · exact Or.inr ⟨x, y, (ha x).mpr hx, (hb y).mpr hy, h0x, h0y, hq⟩

theorem bt2n_cMul_congr (a a' b b' : Cut) (ha : cEq a a') (hb : cEq b b') :
    cEq (cMul a b) (cMul a' b') := by
  have hP1 : cEq (cPosPart a) (cPosPart a') := bt2n_cPosPart_congr a a' ha
  have hP2 : cEq (cPosPart b) (cPosPart b') := bt2n_cPosPart_congr b b' hb
  have hN1 : cEq (cPosPart (cNeg a)) (cPosPart (cNeg a')) :=
    bt2n_cPosPart_congr _ _ (bt2n_cNeg_congr a a' ha)
  have hN2 : cEq (cPosPart (cNeg b)) (cPosPart (cNeg b')) :=
    bt2n_cPosPart_congr _ _ (bt2n_cNeg_congr b b' hb)
  exact bt2n_cAdd_congr _ _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP1 hP2)
    (bt2n_cAdd_congr _ _ _ _ (bt2n_cNeg_congr _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP1 hN2))
      (bt2n_cAdd_congr _ _ _ _ (bt2n_cNeg_congr _ _ (bt2n_cMulNonneg_congr _ _ _ _ hN1 hP2))
        (bt2n_cMulNonneg_congr _ _ _ _ hN1 hN2)))

/-! ### downward closure and no greatest element -/

theorem bt2n_downward_ofRat (r : RatV3) : downward (ofRat r) :=
  fun q s h1 h2 => bt2n_qLt_trans s q r h2 h1

theorem bt2n_downward_zero : downward zero :=
  fun q s h1 h2 => bt2n_qLt_trans s q qZero h2 h1

theorem bt2n_downward_cNeg (a : Cut) : downward (cNeg a) := by
  intro q s h1 h2
  rcases h1 with ⟨r, hr, hq⟩
  exact ⟨r, hr, bt2n_qLt_trans s q (qNeg r) h2 hq⟩

theorem bt2n_downward_cAdd (a b : Cut) (_ha : downward a) (_hb : downward b) :
    downward (cAdd a b) := by
  intro q s h1 h2
  rcases h1 with ⟨x, y, hx, hy, hq⟩
  exact ⟨x, y, hx, hy, bt2n_qLt_trans s q (qAdd x y) h2 hq⟩

theorem bt2n_downward_cPosPart (a : Cut) : downward (cPosPart a) := by
  intro q s h1 h2
  rcases h1 with ⟨x, hx, h0, hq⟩ | hneg
  · exact Or.inl ⟨x, hx, h0, bt2n_qLt_trans s q x h2 hq⟩
  · exact Or.inr (bt2n_qLt_trans s q qZero h2 hneg)

theorem bt2n_downward_cMulNonneg (a b : Cut) : downward (cMulNonneg a b) := by
  intro q s h1 h2
  rcases h1 with hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩
  · exact Or.inl (bt2n_qLt_trans s q qZero h2 hneg)
  · exact Or.inr ⟨x, y, hx, hy, h0x, h0y, bt2n_qLt_trans s q (qMul x y) h2 hq⟩

theorem bt2n_no_max_ofRat (r : RatV3) : no_max (ofRat r) :=
  fun q h => ⟨bt2n_qMid q r, bt2n_qMid_lt_right q r h, bt2n_qMid_lt_left q r h⟩

theorem bt2n_no_max_zero : no_max zero :=
  fun q h => ⟨bt2n_qMid q qZero, bt2n_qMid_lt_right q qZero h, bt2n_qMid_lt_left q qZero h⟩

theorem bt2n_no_max_cNeg (a : Cut) : no_max (cNeg a) := by
  rintro q ⟨r, hr, hq⟩
  exact ⟨bt2n_qMid q (qNeg r), ⟨r, hr, bt2n_qMid_lt_right q (qNeg r) hq⟩,
    bt2n_qMid_lt_left q (qNeg r) hq⟩

theorem bt2n_no_max_cAdd (_a b : Cut) (hnb : no_max b) : no_max (cAdd _a b) := by
  rintro q ⟨x, y, hx, hy, hq⟩
  rcases hnb y hy with ⟨y', hy', hyy⟩
  have hqq : qLt q (qAdd x y') :=
    bt2n_qLt_trans q (qAdd x y) (qAdd x y') hq (bt2n_qAdd_lt_mono_left y y' x hyy)
  exact ⟨bt2n_qMid q (qAdd x y'), ⟨x, y', hx, hy', bt2n_qMid_lt_right q (qAdd x y') hqq⟩,
    bt2n_qMid_lt_left q (qAdd x y') hqq⟩

theorem bt2n_no_max_cPosPart (a : Cut) : no_max (cPosPart a) := by
  rintro q (⟨x, hx, h0, hq⟩ | hneg)
  · exact ⟨bt2n_qMid q x, Or.inl ⟨x, hx, h0, bt2n_qMid_lt_right q x hq⟩,
      bt2n_qMid_lt_left q x hq⟩
  · exact ⟨bt2n_qMid q qZero, Or.inr (bt2n_qMid_lt_right q qZero hneg),
      bt2n_qMid_lt_left q qZero hneg⟩

theorem bt2n_no_max_cMulNonneg (a b : Cut) : no_max (cMulNonneg a b) := by
  rintro q (hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩)
  · exact ⟨bt2n_qMid q qZero, Or.inl (bt2n_qMid_lt_right q qZero hneg),
      bt2n_qMid_lt_left q qZero hneg⟩
  · exact ⟨bt2n_qMid q (qMul x y),
      Or.inr ⟨x, y, hx, hy, h0x, h0y, bt2n_qMid_lt_right q (qMul x y) hq⟩,
      bt2n_qMid_lt_left q (qMul x y) hq⟩

/-! ### Cuts: addition laws -/

theorem bt2n_cAdd_comm (a b : Cut) : cEq (cAdd a b) (cAdd b a) := by
  intro q
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨y, x, hy, hx, (bt2n_qLt_congr_right (qAdd x y) (qAdd y x) q
      (bt2n_qAdd_comm x y)).mp hq⟩
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨y, x, hy, hx, (bt2n_qLt_congr_right (qAdd x y) (qAdd y x) q
      (bt2n_qAdd_comm x y)).mp hq⟩

/-- The unit law for addition on the right, for a cut with no greatest element. -/
theorem bt2n_cAdd_zero_right (a : Cut) (hd : downward a) (hn : no_max a) :
    cEq (cAdd a zero) a := by
  intro q
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    exact hd x q hx (bt2n_qLt_trans q (qAdd x y) x hq (bt2n_qAdd_lt_self x y hy))
  · intro hq
    rcases hn q hq with ⟨y, hy, hqy⟩
    have hsub : qLt (qSub q y) qZero := by
      have h1 : qLt q (qAdd qZero y) :=
        (bt2n_qLt_congr_right (qAdd qZero y) y q
          (bt2n_qEq_trans (qAdd qZero y) (qAdd y qZero) y
            (bt2n_qAdd_comm qZero y) (bt2n_qAdd_zero y))).mpr hqy
      exact bt2n_qSub_lt_of_qLt_qAdd q qZero y h1
    have hmid1 : qLt (qSub q y) (bt2n_qMid (qSub q y) qZero) :=
      bt2n_qMid_lt_left (qSub q y) qZero hsub
    have hmid2 : qLt (bt2n_qMid (qSub q y) qZero) qZero :=
      bt2n_qMid_lt_right (qSub q y) qZero hsub
    have hmono : qLt (qAdd (qSub q y) y) (qAdd (bt2n_qMid (qSub q y) qZero) y) :=
      bt2n_qAdd_lt_mono_right (qSub q y) (bt2n_qMid (qSub q y) qZero) y hmid1
    have h2 : qLt q (qAdd (bt2n_qMid (qSub q y) qZero) y) :=
      (bt2n_qLt_congr_left (qAdd (qSub q y) y) q
        (qAdd (bt2n_qMid (qSub q y) qZero) y) (bt2n_qAdd_qSub_cancel q y)).mp hmono
    have hfin : qLt q (qAdd y (bt2n_qMid (qSub q y) qZero)) :=
      (bt2n_qLt_congr_right (qAdd (bt2n_qMid (qSub q y) qZero) y)
        (qAdd y (bt2n_qMid (qSub q y) qZero)) q
        (bt2n_qAdd_comm (bt2n_qMid (qSub q y) qZero) y)).mp h2
    exact ⟨y, bt2n_qMid (qSub q y) qZero, hy, hmid2, hfin⟩

theorem bt2n_cAdd_zero_left (a : Cut) (hd : downward a) (hn : no_max a) :
    cEq (cAdd zero a) a :=
  bt2n_cEq_trans _ _ _ (bt2n_cAdd_comm zero a) (bt2n_cAdd_zero_right a hd hn)

theorem bt2n_cAdd_assoc (a b c : Cut) (hnb : no_max b) (hna : no_max a) :
    cEq (cAdd (cAdd a b) c) (cAdd a (cAdd b c)) := by
  intro q
  constructor
  · rintro ⟨s, z, ⟨x, y, hx, hy, hs⟩, hz, hq⟩
    rcases hnb y hy with ⟨y', hy', hyy⟩
    have hyz : qLt (qAdd y z) (qAdd y' z) := bt2n_qAdd_lt_mono_right y y' z hyy
    have hmid1 : qLt (bt2n_qMid (qAdd y z) (qAdd y' z)) (qAdd y' z) :=
      bt2n_qMid_lt_right (qAdd y z) (qAdd y' z) hyz
    have hmid2 : qLt (qAdd y z) (bt2n_qMid (qAdd y z) (qAdd y' z)) :=
      bt2n_qMid_lt_left (qAdd y z) (qAdd y' z) hyz
    have hstep : qLt q (qAdd (qAdd x y) z) :=
      bt2n_qLt_trans q (qAdd s z) (qAdd (qAdd x y) z) hq
        (bt2n_qAdd_lt_mono_right s (qAdd x y) z hs)
    have hstep2 : qLt q (qAdd x (qAdd y z)) :=
      (bt2n_qLt_congr_right (qAdd (qAdd x y) z) (qAdd x (qAdd y z)) q
        (bt2n_qAdd_assoc x y z)).mp hstep
    have hstep3 : qLt (qAdd x (qAdd y z)) (qAdd x (bt2n_qMid (qAdd y z) (qAdd y' z))) :=
      bt2n_qAdd_lt_mono_left (qAdd y z) (bt2n_qMid (qAdd y z) (qAdd y' z)) x hmid2
    exact ⟨x, bt2n_qMid (qAdd y z) (qAdd y' z), hx, ⟨y', z, hy', hz, hmid1⟩,
      bt2n_qLt_trans q (qAdd x (qAdd y z)) _ hstep2 hstep3⟩
  · rintro ⟨x, u, hx, ⟨y, z, hy, hz, hu⟩, hq⟩
    rcases hna x hx with ⟨x', hx', hxx⟩
    rcases hnb y hy with ⟨y', hy', hyy⟩
    have hstep1 : qLt (qAdd x u) (qAdd x (qAdd y z)) :=
      bt2n_qAdd_lt_mono_left u (qAdd y z) x hu
    have hstep2 : qLt q (qAdd x (qAdd y z)) := bt2n_qLt_trans q (qAdd x u) _ hq hstep1
    have hstep3 : qLt q (qAdd (qAdd x y) z) :=
      (bt2n_qLt_congr_right (qAdd (qAdd x y) z) (qAdd x (qAdd y z)) q
        (bt2n_qAdd_assoc x y z)).mpr hstep2
    have hsub : qLt (qSub q z) (qAdd x y) := bt2n_qSub_lt_of_qLt_qAdd q (qAdd x y) z hstep3
    have hxx1 : qLt (qAdd x y) (qAdd x' y) := bt2n_qAdd_lt_mono_right x x' y hxx
    have hyy1 : qLt (qAdd x' y) (qAdd x' y') := bt2n_qAdd_lt_mono_left y y' x' hyy
    have hsub' : qLt (qSub q z) (qAdd x' y') :=
      bt2n_qLt_trans _ _ _ (bt2n_qLt_trans _ _ _ hsub hxx1) hyy1
    have hmid1 : qLt (qSub q z) (bt2n_qMid (qSub q z) (qAdd x' y')) :=
      bt2n_qMid_lt_left (qSub q z) (qAdd x' y') hsub'
    have hmid2 : qLt (bt2n_qMid (qSub q z) (qAdd x' y')) (qAdd x' y') :=
      bt2n_qMid_lt_right (qSub q z) (qAdd x' y') hsub'
    have hfin : qLt q (qAdd (bt2n_qMid (qSub q z) (qAdd x' y')) z) := by
      have h1 : qLt (qAdd (qSub q z) z) (qAdd (bt2n_qMid (qSub q z) (qAdd x' y')) z) :=
        bt2n_qAdd_lt_mono_right (qSub q z) (bt2n_qMid (qSub q z) (qAdd x' y')) z hmid1
      exact (bt2n_qLt_congr_left (qAdd (qSub q z) z) q
        (qAdd (bt2n_qMid (qSub q z) (qAdd x' y')) z) (bt2n_qAdd_qSub_cancel q z)).mp h1
    exact ⟨bt2n_qMid (qSub q z) (qAdd x' y'), z, ⟨x', y', hx', hy', hmid2⟩, hz, hfin⟩

/-- Adjacent transposition inside a three-fold sum. -/
theorem bt2n_cAdd_swap (x y z : Cut) (hny : no_max y) (hnx : no_max x) :
    cEq (cAdd x (cAdd y z)) (cAdd y (cAdd x z)) :=
  bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (bt2n_cAdd_assoc x y z hny hnx))
    (bt2n_cEq_trans _ _ _
      (bt2n_cAdd_congr _ _ _ _ (bt2n_cAdd_comm x y) (bt2n_cEq_refl z))
      (bt2n_cAdd_assoc y x z hnx hny))

/-- Full reversal of a four-fold sum. -/
theorem bt2n_cAdd4_rev (p q r s : Cut) (hnq : no_max q) (hnr : no_max r)
    (hnp : no_max p) (hns : no_max s) :
    cEq (cAdd p (cAdd q (cAdd r s))) (cAdd s (cAdd r (cAdd q p))) := by
  have e1 : cEq (cAdd p (cAdd q (cAdd r s))) (cAdd p (cAdd q (cAdd s r))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl p)
      (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl q) (bt2n_cAdd_comm r s))
  have e2 : cEq (cAdd p (cAdd q (cAdd s r))) (cAdd p (cAdd s (cAdd q r))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl p) (bt2n_cAdd_swap q s r hns hnq)
  have e3 : cEq (cAdd p (cAdd s (cAdd q r))) (cAdd s (cAdd p (cAdd q r))) :=
    bt2n_cAdd_swap p s (cAdd q r) hns hnp
  have e4 : cEq (cAdd s (cAdd p (cAdd q r))) (cAdd s (cAdd q (cAdd p r))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl s) (bt2n_cAdd_swap p q r hnq hnp)
  have e5 : cEq (cAdd s (cAdd q (cAdd p r))) (cAdd s (cAdd q (cAdd r p))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl s)
      (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl q) (bt2n_cAdd_comm p r))
  have e6 : cEq (cAdd s (cAdd q (cAdd r p))) (cAdd s (cAdd r (cAdd q p))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl s) (bt2n_cAdd_swap q r p hnr hnq)
  exact bt2n_cEq_trans _ _ _ e1 (bt2n_cEq_trans _ _ _ e2 (bt2n_cEq_trans _ _ _ e3
    (bt2n_cEq_trans _ _ _ e4 (bt2n_cEq_trans _ _ _ e5 e6))))

/-! ### Cuts: negation and the rational units -/

theorem bt2n_cNeg_ofRat (r : RatV3) : cEq (cNeg (ofRat r)) (ofRat (qNeg r)) := by
  intro q
  constructor
  · rintro ⟨t, ht, hq⟩
    have hle : qLe r t := bt2n_qLe_of_not_qLt t r (fun hlt => by
      rcases bt2n_qLt_dense t r hlt with ⟨u, htu, hur⟩
      exact bt2n_qLt_asymm u t (ht u hur) htu)
    exact bt2n_qLt_of_qLt_of_qLe q (qNeg t) (qNeg r) hq (bt2n_qLe_neg r t hle)
  · intro hq
    exact ⟨r, fun s hs => hs, hq⟩

theorem bt2n_cEq_ofRat_of_qEq (p q : RatV3) : qEq p q → cEq (ofRat p) (ofRat q) :=
  fun h r => bt2n_qLt_congr_right p q r h

theorem bt2n_cNeg_zero : cEq (cNeg zero) zero :=
  bt2n_cEq_trans _ _ _ (bt2n_cNeg_ofRat qZero)
    (bt2n_cEq_ofRat_of_qEq (qNeg qZero) qZero bt2n_qNeg_qZero)

/-! ### Cuts: positive parts and the one-quadrant product -/

theorem bt2n_cPosPart_zero : cEq (cPosPart zero) zero := by
  intro q
  constructor
  · rintro (⟨x, hx, h0, hq⟩ | hneg)
    · exact absurd h0 (bt2n_qLt_asymm x qZero hx)
    · exact hneg
  · intro hq
    exact Or.inr hq

theorem bt2n_cPosPart_ofRat_one : cEq (cPosPart (ofRat qOne)) (ofRat qOne) := by
  intro q
  constructor
  · rintro (⟨x, hx, h0, hq⟩ | hneg)
    · exact bt2n_qLt_trans q x qOne hq hx
    · exact bt2n_qLt_trans q qZero qOne hneg bt2n_qZero_lt_qOne
  · intro hq
    by_cases hlt : qLt q qZero
    · exact Or.inr hlt
    · have hle : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hlt
      exact Or.inl ⟨bt2n_qMid q qOne, bt2n_qMid_lt_right q qOne hq,
        bt2n_qMid_qZero_lt q hle, bt2n_qMid_lt_left q qOne hq⟩

theorem bt2n_cPosPart_ofRat_neg_one : cEq (cPosPart (ofRat (qNeg qOne))) zero := by
  intro q
  constructor
  · rintro (⟨x, hx, h0, hq⟩ | hneg)
    · exact absurd (bt2n_qLt_trans qZero x (qNeg qOne) h0 hx) (by decide)
    · exact hneg
  · intro hq
    exact Or.inr hq

theorem bt2n_cMulNonneg_zero_left (b : Cut) : cEq (cMulNonneg zero b) zero := by
  intro q
  constructor
  · rintro (hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩)
    · exact hneg
    · exact absurd h0x (bt2n_qLt_asymm x qZero hx)
  · intro hq
    exact Or.inl hq

theorem bt2n_cMulNonneg_zero_right (a : Cut) : cEq (cMulNonneg a zero) zero := by
  intro q
  constructor
  · rintro (hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩)
    · exact hneg
    · exact absurd h0y (bt2n_qLt_asymm y qZero hy)
  · intro hq
    exact Or.inl hq

/-- The product of the unit with itself in the non-negative quadrant. -/
theorem bt2n_cMulNonneg_ofRat_one_one :
    cEq (cMulNonneg (ofRat qOne) (ofRat qOne)) (ofRat qOne) := by
  intro q
  constructor
  · rintro (hneg | ⟨x, y, hx, hy, h0x, h0y, hq⟩)
    · exact bt2n_qLt_trans q qZero qOne hneg bt2n_qZero_lt_qOne
    · have h1 : qLt (qMul x y) y := bt2n_qMul_lt_self_right x y hx h0y
      have h2 : qLt q y := bt2n_qLt_trans q (qMul x y) y hq h1
      exact bt2n_qLt_trans q y qOne h2 hy
  · intro hq
    by_cases hlt : qLt q qZero
    · exact Or.inl hlt
    · have hle : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hlt
      exact Or.inr ⟨bt2n_qMid q qOne, bt2n_qMid q qOne, bt2n_qMid_lt_right q qOne hq,
        bt2n_qMid_lt_right q qOne hq, bt2n_qMid_qZero_lt q hle, bt2n_qMid_qZero_lt q hle,
        bt2n_qMid_sq_gt q hle hq⟩

/-! ### Cuts: the four-quadrant product of the imaginary unit -/

/-- Rewrite a product of two cuts in terms of four named quadrant pieces. -/
theorem bt2n_cMul_quad (a b A B C D : Cut)
    (hA : cEq (cMulNonneg (cPosPart a) (cPosPart b)) A)
    (hB : cEq (cMulNonneg (cPosPart a) (cPosPart (cNeg b))) B)
    (hC : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)) C)
    (hD : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) D) :
    cEq (cMul a b) (cAdd A (cAdd (cNeg B) (cAdd (cNeg C) D))) :=
  bt2n_cAdd_congr _ _ _ _ hA
    (bt2n_cAdd_congr _ _ _ _ (bt2n_cNeg_congr _ _ hB)
      (bt2n_cAdd_congr _ _ _ _ (bt2n_cNeg_congr _ _ hC) hD))

/-- A four-quadrant sum of vanishing pieces vanishes. -/
theorem bt2n_cMul_quad_zero (A B C D : Cut) (hA : cEq A zero) (hB : cEq B zero)
    (hC : cEq C zero) (hD : cEq D zero) :
    cEq (cAdd A (cAdd (cNeg B) (cAdd (cNeg C) D))) zero := by
  have hB' : cEq (cNeg B) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr B zero hB) bt2n_cNeg_zero
  have hC' : cEq (cNeg C) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr C zero hC) bt2n_cNeg_zero
  have h00 : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have h1 : cEq (cAdd (cNeg C) D) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hC' hD) h00
  have h2 : cEq (cAdd (cNeg B) (cAdd (cNeg C) D)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hB' h1) h00
  exact bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hA h2) h00

/-- A leading cut followed by three vanishing pieces is the leading cut. -/
theorem bt2n_cAdd_zeros_right (A : Cut) (hd : downward A) (hn : no_max A) :
    cEq (cAdd A (cAdd zero (cAdd zero zero))) A := by
  have h00 : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have h1 : cEq (cAdd zero (cAdd zero zero)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl zero) h00)
      (bt2n_cAdd_zero_left zero bt2n_downward_zero bt2n_no_max_zero)
  have h2 : cEq (cAdd A (cAdd zero (cAdd zero zero))) (cAdd A zero) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl A) h1
  exact bt2n_cEq_trans _ _ _ h2 (bt2n_cAdd_zero_right A hd hn)

/-- Three vanishing pieces followed by a cut are that cut. -/
theorem bt2n_cAdd_zeros_left (A : Cut) (hd : downward A) (hn : no_max A) :
    cEq (cAdd zero (cAdd zero (cAdd zero A))) A := by
  have h1 : cEq (cAdd zero A) A := bt2n_cAdd_zero_left A hd hn
  have h2 : cEq (cAdd zero (cAdd zero A)) A :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl zero) h1)
      (bt2n_cAdd_zero_left A hd hn)
  exact bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl zero) h2)
    (bt2n_cAdd_zero_left A hd hn)

theorem bt2n_cMul_zero_left (b : Cut) : cEq (cMul zero b) zero := by
  have hP : cEq (cPosPart zero) zero := bt2n_cPosPart_zero
  have hN : cEq (cPosPart (cNeg zero)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cPosPart_congr _ _ bt2n_cNeg_zero) hP
  have hA : cEq (cMulNonneg (cPosPart zero) (cPosPart b)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hB : cEq (cMulNonneg (cPosPart zero) (cPosPart (cNeg b))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg zero)) (cPosPart b)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hN (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg zero)) (cPosPart (cNeg b))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hN (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  exact bt2n_cEq_trans _ _ _ (bt2n_cMul_quad zero b zero zero zero zero hA hB hC hD)
    (bt2n_cMul_quad_zero zero zero zero zero (bt2n_cEq_refl _) (bt2n_cEq_refl _)
      (bt2n_cEq_refl _) (bt2n_cEq_refl _))

theorem bt2n_cMul_zero_right (a : Cut) : cEq (cMul a zero) zero := by
  have hP : cEq (cPosPart zero) zero := bt2n_cPosPart_zero
  have hN : cEq (cPosPart (cNeg zero)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cPosPart_congr _ _ bt2n_cNeg_zero) hP
  have hA : cEq (cMulNonneg (cPosPart a) (cPosPart zero)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hP)
      (bt2n_cMulNonneg_zero_right _)
  have hB : cEq (cMulNonneg (cPosPart a) (cPosPart (cNeg zero))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hN)
      (bt2n_cMulNonneg_zero_right _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart zero)) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hP)
      (bt2n_cMulNonneg_zero_right _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg zero))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hN)
      (bt2n_cMulNonneg_zero_right _)
  exact bt2n_cEq_trans _ _ _ (bt2n_cMul_quad a zero zero zero zero zero hA hB hC hD)
    (bt2n_cMul_quad_zero zero zero zero zero (bt2n_cEq_refl _) (bt2n_cEq_refl _)
      (bt2n_cEq_refl _) (bt2n_cEq_refl _))

theorem bt2n_cMul_one_one : cEq (cMul (ofRat qOne) (ofRat qOne)) (ofRat qOne) := by
  have hP1 : cEq (cPosPart (ofRat qOne)) (ofRat qOne) := bt2n_cPosPart_ofRat_one
  have hP0 : cEq (cPosPart (cNeg (ofRat qOne))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cPosPart_congr _ _ (bt2n_cNeg_ofRat qOne))
      bt2n_cPosPart_ofRat_neg_one
  have hA : cEq (cMulNonneg (cPosPart (ofRat qOne)) (cPosPart (ofRat qOne))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP1 hP1)
      bt2n_cMulNonneg_ofRat_one_one
  have hB : cEq (cMulNonneg (cPosPart (ofRat qOne)) (cPosPart (cNeg (ofRat qOne)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP1 hP0)
      (bt2n_cMulNonneg_zero_right _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg (ofRat qOne))) (cPosPart (ofRat qOne))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP0 hP1)
      (bt2n_cMulNonneg_zero_left _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg (ofRat qOne)))
      (cPosPart (cNeg (ofRat qOne)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hP0 hP0)
      (bt2n_cMulNonneg_zero_left _)
  have hneg : cEq (cAdd (cNeg zero) (cAdd (cNeg zero) zero)) (cAdd zero (cAdd zero zero)) :=
    bt2n_cAdd_congr _ _ _ _ bt2n_cNeg_zero
      (bt2n_cAdd_congr _ _ _ _ bt2n_cNeg_zero (bt2n_cEq_refl zero))
  exact bt2n_cEq_trans _ _ _
    (bt2n_cMul_quad (ofRat qOne) (ofRat qOne) (ofRat qOne) zero zero zero hA hB hC hD)
    (bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hneg)
      (bt2n_cAdd_zeros_right (ofRat qOne) (bt2n_downward_ofRat qOne) (bt2n_no_max_ofRat qOne)))

theorem bt2n_cMul_neg_one_neg_one :
    cEq (cMul (ofRat (qNeg qOne)) (ofRat (qNeg qOne))) (ofRat qOne) := by
  have hPn : cEq (cPosPart (ofRat (qNeg qOne))) zero := bt2n_cPosPart_ofRat_neg_one
  have hqq : qEq (qNeg (qNeg qOne)) qOne := by decide
  have hPN : cEq (cPosPart (cNeg (ofRat (qNeg qOne)))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _ (bt2n_cPosPart_congr _ _ (bt2n_cNeg_ofRat (qNeg qOne)))
      (bt2n_cEq_trans _ _ _ (bt2n_cPosPart_congr _ _
        (bt2n_cEq_ofRat_of_qEq (qNeg (qNeg qOne)) qOne hqq)) bt2n_cPosPart_ofRat_one)
  have hA : cEq (cMulNonneg (cPosPart (ofRat (qNeg qOne))) (cPosPart (ofRat (qNeg qOne))))
      zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hPn hPn)
      (bt2n_cMulNonneg_zero_left _)
  have hB : cEq (cMulNonneg (cPosPart (ofRat (qNeg qOne)))
      (cPosPart (cNeg (ofRat (qNeg qOne))))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hPn hPN)
      (bt2n_cMulNonneg_zero_left _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg (ofRat (qNeg qOne))))
      (cPosPart (ofRat (qNeg qOne)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hPN hPn)
      (bt2n_cMulNonneg_zero_right _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg (ofRat (qNeg qOne))))
      (cPosPart (cNeg (ofRat (qNeg qOne))))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _ (bt2n_cMulNonneg_congr _ _ _ _ hPN hPN)
      bt2n_cMulNonneg_ofRat_one_one
  have hneg : cEq (cAdd (cNeg zero) (cAdd (cNeg zero) (ofRat qOne)))
      (cAdd zero (cAdd zero (ofRat qOne))) :=
    bt2n_cAdd_congr _ _ _ _ bt2n_cNeg_zero
      (bt2n_cAdd_congr _ _ _ _ bt2n_cNeg_zero (bt2n_cEq_refl (ofRat qOne)))
  exact bt2n_cEq_trans _ _ _
    (bt2n_cMul_quad (ofRat (qNeg qOne)) (ofRat (qNeg qOne)) zero zero zero (ofRat qOne)
      hA hB hC hD)
    (bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl zero) hneg)
      (bt2n_cAdd_zeros_left (ofRat qOne) (bt2n_downward_ofRat qOne) (bt2n_no_max_ofRat qOne)))

/-! ### T.BT.2.3 — the conjugation is an involution on located complex numbers -/

/-- Decidable trichotomy of the share order. -/
theorem bt2n_qLt_trichotomy (p q : RatV3) : qLt p q ∨ qEq p q ∨ qLt q p :=
  Int.lt_trichotomy (p.num * (q.den : Int)) (q.num * (p.den : Int))

/-- Negation of cuts is an involution on located cuts: the located structure
supplies, at a point, the constructive search that a point below every upper
bound of the cut lies in the cut. -/
theorem bt2n_cNeg_cNeg (a : Cut) (h : IsReal a) : cEq (cNeg (cNeg a)) a := by
  have hcut : IsCut a := h.1
  have hloc : Located a := h.2
  have hrep : respects a := hcut.1
  have hdown : downward a := hcut.2.2.2.1
  have hnmax : no_max a := hcut.2.2.2.2
  intro q
  constructor
  · rintro ⟨r, hr, hq⟩
    have hm1 : qLt q (bt2n_qMid q (qNeg r)) := bt2n_qMid_lt_left q (qNeg r) hq
    have hm2 : qLt (bt2n_qMid q (qNeg r)) (qNeg r) := bt2n_qMid_lt_right q (qNeg r) hq
    rcases hloc q (bt2n_qMid q (qNeg r)) hm1 with hqin | hnotm
    · exact hqin
    · have hupper : upper a (bt2n_qMid q (qNeg r)) := by
        intro s hs
        rcases bt2n_qLt_trichotomy s (bt2n_qMid q (qNeg r)) with hlt | heq | hgt
        · exact hlt
        · exact absurd ((hrep s (bt2n_qMid q (qNeg r)) heq).mp hs) hnotm
        · exact absurd (hdown s (bt2n_qMid q (qNeg r)) hs hgt) hnotm
      have hrm : qLt r (qNeg (bt2n_qMid q (qNeg r))) :=
        (bt2n_qNeg_lt_iff (bt2n_qMid q (qNeg r)) r).mp hm2
      have hmem : (cNeg a).L (bt2n_qMid r (qNeg (bt2n_qMid q (qNeg r)))) :=
        ⟨bt2n_qMid q (qNeg r), hupper,
          bt2n_qMid_lt_right r (qNeg (bt2n_qMid q (qNeg r))) hrm⟩
      have hmid : qLt r (bt2n_qMid r (qNeg (bt2n_qMid q (qNeg r)))) :=
        bt2n_qMid_lt_left r (qNeg (bt2n_qMid q (qNeg r))) hrm
      exact absurd (hr _ hmem) (bt2n_qLt_asymm r _ hmid)
  · intro hq
    rcases hnmax q hq with ⟨x, hx, hqx⟩
    refine ⟨qNeg x, ?_, ?_⟩
    · intro s hs
      rcases hs with ⟨t, ht, hst⟩
      exact bt2n_qLt_trans s (qNeg t) (qNeg x) hst (bt2n_qNeg_lt x t (ht x hx))
    · simpa only [qNeg, Int.neg_neg] using hqx

/-- The product of two negated located cuts is the product of the cuts. -/
theorem bt2n_cMul_cNeg_cNeg (a b : Cut) (ha : IsReal a) (hb : IsReal b) :
    cEq (cMul (cNeg a) (cNeg b)) (cMul a b) := by
  have hbb : cEq (cNeg (cNeg b)) b := bt2n_cNeg_cNeg b hb
  have hpaa : cEq (cPosPart (cNeg (cNeg a))) (cPosPart a) :=
    bt2n_cPosPart_congr _ _ (bt2n_cNeg_cNeg a ha)
  have hpbb : cEq (cPosPart (cNeg (cNeg b))) (cPosPart b) := bt2n_cPosPart_congr _ _ hbb
  have hB : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg (cNeg b))))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)) :=
    bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hpbb
  have hC : cEq (cMulNonneg (cPosPart (cNeg (cNeg a))) (cPosPart (cNeg b)))
      (cMulNonneg (cPosPart a) (cPosPart (cNeg b))) :=
    bt2n_cMulNonneg_congr _ _ _ _ hpaa (bt2n_cEq_refl _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg (cNeg a))) (cPosPart (cNeg (cNeg b))))
      (cMulNonneg (cPosPart a) (cPosPart b)) :=
    bt2n_cMulNonneg_congr _ _ _ _ hpaa hpbb
  have hmid : cEq (cMul (cNeg a) (cNeg b))
      (cAdd (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))
        (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
          (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
            (cMulNonneg (cPosPart a) (cPosPart b))))) :=
    bt2n_cMul_quad (cNeg a) (cNeg b)
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))
      (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))
      (cMulNonneg (cPosPart a) (cPosPart b))
      (bt2n_cEq_refl _) hB hC hD
  exact bt2n_cEq_trans _ _ _ hmid
    (bt2n_cEq_symm _ _ (bt2n_cAdd4_rev
      (cMulNonneg (cPosPart a) (cPosPart b))
      (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))
      (bt2n_no_max_cNeg _) (bt2n_no_max_cNeg _) (bt2n_no_max_cMulNonneg _ _)
      (bt2n_no_max_cMulNonneg _ _)))

/-- (ii) the conjugation is involutive. -/
theorem T_BT_2_3_conj_involutive (z : ComplexV3) : T_BT_2_3_conj_involutive_stmt z := by
  show IsComplex z → cpxEq (conj (conj z)) z
  intro hz
  have him : cEq (cNeg (cNeg z.im)) z.im := bt2n_cNeg_cNeg z.im hz.2
  have hre : cEq z.re z.re := bt2n_cEq_refl z.re
  exact ⟨hre, him⟩

/-- (v, companion) the norm square is blind to the chirality. -/
theorem T_BT_2_3_normsq_conj (z : ComplexV3) : T_BT_2_3_normsq_conj_stmt z := by
  show IsComplex z → cEq (normSq (conj z)) (normSq z)
  intro hz
  have hre : cEq (cMul z.re z.re) (cMul z.re z.re) := bt2n_cEq_refl _
  have him : cEq (cMul (cNeg z.im) (cNeg z.im)) (cMul z.im z.im) :=
    bt2n_cMul_cNeg_cNeg z.im z.im hz.2 hz.2
  exact bt2n_cAdd_congr _ _ _ _ hre him


/-- A natural number as a share. -/
def bt2n_qNat (n : Nat) : RatV3 := ⟨(n : Int), 1, by decide⟩

/-- A quarter of a positive share, written explicitly. -/
def bt2n_qQuart (d : RatV3) : RatV3 :=
  ⟨d.num, 4 * d.den, Nat.mul_pos (by decide) d.den_pos⟩

set_option linter.unusedSimpArgs false in
theorem bt2n_qQuart_pos (d : RatV3) (h : qLt qZero d) : qLt qZero (bt2n_qQuart d) := by
  have hd : 0 < d.num := by
    have hh := h
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hh
  simpa only [qLt, qZero, bt2n_qQuart, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.zero_mul] using hd

set_option linter.unusedSimpArgs false in
theorem bt2n_qQuart_double_lt (d : RatV3) (h : qLt qZero d) :
    qLt (qAdd (bt2n_qQuart d) (bt2n_qQuart d)) d := by
  have hd : 0 < d.num := by
    have hh := h
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hh
  have hden : (0 : Int) < (d.den : Int) := by exact_mod_cast d.den_pos
  have hpos : 0 < d.num * ((d.den : Int) * (d.den : Int)) :=
    Int.mul_pos hd (Int.mul_pos hden hden)
  have hlt : 8 * (d.num * ((d.den : Int) * (d.den : Int)))
      < 16 * (d.num * ((d.den : Int) * (d.den : Int))) :=
    Int.mul_lt_mul_of_pos_right (by decide : (8 : Int) < 16) hpos
  have eL : (d.num * (((4 * d.den : Nat)) : Int) + d.num * (((4 * d.den : Nat)) : Int))
        * (d.den : Int)
      = 8 * (d.num * ((d.den : Int) * (d.den : Int))) := by
    rw [Int.natCast_mul]
    rw [show (((4 : Nat)) : Int) = (4 : Int) from rfl]
    rw [Int.add_mul]
    have h1 : d.num * (4 * (d.den : Int)) * (d.den : Int)
        = 4 * (d.num * ((d.den : Int) * (d.den : Int))) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [h1, show (8 : Int) = 4 + 4 from by decide, Int.add_mul]
  have eR : d.num * ((((4 * d.den : Nat)) : Int) * (((4 * d.den : Nat)) : Int))
      = 16 * (d.num * ((d.den : Int) * (d.den : Int))) := by
    rw [Int.natCast_mul]
    rw [show (((4 : Nat)) : Int) = (4 : Int) from rfl]
    have h1 : 4 * (d.den : Int) * (4 * (d.den : Int))
        = 16 * ((d.den : Int) * (d.den : Int)) := by
      rw [show (4 : Int) * (d.den : Int) * (4 * (d.den : Int))
        = ((4 : Int) * 4) * ((d.den : Int) * (d.den : Int)) from by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]]
      rw [show (4 : Int) * 4 = 16 from by decide]
    rw [h1]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  show (d.num * (((4 * d.den : Nat)) : Int) + d.num * (((4 * d.den : Nat)) : Int))
      * (d.den : Int)
      < d.num * ((((4 * d.den : Nat)) : Int) * (((4 * d.den : Nat)) : Int))
  rw [eL, eR]
  exact hlt

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_qZero_qSub (q r : RatV3) (h : qLt r (qNeg q)) :
    qLt qZero (qSub (qNeg q) r) := by
  have h1 : qLt (qAdd r (qNeg r)) (qSub (qNeg q) r) :=
    bt2n_qAdd_lt_mono_right r (qNeg q) (qNeg r) h
  exact (bt2n_qLt_congr_left (qAdd r (qNeg r)) qZero (qSub (qNeg q) r)
    (bt2n_qAdd_neg r)).mp h1

set_option linter.unusedSimpArgs false in
theorem bt2n_qMul_qNat_zero (d : RatV3) : qEq (qMul (bt2n_qNat 0) d) qZero := by
  have h0 : (((0 : Nat)) : Int) = 0 := rfl
  simp only [qEq, qMul, bt2n_qNat, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.one_mul, Int.zero_mul, Int.mul_zero, h0]


set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_qSub_cancel_left (a b : RatV3) : qEq (qAdd b (qSub a b)) a := by
  have h1 : qEq (qAdd b (qSub a b)) (qAdd b (qAdd a (qNeg b))) := rfl
  have h2 : qEq (qAdd b (qAdd a (qNeg b))) (qAdd (qAdd a b) (qNeg b)) :=
    bt2n_qEq_trans _ _ _ (bt2n_qAdd_assoc b a (qNeg b)).symm
      (bt2n_qEq_qAdd_congr (qAdd b a) (qAdd a b) (qNeg b) (qNeg b)
        (bt2n_qAdd_comm b a) (bt2n_qEq_refl _))
  have h3 : qEq (qAdd (qAdd a b) (qNeg b)) (qAdd a (qAdd b (qNeg b))) :=
    bt2n_qAdd_assoc a b (qNeg b)
  have h4 : qEq (qAdd a (qAdd b (qNeg b))) a :=
    bt2n_qEq_trans _ _ _ (bt2n_qEq_qAdd_congr a a (qAdd b (qNeg b)) qZero
      (bt2n_qEq_refl a) (bt2n_qAdd_neg b)) (bt2n_qAdd_zero a)
  exact bt2n_qEq_trans _ _ _ h1 (bt2n_qEq_trans _ _ _ h2 (bt2n_qEq_trans _ _ _ h3 h4))

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_cancel_mid (x A r : RatV3) :
    qEq (qAdd (qAdd x A) (qSub r x)) (qAdd r A) := by
  have hA : qEq (qAdd x (qAdd A (qNeg x))) A :=
    bt2n_qEq_trans _ _ _ (bt2n_qAdd_assoc x A (qNeg x)).symm
      (bt2n_qEq_trans _ _ _ (bt2n_qEq_qAdd_congr (qAdd x A) (qAdd A x) (qNeg x) (qNeg x)
        (bt2n_qAdd_comm x A) (bt2n_qEq_refl _))
        (bt2n_qEq_trans _ _ _ (bt2n_qAdd_assoc A x (qNeg x))
          (bt2n_qEq_trans _ _ _ (bt2n_qEq_qAdd_congr A A (qAdd x (qNeg x)) qZero
            (bt2n_qEq_refl A) (bt2n_qAdd_neg x)) (bt2n_qAdd_zero A))))
  have h9 : qEq (qAdd r (qAdd x (qAdd A (qNeg x)))) (qAdd r A) :=
    bt2n_qEq_qAdd_congr r r (qAdd x (qAdd A (qNeg x))) A (bt2n_qEq_refl r) hA
  have hL : qEq (qAdd (qAdd x A) (qSub r x)) (qAdd x (qAdd A (qSub r x))) :=
    bt2n_qAdd_assoc x A (qSub r x)
  have hM : qEq (qAdd x (qAdd A (qSub r x))) (qAdd x (qAdd A (qAdd r (qNeg x)))) :=
    bt2n_qEq_qAdd_congr x x (qAdd A (qSub r x)) (qAdd A (qAdd r (qNeg x)))
      (bt2n_qEq_refl x)
      (bt2n_qEq_qAdd_congr A A (qSub r x) (qAdd r (qNeg x)) (bt2n_qEq_refl A) rfl)
  have hN : qEq (qAdd x (qAdd A (qAdd r (qNeg x)))) (qAdd x (qAdd r (qAdd A (qNeg x)))) :=
    bt2n_qEq_qAdd_congr x x (qAdd A (qAdd r (qNeg x))) (qAdd r (qAdd A (qNeg x)))
      (bt2n_qEq_refl x)
      (bt2n_qEq_trans _ _ _ (bt2n_qAdd_assoc A r (qNeg x)).symm
        (bt2n_qEq_trans _ _ _ (bt2n_qEq_qAdd_congr (qAdd A r) (qAdd r A) (qNeg x) (qNeg x)
          (bt2n_qAdd_comm A r) (bt2n_qEq_refl _)) (bt2n_qAdd_assoc r A (qNeg x))))
  have hP : qEq (qAdd x (qAdd r (qAdd A (qNeg x)))) (qAdd (qAdd x r) (qAdd A (qNeg x))) :=
    (bt2n_qAdd_assoc x r (qAdd A (qNeg x))).symm
  have hQ : qEq (qAdd (qAdd x r) (qAdd A (qNeg x))) (qAdd (qAdd r x) (qAdd A (qNeg x))) :=
    bt2n_qEq_qAdd_congr (qAdd x r) (qAdd r x) (qAdd A (qNeg x)) (qAdd A (qNeg x))
      (bt2n_qAdd_comm x r) (bt2n_qEq_refl _)
  have hR : qEq (qAdd (qAdd r x) (qAdd A (qNeg x))) (qAdd r (qAdd x (qAdd A (qNeg x)))) :=
    bt2n_qAdd_assoc r x (qAdd A (qNeg x))
  exact bt2n_qEq_trans _ _ _ hL (bt2n_qEq_trans _ _ _ hM (bt2n_qEq_trans _ _ _ hN
    (bt2n_qEq_trans _ _ _ hP (bt2n_qEq_trans _ _ _ hQ (bt2n_qEq_trans _ _ _ hR h9)))))
set_option linter.unusedSimpArgs false in
theorem bt2n_qLe_self_of_mul_qNat (Y d : RatV3) (hY : qLt qZero Y) (hd : qLt qZero d) :
    qLe Y (qMul (bt2n_qNat (Y.num.toNat * d.den)) d) := by
  have hYn : 0 < Y.num := by
    have hh := hY
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hh
  have hdn : 0 < d.num := by
    have hh := hd
    simpa only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hh
  have hden : (0 : Int) < (d.den : Int) := by exact_mod_cast d.den_pos
  have hcast : (((Y.num.toNat : Nat)) : Int) = Y.num := Int.toNat_of_nonneg (Int.le_of_lt hYn)
  have hge : (1 : Int) ≤ d.num * (Y.den : Int) := by
    have h3 : 0 < d.num * (Y.den : Int) :=
      Int.mul_pos hdn (by exact_mod_cast Y.den_pos)
    omega
  have hi : 0 ≤ Y.num * (d.den : Int) := Int.mul_nonneg (Int.le_of_lt hYn) (Int.le_of_lt hden)
  have hkey : Y.num * (d.den : Int) * 1 ≤ (Y.num * (d.den : Int)) * (d.num * (Y.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hge hi
  simp only [Int.mul_one] at hkey
  show qLe Y (qMul (bt2n_qNat (Y.num.toNat * d.den)) d)
  simp only [qLe, qMul, bt2n_qNat, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
  rw [hcast]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hkey ⊢
  exact hkey

/-! ### T.BT.2.3 — the additive law of the located negation -/

set_option linter.unusedSimpArgs false in
theorem bt2n_qNeg_qAdd (t t' : RatV3) : qEq (qNeg (qAdd t t')) (qAdd (qNeg t) (qNeg t')) := by
  simp only [qEq, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.neg_mul, Int.mul_neg,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
    Int.add_comm, Int.add_left_comm]

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_sub_assoc (a b c : RatV3) :
    qEq (qAdd a (qSub b c)) (qSub (qAdd a b) c) :=
  (bt2_qAdd_assoc a b (qNeg c)).symm

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_swap_sub (x r r₀ : RatV3) :
    qEq (qAdd r₀ (qSub r x)) (qAdd r (qSub r₀ x)) :=
  bt2_qEq_trans (bt2n_qAdd_sub_assoc r₀ r x)
    (bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qAdd_comm r₀ r))
      (bt2_qEq_symm (bt2n_qAdd_sub_assoc r r₀ x)))

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_add_neg (q t t' : RatV3) (h : qLt q (qNeg (qAdd t t'))) :
    qLt (qAdd q t') (qNeg t) := by
  have h1 : qLt q (qAdd (qNeg t) (qNeg t')) := (bt2_qLt_congr_right (bt2n_qNeg_qAdd t t')).mp h
  have h2 : qLt q (qAdd (qNeg t') (qNeg t)) :=
    (bt2_qLt_congr_right (bt2_qAdd_comm (qNeg t) (qNeg t'))).mp h1
  have h3 : qLt (qSub q (qNeg t')) (qNeg t) := (bt2_qLt_sub_iff).mpr h2
  exact (bt2_qLt_congr_left (bt2_qAdd_congr_right (bt2_qNeg_neg t'))).mp h3

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_of_qLt_add_sub (q u t' : RatV3) (h : qLt (qAdd q t') u) :
    qLt (qSub q u) (qNeg t') := by
  have h1 : qLt (qAdd t' q) u := (bt2_qLt_congr_left (bt2_qAdd_comm q t')).mp h
  exact (bt2_qLt_sub_iff).mpr ((bt2_qLt_add_sub_iff).mp h1)

set_option linter.unusedSimpArgs false in
theorem bt2n_qSub_lt_of_qNeg_lt_sub (e x r : RatV3) (h : qLt (qNeg e) (qSub x r)) :
    qLt (qSub r x) e := by
  have h1 : qLt (qAdd (qNeg e) r) (qAdd (qSub x r) r) := bt2_qLt_add_right (c := r) h
  have h1b : qLt (qAdd (qNeg e) r) (qAdd r (qSub x r)) :=
    (bt2_qLt_congr_right (bt2_qAdd_comm (qSub x r) r)).mp h1
  have h2 : qLt (qSub r e) x :=
    (bt2_qLt_congr_left (bt2_qAdd_comm (qNeg e) r)).mp
      ((bt2_qLt_congr_right (bt2_qAdd_sub_self r x)).mp h1b)
  have h3 : qLt r (qAdd e x) := (bt2_qLt_sub_iff).mp h2
  exact (bt2_qLt_sub_iff).mpr ((bt2_qLt_congr_right (bt2_qAdd_comm e x)).mp h3)

/-- Shifting an upper bound of a sum onto the second summand. -/
theorem bt2n_upper_sub_left (a b : Cut) (hna : no_max a) (r x : RatV3)
    (hr : upper (cAdd a b) r) (hx : a.L x) : upper b (qSub r x) := by
  intro y hy
  rcases hna x hx with ⟨x', hx', hxx⟩
  have hmem : (cAdd a b).L (qAdd x y) := ⟨x', y, hx', hy, bt2n_qAdd_lt_mono_right x x' y hxx⟩
  have h1 : qLt (qAdd x y) r := hr _ hmem
  have h2 : qLt (qAdd (qAdd x y) (qNeg x)) (qAdd r (qNeg x)) :=
    bt2n_qAdd_lt_mono_right (qAdd x y) r (qNeg x) h1
  exact (bt2_qLt_congr_left (bt2_qEq_add_sub_self x y)).mp h2

/-- Two upper bounds of small sum exhibit the members of the two negated cuts. -/
theorem bt2n_neg_sum_of_upper (a b : Cut) (q t t' : RatV3) (ht : upper a t)
    (ht' : upper b t') (h : qLt (qAdd t t') (qNeg q)) :
    ∃ u v, (cNeg a).L u ∧ (cNeg b).L v ∧ qLt q (qAdd u v) := by
  have hq : qLt q (qNeg (qAdd t t')) := (bt2n_qNeg_lt_iff (qAdd t t') q).mp h
  have h1 : qLt (qAdd q t') (qNeg t) := bt2n_qLt_add_neg q t t' hq
  have h2 : qLt (qSub q (bt2n_qMid (qAdd q t') (qNeg t))) (qNeg t') :=
    bt2n_qLt_of_qLt_add_sub q (bt2n_qMid (qAdd q t') (qNeg t)) t'
      (bt2n_qMid_lt_left (qAdd q t') (qNeg t) h1)
  have h3 : qLt q (qAdd (bt2n_qMid (qAdd q t') (qNeg t))
      (bt2n_qMid (qSub q (bt2n_qMid (qAdd q t') (qNeg t))) (qNeg t'))) :=
    (bt2_qLt_sub_iff).mp (bt2n_qMid_lt_left (qSub q (bt2n_qMid (qAdd q t') (qNeg t))) (qNeg t') h2)
  exact ⟨bt2n_qMid (qAdd q t') (qNeg t),
    bt2n_qMid (qSub q (bt2n_qMid (qAdd q t') (qNeg t))) (qNeg t'),
    ⟨t, ht, bt2n_qMid_lt_right (qAdd q t') (qNeg t) h1⟩,
    ⟨t', ht', bt2n_qMid_lt_right (qSub q (bt2n_qMid (qAdd q t') (qNeg t))) (qNeg t') h2⟩,
    h3⟩

/-- The shift used by the located search: one step of the count descent. -/
theorem bt2n_shift_lt (M u e : RatV3) (hT : qLt qZero (qSub M u))
    (hd : qLt (qMul qHalf (qNeg e)) qZero) :
    qLt (bt2_shift M (qMul qHalf (qNeg e))
      (bt2_count (qSub M u) (qMul qHalf (qNeg e)))) u := by
  have hcnt := bt2_count_lt hT hd
  have h1 : qLt (qNeg (qMul (qOfInt ((bt2_count (qSub M u) (qMul qHalf (qNeg e)) : Nat) : Int))
      (qNeg (qMul qHalf (qNeg e))))) (qNeg (qSub M u)) := bt2_qNeg_lt_neg hcnt
  have h2 : qLt (qMul (qOfInt ((bt2_count (qSub M u) (qMul qHalf (qNeg e)) : Nat) : Int))
      (qMul qHalf (qNeg e))) (qNeg (qSub M u)) :=
    (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qNeg_mul
      (qOfInt ((bt2_count (qSub M u) (qMul qHalf (qNeg e)) : Nat) : Int))
      (qNeg (qMul qHalf (qNeg e))))
      (bt2_qMul_congr_right (bt2_qNeg_neg (qMul qHalf (qNeg e)))))).mp h1
  have h3 : qLt (qMul (qOfInt ((bt2_count (qSub M u) (qMul qHalf (qNeg e)) : Nat) : Int))
      (qMul qHalf (qNeg e))) (qSub u M) := (bt2_qLt_congr_right (bt2_qSub_neg M u)).mpr h2
  exact (bt2_qLt_add_sub_iff (a := M)
    (x := qMul (qOfInt ((bt2_count (qSub M u) (qMul qHalf (qNeg e)) : Nat) : Int))
      (qMul qHalf (qNeg e))) (b := u)).mpr h3

/-- The located search in the form used here: an element of a cut and an upper bound
of the cut lie closer to each other than any prescribed positive amount. -/
theorem bt2n_upper_close (a : Cut) (ha : IsReal a) (e : RatV3) (he : qLt qZero e) :
    ∃ x r, a.L x ∧ upper a r ∧ qLt (qSub r x) e := by
  have hcut : IsCut a := ha.1
  have hloc : Located a := ha.2
  obtain ⟨u, hu⟩ := hcut.2.1
  obtain ⟨M, hM⟩ := hcut.2.2.1
  have hne : qLt (qNeg e) qZero := (bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg he)
  have hT : qLt qZero (qSub M u) := bt2_qSub_pos (hM u hu)
  have hd : qLt (qMul qHalf (qNeg e)) qZero := bt2_qMul_half_zero hne
  have hshift := bt2n_shift_lt M u e hT hd
  obtain ⟨x, r, hax, hr, hqr⟩ := bt2_descent a hloc hcut.2.2.2.2 (qNeg e) hne
    (bt2_count (qSub M u) (qMul qHalf (qNeg e))) M u hM hu hshift
  exact ⟨x, r, hax, hr, bt2n_qSub_lt_of_qNeg_lt_sub e x r hqr⟩

/-- The negation is additive on located cuts. -/
theorem bt2n_cNeg_cAdd (a b : Cut) (ha : IsReal a) :
    cEq (cNeg (cAdd a b)) (cAdd (cNeg a) (cNeg b)) := by
  have hcut : IsCut a := ha.1
  have hnma : no_max a := hcut.2.2.2.2
  intro q
  constructor
  · rintro ⟨r₀, hr₀, hq₀⟩
    have hsub : qLt r₀ (qNeg q) := (bt2n_qNeg_lt_iff q r₀).mp hq₀
    have he : qLt qZero (qSub (qNeg q) r₀) := bt2n_qLt_qZero_qSub q r₀ hsub
    obtain ⟨x, r, hax, hr, hgap⟩ := bt2n_upper_close a ha (qSub (qNeg q) r₀) he
    have htb : upper b (qSub r₀ x) := bt2n_upper_sub_left a b hnma r₀ x hr₀ hax
    have hsum : qLt (qAdd r (qSub r₀ x)) (qNeg q) := by
      have h1 : qLt (qAdd r₀ (qSub r x)) (qAdd r₀ (qSub (qNeg q) r₀)) :=
        bt2_qLt_add_left hgap
      have h2 : qEq (qAdd r₀ (qSub r x)) (qAdd r (qSub r₀ x)) := bt2n_qAdd_swap_sub x r r₀
      have h3 : qEq (qAdd r₀ (qSub (qNeg q) r₀)) (qNeg q) := bt2_qAdd_sub_self r₀ (qNeg q)
      exact (bt2_qLt_congr_right h3).mp ((bt2_qLt_congr_left h2).mp h1)
    exact bt2n_neg_sum_of_upper a b q r (qSub r₀ x) hr htb hsum
  · rintro ⟨u, v, hu, hv, hq⟩
    rcases hu with ⟨t, ht, hut⟩
    rcases hv with ⟨t', ht', hvt⟩
    refine ⟨qAdd t t', ?_, ?_⟩
    · intro s hs
      rcases hs with ⟨x, y, hx, hy, hsxy⟩
      exact bt2_qLt_trans hsxy (bt2_qAdd_lt_add (ht x hx) (ht' y hy))
    · have h1 : qLt (qAdd u v) (qAdd (qNeg t) (qNeg t')) := bt2_qAdd_lt_add hut hvt
      have h2 : qEq (qAdd (qNeg t) (qNeg t')) (qNeg (qAdd t t')) :=
        bt2_qEq_symm (bt2n_qNeg_qAdd t t')
      exact bt2_qLt_trans hq ((bt2_qLt_congr_right h2).mp h1)


/-- (ii) the conjugation is additive. -/
theorem T_BT_2_3_conj_add (z w : ComplexV3) : T_BT_2_3_conj_add_stmt z w := by
  show IsComplex z → IsComplex w → cpxEq (conj (cpxAdd z w)) (cpxAdd (conj z) (conj w))
  intro hz hw
  have hre : cEq (cAdd z.re w.re) (cAdd z.re w.re) := bt2n_cEq_refl _
  have him : cEq (cNeg (cAdd z.im w.im)) (cAdd (cNeg z.im) (cNeg w.im)) :=
    bt2n_cNeg_cAdd z.im w.im hz.2
  exact ⟨hre, him⟩
/-! ### T.BT.2.3 — chirality (the imaginary unit and the sign character) -/

/-- (i) the imaginary unit squares to minus the unit. -/
theorem T_BT_2_3_i_sq : T_BT_2_3_i_sq_stmt := by
  show cEq (cSub (cMul zero zero) (cMul (ofRat qOne) (ofRat qOne))) (cNeg (ofRat qOne)) ∧
    cEq (cAdd (cMul zero (ofRat qOne)) (cMul (ofRat qOne) zero)) (cNeg zero)
  have hre : cEq (cSub (cMul zero zero) (cMul (ofRat qOne) (ofRat qOne)))
      (cNeg (ofRat qOne)) := by
    have hz : cEq (cMul zero zero) zero := bt2n_cMul_zero_left zero
    have ho : cEq (cMul (ofRat qOne) (ofRat qOne)) (ofRat qOne) := bt2n_cMul_one_one
    have h1 : cEq (cSub (cMul zero zero) (cMul (ofRat qOne) (ofRat qOne)))
        (cAdd zero (cNeg (ofRat qOne))) :=
      bt2n_cAdd_congr _ _ _ _ hz (bt2n_cNeg_congr _ _ ho)
    exact bt2n_cEq_trans _ _ _ h1
      (bt2n_cAdd_zero_left (cNeg (ofRat qOne)) (bt2n_downward_cNeg _) (bt2n_no_max_cNeg _))
  have him : cEq (cAdd (cMul zero (ofRat qOne)) (cMul (ofRat qOne) zero)) (cNeg zero) := by
    have h1 : cEq (cMul zero (ofRat qOne)) zero := bt2n_cMul_zero_left (ofRat qOne)
    have h2 : cEq (cMul (ofRat qOne) zero) zero := bt2n_cMul_zero_right (ofRat qOne)
    have h3 : cEq (cAdd (cMul zero (ofRat qOne)) (cMul (ofRat qOne) zero)) (cAdd zero zero) :=
      bt2n_cAdd_congr _ _ _ _ h1 h2
    exact bt2n_cEq_trans _ _ _ h3
      (bt2n_cEq_trans _ _ _ (bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero)
        (bt2n_cEq_symm _ _ bt2n_cNeg_zero))
  exact ⟨hre, him⟩

/-- (ii) the conjugation fixes the real line. -/
theorem T_BT_2_3_conj_fixes_reals (r : RatV3) : T_BT_2_3_conj_fixes_reals_stmt r := by
  show cpxEq (conj (ofReal r)) (ofReal r)
  have hre : cEq (ofRat r) (ofRat r) := bt2n_cEq_refl (ofRat r)
  have him : cEq (cNeg zero) zero := bt2n_cNeg_zero
  exact ⟨hre, him⟩

/-- (v) the sign character of A.2 lands on conjugation-fixed real units. -/
theorem T_BT_2_3_sign_char (b : A2.Bit) : T_BT_2_3_sign_char_stmt b := by
  show cpxEq (conj (ofReal (qOfInt (A2.sigma b)))) (ofReal (qOfInt (A2.sigma b))) ∧
    cEq (normSq (ofReal (qOfInt (A2.sigma b)))) (ofRat qOne)
  have hfix : cpxEq (conj (ofReal (qOfInt (A2.sigma b)))) (ofReal (qOfInt (A2.sigma b))) :=
    T_BT_2_3_conj_fixes_reals (qOfInt (A2.sigma b))
  have hsq : cEq (cMul (ofRat (qOfInt (A2.sigma b))) (ofRat (qOfInt (A2.sigma b))))
      (ofRat qOne) := by
    cases b with
    | false =>
      have h1 : cEq (ofRat (qOfInt 1)) (ofRat qOne) :=
        bt2n_cEq_ofRat_of_qEq (qOfInt 1) qOne (by decide)
      exact bt2n_cEq_trans _ _ _ (bt2n_cMul_congr _ _ _ _ h1 h1) bt2n_cMul_one_one
    | true =>
      have h1 : cEq (ofRat (qOfInt (-1))) (ofRat (qNeg qOne)) :=
        bt2n_cEq_ofRat_of_qEq (qOfInt (-1)) (qNeg qOne) (by decide)
      exact bt2n_cEq_trans _ _ _ (bt2n_cMul_congr _ _ _ _ h1 h1)
        bt2n_cMul_neg_one_neg_one
  have hnorm : cEq (normSq (ofReal (qOfInt (A2.sigma b)))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _
      (bt2n_cAdd_congr _ _ _ _ hsq (bt2n_cMul_zero_left zero))
      (bt2n_cAdd_zero_right (ofRat qOne) (bt2n_downward_ofRat qOne) (bt2n_no_max_ofRat qOne))
  exact ⟨hfix, hnorm⟩

/-! ### Rational brackets for located cuts (the bookkeeping of the chirality sandwich) -/

/-- x is within d of the cut c: x - d lies in c and x + d lies above c. -/
def bt2n_near (c : Cut) (x d : RatV3) : Prop := c.L (qSub x d) ∧ upper c (qAdd x d)

theorem bt2n_near_congr {c c' : Cut} (h : cEq c c') {x d : RatV3} (hn : bt2n_near c x d) :
    bt2n_near c' x d :=
  ⟨(h _).mp hn.1, fun _ hs => hn.2 _ ((h _).mpr hs)⟩

theorem bt2n_near_ofRat {r x d : RatV3} (h1 : qLt (qSub x d) r) (h2 : qLe r (qAdd x d)) :
    bt2n_near (ofRat r) x d :=
  ⟨h1, fun _ hs => bt2_qLt_of_lt_le hs h2⟩

set_option linter.unusedSimpArgs false in
theorem bt2n_qSub_add_sub (x y d₁ d₂ : RatV3) :
    qEq (qSub (qAdd x y) (qAdd d₁ d₂)) (qAdd (qSub x d₁) (qSub y d₂)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_add_add (x y d₁ d₂ : RatV3) :
    qEq (qAdd (qAdd x d₁) (qAdd y d₂)) (qAdd (qAdd x y) (qAdd d₁ d₂)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qNeg_sub (x d : RatV3) : qEq (qNeg (qSub x d)) (qAdd (qNeg x) d) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_self_lt (d e : RatV3) (he : qLt qZero e) : qLt d (qAdd d e) := by
  have h1 : qLt (qAdd d qZero) (qAdd d e) := bt2_qLt_add_left he
  exact (bt2_qLt_congr_left (bt2_qAdd_zero d)).mp h1

set_option linter.unusedSimpArgs false in
theorem bt2n_qLt_neg_sub_add (x d e : RatV3) (he : qLt qZero e) :
    qLt (qSub (qNeg x) (qAdd d e)) (qNeg (qAdd x d)) := by
  have h : qLt (qAdd x d) (qAdd x (qAdd d e)) := bt2_qLt_add_left (bt2n_qAdd_self_lt d e he)
  have h1 : qEq (qNeg (qAdd x (qAdd d e))) (qSub (qNeg x) (qAdd d e)) := bt2n_qNeg_qAdd x (qAdd d e)
  exact (bt2_qLt_congr_left h1).mp (bt2_qNeg_lt_neg h)

theorem bt2n_near_cAdd {a b : Cut} {x y d₁ d₂ : RatV3} (hna : no_max a) (hnb : no_max b)
    (_hd₁ : qLt qZero d₁) (_hd₂ : qLt qZero d₂)
    (hn₁ : bt2n_near a x d₁) (hn₂ : bt2n_near b y d₂) :
    bt2n_near (cAdd a b) (qAdd x y) (qAdd d₁ d₂) := by
  obtain ⟨x', hx', hxx⟩ := hna _ hn₁.1
  obtain ⟨y', hy', hyy⟩ := hnb _ hn₂.1
  constructor
  · refine ⟨x', y', hx', hy', ?_⟩
    have h3 : qLt (qAdd (qSub x d₁) (qSub y d₂)) (qAdd x' y') := bt2_qAdd_lt_add hxx hyy
    exact (bt2_qLt_congr_left (bt2n_qSub_add_sub x y d₁ d₂)).mpr h3
  · rintro s ⟨x'', y'', hx'', hy'', hs''⟩
    have h1 : qLt x'' (qAdd x d₁) := hn₁.2 x'' hx''
    have h2 : qLt y'' (qAdd y d₂) := hn₂.2 y'' hy''
    have h3 : qLt (qAdd x'' y'') (qAdd (qAdd x d₁) (qAdd y d₂)) := bt2_qAdd_lt_add h1 h2
    have h4 : qLt (qAdd x'' y'') (qAdd (qAdd x y) (qAdd d₁ d₂)) :=
      (bt2_qLt_congr_right (bt2n_qAdd_add_add x y d₁ d₂)).mp h3
    exact bt2_qLt_trans hs'' h4

theorem bt2n_near_cNeg {a : Cut} {x d e : RatV3} (he : qLt qZero e) (hn : bt2n_near a x d) :
    bt2n_near (cNeg a) (qNeg x) (qAdd d e) := by
  constructor
  · exact ⟨qAdd x d, hn.2, bt2n_qLt_neg_sub_add x d e he⟩
  · rintro s ⟨t, ht, hst⟩
    have h1 : qLt (qSub x d) t := ht _ hn.1
    have h2 : qLt (qNeg t) (qNeg (qSub x d)) := bt2_qNeg_lt_neg h1
    have h3 : qLt (qNeg (qSub x d)) (qAdd (qNeg x) (qAdd d e)) :=
      (bt2_qLt_congr_left (bt2n_qNeg_sub x d)).mpr
        (bt2_qLt_add_left (bt2n_qAdd_self_lt d e he))
    exact bt2_qLt_trans hst (bt2_qLt_trans h2 h3)

/-! ### The bracket squeeze and the quadratic identity of the chirality block -/

theorem bt2n_cpxEq_refl (z : ComplexV3) : cpxEq z z := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem bt2n_cpxEq_symm {z w : ComplexV3} (h : cpxEq z w) : cpxEq w z :=
  ⟨fun q => (h.1 q).symm, fun q => (h.2 q).symm⟩

theorem bt2n_cpxEq_trans {u v w : ComplexV3} (h1 : cpxEq u v) (h2 : cpxEq v w) : cpxEq u w :=
  ⟨fun q => (h1.1 q).trans (h2.1 q), fun q => (h1.2 q).trans (h2.2 q)⟩

/-- (i) of the chirality block, isolated: a unital ring self-map fixing the reals sends
the imaginary unit to a square root of minus one. -/
theorem bt2n_chirality_sq (φ : ComplexV3 → ComplexV3) (h : IsCpxRingHom φ)
    (hfix : FixesReals φ) : cpxEq (cpxMul (φ iUnit) (φ iUnit)) (cpxNeg cpxOne) := by
  have hmul : cpxEq (φ (cpxMul iUnit iUnit)) (cpxMul (φ iUnit) (φ iUnit)) := h.2.1 iUnit iUnit
  have hcongr : cpxEq (φ (cpxMul iUnit iUnit)) (φ (cpxNeg cpxOne)) :=
    h.2.2.2 _ _ (show cpxEq (cpxMul iUnit iUnit) (cpxNeg cpxOne) from T_BT_2_3_i_sq)
  have hreal : cpxEq (cpxNeg cpxOne) (ofReal (qNeg qOne)) :=
    ⟨bt2n_cNeg_ofRat qOne, bt2n_cNeg_zero⟩
  have hφ : cpxEq (φ (cpxNeg cpxOne)) (ofReal (qNeg qOne)) :=
    bt2n_cpxEq_trans (h.2.2.2 _ _ hreal) (hfix (qNeg qOne))
  exact bt2n_cpxEq_trans (bt2n_cpxEq_symm hmul)
    (bt2n_cpxEq_trans hcongr (bt2n_cpxEq_trans hφ (bt2n_cpxEq_symm hreal)))

theorem bt2n_qSub_lt_sub_left (z x y : RatV3) (h : qLt x y) : qLt (qSub z y) (qSub z x) :=
  bt2_qLt_add_left (bt2_qNeg_lt_neg h)


theorem bt2n_qSub_sub_self (z e : RatV3) : qEq (qSub z (qSub z e)) e := by
  have h2 : qEq (qAdd z (qSub e z)) (qSub z (qSub z e)) :=
    bt2_qAdd_congr_right (bt2_qSub_neg z e)
  have h4 : qEq (qAdd z (qAdd e (qNeg z))) (qAdd (qAdd z e) (qNeg z)) :=
    (bt2_qAdd_assoc z e (qNeg z)).symm
  have h5 : qEq (qAdd (qAdd z e) (qNeg z)) (qAdd (qAdd e z) (qNeg z)) :=
    bt2_qAdd_congr_left (bt2_qAdd_comm z e)
  have h6 : qEq (qAdd (qAdd e z) (qNeg z)) (qAdd e (qAdd z (qNeg z))) :=
    bt2_qAdd_assoc e z (qNeg z)
  have h7 : qEq (qAdd e (qAdd z (qNeg z))) (qAdd e qZero) :=
    bt2_qAdd_congr_right (bt2_qAdd_neg z)
  have h8 : qEq (qAdd e qZero) e := bt2_qAdd_zero e
  exact bt2_qEq_trans (bt2_qEq_symm h2)
    (bt2_qEq_trans (bt2_qEq_refl (qAdd z (qAdd e (qNeg z))))
      (bt2_qEq_trans h4 (bt2_qEq_trans h5 (bt2_qEq_trans h6 (bt2_qEq_trans h7 h8)))))

theorem bt2n_qSub_add_cancel (z eps : RatV3) :
    qEq (qSub (qAdd z eps) (qAdd eps eps)) (qSub z eps) := by
  have h1 : qEq (qSub (qAdd z eps) (qAdd eps eps))
      (qAdd z (qAdd eps (qNeg (qAdd eps eps)))) := bt2_qAdd_assoc z eps (qNeg (qAdd eps eps))
  have h2 : qEq (qAdd z (qAdd eps (qNeg (qAdd eps eps))))
      (qAdd z (qAdd eps (qAdd (qNeg eps) (qNeg eps)))) :=
    bt2_qAdd_congr_right (bt2_qAdd_congr_right (bt2n_qNeg_qAdd eps eps))
  have h3 : qEq (qAdd z (qAdd eps (qAdd (qNeg eps) (qNeg eps))))
      (qAdd z (qAdd (qAdd eps (qNeg eps)) (qNeg eps))) :=
    bt2_qAdd_congr_right (bt2_qAdd_assoc eps (qNeg eps) (qNeg eps)).symm
  have h4 : qEq (qAdd z (qAdd (qAdd eps (qNeg eps)) (qNeg eps)))
      (qAdd z (qAdd qZero (qNeg eps))) :=
    bt2_qAdd_congr_right (bt2_qAdd_congr_left (bt2_qAdd_neg eps))
  have h5 : qEq (qAdd z (qAdd qZero (qNeg eps))) (qAdd z (qNeg eps)) :=
    bt2_qAdd_congr_right (bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg eps))
      (bt2_qAdd_zero (qNeg eps)))
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 (bt2_qEq_trans h3 (bt2_qEq_trans h4 h5)))
set_option linter.unusedSimpArgs false in
theorem bt2n_cEq_of_bracket_near {A B : Cut} (hA : no_max A) (hB : no_max B)
    (hnear : ∀ eps, qLt qZero eps → ∃ z : RatV3,
      cLe (ofRat (qSub z eps)) A ∧ cLe A (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps)) B ∧ cLe B (ofRat (qAdd z eps))) : cEq A B := by
  intro q
  constructor
  · intro hq
    obtain ⟨q', hq', hqq'⟩ := hA q hq
    let eps := qMul qHalf (qSub q' q)
    let eps2 := qAdd eps eps
    have hsum : qEq eps2 (qSub q' q) := bt2_qAdd_half_sum (qSub q' q)
    have heps : qLt qZero eps := (bt2_qLt_zero_half _).mpr (bt2_qSub_pos hqq')
    obtain ⟨z, _, h2, h3, _⟩ := hnear eps heps
    have h5 : qLt q' (qAdd z eps) := h2 q' hq'
    have hq1 : qEq (qSub q' eps2) q :=
      bt2_qEq_trans (bt2_qAdd_congr_right (bt2m_qNeg_congr hsum))
        (bt2n_qSub_sub_self q' q)
    have h6 : qLt (qSub q' eps2) (qSub (qAdd z eps) eps2) := bt2_qSub_lt_sub (x := eps2) h5
    have h7 : qLt q (qSub (qAdd z eps) eps2) := (bt2_qLt_congr_left hq1).mp h6
    have h8 : qEq (qSub (qAdd z eps) eps2) (qSub z eps) := bt2n_qSub_add_cancel z eps
    exact h3 q ((bt2_qLt_congr_right h8).mp h7)
  · intro hq
    obtain ⟨q', hq', hqq'⟩ := hB q hq
    let eps := qMul qHalf (qSub q' q)
    let eps2 := qAdd eps eps
    have hsum : qEq eps2 (qSub q' q) := bt2_qAdd_half_sum (qSub q' q)
    have heps : qLt qZero eps := (bt2_qLt_zero_half _).mpr (bt2_qSub_pos hqq')
    obtain ⟨z, h1, _, _, h4⟩ := hnear eps heps
    have h5 : qLt q' (qAdd z eps) := h4 q' hq'
    have hq1 : qEq (qSub q' eps2) q :=
      bt2_qEq_trans (bt2_qAdd_congr_right (bt2m_qNeg_congr hsum))
        (bt2n_qSub_sub_self q' q)
    have h6 : qLt (qSub q' eps2) (qSub (qAdd z eps) eps2) := bt2_qSub_lt_sub (x := eps2) h5
    have h7 : qLt q (qSub (qAdd z eps) eps2) := (bt2_qLt_congr_left hq1).mp h6
    have h8 : qEq (qSub (qAdd z eps) eps2) (qSub z eps) := bt2n_qSub_add_cancel z eps
    exact h1 q ((bt2_qLt_congr_right h8).mp h7)


/-! ### Bracket packaging: one width, one uniform bound -/

theorem bt2n_abs_nonneg (w : RatV3) :
    qLe qZero (qAdd (bt2m_qPos w) (bt2m_qNegPart w)) := by
  have h1 : qLe (qAdd (bt2m_qPos w) qZero) (qAdd (bt2m_qPos w) (bt2m_qNegPart w)) :=
    bt2m_qLe_add_left (a := qZero) (b := bt2m_qNegPart w) (c := bt2m_qPos w)
      (bt2m_qNegPart_nonneg w)
  have h2 : qLe (bt2m_qPos w) (qAdd (bt2m_qPos w) (bt2m_qNegPart w)) :=
    bt2m_qLe_congr (bt2_qAdd_zero (bt2m_qPos w)) (bt2_qEq_refl _) h1
  exact bt2_qLe_trans (bt2m_qPos_nonneg w) h2

theorem bt2n_le_abs (w : RatV3) : qLe w (qAdd (bt2m_qPos w) (bt2m_qNegPart w)) := bt2m_le_abs w

theorem bt2n_abs_ge (w : RatV3) :
    qLe (qNeg (qAdd (bt2m_qPos w) (bt2m_qNegPart w))) w := bt2m_abs_ge w

theorem bt2n_qLe_add_nonneg_left (a b : RatV3) (h : qLe qZero a) : qLe b (qAdd a b) := by
  have h1 : qLe (qAdd b qZero) (qAdd b a) := bt2m_qLe_add_left (a := qZero) (b := a) (c := b) h
  have h2 : qLe b (qAdd b a) :=
    bt2m_qLe_congr (bt2_qAdd_zero b) (bt2_qEq_refl _) h1
  exact bt2m_qLe_congr (bt2_qEq_refl b) (bt2_qAdd_comm b a) h2

theorem bt2n_qLe_add_nonneg (a b : RatV3) (ha : qLe qZero a) (hb : qLe qZero b) :
    qLe qZero (qAdd a b) :=
  bt2_qLe_trans ha (bt2m_qLe_self_add (a := a) (d := b) hb)

theorem bt2n_qLt_neg_of_zero_lt_add (M x : RatV3) (h : qLt qZero (qAdd M x)) :
    qLt (qNeg M) x := by
  have h1 : qLt (qAdd (qNeg M) qZero) (qAdd (qNeg M) (qAdd M x)) := bt2_qLt_add_left h
  have h2 : qEq (qAdd (qNeg M) (qAdd M x)) x :=
    bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (qNeg M) M x))
      (bt2_qEq_trans (bt2_qAdd_congr_left
        (bt2_qEq_trans (bt2_qAdd_comm (qNeg M) M) (bt2_qAdd_neg M)))
        (bt2_qEq_trans (bt2_qAdd_comm qZero x) (bt2_qAdd_zero x)))
  exact (bt2_qLt_congr_right h2).mp ((bt2_qLt_congr_left (bt2_qAdd_zero (qNeg M))).mp h1)


/-- Any located cut has, at any prescribed width d, a rational bracket whose centre and
width are dominated by one positive bound M (the input cMul_near_ofRat asks for). -/
theorem bt2n_bracket_data (a : Cut) (ha : IsReal a) (d : RatV3) (hd : qLt qZero d) :
    ∃ x M : RatV3, qLt qZero M ∧ qLt d M ∧ qLt x M ∧ qLt (qNeg M) x ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x d)) := by
  have hcut : IsCut a := ha.1
  obtain ⟨x0, hx0⟩ := hcut.2.1
  obtain ⟨Mb, hMb⟩ := hcut.2.2.1
  obtain ⟨x, hxa, hax, hx0x, hxMb⟩ := locate_bracket_bdd a ha x0 Mb d hx0 hMb hd
  have hD : qLt d (qAdd d qOne) := bt2n_qAdd_self_lt d qOne (by decide : qLt qZero qOne)
  have hD0 : qLt qZero (qAdd d qOne) := bt2_qLt_trans hd hD
  have hA : qLe qZero (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) := bt2n_abs_nonneg x0
  have hB : qLe qZero (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) := bt2n_abs_nonneg Mb
  have hAD : qLe qZero (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))) :=
    bt2n_qLe_add_nonneg _ _ (bt2_qLe_of_lt hD0) hA
  have hAx : qLe qZero (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0) := by
    have h1 : qLe (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
        (qNeg (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))))
        (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0) :=
      bt2m_qLe_add_left (a := qNeg (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))) (b := x0)
        (c := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) (bt2n_abs_ge x0)
    exact bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2_qAdd_neg _))) h1
  refine ⟨x, qAdd (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
    (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)), ?_, ?_, ?_, ?_, hxa, hax⟩
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le hD0 (bt2m_qLe_self_add (a := qAdd d qOne)
      (d := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) hA))
      (bt2m_qLe_self_add (a := qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
        (d := qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) hB)
  · exact bt2_qLt_of_lt_le hD (bt2_qLe_trans (bt2m_qLe_self_add (a := qAdd d qOne)
      (d := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) hA)
      (bt2m_qLe_self_add (a := qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
        (d := qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) hB))
  · exact bt2_qLt_of_lt_le hxMb (bt2_qLe_trans (bt2n_le_abs Mb)
      (bt2n_qLe_add_nonneg_left _ _ hAD))
  · have h1 : qLe (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0)
        (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)) :=
      bt2m_qLe_add_left (a := x0) (b := qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)
        (c := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) (bt2n_qLe_add_nonneg_left _ _ hB)
    have h2 : qLe (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0))
        (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0))) :=
      bt2m_qLe_add_left (c := qAdd d qOne) h1
    have h3 : qEq (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)))
        (qAdd (qAdd (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
          (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb))) x0) :=
      bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (qAdd d qOne)
          (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)))
        (bt2_qEq_symm (bt2_qAdd_assoc (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0)
          (bt2m_qNegPart x0))) (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0))
    have h4 : qLt qZero (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0)) :=
      bt2_qLt_of_lt_le hD0 (bt2m_qLe_self_add (a := qAdd d qOne)
        (d := qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0) hAx)
    have h5 : qLt qZero (qAdd (qAdd (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0)
        (bt2m_qNegPart x0))) (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb))) x0) :=
      bt2_qLt_of_lt_le h4 (bt2_qLe_trans h2 (bt2m_qLe_of_qEq h3))
    refine bt2n_qLt_neg_of_zero_lt_add _ x (bt2_qLt_of_lt_le h5 ?_)
    exact bt2m_qLe_add_left (a := x0) (b := x) (c := _) hx0x



/-- A bracket of a cut that is equal to a rational cut bounds that rational between the
bracket endpoints. -/
theorem bt2n_bracket_bounds (A : Cut) (r x y : RatV3) (heq : cEq A (ofRat r))
    (hx : cLe (ofRat x) A) (hy : cLe A (ofRat y)) : qLe x r ∧ qLe r y := by
  constructor
  · refine bt2_qLe_of_not_lt (fun hlt => ?_)
    have h1 : A.L r := hx r hlt
    exact absurd ((heq r).mp h1) (bt2_qLt_irrefl r)
  · refine bt2_qLe_of_not_lt (fun hlt => ?_)
    obtain ⟨m, hym, hmr⟩ := bt2_qLt_mid hlt
    have h1 : A.L m := (heq m).mpr hmr
    exact absurd (bt2_qLt_trans hym (hy m h1)) (bt2_qLt_irrefl y)



/-- The two numeric bounds behind the chirality dichotomy, from the four product brackets
(radius e each) and the two complex identities. -/
theorem bt2n_chirality_bounds (A2 B2 AB BA : Cut) (x y e : RatV3)
    (hA2 : cLe (ofRat (qSub (qMul x x) e)) A2) (hA2' : cLe A2 (ofRat (qAdd (qMul x x) e)))
    (hB2 : cLe (ofRat (qSub (qMul y y) e)) B2) (hB2' : cLe B2 (ofRat (qAdd (qMul y y) e)))
    (hAB : cLe (ofRat (qSub (qMul x y) e)) AB) (hAB' : cLe AB (ofRat (qAdd (qMul x y) e)))
    (hBA : cLe (ofRat (qSub (qMul y x) e)) BA) (hBA' : cLe BA (ofRat (qAdd (qMul y x) e)))
    (hid1 : cEq (cSub A2 B2) (ofRat (qNeg qOne)))
    (hid2 : cEq (cAdd AB BA) (ofRat qZero)) :
    qLe (qSub (qSub (qMul x x) e) (qAdd (qMul y y) e)) (qNeg qOne) ∧
    qLe (qNeg qOne) (qSub (qAdd (qMul x x) e) (qSub (qMul y y) e)) ∧
    qLe (qAdd (qSub (qMul x y) e) (qSub (qMul y x) e)) qZero ∧
    qLe qZero (qAdd (qAdd (qMul x y) e) (qAdd (qMul y x) e)) := by
  have hneg := cNeg_bracket hB2 hB2'
  have hsub := cAdd_bracket hA2 hA2' hneg.1 hneg.2
  have hsum := cAdd_bracket hAB hAB' hBA hBA'
  have h1 := bt2n_bracket_bounds (cSub A2 B2) (qNeg qOne)
    (qAdd (qSub (qMul x x) e) (qNeg (qAdd (qMul y y) e)))
    (qAdd (qAdd (qMul x x) e) (qNeg (qSub (qMul y y) e))) hid1 hsub.1 hsub.2
  have h2 := bt2n_bracket_bounds (cAdd AB BA) qZero
    (qAdd (qSub (qMul x y) e) (qSub (qMul y x) e))
    (qAdd (qAdd (qMul x y) e) (qAdd (qMul y x) e)) hid2 hsum.1 hsum.2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩




/-- Two rational brackets of the same cut: the centres differ by at most the other width. -/
theorem bt2n_bracket_shift (A : Cut) (x y d e : RatV3)
    (hx : cLe (ofRat x) A) (hxu : cLe A (ofRat (qAdd x d)))
    (hy : cLe (ofRat y) A) (hyu : cLe A (ofRat (qAdd y e))) :
    qLe (qSub x y) e ∧ qLe (qSub y x) d := by
  constructor
  · refine bt2m_qLe_sub_of_add ?_
    refine bt2_qLe_of_not_lt (fun hlt => ?_)
    have h1 : A.L (qAdd y e) := hx _ hlt
    exact absurd (hyu _ h1) (bt2_qLt_irrefl _)
  · refine bt2m_qLe_sub_of_add ?_
    refine bt2_qLe_of_not_lt (fun hlt => ?_)
    have h1 : A.L (qAdd x d) := hy _ hlt
    exact absurd (hxu _ h1) (bt2_qLt_irrefl _)




/-- Squares are monotone on the non-negative rationals. -/
theorem bt2n_qLe_of_sq_le_sq (y h : RatV3) (hy : qLe qZero y) (_hh : qLe qZero h)
    (h2 : qLe (qMul h h) (qMul y y)) : qLe h y := by
  refine bt2_qLe_of_not_lt (fun hlt => ?_)
  have hyh : qLe y h := bt2m_qLe_of_lt hlt
  have h1 : qLe (qMul y y) (qMul y h) := bt2m_qLe_mul_left hyh hy
  have hpos : qLt qZero h := bt2m_qLt_of_le_lt hy hlt
  have h3 : qLt (qMul y h) (qMul h h) := bt2_qMul_lt_mul_right_pos hlt hpos
  exact bt2m_not_qLt_of_qLe h2 (bt2m_qLt_of_le_lt h1 h3)

theorem bt2n_qMul_neg_neg (y : RatV3) : qEq (qMul (qNeg y) (qNeg y)) (qMul y y) := by
  have h1 : qEq (qMul (qNeg y) (qNeg y)) (qNeg (qMul (qNeg y) y)) :=
    bt2_qEq_symm (bt2_qNeg_mul (qNeg y) y)
  have h2 : qEq (qMul (qNeg y) y) (qNeg (qMul y y)) :=
    bt2_qEq_trans (bt2_qMul_comm (qNeg y) y) (bt2_qEq_symm (bt2_qNeg_mul y y))
  have h3 : qEq (qNeg (qMul (qNeg y) y)) (qNeg (qNeg (qMul y y))) := bt2m_qNeg_congr h2
  have h4 : qEq (qNeg (qNeg (qMul y y))) (qMul y y) := bt2_qNeg_neg (qMul y y)
  exact bt2_qEq_trans h1 (bt2_qEq_trans h3 h4)

theorem bt2n_half_nonneg : qLe qZero qHalf := bt2m_qLe_of_lt (by decide : qLt qZero qHalf)

/-- Half-squared before the square: y^2 >= 1/4 splits decidably at +-1/2. -/
theorem bt2n_half_split (y : RatV3) (h : qLe (qMul qHalf qHalf) (qMul y y)) :
    qLe qHalf y ∨ qLe y (qNeg qHalf) := by
  by_cases hy : qLt y qZero
  · right
    have hpos : qLt qZero (qNeg y) := bt2_qNeg_lt_zero hy
    have h1 : qLe (qMul qHalf qHalf) (qMul (qNeg y) (qNeg y)) :=
      bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm (bt2n_qMul_neg_neg y)) h
    have h3 : qLe qHalf (qNeg y) :=
      bt2n_qLe_of_sq_le_sq (qNeg y) qHalf (bt2m_qLe_of_lt hpos) bt2n_half_nonneg h1
    have h4 : qLe (qNeg (qNeg y)) (qNeg qHalf) := bt2m_qLe_neg h3
    exact bt2m_qLe_congr (bt2_qNeg_neg y) (bt2_qEq_refl _) h4
  · left
    exact bt2n_qLe_of_sq_le_sq y qHalf (bt2_qLe_of_not_lt hy) bt2n_half_nonneg h



/-- Product bracket of two located cuts with ONE uniform bound: the two bracket centres
share a bound M satisfying every side condition of cMul_near_ofRat. -/
theorem bt2n_cMul_bracket (a b : Cut) (ha : IsReal a) (hb : IsReal b) (d : RatV3)
    (hd : qLt qZero d) :
    ∃ x y M : RatV3, qLt qZero M ∧ qLt d M ∧ qLt x M ∧ qLt (qNeg M) x ∧
      qLt y M ∧ qLt (qNeg M) y ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x d)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y d)) ∧
      cLe (ofRat (qSub (qMul x y) (qMul (qOfInt 8) (qMul M d)))) (cMul a b) ∧
      cLe (cMul a b) (ofRat (qAdd (qMul x y) (qMul (qOfInt 8) (qMul M d)))) := by
  obtain ⟨x, Ma, hMa0, hdMa, hxMa, hxaM, hxa, hax⟩ := bt2n_bracket_data a ha d hd
  obtain ⟨y, Mb, hMb0, hdMb, hyMb, hybM, hyb, hby⟩ := bt2n_bracket_data b hb d hd
  have hMa0' : qLe qZero Ma := bt2m_qLe_of_lt hMa0
  have hMb0' : qLe qZero Mb := bt2m_qLe_of_lt hMb0
  have hMbD : qLt Mb (qAdd Mb qOne) := bt2n_qAdd_self_lt Mb qOne (by decide : qLt qZero qOne)
  have hD : qLt qZero (qAdd Mb qOne) := bt2m_qLt_of_le_lt hMb0' hMbD
  have hstep : qLe (qAdd Mb qOne) (qAdd Ma (qAdd Mb qOne)) :=
    bt2n_qLe_add_nonneg_left Ma (qAdd Mb qOne) hMa0'
  have hMaM : qLt Ma (qAdd Ma (qAdd Mb qOne)) := bt2n_qAdd_self_lt Ma (qAdd Mb qOne) hD
  have hMbM : qLt Mb (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hMbD hstep
  have hMpos : qLt qZero (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hD hstep
  have hdM : qLt d (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hdMa (bt2m_qLe_of_lt hMaM)
  have hxM : qLt x (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hxMa (bt2m_qLe_of_lt hMaM)
  have hxM' : qLt (qNeg (qAdd Ma (qAdd Mb qOne))) x :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMaM) hxaM
  have hyM : qLt y (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hyMb (bt2m_qLe_of_lt hMbM)
  have hyM' : qLt (qNeg (qAdd Ma (qAdd Mb qOne))) y :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMbM) hybM
  have hres := cMul_near_ofRat a b ha.1 hb.1 x y d (qAdd Ma (qAdd Mb qOne)) hxa hax hyb hby
    hd hdM hMpos hxM hxM' hyM hyM'
  exact ⟨x, y, qAdd Ma (qAdd Mb qOne), hMpos, hdM, hxM, hxM', hyM, hyM', hxa, hax, hyb, hby,
    hres.1, hres.2⟩




/-- If x and d are both dominated by S in absolute value and 2S < M, then the shifted
centre x + d is dominated by M: the plumbing for the cNeg-bracket centres. -/
theorem bt2n_shift_bounds (x d S M : RatV3) (hx : qLt x S) (hxlo : qLt (qNeg S) x)
    (hd : qLt d S) (hdlo : qLt (qNeg S) d) (hSS : qLt (qAdd S S) M) :
    qLt (qAdd x d) M ∧ qLt (qNeg M) (qAdd x d) := by
  constructor
  · exact bt2_qLt_trans (bt2_qAdd_lt_add hx hd) hSS
  · have h1 : qLt (qAdd (qNeg S) (qNeg S)) (qAdd x d) := bt2_qAdd_lt_add hxlo hdlo
    have h2 : qEq (qNeg (qAdd S S)) (qAdd (qNeg S) (qNeg S)) := bt2n_qNeg_qAdd S S
    have h3 : qLt (qNeg (qAdd S S)) (qAdd x d) := (bt2_qLt_congr_left h2).mpr h1
    exact bt2_qLt_trans (bt2_qNeg_lt_neg hSS) h3

/-- A non-negative quantity is below the doubled sum that includes it. -/
theorem bt2n_le_flat_sum (a b c d : RatV3) (ha : qLe qZero a) (hb : qLe qZero b)
    (hc : qLe qZero c) (hd : qLe qZero d) :
    qLe a (qAdd (qAdd (qAdd a b) c) d) ∧ qLe b (qAdd (qAdd (qAdd a b) c) d) ∧
    qLe c (qAdd (qAdd (qAdd a b) c) d) ∧ qLe d (qAdd (qAdd (qAdd a b) c) d) := by
  have hab : qLe qZero (qAdd a b) := bt2n_qLe_add_nonneg a b ha hb
  have habc : qLe qZero (qAdd (qAdd a b) c) := bt2n_qLe_add_nonneg _ _ hab hc
  have ha1 : qLe a (qAdd a b) := bt2m_qLe_self_add (a := a) (d := b) hb
  have hb1 : qLe b (qAdd a b) := bt2n_qLe_add_nonneg_left a b ha
  have h2 : qLe (qAdd a b) (qAdd (qAdd a b) c) := bt2m_qLe_self_add (a := qAdd a b) (d := c) hc
  have h3 : qLe (qAdd (qAdd a b) c) (qAdd (qAdd (qAdd a b) c) d) :=
    bt2m_qLe_self_add (a := qAdd (qAdd a b) c) (d := d) hd
  have hc1 : qLe c (qAdd (qAdd a b) c) := bt2n_qLe_add_nonneg_left (qAdd a b) c hab
  exact ⟨bt2_qLe_trans ha1 (bt2_qLe_trans h2 h3), bt2_qLe_trans hb1 (bt2_qLe_trans h2 h3),
    bt2_qLe_trans hc1 h3, bt2n_qLe_add_nonneg_left (qAdd (qAdd a b) c) d habc⟩




/-- Four rational brackets at one width d with ONE flat bound M dominating every centre
used in the conjugation computation (including the shifted centres x + d). -/
theorem bt2n_conj_mul_data (z w : ComplexV3) (hz : IsComplex z) (hw : IsComplex w) (d : RatV3)
    (hd : qLt qZero d) :
    ∃ x1 x2 x3 x4 M : RatV3,
      qLt qZero M ∧ qLt d M ∧
      qLt x1 M ∧ qLt (qNeg M) x1 ∧ qLt x2 M ∧ qLt (qNeg M) x2 ∧
      qLt x3 M ∧ qLt (qNeg M) x3 ∧ qLt x4 M ∧ qLt (qNeg M) x4 ∧
      qLt (qAdd x2 d) M ∧ qLt (qNeg M) (qAdd x2 d) ∧
      qLt (qAdd x4 d) M ∧ qLt (qNeg M) (qAdd x4 d) ∧
      cLe (ofRat x1) z.re ∧ cLe z.re (ofRat (qAdd x1 d)) ∧
      cLe (ofRat x2) z.im ∧ cLe z.im (ofRat (qAdd x2 d)) ∧
      cLe (ofRat x3) w.re ∧ cLe w.re (ofRat (qAdd x3 d)) ∧
      cLe (ofRat x4) w.im ∧ cLe w.im (ofRat (qAdd x4 d)) := by
  obtain ⟨x1, M1, hM10, hdM1, hx1M1, hx1M1', hx1a, hx1a'⟩ := bt2n_bracket_data z.re hz.1 d hd
  obtain ⟨x2, M2, hM20, _hdM2, hx2M2, hx2M2', hx2a, hx2a'⟩ := bt2n_bracket_data z.im hz.2 d hd
  obtain ⟨x3, M3, hM30, _hdM3, hx3M3, hx3M3', hx3a, hx3a'⟩ := bt2n_bracket_data w.re hw.1 d hd
  obtain ⟨x4, M4, hM40, _hdM4, hx4M4, hx4M4', hx4a, hx4a'⟩ := bt2n_bracket_data w.im hw.2 d hd
  let S := qAdd (qAdd (qAdd M1 M2) M3) M4
  let M := qAdd S (qAdd S qOne)
  have hfl := bt2n_le_flat_sum M1 M2 M3 M4 (bt2m_qLe_of_lt hM10) (bt2m_qLe_of_lt hM20)
    (bt2m_qLe_of_lt hM30) (bt2m_qLe_of_lt hM40)
  have h1 : qLe M1 S := hfl.1
  have h2 : qLe M2 S := hfl.2.1
  have h3 : qLe M3 S := hfl.2.2.1
  have h4 : qLe M4 S := hfl.2.2.2
  have hS0 : qLt qZero S := bt2_qLt_of_lt_le hM10 h1
  have hSM : qLt S M := bt2n_qAdd_self_lt S (qAdd S qOne)
    (bt2_qLt_trans hS0 (bt2n_qAdd_self_lt S qOne (by decide : qLt qZero qOne)))
  have hM0 : qLt qZero M := bt2_qLt_of_lt_le hS0 (bt2m_qLe_of_lt hSM)
  have hM1M : qLt M1 M := bt2m_qLt_of_le_lt h1 hSM
  have hM2M : qLt M2 M := bt2m_qLt_of_le_lt h2 hSM
  have hM3M : qLt M3 M := bt2m_qLt_of_le_lt h3 hSM
  have hM4M : qLt M4 M := bt2m_qLt_of_le_lt h4 hSM
  have hSS : qLt (qAdd S S) M := bt2_qLt_of_lt_le
    (bt2_qLt_add_left (c := S) (bt2n_qAdd_self_lt S qOne (by decide : qLt qZero qOne)))
    (bt2m_qLe_of_qEq (bt2_qEq_refl M))
  refine ⟨x1, x2, x3, x4, M, hM0, bt2_qLt_of_lt_le hdM1 (bt2m_qLe_of_lt hM1M),
    bt2_qLt_of_lt_le hx1M1 (bt2m_qLe_of_lt hM1M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM1M) hx1M1',
    bt2_qLt_of_lt_le hx2M2 (bt2m_qLe_of_lt hM2M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM2M) hx2M2',
    bt2_qLt_of_lt_le hx3M3 (bt2m_qLe_of_lt hM3M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM3M) hx3M3',
    bt2_qLt_of_lt_le hx4M4 (bt2m_qLe_of_lt hM4M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM4M) hx4M4',
    (bt2n_shift_bounds x2 d S M (bt2_qLt_of_lt_le hx2M2 h2)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h2) hx2M2')
      (bt2_qLt_of_lt_le hdM1 h1)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h1) (bt2_qLt_trans ((bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hM10)) hd))
      hSS).1,
    (bt2n_shift_bounds x2 d S M (bt2_qLt_of_lt_le hx2M2 h2)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h2) hx2M2')
      (bt2_qLt_of_lt_le hdM1 h1)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h1) (bt2_qLt_trans ((bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hM10)) hd))
      hSS).2,
    (bt2n_shift_bounds x4 d S M (bt2_qLt_of_lt_le hx4M4 h4)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h4) hx4M4')
      (bt2_qLt_of_lt_le hdM1 h1)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h1) (bt2_qLt_trans ((bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hM10)) hd))
      hSS).1,
    (bt2n_shift_bounds x4 d S M (bt2_qLt_of_lt_le hx4M4 h4)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h4) hx4M4')
      (bt2_qLt_of_lt_le hdM1 h1)
      (bt2m_qLt_of_le_lt (bt2m_qLe_neg h1) (bt2_qLt_trans ((bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hM10)) hd))
      hSS).2,
    hx1a, hx1a', hx2a, hx2a', hx3a, hx3a', hx4a, hx4a'⟩



def bt2n_bracket_M (d x0 Mb : RatV3) : RatV3 :=
  qAdd (qAdd (qAdd d qOne) (bt2m_yabs x0)) (bt2m_yabs Mb)

theorem bt2n_bracket_M_lin (d x0 Mb : RatV3) :
    qEq (bt2n_bracket_M d x0 Mb) (qAdd d (qAdd (qAdd qOne (bt2m_yabs x0)) (bt2m_yabs Mb))) :=
  bt2_qEq_trans
    (bt2_qEq_trans (bt2_qAdd_assoc (qAdd d qOne) (bt2m_yabs x0) (bt2m_yabs Mb))
      (bt2_qAdd_assoc d qOne (qAdd (bt2m_yabs x0) (bt2m_yabs Mb))))
    (bt2_qAdd_congr_right (bt2_qAdd_assoc qOne (bt2m_yabs x0) (bt2m_yabs Mb)).symm)

/-- The bracket construction of bt2n_bracket_data with the witnesses supplied and the
bound fixed as the explicit (linear-in-d) term bt2n_bracket_M d x0 Mb. -/
theorem bt2n_bracket_data_at (a : Cut) (ha : IsReal a) (d x0 Mb : RatV3) (hx0 : a.L x0)
    (hMb : upper a Mb) (hd : qLt qZero d) :
    ∃ x, qLt qZero (bt2n_bracket_M d x0 Mb) ∧ qLt d (bt2n_bracket_M d x0 Mb) ∧
      qLt x (bt2n_bracket_M d x0 Mb) ∧ qLt (qNeg (bt2n_bracket_M d x0 Mb)) x ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x d)) := by
  obtain ⟨x, hxa, hax, hx0x, hxMb⟩ := locate_bracket_bdd a ha x0 Mb d hx0 hMb hd
  have hD : qLt d (qAdd d qOne) := bt2n_qAdd_self_lt d qOne (by decide : qLt qZero qOne)
  have hD0 : qLt qZero (qAdd d qOne) := bt2_qLt_trans hd hD
  have hA : qLe qZero (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) := bt2n_abs_nonneg x0
  have hB : qLe qZero (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) := bt2n_abs_nonneg Mb
  have hAD : qLe qZero (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))) :=
    bt2n_qLe_add_nonneg _ _ (bt2_qLe_of_lt hD0) hA
  have hAx : qLe qZero (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0) := by
    have h1 : qLe (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
        (qNeg (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))))
        (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0) :=
      bt2m_qLe_add_left (a := qNeg (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))) (b := x0)
        (c := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) (bt2n_abs_ge x0)
    exact bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2_qAdd_neg _))) h1
  refine ⟨x, ?_, ?_, ?_, ?_, hxa, hax⟩
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le hD0 (bt2m_qLe_self_add (a := qAdd d qOne)
      (d := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) hA))
      (bt2m_qLe_self_add (a := qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
        (d := qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) hB)
  · exact bt2_qLt_of_lt_le hD (bt2_qLe_trans (bt2m_qLe_self_add (a := qAdd d qOne)
      (d := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) hA)
      (bt2m_qLe_self_add (a := qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
        (d := qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) hB))
  · exact bt2_qLt_of_lt_le hxMb (bt2_qLe_trans (bt2n_le_abs Mb)
      (bt2n_qLe_add_nonneg_left _ _ hAD))
  · have h1 : qLe (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0)
        (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)) :=
      bt2m_qLe_add_left (a := x0) (b := qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)
        (c := qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) (bt2n_qLe_add_nonneg_left _ _ hB)
    have h2 : qLe (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0))
        (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0))) :=
      bt2m_qLe_add_left (c := qAdd d qOne) h1
    have h3 : qEq (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)))
        (qAdd (qAdd (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)))
          (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb))) x0) :=
      bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (qAdd d qOne)
          (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0))
          (qAdd (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0)))
        (bt2_qEq_symm (bt2_qAdd_assoc (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0)
          (bt2m_qNegPart x0))) (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb)) x0))
    have h4 : qLt qZero (qAdd (qAdd d qOne) (qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0)) :=
      bt2_qLt_of_lt_le hD0 (bt2m_qLe_self_add (a := qAdd d qOne)
        (d := qAdd (qAdd (bt2m_qPos x0) (bt2m_qNegPart x0)) x0) hAx)
    have h5 : qLt qZero (qAdd (qAdd (qAdd (qAdd d qOne) (qAdd (bt2m_qPos x0)
        (bt2m_qNegPart x0))) (qAdd (bt2m_qPos Mb) (bt2m_qNegPart Mb))) x0) :=
      bt2_qLt_of_lt_le h4 (bt2_qLe_trans h2 (bt2m_qLe_of_qEq h3))
    refine bt2n_qLt_neg_of_zero_lt_add _ x (bt2_qLt_of_lt_le h5 ?_)
    exact bt2m_qLe_add_left (a := x0) (b := x) (c := _) hx0x



/-- The asymmetric bracket of a negated factor: from a bracket [x, x+d] of a, the cut
cNeg a is bracketed by [-(x+d), -(x+d)+d]. -/
theorem bt2n_qNeg_add_add (x d : RatV3) :
    qEq (qAdd (qNeg (qAdd x d)) d) (qNeg x) := by
  have h1 : qEq (qAdd (qNeg (qAdd x d)) d) (qAdd (qNeg (qAdd x d)) (qNeg (qNeg d))) :=
    bt2_qAdd_congr_right (bt2_qEq_symm (bt2_qNeg_neg d))
  have h2 : qEq (qAdd (qNeg (qAdd x d)) (qNeg (qNeg d))) (qNeg (qAdd (qAdd x d) (qNeg d))) :=
    bt2_qEq_symm (bt2n_qNeg_qAdd (qAdd x d) (qNeg d))
  have h3 : qEq (qAdd (qAdd x d) (qNeg d)) x :=
    bt2_qEq_trans (bt2_qAdd_assoc x d (qNeg d))
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_neg d)) (bt2_qAdd_zero x))
  have h4 : qEq (qNeg (qAdd (qAdd x d) (qNeg d))) (qNeg x) := bt2m_qNeg_congr h3
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 h4)

theorem bt2n_neg_factor_bracket (a : Cut) (x d : RatV3)
    (hx : cLe (ofRat x) a) (hxd : cLe a (ofRat (qAdd x d))) :
    cLe (ofRat (qNeg (qAdd x d))) (cNeg a) ∧
      cLe (cNeg a) (ofRat (qAdd (qNeg (qAdd x d)) d)) := by
  have h := cNeg_bracket hx hxd
  exact ⟨h.1, bt2_cLe_of_cEq_right (bt2m_ofRat_congr (bt2_qEq_symm (bt2n_qNeg_add_add x d))) h.2⟩




theorem bt2n_centre_lt (x Mi Ci C d : RatV3) (hx : qLt x Mi) (hMi : qEq Mi (qAdd d Ci))
    (hCi : qLe Ci C) (hd : qLt qZero d) : qLt x (qAdd C (qAdd d d)) := by
  have h1 : qLt x (qAdd d Ci) := (bt2_qLt_congr_right hMi).mp hx
  have h2 : qLe (qAdd d Ci) (qAdd d C) := bt2m_qLe_add_left (a := Ci) (b := C) (c := d) hCi
  have h3 : qLe (qAdd d C) (qAdd C (qAdd d d)) := by
    have h4 : qLt (qAdd C d) (qAdd C (qAdd d d)) :=
      bt2_qLt_add_left (c := C) (bt2n_qAdd_self_lt d d hd)
    exact bt2m_qLe_of_lt ((bt2_qLt_congr_left (bt2_qAdd_comm C d)).mp h4)
  exact bt2_qLt_of_lt_le h1 (bt2_qLe_trans h2 h3)

theorem bt2n_centre_gt (x Mi Ci C d : RatV3) (hx : qLt (qNeg Mi) x) (hMi : qEq Mi (qAdd d Ci))
    (hCi : qLe Ci C) (hd : qLt qZero d) : qLt (qNeg (qAdd C (qAdd d d))) x := by
  have h1 : qLt (qNeg (qAdd d Ci)) x := (bt2_qLt_congr_left (bt2m_qNeg_congr hMi)).mp hx
  have h2 : qLe (qNeg (qAdd d C)) (qNeg (qAdd d Ci)) :=
    bt2m_qLe_neg (bt2m_qLe_add_left (a := Ci) (b := C) (c := d) hCi)
  have h3 : qLt (qNeg (qAdd C (qAdd d d))) (qNeg (qAdd d C)) := by
    have h4 : qLt (qAdd C d) (qAdd C (qAdd d d)) :=
      bt2_qLt_add_left (c := C) (bt2n_qAdd_self_lt d d hd)
    have h5 : qLt (qAdd d C) (qAdd C (qAdd d d)) :=
      (bt2_qLt_congr_left (bt2_qAdd_comm C d)).mp h4
    exact bt2_qNeg_lt_neg h5
  exact bt2_qLt_trans (bt2_qLt_of_lt_le h3 h2) h1

set_option linter.unusedVariables false in
theorem bt2n_shift_lt_env (x Mi Ci C d : RatV3) (hx : qLt x Mi) (hMi : qEq Mi (qAdd d Ci))
    (hCi : qLe Ci C) (hd : qLt qZero d) : qLt (qAdd x d) (qAdd C (qAdd d d)) := by
  have h1 : qLt x (qAdd d Ci) := (bt2_qLt_congr_right hMi).mp hx
  have h2 : qLt (qAdd x d) (qAdd (qAdd d Ci) d) := bt2_qLt_add_right (c := d) h1
  have h3 : qEq (qAdd (qAdd d Ci) d) (qAdd Ci (qAdd d d)) :=
    bt2_qEq_trans (bt2_qAdd_assoc d Ci d)
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_comm Ci d))
        (bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc d d Ci)) (bt2_qAdd_comm (qAdd d d) Ci)))
  have h4 : qLt (qAdd x d) (qAdd Ci (qAdd d d)) := (bt2_qLt_congr_right h3).mp h2
  have h5 : qLe (qAdd Ci (qAdd d d)) (qAdd C (qAdd d d)) :=
    bt2m_qLe_add_right (a := Ci) (b := C) (c := qAdd d d) hCi
  exact bt2_qLt_of_lt_le h4 h5

set_option linter.unusedVariables false in
theorem bt2n_shift_gt (x Mi Ci C d : RatV3) (hx : qLt (qNeg Mi) x) (hMi : qEq Mi (qAdd d Ci))
    (hCi : qLe Ci C) (hd : qLt qZero d) : qLt (qNeg (qAdd C (qAdd d d))) (qAdd x d) := by
  have h1 : qLt (qNeg (qAdd d Ci)) x := (bt2_qLt_congr_left (bt2m_qNeg_congr hMi)).mp hx
  have h2 : qLt (qAdd (qNeg (qAdd d Ci)) d) (qAdd x d) := bt2_qLt_add_right (c := d) h1
  have h2' : qLt (qNeg Ci) (qAdd x d) :=
    (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_qNeg_congr (bt2_qAdd_comm d Ci))) (bt2n_qNeg_add_add Ci d))).mp h2
  have hC0 : qLt qZero (qAdd d d) := bt2_qLt_trans hd (bt2n_qAdd_self_lt d d hd)
  have h3 : qLt Ci (qAdd C (qAdd d d)) :=
    bt2m_qLt_of_le_lt hCi (bt2n_qAdd_self_lt C (qAdd d d) hC0)
  have h4 : qLt (qNeg (qAdd C (qAdd d d))) (qNeg Ci) := bt2_qNeg_lt_neg h3
  exact bt2_qLt_trans h4 h2'




/-- The conjugation data at one width d, with ONE envelope C + 2d dominating all five
centres (the four brackets and the two shifted ones). -/
theorem bt2n_conj_mul_at (z w : ComplexV3) (hz : IsComplex z) (hw : IsComplex w) (d : RatV3)
    (hd : qLt qZero d) :
    ∃ x1 x2 x3 x4 C : RatV3, qLt qZero C ∧ qLt qZero (qAdd C (qAdd d d)) ∧
      qLt d (qAdd C (qAdd d d)) ∧
      qLt x1 (qAdd C (qAdd d d)) ∧ qLt (qNeg (qAdd C (qAdd d d))) x1 ∧
      qLt x2 (qAdd C (qAdd d d)) ∧ qLt (qNeg (qAdd C (qAdd d d))) x2 ∧
      qLt x3 (qAdd C (qAdd d d)) ∧ qLt (qNeg (qAdd C (qAdd d d))) x3 ∧
      qLt x4 (qAdd C (qAdd d d)) ∧ qLt (qNeg (qAdd C (qAdd d d))) x4 ∧
      qLt (qAdd x2 d) (qAdd C (qAdd d d)) ∧ qLt (qNeg (qAdd C (qAdd d d))) (qAdd x2 d) ∧
      qLt (qAdd x4 d) (qAdd C (qAdd d d)) ∧ qLt (qNeg (qAdd C (qAdd d d))) (qAdd x4 d) ∧
      cLe (ofRat x1) z.re ∧ cLe z.re (ofRat (qAdd x1 d)) ∧
      cLe (ofRat x2) z.im ∧ cLe z.im (ofRat (qAdd x2 d)) ∧
      cLe (ofRat x3) w.re ∧ cLe w.re (ofRat (qAdd x3 d)) ∧
      cLe (ofRat x4) w.im ∧ cLe w.im (ofRat (qAdd x4 d)) := by
  obtain ⟨x01, hx01⟩ := hz.1.1.2.1
  obtain ⟨Mb1, hMb1⟩ := hz.1.1.2.2.1
  obtain ⟨x02, hx02⟩ := hz.2.1.2.1
  obtain ⟨Mb2, hMb2⟩ := hz.2.1.2.2.1
  obtain ⟨x03, hx03⟩ := hw.1.1.2.1
  obtain ⟨Mb3, hMb3⟩ := hw.1.1.2.2.1
  obtain ⟨x04, hx04⟩ := hw.2.1.2.1
  obtain ⟨Mb4, hMb4⟩ := hw.2.1.2.2.1
  obtain ⟨x1, hM10, hdM1, hx1M1, hx1M1', hx1a, hx1a'⟩ :=
    bt2n_bracket_data_at z.re hz.1 d x01 Mb1 hx01 hMb1 hd
  obtain ⟨x2, hM20, hdM2, hx2M2, hx2M2', hx2a, hx2a'⟩ :=
    bt2n_bracket_data_at z.im hz.2 d x02 Mb2 hx02 hMb2 hd
  obtain ⟨x3, hM30, hdM3, hx3M3, hx3M3', hx3a, hx3a'⟩ :=
    bt2n_bracket_data_at w.re hw.1 d x03 Mb3 hx03 hMb3 hd
  obtain ⟨x4, hM40, hdM4, hx4M4, hx4M4', hx4a, hx4a'⟩ :=
    bt2n_bracket_data_at w.im hw.2 d x04 Mb4 hx04 hMb4 hd
  let C1 := qAdd (qAdd qOne (bt2m_yabs x01)) (bt2m_yabs Mb1)
  let C2 := qAdd (qAdd qOne (bt2m_yabs x02)) (bt2m_yabs Mb2)
  let C3 := qAdd (qAdd qOne (bt2m_yabs x03)) (bt2m_yabs Mb3)
  let C4 := qAdd (qAdd qOne (bt2m_yabs x04)) (bt2m_yabs Mb4)
  let C := qAdd (qAdd (qAdd C1 C2) C3) C4
  have h1 : qEq (bt2n_bracket_M d x01 Mb1) (qAdd d C1) := bt2n_bracket_M_lin d x01 Mb1
  have h2 : qEq (bt2n_bracket_M d x02 Mb2) (qAdd d C2) := bt2n_bracket_M_lin d x02 Mb2
  have h3 : qEq (bt2n_bracket_M d x03 Mb3) (qAdd d C3) := bt2n_bracket_M_lin d x03 Mb3
  have h4 : qEq (bt2n_bracket_M d x04 Mb4) (qAdd d C4) := bt2n_bracket_M_lin d x04 Mb4
  have hC10 : qLe qZero C1 :=
    bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (bt2m_qLe_of_lt bt2m_qOne_pos)
      (bt2m_yabs_nonneg x01)) (bt2m_yabs_nonneg Mb1)
  have hC20 : qLe qZero C2 :=
    bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (bt2m_qLe_of_lt bt2m_qOne_pos)
      (bt2m_yabs_nonneg x02)) (bt2m_yabs_nonneg Mb2)
  have hC30 : qLe qZero C3 :=
    bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (bt2m_qLe_of_lt bt2m_qOne_pos)
      (bt2m_yabs_nonneg x03)) (bt2m_yabs_nonneg Mb3)
  have hC40 : qLe qZero C4 :=
    bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (bt2m_qLe_of_lt bt2m_qOne_pos)
      (bt2m_yabs_nonneg x04)) (bt2m_yabs_nonneg Mb4)
  have hC1 : qLe C1 C :=
    bt2_qLe_trans (bt2m_qLe_self_add (a := C1) (d := C2) hC20)
      (bt2_qLe_trans (bt2m_qLe_self_add (a := qAdd C1 C2) (d := C3) hC30)
        (bt2m_qLe_self_add (a := qAdd (qAdd C1 C2) C3) (d := C4) hC40))
  have hC2 : qLe C2 C :=
    bt2_qLe_trans (bt2n_qLe_add_nonneg_left C1 C2 hC10)
      (bt2_qLe_trans (bt2m_qLe_self_add (a := qAdd C1 C2) (d := C3) hC30)
        (bt2m_qLe_self_add (a := qAdd (qAdd C1 C2) C3) (d := C4) hC40))
  have hC3 : qLe C3 C :=
    bt2_qLe_trans (bt2n_qLe_add_nonneg_left (qAdd C1 C2) C3 (bt2n_qLe_add_nonneg _ _ hC10 hC20))
      (bt2m_qLe_self_add (a := qAdd (qAdd C1 C2) C3) (d := C4) hC40)
  have hC4 : qLe C4 C := bt2n_qLe_add_nonneg_left (qAdd (qAdd C1 C2) C3) C4
    (bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ hC10 hC20) hC30)
  have hP1 : qLe (qAdd qOne (bt2m_yabs x01)) (qAdd (qAdd qOne (bt2m_yabs x01)) (bt2m_yabs Mb1)) :=
    bt2m_qLe_self_add (a := qAdd qOne (bt2m_yabs x01)) (d := bt2m_yabs Mb1) (bt2m_yabs_nonneg Mb1)
  have hP0 : qLe qOne (qAdd qOne (bt2m_yabs x01)) :=
    bt2m_qLe_self_add (a := qOne) (d := bt2m_yabs x01) (bt2m_yabs_nonneg x01)
  have hC1pos : qLt qZero C1 := bt2_qLt_of_lt_le bt2m_qOne_pos (bt2_qLe_trans hP0 hP1)
  have hC0 : qLt qZero C := bt2_qLt_of_lt_le hC1pos hC1
  have h2d : qLt qZero (qAdd d d) := bt2_qLt_trans hd (bt2n_qAdd_self_lt d d hd)
  have hE0 : qLt qZero (qAdd C (qAdd d d)) :=
    bt2_qLt_of_lt_le hC0 (bt2m_qLe_of_lt (bt2n_qAdd_self_lt C (qAdd d d) h2d))
  have hCd : qLt qZero (qAdd C d) := bt2_qLt_trans hC0 (bt2n_qAdd_self_lt C d hd)
  have hdE : qLt d (qAdd C (qAdd d d)) := by
    have h1' : qLt d (qAdd d (qAdd C d)) := bt2n_qAdd_self_lt d (qAdd C d) hCd
    exact (bt2_qLt_congr_right (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc d C d))
      (bt2_qAdd_congr_left (bt2_qAdd_comm d C))) (bt2_qAdd_assoc C d d))).mp h1'
  refine ⟨x1, x2, x3, x4, C, hC0, hE0, hdE,
    bt2n_centre_lt x1 _ C1 C d hx1M1 h1 hC1 hd,
    bt2n_centre_gt x1 _ C1 C d hx1M1' h1 hC1 hd,
    bt2n_centre_lt x2 _ C2 C d hx2M2 h2 hC2 hd,
    bt2n_centre_gt x2 _ C2 C d hx2M2' h2 hC2 hd,
    bt2n_centre_lt x3 _ C3 C d hx3M3 h3 hC3 hd,
    bt2n_centre_gt x3 _ C3 C d hx3M3' h3 hC3 hd,
    bt2n_centre_lt x4 _ C4 C d hx4M4 h4 hC4 hd,
    bt2n_centre_gt x4 _ C4 C d hx4M4' h4 hC4 hd,
    bt2n_shift_lt_env x2 _ C2 C d hx2M2 h2 hC2 hd,
    bt2n_shift_gt x2 _ C2 C d hx2M2' h2 hC2 hd,
    bt2n_shift_lt_env x4 _ C4 C d hx4M4 h4 hC4 hd,
    bt2n_shift_gt x4 _ C4 C d hx4M4' h4 hC4 hd,
    hx1a, hx1a', hx2a, hx2a', hx3a, hx3a', hx4a, hx4a'⟩




/-! ### Ring identities for the imaginary component of the conjugation -/

theorem bt2n_im_rhs_centre (x1 x2 x3 x4 d : RatV3) :
    qEq (qAdd (qMul x1 (qNeg (qAdd x4 d))) (qMul (qNeg (qAdd x2 d)) x3))
      (qSub (qNeg (qAdd (qMul x1 x4) (qMul x2 x3))) (qMul d (qAdd x1 x3))) := by
  have h1 : qEq (qMul x1 (qNeg (qAdd x4 d))) (qNeg (qMul x1 (qAdd x4 d))) :=
    bt2_qEq_symm (bt2_qNeg_mul x1 (qAdd x4 d))
  have h2 : qEq (qMul (qNeg (qAdd x2 d)) x3) (qNeg (qMul x3 (qAdd x2 d))) :=
    bt2_qEq_trans (bt2_qMul_comm (qNeg (qAdd x2 d)) x3) (bt2_qEq_symm (bt2_qNeg_mul x3 (qAdd x2 d)))
  have h3 : qEq (qAdd (qMul x1 (qNeg (qAdd x4 d))) (qMul (qNeg (qAdd x2 d)) x3))
      (qNeg (qAdd (qMul x1 (qAdd x4 d)) (qMul x3 (qAdd x2 d)))) :=
    bt2_qEq_trans ((bt2_qEq_trans (bt2_qAdd_congr_left h1) (bt2_qAdd_congr_right h2))) (bt2_qEq_symm (bt2n_qNeg_qAdd _ _))
  have h4 : qEq (qAdd (qMul x1 (qAdd x4 d)) (qMul x3 (qAdd x2 d)))
      (qAdd (qAdd (qMul x1 x4) (qMul x2 x3)) (qMul d (qAdd x1 x3))) := by
    have a1 : qEq (qMul x1 (qAdd x4 d)) (qAdd (qMul x1 x4) (qMul x1 d)) := bt2_qMul_distrib x1 x4 d
    have a2 : qEq (qMul x3 (qAdd x2 d)) (qAdd (qMul x3 x2) (qMul x3 d)) := bt2_qMul_distrib x3 x2 d
    have a3 : qEq (qAdd (qAdd (qMul x1 x4) (qMul x1 d)) (qAdd (qMul x3 x2) (qMul x3 d)))
        (qAdd (qAdd (qMul x1 x4) (qMul x3 x2)) (qAdd (qMul x1 d) (qMul x3 d))) := by
      have b1 : qEq (qAdd (qAdd (qMul x1 x4) (qMul x1 d)) (qAdd (qMul x3 x2) (qMul x3 d)))
          (qAdd (qMul x1 x4) (qAdd (qMul x1 d) (qAdd (qMul x3 x2) (qMul x3 d)))) :=
        bt2_qAdd_assoc _ _ _
      have b2 : qEq (qAdd (qMul x1 x4) (qAdd (qMul x1 d) (qAdd (qMul x3 x2) (qMul x3 d))))
          (qAdd (qMul x1 x4) (qAdd (qAdd (qMul x1 d) (qMul x3 x2)) (qMul x3 d))) :=
        bt2_qAdd_congr_right (bt2_qAdd_assoc (qMul x1 d) (qMul x3 x2) (qMul x3 d)).symm
      have b3 : qEq (qAdd (qMul x1 x4) (qAdd (qAdd (qMul x1 d) (qMul x3 x2)) (qMul x3 d)))
          (qAdd (qMul x1 x4) (qAdd (qAdd (qMul x3 x2) (qMul x1 d)) (qMul x3 d))) :=
        bt2_qAdd_congr_right (bt2_qAdd_congr_left (bt2_qAdd_comm (qMul x1 d) (qMul x3 x2)))
      have b4 : qEq (qAdd (qMul x1 x4) (qAdd (qAdd (qMul x3 x2) (qMul x1 d)) (qMul x3 d)))
          (qAdd (qMul x1 x4) (qAdd (qMul x3 x2) (qAdd (qMul x1 d) (qMul x3 d)))) :=
        bt2_qAdd_congr_right (bt2_qAdd_assoc (qMul x3 x2) (qMul x1 d) (qMul x3 d))
      have b5 : qEq (qAdd (qMul x1 x4) (qAdd (qMul x3 x2) (qAdd (qMul x1 d) (qMul x3 d))))
          (qAdd (qAdd (qMul x1 x4) (qMul x3 x2)) (qAdd (qMul x1 d) (qMul x3 d))) :=
        (bt2_qAdd_assoc (qMul x1 x4) (qMul x3 x2) _).symm
      exact bt2_qEq_trans b1 (bt2_qEq_trans b2 (bt2_qEq_trans b3 (bt2_qEq_trans b4 b5)))
    have a4 : qEq (qAdd (qMul x1 d) (qMul x3 d)) (qMul d (qAdd x1 x3)) := by
      have c1 : qEq (qMul x1 d) (qMul d x1) := bt2_qMul_comm x1 d
      have c2 : qEq (qMul x3 d) (qMul d x3) := bt2_qMul_comm x3 d
      exact bt2_qEq_trans ((bt2_qEq_trans (bt2_qAdd_congr_left c1) (bt2_qAdd_congr_right c2))) (bt2_qEq_symm (bt2_qMul_distrib d x1 x3))
    have a5 : qEq (qAdd (qMul x3 x2) (qMul d (qAdd x1 x3)))
        (qAdd (qMul x2 x3) (qMul d (qAdd x1 x3))) :=
      bt2_qAdd_congr_left (bt2_qMul_comm x3 x2)
    have a6 : qEq (qAdd (qAdd (qMul x1 x4) (qMul x3 x2)) (qAdd (qMul x1 d) (qMul x3 d)))
        (qAdd (qAdd (qMul x1 x4) (qMul x3 x2)) (qMul d (qAdd x1 x3))) :=
      bt2_qAdd_congr_right a4
    exact bt2_qEq_trans ((bt2_qEq_trans (bt2_qAdd_congr_left a1) (bt2_qAdd_congr_right a2))) (bt2_qEq_trans a3 (bt2_qEq_trans a6
      (bt2_qAdd_congr_left (bt2_qAdd_congr_right (bt2_qMul_comm x3 x2)))))
  have h5 : qEq (qNeg (qAdd (qAdd (qMul x1 x4) (qMul x2 x3)) (qMul d (qAdd x1 x3))))
      (qSub (qNeg (qAdd (qMul x1 x4) (qMul x2 x3))) (qMul d (qAdd x1 x3))) :=
    (bt2n_qNeg_qAdd _ _)
  exact bt2_qEq_trans h3 (bt2_qEq_trans (bt2m_qNeg_congr h4) h5)




theorem bt2n_qLe_sub_of_le (z a b : RatV3) (h : qLe a b) : qLe (qSub z b) (qSub z a) := by
  refine bt2_qLe_of_not_lt (fun hlt => ?_)
  have h1 : qLt (qSub (qSub z a) z) (qSub (qSub z b) z) := bt2_qSub_lt_sub (x := z) hlt
  have h2 : qEq (qSub (qSub z a) z) (qNeg a) :=
    bt2_qEq_trans (bt2_qAdd_assoc z (qNeg a) (qNeg z))
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_comm (qNeg a) (qNeg z)))
        (bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc z (qNeg z) (qNeg a)))
          (bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qAdd_neg z))
            (bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg a)) (bt2_qAdd_zero (qNeg a))))))
  have h3 : qEq (qSub (qSub z b) z) (qNeg b) :=
    bt2_qEq_trans (bt2_qAdd_assoc z (qNeg b) (qNeg z))
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_comm (qNeg b) (qNeg z)))
        (bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc z (qNeg z) (qNeg b)))
          (bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qAdd_neg z))
            (bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg b)) (bt2_qAdd_zero (qNeg b))))))
  have h4 : qLt (qNeg a) (qNeg b) :=
    (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  have h5 : qLt b a :=
    (bt2_qLt_congr_left (bt2_qNeg_neg b)).mp
      ((bt2_qLt_congr_right (bt2_qNeg_neg a)).mp (bt2_qNeg_lt_neg h4))
  exact bt2m_not_qLt_of_qLe h h5

theorem bt2n_E8_pair_le_K (E d : RatV3) (h : qLe qZero (qMul E d)) :
    qLe (qAdd (qMul (qOfInt 8) (qMul E d)) (qMul (qOfInt 8) (qMul E d)))
      (qMul (qOfInt 18) (qMul E d)) := by
  have h1a : qEq (qAdd (qMul (qOfInt 8) (qMul E d)) (qMul (qOfInt 8) (qMul E d)))
      (qAdd (qMul (qMul E d) (qOfInt 8)) (qMul (qMul E d) (qOfInt 8))) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qMul_comm (qOfInt 8) (qMul E d)))
      (bt2_qAdd_congr_right (bt2_qMul_comm (qOfInt 8) (qMul E d)))
  have h1b : qEq (qAdd (qMul (qMul E d) (qOfInt 8)) (qMul (qMul E d) (qOfInt 8)))
      (qMul (qMul E d) (qAdd (qOfInt 8) (qOfInt 8))) :=
    bt2_qEq_symm (bt2_qMul_distrib (qMul E d) (qOfInt 8) (qOfInt 8))
  have h1c : qEq (qMul (qMul E d) (qAdd (qOfInt 8) (qOfInt 8)))
      (qMul (qOfInt 16) (qMul E d)) :=
    bt2_qEq_trans (bt2_qMul_congr_right (bt2_qEq_symm bt2m_ofInt_16))
      (bt2_qMul_comm (qMul E d) (qOfInt 16))
  have h2 : qLe (qMul (qOfInt 16) (qMul E d)) (qMul (qOfInt 18) (qMul E d)) :=
    bt2m_qLe_mul_right (by decide : qLe (qOfInt 16) (qOfInt 18)) h
  exact bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qEq_trans h1a (bt2_qEq_trans h1b h1c))) h2

theorem bt2n_neg_transpose (x b : RatV3) (h : qLt (qNeg x) b) : qLt (qNeg b) x :=
  (bt2_qLt_congr_right (bt2_qNeg_neg x)).mp (bt2_qNeg_lt_neg h)

theorem bt2n_cNeg_add_neg (A B E8 : RatV3) :
    qEq (qNeg (qAdd (qAdd A E8) (qAdd B E8))) (qSub (qNeg (qAdd A B)) (qAdd E8 E8)) := by
  have h1 : qEq (qNeg (qAdd (qAdd A E8) (qAdd B E8)))
      (qAdd (qNeg (qAdd A E8)) (qNeg (qAdd B E8))) := bt2n_qNeg_qAdd _ _
  have h2 : qEq (qAdd (qNeg (qAdd A E8)) (qNeg (qAdd B E8)))
      (qAdd (qAdd (qNeg A) (qNeg E8)) (qAdd (qNeg B) (qNeg E8))) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2n_qNeg_qAdd A E8))
      (bt2_qAdd_congr_right (bt2n_qNeg_qAdd B E8))
  have h3 : qEq (qAdd (qAdd (qNeg A) (qNeg E8)) (qAdd (qNeg B) (qNeg E8)))
      (qAdd (qAdd (qNeg A) (qNeg B)) (qAdd (qNeg E8) (qNeg E8))) := by
    have a1 : qEq (qAdd (qAdd (qNeg A) (qNeg E8)) (qAdd (qNeg B) (qNeg E8)))
        (qAdd (qNeg A) (qAdd (qNeg E8) (qAdd (qNeg B) (qNeg E8)))) := bt2_qAdd_assoc _ _ _
    have a2 : qEq (qAdd (qNeg A) (qAdd (qNeg E8) (qAdd (qNeg B) (qNeg E8))))
        (qAdd (qNeg A) (qAdd (qAdd (qNeg E8) (qNeg B)) (qNeg E8))) :=
      bt2_qAdd_congr_right (bt2_qAdd_assoc (qNeg E8) (qNeg B) (qNeg E8)).symm
    have a3 : qEq (qAdd (qNeg A) (qAdd (qAdd (qNeg E8) (qNeg B)) (qNeg E8)))
        (qAdd (qNeg A) (qAdd (qAdd (qNeg B) (qNeg E8)) (qNeg E8))) :=
      bt2_qAdd_congr_right (bt2_qAdd_congr_left (bt2_qAdd_comm (qNeg E8) (qNeg B)))
    have a4 : qEq (qAdd (qNeg A) (qAdd (qAdd (qNeg B) (qNeg E8)) (qNeg E8)))
        (qAdd (qNeg A) (qAdd (qNeg B) (qAdd (qNeg E8) (qNeg E8)))) :=
      bt2_qAdd_congr_right (bt2_qAdd_assoc (qNeg B) (qNeg E8) (qNeg E8))
    have a5 : qEq (qAdd (qNeg A) (qAdd (qNeg B) (qAdd (qNeg E8) (qNeg E8))))
        (qAdd (qAdd (qNeg A) (qNeg B)) (qAdd (qNeg E8) (qNeg E8))) :=
      (bt2_qAdd_assoc (qNeg A) (qNeg B) _).symm
    exact bt2_qEq_trans a1 (bt2_qEq_trans a2 (bt2_qEq_trans a3 (bt2_qEq_trans a4 a5)))
  have h4 : qEq (qAdd (qAdd (qNeg A) (qNeg B)) (qAdd (qNeg E8) (qNeg E8)))
      (qSub (qNeg (qAdd A B)) (qAdd E8 E8)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qEq_symm (bt2n_qNeg_qAdd A B)))
      (bt2_qAdd_congr_right (bt2_qEq_symm (bt2n_qNeg_qAdd E8 E8)))
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 (bt2_qEq_trans h3 h4))

theorem bt2n_im_lower_gap (A B E8 K : RatV3) (h : qLe (qAdd E8 E8) K) :
    qLe (qSub (qNeg (qAdd A B)) K) (qNeg (qAdd (qAdd A E8) (qAdd B E8))) :=
  bt2_qLe_trans (bt2n_qLe_sub_of_le (qNeg (qAdd A B)) (qAdd E8 E8) K h)
    (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2n_cNeg_add_neg A B E8)))

theorem bt2n_im_upper_gap (A B E8 K : RatV3) (h : qLe (qAdd E8 E8) K) :
    qLe (qNeg (qAdd (qSub A E8) (qSub B E8))) (qAdd (qNeg (qAdd A B)) K) := by
  have hs : qEq (qAdd (qSub A E8) (qSub B E8)) (qSub (qAdd A B) (qAdd E8 E8)) :=
    bt2_qEq_symm (bt2n_qSub_add_sub A B E8 E8)
  have h1 : qEq (qNeg (qAdd (qSub A E8) (qSub B E8))) (qAdd (qNeg (qAdd A B)) (qAdd E8 E8)) :=
    bt2_qEq_trans (bt2m_qNeg_congr hs)
      (bt2_qEq_trans (bt2n_qNeg_qAdd (qAdd A B) (qNeg (qAdd E8 E8)))
        (bt2_qAdd_congr_right (bt2_qNeg_neg (qAdd E8 E8))))
  have h2 : qLe (qAdd (qNeg (qAdd A B)) (qAdd E8 E8)) (qAdd (qNeg (qAdd A B)) K) :=
    bt2m_qLe_add_left (a := qAdd E8 E8) (b := K) (c := qNeg (qAdd A B)) h
  exact bt2_qLe_trans (bt2m_qLe_of_qEq h1) h2




/-- The gap bound for the imaginary component: |d*(x1+x3)| <= d*(E+E) whenever
|x1| < E and |x3| < E and d >= 0. -/
theorem bt2n_gap_bound (x1 x3 E d : RatV3) (hx1 : qLt x1 E) (hx1' : qLt (qNeg E) x1)
    (hx3 : qLt x3 E) (hx3' : qLt (qNeg E) x3) (hd0 : qLe qZero d) :
    qLe (qMul d (qAdd x1 x3)) (qMul d (qAdd E E)) ∧
      qLe (qNeg (qMul d (qAdd E E))) (qMul d (qAdd x1 x3)) := by
  have h1 : qLe (qAdd x1 x3) (qAdd E E) :=
    bt2_qLe_trans (bt2m_qLe_add_right (a := x1) (b := E) (c := x3) (bt2m_qLe_of_lt hx1))
      (bt2m_qLe_add_left (a := x3) (b := E) (c := E) (bt2m_qLe_of_lt hx3))
  have h2 : qLe (qAdd (qNeg E) (qNeg E)) (qAdd x1 x3) :=
    bt2_qLe_trans (bt2m_qLe_add_right (a := qNeg E) (b := x1) (c := qNeg E) (bt2m_qLe_of_lt hx1'))
      (bt2m_qLe_add_left (a := qNeg E) (b := x3) (c := x1) (bt2m_qLe_of_lt hx3'))
  constructor
  · exact bt2m_qLe_mul_left h1 hd0
  · have h3 : qLe (qMul d (qAdd (qNeg E) (qNeg E))) (qMul d (qAdd x1 x3)) :=
      bt2m_qLe_mul_left h2 hd0
    have h4 : qEq (qNeg (qMul d (qAdd E E))) (qMul d (qAdd (qNeg E) (qNeg E))) :=
      bt2_qEq_trans (bt2_qNeg_mul d (qAdd E E))
        (bt2_qMul_congr_right (bt2n_qNeg_qAdd E E))
    exact bt2_qLe_trans (bt2m_qLe_of_qEq h4) h3


/-- The real component of the conjugation law: the two sides of
`conj (cpxMul z w)` and `cpxMul (conj z) (conj w)` differ only in the sign of both
factors of the imaginary product, which is the located involution already proved. -/
theorem bt2n_conj_mul_re (z w : ComplexV3) (hz : IsComplex z) (hw : IsComplex w) :
    cEq (cSub (cMul z.re w.re) (cMul z.im w.im))
      (cSub (cMul z.re w.re) (cMul (cNeg z.im) (cNeg w.im))) :=
  bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _)
    (bt2n_cNeg_congr _ _ (bt2n_cEq_symm _ _ (bt2n_cMul_cNeg_cNeg z.im w.im hz.2 hw.2)))

/-! ### The imaginary component of the conjugation law: rational gluing -/

set_option linter.unusedSimpArgs false in
theorem bt2n_qSub_sub_swap (z G X : RatV3) :
    qEq (qSub (qSub z G) X) (qSub z (qAdd G X)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qSub_add_swap (z X D : RatV3) :
    qEq (qSub z (qAdd X D)) (qSub (qSub z D) X) :=
  bt2_qEq_trans (bt2_qAdd_congr_right (a := z) (bt2m_qNeg_congr (bt2_qAdd_comm X D)))
    (bt2n_qSub_sub_swap z D X).symm

set_option linter.unusedSimpArgs false in
theorem bt2n_qAdd_add_swap (z X D : RatV3) :
    qEq (qAdd (qAdd z D) X) (qAdd (qAdd z X) D) :=
  bt2_qEq_trans (bt2_qAdd_assoc z D X)
    (bt2_qEq_trans (bt2_qAdd_congr_right (a := z) (bt2_qAdd_comm D X))
      (bt2_qAdd_assoc z X D).symm)

/-- The gap absorption on the sum side: if the gap is dominated by D then adding the
error X to the shifted centre stays below z + X + D. -/
theorem bt2n_qLe_sub_gap (z G D X : RatV3) (h : qLe (qNeg G) D) :
    qLe (qAdd (qSub z G) X) (qAdd (qAdd z X) D) :=
  bt2_qLe_trans
    (bt2m_qLe_add_right (a := qSub z G) (b := qAdd z D) (c := X)
      (bt2m_qLe_add_left (a := qNeg G) (b := D) (c := z) h))
    (bt2m_qLe_of_qEq (bt2n_qAdd_add_swap z X D))

/-- Sandwich transfer: a rational bracket [L, U] of a cut, squeezed between z - K and
z + K, is the bracket of width 2K that the cEq closer consumes. -/
theorem bt2n_cLe_of_sandwich {A : Cut} {L U z K : RatV3}
    (hL : cLe (ofRat L) A) (hU : cLe A (ofRat U))
    (h1 : qLe (qSub z K) L) (h2 : qLe U (qAdd z K)) :
    cLe (ofRat (qSub z K)) A ∧ cLe A (ofRat (qAdd z K)) :=
  ⟨fun q hq => hL q (bt2n_qLt_of_qLt_of_qLe q (qSub z K) L hq h1),
    fun q hq => bt2n_qLt_of_qLt_of_qLe q U (qAdd z K) (hU q hq) h2⟩

/-- The negated-sum sandwich: the bracket of `-(P + Q)` around the centre
`-(A + B)`, with the two product errors absorbed into K. -/
theorem bt2n_cNeg_add_sandwich (P Q : Cut) (A B E8 K : RatV3)
    (hP : cLe (ofRat (qSub A E8)) P) (hPU : cLe P (ofRat (qAdd A E8)))
    (hQ : cLe (ofRat (qSub B E8)) Q) (hQU : cLe Q (ofRat (qAdd B E8)))
    (hK : qLe (qAdd E8 E8) K) :
    cLe (ofRat (qSub (qNeg (qAdd A B)) K)) (cNeg (cAdd P Q)) ∧
      cLe (cNeg (cAdd P Q)) (ofRat (qAdd (qNeg (qAdd A B)) K)) := by
  have hbr := cAdd_bracket hP hPU hQ hQU
  have hneg := cNeg_bracket hbr.1 hbr.2
  exact bt2n_cLe_of_sandwich hneg.1 hneg.2
    (bt2n_im_lower_gap A B E8 K hK) (bt2n_im_upper_gap A B E8 K hK)

/-- The sum sandwich on the negated side: the two product centres are the shifted
centres of the conjugation, so the centre of the sum is the centre of the left side
minus the gap d*(x1 + x3), which the gap bound absorbs. -/
theorem bt2n_add_sandwich (R S : Cut) (A' B' E8 D G z : RatV3)
    (hR : cLe (ofRat (qSub A' E8)) R) (hRU : cLe R (ofRat (qAdd A' E8)))
    (hS : cLe (ofRat (qSub B' E8)) S) (hSU : cLe S (ofRat (qAdd B' E8)))
    (hcent : qEq (qAdd A' B') (qSub z G))
    (hgl : qLe G D) (hgu : qLe (qNeg G) D) :
    cLe (ofRat (qSub z (qAdd (qAdd E8 E8) D))) (cAdd R S) ∧
      cLe (cAdd R S) (ofRat (qAdd z (qAdd (qAdd E8 E8) D))) := by
  have hbr := cAdd_bracket hR hRU hS hSU
  refine bt2n_cLe_of_sandwich hbr.1 hbr.2 ?_ ?_
  · have h1 : qEq (qSub z (qAdd (qAdd E8 E8) D)) (qSub (qSub z D) (qAdd E8 E8)) :=
      bt2n_qSub_add_swap z (qAdd E8 E8) D
    have h2 : qLe (qSub (qSub z D) (qAdd E8 E8)) (qSub (qSub z G) (qAdd E8 E8)) :=
      bt2m_qLe_add_right (a := qSub z D) (b := qSub z G) (c := qNeg (qAdd E8 E8))
        (bt2n_qLe_sub_of_le z G D hgl)
    have h3 : qEq (qSub (qSub z G) (qAdd E8 E8)) (qSub (qAdd A' B') (qAdd E8 E8)) :=
      bt2_qAdd_congr_left (a := qSub z G) (b := qNeg (qAdd E8 E8)) hcent.symm
    have h4 : qEq (qSub (qAdd A' B') (qAdd E8 E8)) (qAdd (qSub A' E8) (qSub B' E8)) :=
      bt2n_qSub_add_sub A' B' E8 E8
    exact bt2_qLe_trans (bt2m_qLe_of_qEq h1)
      (bt2_qLe_trans h2 (bt2m_qLe_of_qEq (bt2_qEq_trans h3 h4)))
  · have h1 : qEq (qAdd (qAdd A' E8) (qAdd B' E8)) (qAdd (qAdd A' B') (qAdd E8 E8)) :=
      bt2n_qAdd_add_add A' B' E8 E8
    have h2 : qEq (qAdd (qAdd A' B') (qAdd E8 E8)) (qAdd (qSub z G) (qAdd E8 E8)) :=
      bt2_qAdd_congr_left (a := qAdd A' B') (b := qAdd E8 E8) hcent
    have h3 : qLe (qAdd (qSub z G) (qAdd E8 E8)) (qAdd (qAdd z (qAdd E8 E8)) D) :=
      bt2n_qLe_sub_gap z G D (qAdd E8 E8) hgu
    have h4 : qEq (qAdd (qAdd z (qAdd E8 E8)) D) (qAdd z (qAdd (qAdd E8 E8) D)) :=
      (bt2_qAdd_assoc z (qAdd E8 E8) D)
    exact bt2_qLe_trans (bt2m_qLe_of_qEq h1)
      (bt2_qLe_trans (bt2m_qLe_of_qEq h2) (bt2_qLe_trans h3 (bt2m_qLe_of_qEq h4)))

/-- A bracket of width K is a bracket of any larger width. -/
theorem bt2n_cLe_squeeze {A : Cut} {z K eps : RatV3} (hK : qLe K eps)
    (h1 : cLe (ofRat (qSub z K)) A) (h2 : cLe A (ofRat (qAdd z K))) :
    cLe (ofRat (qSub z eps)) A ∧ cLe A (ofRat (qAdd z eps)) :=
  ⟨fun q hq =>
      h1 q (bt2n_qLt_of_qLt_of_qLe q (qSub z eps) (qSub z K) hq (bt2n_qLe_sub_of_le z K eps hK)),
    fun q hq =>
      bt2n_qLt_of_qLt_of_qLe q (qAdd z K) (qAdd z eps) (h2 q hq)
        (bt2m_qLe_add_left (a := K) (b := eps) (c := z) hK)⟩

/-! ### The shared envelope constants -/

/-- The two error pieces of the imaginary component are dominated by the single
constant K = 18*M*d: the doubled product error and the gap d*(M + M). -/
theorem bt2n_envelope (M d : RatV3) (hM : qLe qZero M) (hd : qLe qZero d) :
    qLe (qAdd (qMul (qOfInt 8) (qMul M d)) (qMul (qOfInt 8) (qMul M d)))
        (qMul (qOfInt 18) (qMul M d)) ∧
      qLe (qMul d (qAdd M M)) (qMul (qOfInt 18) (qMul M d)) := by
  have hMd : qLe qZero (qMul M d) := bt2m_qLe_mul_nonneg hM hd
  have hMM : qLe (qAdd M M) (qMul (qOfInt 18) M) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_add_self M))
      (bt2m_qLe_mul_right (a := qOfInt (2 : Int)) (b := qOfInt (18 : Int)) (c := M)
        (by decide : qLe (qOfInt (2 : Int)) (qOfInt (18 : Int))) hM)
  have hD1 : qLe (qMul d (qAdd M M)) (qMul d (qMul (qOfInt 18) M)) :=
    bt2m_qLe_mul_left (a := qAdd M M) (b := qMul (qOfInt 18) M) (c := d) hMM hd
  have h8 : qLe (qAdd (qMul (qOfInt 8) (qMul M d)) (qMul (qOfInt 8) (qMul M d)))
      (qMul (qOfInt 18) (qMul M d)) :=
    bt2_qLe_trans
      (bt2m_qLe_of_qEq (bt2m_qAdd_mul (qOfInt 8) (qOfInt 8) (qMul M d)).symm)
      (bt2m_qLe_mul_right (a := qAdd (qOfInt 8) (qOfInt 8)) (b := qOfInt 18)
        (c := qMul M d) (by decide : qLe (qAdd (qOfInt 8) (qOfInt 8)) (qOfInt 18)) hMd)
  refine ⟨h8, ?_⟩
  refine bt2_qLe_trans hD1 (bt2m_qLe_of_qEq ?_)
  exact bt2_qEq_trans (bt2_qMul_comm d (qMul (qOfInt 18) M))
    (bt2n_qEq_symm _ _ (bt2n_mul_assoc3 (qOfInt 18) M d))

/-- The envelope constant of the shared bound, written with the coefficient first. -/
theorem bt2n_K_eq (M d : RatV3) :
    qEq (qMul (qOfInt 18) (qMul M d)) (qMul (qMul (qOfInt 18) M) d) :=
  bt2n_mul_assoc3 (qOfInt 18) M d

/-! ### The explicit envelope for the shared bracket of the four components -/

set_option linter.unusedSimpArgs false in
theorem bt2n_qOne_shift_reassoc (a b : RatV3) :
    qEq (qAdd qOne (qAdd (qAdd qOne a) b)) (qAdd (qAdd a b) (qAdd qOne qOne)) := by
  simp only [qEq, qAdd, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- One component bound of the shared envelope, in explicit form. -/
theorem bt2n_envMi_le (x0 M0 d : RatV3) (hd : qLt d qOne) :
    qLe (bt2n_bracket_M d x0 M0) (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) (qAdd qOne qOne)) :=
  bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_bracket_M_lin d x0 M0))
    (bt2_qLe_trans
      (bt2m_qLe_add_right (a := d) (b := qOne) (c := qAdd (qAdd qOne (bt2m_yabs x0)) (bt2m_yabs M0))
        (bt2m_qLe_of_lt hd))
      (bt2m_qLe_of_qEq (bt2n_qOne_shift_reassoc (bt2m_yabs x0) (bt2m_yabs M0))))

/-- One component of the shared envelope: the explicit linear bound is positive. -/
@[reducible] def bt2n_envV (x0 M0 : RatV3) : RatV3 :=
  qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) (qAdd qOne qOne)

theorem bt2n_envV_nonneg (x0 M0 : RatV3) : qLe qZero (bt2n_envV x0 M0) :=
  bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0) (bt2m_yabs_nonneg M0))
    (bt2m_v_qLe_add2 (bt2m_qLe_of_lt bt2m_qOne_pos) (bt2m_qLe_of_lt bt2m_qOne_pos))

@[reducible] def bt2n_envS (x1 M1 x2 M2 x3 M3 x4 M4 d : RatV3) : RatV3 :=
  qAdd (qAdd (qAdd (bt2n_bracket_M d x1 M1) (bt2n_bracket_M d x2 M2))
    (bt2n_bracket_M d x3 M3)) (bt2n_bracket_M d x4 M4)

@[reducible] def bt2n_envM (x1 M1 x2 M2 x3 M3 x4 M4 d : RatV3) : RatV3 :=
  qAdd (bt2n_envS x1 M1 x2 M2 x3 M3 x4 M4 d)
    (qAdd (bt2n_envS x1 M1 x2 M2 x3 M3 x4 M4 d) qOne)

@[reducible] def bt2n_envZ (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) : RatV3 :=
  qAdd (qAdd (qAdd (bt2n_envV x1 M1) (bt2n_envV x2 M2)) (bt2n_envV x3 M3)) (bt2n_envV x4 M4)

@[reducible] def bt2n_envMb (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) : RatV3 :=
  qAdd (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4))
    (qOfInt (32 : Int))

theorem bt2n_envZ_nonneg (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) :
    qLe qZero (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) :=
  bt2m_v_qLe_add2
    (bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2n_envV_nonneg x1 M1) (bt2n_envV_nonneg x2 M2))
      (bt2n_envV_nonneg x3 M3)) (bt2n_envV_nonneg x4 M4)

theorem bt2n_envS_le (x1 M1 x2 M2 x3 M3 x4 M4 d : RatV3) (hd : qLt d qOne) :
    qLe (bt2n_envS x1 M1 x2 M2 x3 M3 x4 M4 d) (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) :=
  bt2m_v_qLe_add2
    (bt2m_v_qLe_add2
      (bt2m_v_qLe_add2 (bt2n_envMi_le x1 M1 d hd) (bt2n_envMi_le x2 M2 d hd))
      (bt2n_envMi_le x3 M3 d hd))
    (bt2n_envMi_le x4 M4 d hd)

theorem bt2n_envM_le (x1 M1 x2 M2 x3 M3 x4 M4 d : RatV3) (hd : qLt d qOne) :
    qLe (bt2n_envM x1 M1 x2 M2 x3 M3 x4 M4 d) (bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4) := by
  have hSZ : qLe (bt2n_envS x1 M1 x2 M2 x3 M3 x4 M4 d)
      (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) := bt2n_envS_le x1 M1 x2 M2 x3 M3 x4 M4 d hd
  have hA : qLe qOne (qOfInt (32 : Int)) := by decide
  have hB : qLe (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) qOne)
      (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) (qOfInt (32 : Int))) :=
    bt2m_qLe_add_left (a := qOne) (b := qOfInt (32 : Int))
      (c := bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) hA
  have hC : qLe (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4)
        (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) qOne))
      (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4)
        (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) (qOfInt (32 : Int)))) :=
    bt2m_qLe_add_left (a := qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) qOne)
      (b := qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) (qOfInt (32 : Int)))
      (c := bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) hB
  have hD : qLe (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4)
        (qAdd (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) (qOfInt (32 : Int))))
      (bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4) :=
    bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ (bt2_qAdd_assoc (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4)
      (bt2n_envZ x1 M1 x2 M2 x3 M3 x4 M4) (qOfInt (32 : Int))))
  refine bt2_qLe_trans (bt2m_v_qLe_add2 hSZ (bt2m_v_qLe_add2 hSZ (bt2n_qLe_refl qOne))) ?_
  exact bt2_qLe_trans hC hD

theorem bt2n_envMb_pos (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) :
    qLt qZero (bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4) :=
  bt2m_add_pos
    (bt2m_v_qLe_add2 (bt2n_envZ_nonneg x1 M1 x2 M2 x3 M3 x4 M4)
      (bt2n_envZ_nonneg x1 M1 x2 M2 x3 M3 x4 M4))
    (by decide : qLt qZero (qOfInt (32 : Int)))

theorem bt2n_envMb_nonneg (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) :
    qLe qZero (bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4) :=
  bt2m_qLe_of_lt (bt2n_envMb_pos x1 M1 x2 M2 x3 M3 x4 M4)

/-- The envelope constant of the residual width, with the coefficient first. -/
@[reducible] def bt2n_envC (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) : RatV3 :=
  qMul (qOfInt (18 : Int)) (bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4)

theorem bt2n_envC_pos (x1 M1 x2 M2 x3 M3 x4 M4 : RatV3) :
    qLt qZero (bt2n_envC x1 M1 x2 M2 x3 M3 x4 M4) :=
  bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (18 : Int)))
    (bt2n_envMb_pos x1 M1 x2 M2 x3 M3 x4 M4)

/-- The residual width of the shared bracket is dominated by the a-priori coefficient
times the bracket width. -/
theorem bt2n_envK_le (x1 M1 x2 M2 x3 M3 x4 M4 d : RatV3) (hd : qLt d qOne)
    (hd0 : qLe qZero d) :
    qLe (qMul (qOfInt (18 : Int)) (qMul (bt2n_envM x1 M1 x2 M2 x3 M3 x4 M4 d) d))
      (qMul (bt2n_envC x1 M1 x2 M2 x3 M3 x4 M4) d) :=
  bt2m_qLe_congr
    (bt2n_qEq_symm _ _ (bt2n_mul_assoc3 (qOfInt (18 : Int))
      (bt2n_envM x1 M1 x2 M2 x3 M3 x4 M4 d) d))
    (bt2n_qEq_refl _)
    (bt2m_qLe_mul_right
      (a := qMul (qOfInt (18 : Int)) (bt2n_envM x1 M1 x2 M2 x3 M3 x4 M4 d))
      (b := qMul (qOfInt (18 : Int)) (bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4))
      (c := d)
      (bt2m_qLe_mul_left
        (a := bt2n_envM x1 M1 x2 M2 x3 M3 x4 M4 d)
        (b := bt2n_envMb x1 M1 x2 M2 x3 M3 x4 M4)
        (c := qOfInt (18 : Int))
        (bt2n_envM_le x1 M1 x2 M2 x3 M3 x4 M4 d hd)
        (by decide : qLe qZero (qOfInt (18 : Int))))
      hd0)

theorem bt2n_conj_mul_env (z w : ComplexV3) (hz : IsComplex z) (hw : IsComplex w)
    (x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d : RatV3)
    (hx1 : z.re.L x1₀) (hM1u : upper z.re M1₀) (hx2 : z.im.L x2₀) (hM2u : upper z.im M2₀)
    (hx3 : w.re.L x3₀) (hM3u : upper w.re M3₀) (hx4 : w.im.L x4₀) (hM4u : upper w.im M4₀)
    (hd : qLt qZero d) :
    ∃ x1 x2 x3 x4 : RatV3,
      qLt qZero (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt d (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧
      qLt x1 (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt (qNeg (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d)) x1 ∧
      qLt x2 (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt (qNeg (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d)) x2 ∧
      qLt x3 (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt (qNeg (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d)) x3 ∧
      qLt x4 (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt (qNeg (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d)) x4 ∧
      qLt (qAdd x2 d) (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt (qNeg (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d)) (qAdd x2 d) ∧
      qLt (qAdd x4 d) (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d) ∧ qLt (qNeg (bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d)) (qAdd x4 d) ∧
      cLe (ofRat x1) z.re ∧ cLe z.re (ofRat (qAdd x1 d)) ∧
      cLe (ofRat x2) z.im ∧ cLe z.im (ofRat (qAdd x2 d)) ∧
      cLe (ofRat x3) w.re ∧ cLe w.re (ofRat (qAdd x3 d)) ∧
      cLe (ofRat x4) w.im ∧ cLe w.im (ofRat (qAdd x4 d)) := by
  obtain ⟨x1, hM10, hdM1, hx1M1, hx1M1', hx1a, hx1a'⟩ :=
    bt2n_bracket_data_at z.re hz.1 d x1₀ M1₀ hx1 hM1u hd
  obtain ⟨x2, hM20, hdM2, hx2M2, hx2M2', hx2a, hx2a'⟩ :=
    bt2n_bracket_data_at z.im hz.2 d x2₀ M2₀ hx2 hM2u hd
  obtain ⟨x3, hM30, hdM3, hx3M3, hx3M3', hx3a, hx3a'⟩ :=
    bt2n_bracket_data_at w.re hw.1 d x3₀ M3₀ hx3 hM3u hd
  obtain ⟨x4, hM40, hdM4, hx4M4, hx4M4', hx4a, hx4a'⟩ :=
    bt2n_bracket_data_at w.im hw.2 d x4₀ M4₀ hx4 hM4u hd
  let S : RatV3 := bt2n_envS x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d
  let MM : RatV3 := bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d
  have hfl := bt2n_le_flat_sum (bt2n_bracket_M d x1₀ M1₀) (bt2n_bracket_M d x2₀ M2₀)
    (bt2n_bracket_M d x3₀ M3₀) (bt2n_bracket_M d x4₀ M4₀)
    (bt2m_qLe_of_lt hM10) (bt2m_qLe_of_lt hM20) (bt2m_qLe_of_lt hM30) (bt2m_qLe_of_lt hM40)
  have h1 : qLe (bt2n_bracket_M d x1₀ M1₀) S := hfl.1
  have h2 : qLe (bt2n_bracket_M d x2₀ M2₀) S := hfl.2.1
  have h3 : qLe (bt2n_bracket_M d x3₀ M3₀) S := hfl.2.2.1
  have h4 : qLe (bt2n_bracket_M d x4₀ M4₀) S := hfl.2.2.2
  have hS0 : qLt qZero S := bt2_qLt_of_lt_le hM10 h1
  have hSM : qLt S MM :=
    bt2n_qAdd_self_lt S (qAdd S qOne)
      (bt2_qLt_trans hS0 (bt2n_qAdd_self_lt S qOne (by decide : qLt qZero qOne)))
  have hM0 : qLt qZero MM := bt2_qLt_of_lt_le hS0 (bt2m_qLe_of_lt hSM)
  have hM1M : qLt (bt2n_bracket_M d x1₀ M1₀) MM := bt2m_qLt_of_le_lt h1 hSM
  have hM2M : qLt (bt2n_bracket_M d x2₀ M2₀) MM := bt2m_qLt_of_le_lt h2 hSM
  have hM3M : qLt (bt2n_bracket_M d x3₀ M3₀) MM := bt2m_qLt_of_le_lt h3 hSM
  have hM4M : qLt (bt2n_bracket_M d x4₀ M4₀) MM := bt2m_qLt_of_le_lt h4 hSM
  have hSS : qLt (qAdd S S) MM :=
    bt2_qLt_of_lt_le
      (bt2_qLt_add_left (c := S) (bt2n_qAdd_self_lt S qOne (by decide : qLt qZero qOne)))
      (bt2m_qLe_of_qEq (bt2_qEq_refl MM))
  have hsh2 := bt2n_shift_bounds x2 d S MM (bt2_qLt_of_lt_le hx2M2 h2)
    (bt2m_qLt_of_le_lt (bt2m_qLe_neg h2) hx2M2') (bt2_qLt_of_lt_le hdM1 h1)
    (bt2m_qLt_of_le_lt (bt2m_qLe_neg h1)
      (bt2_qLt_trans ((bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hM10)) hd)) hSS
  have hsh4 := bt2n_shift_bounds x4 d S MM (bt2_qLt_of_lt_le hx4M4 h4)
    (bt2m_qLt_of_le_lt (bt2m_qLe_neg h4) hx4M4') (bt2_qLt_of_lt_le hdM1 h1)
    (bt2m_qLt_of_le_lt (bt2m_qLe_neg h1)
      (bt2_qLt_trans ((bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hM10)) hd)) hSS
  exact ⟨x1, x2, x3, x4, hM0, bt2_qLt_of_lt_le hdM1 (bt2m_qLe_of_lt hM1M),
    bt2_qLt_of_lt_le hx1M1 (bt2m_qLe_of_lt hM1M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM1M) hx1M1',
    bt2_qLt_of_lt_le hx2M2 (bt2m_qLe_of_lt hM2M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM2M) hx2M2',
    bt2_qLt_of_lt_le hx3M3 (bt2m_qLe_of_lt hM3M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM3M) hx3M3',
    bt2_qLt_of_lt_le hx4M4 (bt2m_qLe_of_lt hM4M),
    bt2_qLt_trans (bt2_qNeg_lt_neg hM4M) hx4M4',
    hsh2.1, hsh2.2, hsh4.1, hsh4.2,
    hx1a, hx1a', hx2a, hx2a', hx3a, hx3a', hx4a, hx4a'⟩

set_option linter.unusedSimpArgs false in
theorem bt2n_qMul_add_self (n : Int) (X : RatV3) :
    qEq (qAdd (qMul (qOfInt n) X) (qMul (qOfInt n) X)) (qMul (qOfInt (n + n)) X) := by
  simp only [qEq, qMul, qAdd, qOfInt, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The whole residual width of the imaginary component is dominated by the a-priori
coefficient times the bracket width. -/
theorem bt2n_envKtot (x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ M d : RatV3)
    (hMle : qLe M (bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀))
    (hM0 : qLe qZero M) (hd0 : qLe qZero d) :
    qLe (qAdd (qAdd (qMul (qOfInt 8) (qMul M d)) (qMul (qOfInt 8) (qMul M d)))
        (qMul d (qAdd M M)))
      (qMul (qMul (qOfInt (36 : Int)) (bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀)) d) := by
  have henv := bt2n_envelope M d hM0 hd0
  have h1 : qLe (qAdd (qAdd (qMul (qOfInt 8) (qMul M d)) (qMul (qOfInt 8) (qMul M d)))
        (qMul d (qAdd M M)))
      (qAdd (qMul (qOfInt (18 : Int)) (qMul M d)) (qMul (qOfInt (18 : Int)) (qMul M d))) :=
    bt2m_v_qLe_add2 henv.1 henv.2
  have h2 : qEq (qAdd (qMul (qOfInt (18 : Int)) (qMul M d))
        (qMul (qOfInt (18 : Int)) (qMul M d)))
      (qMul (qMul (qOfInt (36 : Int)) M) d) :=
    bt2_qEq_trans (bt2n_qMul_add_self (18 : Int) (qMul M d))
      (bt2n_mul_assoc3 (qOfInt (36 : Int)) M d)
  have h3 : qLe (qMul (qMul (qOfInt (36 : Int)) M) d)
      (qMul (qMul (qOfInt (36 : Int)) (bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀)) d) :=
    bt2m_qLe_mul_right (a := qMul (qOfInt (36 : Int)) M)
      (b := qMul (qOfInt (36 : Int)) (bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀))
      (c := d)
      (bt2m_qLe_mul_left (a := M) (b := bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀)
        (c := qOfInt (36 : Int)) hMle (by decide : qLe qZero (qOfInt (36 : Int))))
      hd0
  exact bt2_qLe_trans h1 (bt2_qLe_trans (bt2m_qLe_of_qEq h2) h3)

/-- The coefficient of the residual width is positive. -/
theorem bt2n_envC36_pos (x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ : RatV3) :
    qLt qZero (qMul (qOfInt (36 : Int)) (bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀)) :=
  bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (36 : Int)))
    (bt2n_envMb_pos x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀)

/-- The imaginary component of the conjugation law: the negated sum of the two
products equals the sum of the two conjugated products.  Both sides are bracketed
inside ONE shared rational envelope, so the cEq closer applies to each. -/
theorem bt2n_conj_mul_im (z w : ComplexV3) (hz : IsComplex z) (hw : IsComplex w) :
    cEq (cNeg (cAdd (cMul z.re w.im) (cMul z.im w.re)))
      (cAdd (cMul z.re (cNeg w.im)) (cMul (cNeg z.im) w.re)) := by
  have hcut1 : IsCut z.re := hz.1.1
  have hcut2 : IsCut z.im := hz.2.1
  have hcut3 : IsCut w.re := hw.1.1
  have hcut4 : IsCut w.im := hw.2.1
  have hneg4 : IsCut (cNeg w.im) := T_BT_2_2_cNeg_isCut w.im hcut4
  have hneg2 : IsCut (cNeg z.im) := T_BT_2_2_cNeg_isCut z.im hcut2
  refine bt2n_cEq_of_bracket_near (bt2n_no_max_cNeg _)
    (bt2n_no_max_cAdd _ _ (bt2_cMul_no_max (cNeg z.im) w.re hneg2 hcut3)) ?_
  intro eps heps
  obtain ⟨x1₀, hx1₀⟩ := hcut1.2.1
  obtain ⟨M1₀, hM1₀⟩ := hcut1.2.2.1
  obtain ⟨x2₀, hx2₀⟩ := hcut2.2.1
  obtain ⟨M2₀, hM2₀⟩ := hcut2.2.2.1
  obtain ⟨x3₀, hx3₀⟩ := hcut3.2.1
  obtain ⟨M3₀, hM3₀⟩ := hcut3.2.2.1
  obtain ⟨x4₀, hx4₀⟩ := hcut4.2.1
  obtain ⟨M4₀, hM4₀⟩ := hcut4.2.2.1
  obtain ⟨d, hd0, hd1, hdC⟩ :=
    bt2n_small_delta_lt_one (bt2n_envC36_pos x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀) heps
  have hd0le : qLe qZero d := bt2m_qLe_of_lt hd0
  obtain ⟨x1, x2, x3, x4, hM0, hdM, hx1M, hx1M', hx2M, hx2M', hx3M, hx3M', hx4M, hx4M',
    hs2l, hs2u, hs4l, hs4u, hb1l, hb1u, hb2l, hb2u, hb3l, hb3u, hb4l, hb4u⟩ :=
    bt2n_conj_mul_env z w hz hw x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d hx1₀ hM1₀ hx2₀ hM2₀
      hx3₀ hM3₀ hx4₀ hM4₀ hd0
  let MM : RatV3 := bt2n_envM x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d
  let e8 : RatV3 := qMul (qOfInt (8 : Int)) (qMul MM d)
  let dgap : RatV3 := qMul d (qAdd MM MM)
  let zc : RatV3 := qNeg (qAdd (qMul x1 x4) (qMul x2 x3))
  let Ktot : RatV3 := qAdd (qAdd e8 e8) dgap
  have hM0le : qLe qZero MM := bt2m_qLe_of_lt hM0
  have hgap0 : qLe qZero dgap := bt2m_qLe_mul_nonneg hd0le (bt2m_v_qLe_add2 hM0le hM0le)
  have hKe8 : qLe (qAdd e8 e8) Ktot := bt2m_qLe_self_add (a := qAdd e8 e8) (d := dgap) hgap0
  have hbr1 := cMul_near_ofRat z.re w.im hcut1 hcut4 x1 x4 d MM hb1l hb1u hb4l hb4u
    hd0 hdM hM0 hx1M hx1M' hx4M hx4M'
  have hbr2 := cMul_near_ofRat z.im w.re hcut2 hcut3 x2 x3 d MM hb2l hb2u hb3l hb3u
    hd0 hdM hM0 hx2M hx2M' hx3M hx3M'
  have hbr3 := cMul_near_ofRat z.re (cNeg w.im) hcut1 hneg4 x1 (qNeg (qAdd x4 d)) d MM
    hb1l hb1u (cNeg_bracket hb4l hb4u).1
    (bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ (bt2m_ofRat_congr (bt2n_qNeg_add_add x4 d)))
      (cNeg_bracket hb4l hb4u).2)
    hd0 hdM hM0 hx1M hx1M'
    (bt2n_neg_transpose MM (qAdd x4 d) hs4u) (bt2_qNeg_lt_neg hs4l)
  have hbr4 := cMul_near_ofRat (cNeg z.im) w.re hneg2 hcut3 (qNeg (qAdd x2 d)) x3 d MM
    (cNeg_bracket hb2l hb2u).1
    (bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ (bt2m_ofRat_congr (bt2n_qNeg_add_add x2 d)))
      (cNeg_bracket hb2l hb2u).2)
    hb3l hb3u hd0 hdM hM0
    (bt2n_neg_transpose MM (qAdd x2 d) hs2u) (bt2_qNeg_lt_neg hs2l) hx3M hx3M'
  have hL := bt2n_cNeg_add_sandwich (cMul z.re w.im) (cMul z.im w.re)
    (qMul x1 x4) (qMul x2 x3) e8 Ktot hbr1.1 hbr1.2 hbr2.1 hbr2.2 hKe8
  have hgap := bt2n_gap_bound x1 x3 MM d hx1M hx1M' hx3M hx3M' hd0le
  have hgapu : qLe (qNeg (qMul d (qAdd x1 x3))) dgap :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg (qMul d (qAdd MM MM)))
      (bt2m_qLe_neg hgap.2)
  have hR := bt2n_add_sandwich (cMul z.re (cNeg w.im)) (cMul (cNeg z.im) w.re)
    (qMul x1 (qNeg (qAdd x4 d))) (qMul (qNeg (qAdd x2 d)) x3) e8 dgap
    (qMul d (qAdd x1 x3)) zc hbr3.1 hbr3.2 hbr4.1 hbr4.2
    (bt2n_im_rhs_centre x1 x2 x3 x4 d) hgap.1 hgapu
  have hKtot : qLe Ktot (qMul (qMul (qOfInt (36 : Int))
      (bt2n_envMb x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀)) d) :=
    bt2n_envKtot x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ MM d
      (bt2n_envM_le x1₀ M1₀ x2₀ M2₀ x3₀ M3₀ x4₀ M4₀ d hd1) hM0le hd0le
  have hKeps : qLt Ktot eps := bt2m_qLt_of_le_lt hKtot hdC
  have hKle : qLe Ktot eps := bt2m_qLe_of_lt hKeps
  have hLz := bt2n_cLe_squeeze (A := cNeg (cAdd (cMul z.re w.im) (cMul z.im w.re)))
    hKle hL.1 hL.2
  have hRz := bt2n_cLe_squeeze (A := cAdd (cMul z.re (cNeg w.im)) (cMul (cNeg z.im) w.re))
    hKle hR.1 hR.2
  exact ⟨zc, hLz.1, hLz.2, hRz.1, hRz.2⟩

/-- (ii) the conjugation is multiplicative: the conjugation is a ring homomorphism of
the two-dimensional algebra (89/90). -/
theorem T_BT_2_3_conj_mul (z w : ComplexV3) : T_BT_2_3_conj_mul_stmt z w := by
  show IsComplex z → IsComplex w → cpxEq (conj (cpxMul z w)) (cpxMul (conj z) (conj w))
  intro hz hw
  have hconj : cpxEq (conj (cpxMul z w)) (cpxMul (conj z) (conj w)) :=
    ⟨bt2n_conj_mul_re z w hz hw, bt2n_conj_mul_im z w hz hw⟩
  exact hconj

/-! ### T.BT.2.3 (iii) — the numeric core of the chirality dichotomy -/

theorem bt2n_sq_nonneg (a : RatV3) : qLe qZero (qMul a a) := by
  by_cases h : qLt qZero a
  · exact bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt h) (bt2m_qLe_of_lt h)
  · have h1 : qLe a qZero := bt2_qLe_of_not_lt h
    have h2 : qLe qZero (qNeg a) :=
      bt2m_qLe_congr (bt2_qNeg_zero) (bt2n_qEq_refl _) (bt2m_qLe_neg h1)
    exact bt2m_qLe_congr (bt2n_qEq_refl qZero) (bt2n_qMul_neg_neg a)
      (bt2m_qLe_mul_nonneg h2 h2)

theorem bt2n_qLe_of_double (a b : RatV3) (h : qLe (qAdd a a) (qAdd b b)) : qLe a b := by
  refine bt2n_qLe_of_not_qLt b a (fun hlt => ?_)
  exact bt2m_not_qLt_of_qLe h (bt2_qAdd_lt_add hlt hlt)

set_option linter.unusedSimpArgs false in
theorem bt2n_chir_rearr (B e : RatV3) :
    qEq (qAdd (qAdd e (qAdd B e)) (qNeg qOne)) (qSub (qAdd (qAdd e e) B) qOne) := by
  simp only [qEq, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_qOne_add_sub_self (X : RatV3) : qEq (qAdd qOne (qSub X qOne)) X := by
  simp only [qEq, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

/-- From 0 <= X - 1 conclude 1 <= X. -/
theorem bt2n_qLe_one_of_sub (X : RatV3) (h : qLe qZero (qSub X qOne)) : qLe qOne X :=
  bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2_qAdd_zero qOne)) (bt2n_qOne_add_sub_self X)
    (bt2m_qLe_add_left (a := qZero) (b := qSub X qOne) (c := qOne) h)

/-- The first chirality inequality read as a lower bound on the square of the imaginary
coordinate: x1^2 - e - (x2^2 + e) <= -1 and x1^2 >= 0 give x2^2 >= 1 - 2e. -/
theorem bt2n_chir_sq_lower (A B e : RatV3) (hA : qLe qZero A)
    (h : qLe (qSub (qSub A e) (qAdd B e)) (qNeg qOne)) :
    qLe (qSub qOne (qAdd e e)) B := by
  have s1 : qEq (qSub (qSub A e) (qAdd B e)) (qSub A (qAdd e (qAdd B e))) :=
    bt2n_qSub_sub_swap A e (qAdd B e)
  have s2 : qLe (qSub A (qAdd e (qAdd B e))) (qNeg qOne) :=
    bt2m_qLe_congr s1 (bt2n_qEq_refl _) h
  have s3 : qLe A (qAdd (qAdd e (qAdd B e)) (qNeg qOne)) := bt2m_qLe_of_sub s2
  have s4 : qLe qZero (qAdd (qAdd e (qAdd B e)) (qNeg qOne)) := bt2_qLe_trans hA s3
  have s5 : qLe qZero (qSub (qAdd (qAdd e e) B) qOne) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_chir_rearr B e) s4
  exact bt2m_qLe_sub_of_add (bt2n_qLe_one_of_sub (qAdd (qAdd e e) B) s5)

set_option linter.unusedSimpArgs false in
theorem bt2n_pp_cancel (P E : RatV3) :
    qEq (qAdd (qAdd P E) (qNeg E)) P := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_add_zero_swap (X B : RatV3) : qEq (qAdd B (qSub X B)) X := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- From 0 <= X - B conclude B <= X. -/
theorem bt2n_qLe_of_zero_sub (X B : RatV3) (h : qLe qZero (qSub X B)) : qLe B X :=
  bt2m_qLe_congr (bt2_qAdd_zero B) (bt2n_add_zero_swap X B)
    (bt2m_qLe_add_left (a := qZero) (b := qSub X B) (c := B) h)

/-- The two product bounds of bt2n_chirality_bounds collapse to |P| <= e. -/
theorem bt2n_prod2_le (P Q e : RatV3) (hc : qEq Q P)
    (h3 : qLe (qAdd (qSub P e) (qSub Q e)) qZero)
    (h4 : qLe qZero (qAdd (qAdd P e) (qAdd Q e))) :
    qLe P e ∧ qLe (qNeg e) P := by
  have hs : qEq (qAdd (qSub P e) (qSub Q e)) (qSub (qAdd P Q) (qAdd e e)) :=
    bt2n_qEq_symm _ _ (bt2n_qSub_add_sub P Q e e)
  have h3a : qLe (qSub (qAdd P Q) (qAdd e e)) qZero :=
    bt2m_qLe_congr hs (bt2n_qEq_refl _) h3
  have h3b : qLe (qAdd P Q) (qAdd (qAdd e e) qZero) := bt2m_qLe_of_sub h3a
  have h3c : qLe (qAdd P Q) (qAdd e e) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qAdd_zero (qAdd e e)) h3b
  have hPQ : qEq (qAdd P Q) (qAdd P P) := bt2_qAdd_congr_right (a := P) hc
  have hPP : qLe (qAdd P P) (qAdd e e) := bt2m_qLe_congr hPQ (bt2n_qEq_refl _) h3c
  have h4a : qEq (qAdd (qAdd P e) (qAdd Q e)) (qAdd (qAdd P Q) (qAdd e e)) :=
    bt2n_qAdd_add_add P Q e e
  have h4b : qLe qZero (qAdd (qAdd P Q) (qAdd e e)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) h4a h4
  have h4c : qLe qZero (qAdd (qAdd P P) (qAdd e e)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _)
      (bt2_qAdd_congr_left (a := qAdd P Q) (a' := qAdd P P) (b := qAdd e e) hPQ) h4b
  have h4d : qLe (qNeg (qAdd e e)) (qAdd P P) := by
    have hh : qLe (qAdd qZero (qNeg (qAdd e e)))
        (qAdd (qAdd (qAdd P P) (qAdd e e)) (qNeg (qAdd e e))) :=
      bt2m_qLe_add_right (a := qZero) (b := qAdd (qAdd P P) (qAdd e e))
        (c := qNeg (qAdd e e)) h4c
    have e1 : qEq (qAdd qZero (qNeg (qAdd e e))) (qNeg (qAdd e e)) :=
      bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg (qAdd e e)))
        (bt2_qAdd_zero (qNeg (qAdd e e)))
    exact bt2m_qLe_congr e1 (bt2n_pp_cancel (qAdd P P) (qAdd e e)) hh
  have h4f : qLe (qAdd (qNeg e) (qNeg e)) (qAdd P P) :=
    bt2m_qLe_congr (bt2n_qNeg_qAdd e e) (bt2n_qEq_refl _) h4d
  exact ⟨bt2n_qLe_of_double P e hPP, bt2n_qLe_of_double (qNeg e) P h4f⟩

theorem bt2n_neg_half_le (x2 : RatV3) (h : qLe x2 (qNeg qHalf)) : qLe qHalf (qNeg x2) :=
  bt2m_qLe_congr (bt2_qNeg_neg qHalf) (bt2n_qEq_refl _) (bt2m_qLe_neg h)

theorem bt2n_qMul_neg_left (a b : RatV3) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) :=
  bt2_qEq_trans (bt2_qMul_comm (qNeg a) b)
    (bt2_qEq_trans
      (bt2n_qEq_symm (qNeg (qMul b a)) (qMul b (qNeg a)) (bt2_qNeg_mul b a))
      (bt2m_qNeg_congr (bt2_qMul_comm b a)))

theorem bt2n_qMul_two (a g : RatV3) :
    qEq (qAdd (qMul a g) (qMul a g)) (qMul a (qAdd g g)) :=
  bt2n_qEq_symm (qMul a (qAdd g g)) (qAdd (qMul a g) (qMul a g))
    (bt2_qMul_distrib a g g)

/-- In the positive branch the first coordinate is at most twice the product error. -/
theorem bt2n_le_two_e (u g e : RatV3) (hg : qLe qHalf g) (hP : qLe (qMul u g) e)
    (he0 : qLe qZero e) : qLe u (qAdd e e) := by
  have h2g : qLe qOne (qAdd g g) :=
    bt2m_qLe_congr (by decide : qEq (qAdd qHalf qHalf) qOne) (bt2n_qEq_refl _)
      (bt2m_v_qLe_add2 hg hg)
  have hpos : qLt qZero (qAdd g g) := bt2_qLt_of_lt_le bt2m_qOne_pos h2g
  refine bt2n_qLe_of_not_qLt (qAdd e e) u (fun hlt => ?_)
  have hlt2 : qLt (qMul (qAdd e e) (qAdd g g)) (qMul u (qAdd g g)) :=
    bt2_qMul_lt_mul_right_pos hlt hpos
  have hge : qLe (qAdd e e) (qMul (qAdd e e) (qAdd g g)) :=
    bt2m_qLe_congr (bt2_qMul_one (qAdd e e)) (bt2n_qEq_refl _)
      (bt2m_qLe_mul_left (a := qOne) (b := qAdd g g) (c := qAdd e e) h2g
        (bt2m_v_qLe_add2 he0 he0))
  have hle : qLe (qMul u (qAdd g g)) (qAdd e e) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2_qMul_distrib u g g)) (bt2n_qEq_refl _)
      (bt2m_v_qLe_add2 hP hP)
  exact bt2n_qLt_irrefl (qAdd e e)
    (bt2m_qLt_of_le_lt hge hlt2 |> fun h => bt2_qLt_of_lt_le h hle)

/-- Mirror image: the negative branch. -/
theorem bt2n_le_two_e_neg (u g e : RatV3) (hg : qLe qHalf g) (hPn : qLe (qNeg e) (qMul u g))
    (he0 : qLe qZero e) : qLe (qNeg u) (qAdd e e) := by
  have h2g : qLe qOne (qAdd g g) :=
    bt2m_qLe_congr (by decide : qEq (qAdd qHalf qHalf) qOne) (bt2n_qEq_refl _)
      (bt2m_v_qLe_add2 hg hg)
  have hpos : qLt qZero (qAdd g g) := bt2_qLt_of_lt_le bt2m_qOne_pos h2g
  refine bt2n_qLe_of_not_qLt (qAdd e e) (qNeg u) (fun hlt => ?_)
  have hlt2 : qLt (qMul (qAdd e e) (qAdd g g)) (qMul (qNeg u) (qAdd g g)) :=
    bt2_qMul_lt_mul_right_pos hlt hpos
  have hge : qLe (qAdd e e) (qMul (qAdd e e) (qAdd g g)) :=
    bt2m_qLe_congr (bt2_qMul_one (qAdd e e)) (bt2n_qEq_refl _)
      (bt2m_qLe_mul_left (a := qOne) (b := qAdd g g) (c := qAdd e e) h2g
        (bt2m_v_qLe_add2 he0 he0))
  have hPn' : qLe (qMul (qNeg u) g) e :=
    bt2m_qLe_congr (bt2n_qEq_symm (qMul (qNeg u) g) (qNeg (qMul u g))
      (bt2n_qMul_neg_left u g)) (bt2_qNeg_neg e) (bt2m_qLe_neg hPn)
  have hle : qLe (qMul (qNeg u) (qAdd g g)) (qAdd e e) :=
    bt2m_qLe_congr (bt2n_qMul_two (qNeg u) g) (bt2n_qEq_refl _)
      (bt2m_v_qLe_add2 hPn' hPn')
  exact bt2n_qLt_irrefl (qAdd e e) (bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hge hlt2) hle)

theorem bt2n_qLe_mul_two (e : RatV3) (he2 : qLe (qAdd e e) qHalf) :
    qLe (qAdd e e) (qOfInt (8 : Int)) :=
  bt2_qLe_trans he2 (by decide : qLe qHalf (qOfInt (8 : Int)))

theorem bt2n_two_eight (e : RatV3) :
    qEq (qMul (qAdd e e) (qOfInt (8 : Int))) (qMul (qOfInt (16 : Int)) e) :=
  bt2_qEq_trans (bt2m_qAdd_mul e e (qOfInt (8 : Int)))
    (bt2_qEq_trans
      (bt2n_qEq_qAdd_congr (qMul e (qOfInt (8 : Int))) (qMul (qOfInt (8 : Int)) e)
        (qMul e (qOfInt (8 : Int))) (qMul (qOfInt (8 : Int)) e)
        (bt2_qMul_comm e (qOfInt (8 : Int))) (bt2_qMul_comm e (qOfInt (8 : Int))))
      (bt2n_qMul_add_self (8 : Int) e))

/-- Two constant multiples of a share are bounded by a third, at the level of the
integer coefficients. -/
theorem bt2n_int_mul_congr (m n : Int) (e : RatV3) :
    qEq (qMul (qAdd (qOfInt m) (qOfInt n)) e) (qMul (qOfInt (m + n)) e) :=
  bt2_qEq_trans (bt2_qMul_comm (qAdd (qOfInt m) (qOfInt n)) e)
    (bt2_qEq_trans
      (bt2_qMul_congr_right (a := e) (bt2n_qEq_symm (qOfInt (m + n))
        (qAdd (qOfInt m) (qOfInt n)) (bt2n_ofInt_add m n)))
      (bt2_qMul_comm e (qOfInt (m + n))))

theorem bt2n_const_sum_le (m n k : Int) (e : RatV3) (he0 : qLe qZero e)
    (h : qLe (qOfInt (m + n)) (qOfInt k)) :
    qLe (qAdd (qMul (qOfInt m) e) (qMul (qOfInt n) e)) (qMul (qOfInt k) e) :=
  bt2_qLe_trans
    (bt2m_qLe_of_qEq
      (bt2_qEq_trans (bt2n_qEq_symm (qMul (qAdd (qOfInt m) (qOfInt n)) e)
          (qAdd (qMul (qOfInt m) e) (qMul (qOfInt n) e))
          (bt2m_qAdd_mul (qOfInt m) (qOfInt n) e))
        (bt2n_int_mul_congr m n e)))
    (bt2m_qLe_mul_right (a := qOfInt (m + n)) (b := qOfInt k) (c := e) h he0)

theorem bt2n_eight_add_two (e : RatV3) (he0 : qLe qZero e) :
    qLe (qAdd (qMul (qOfInt (8 : Int)) e) (qAdd e e)) (qMul (qOfInt (256 : Int)) e) :=
  bt2_qLe_trans
    (bt2m_qLe_of_qEq
      (bt2_qAdd_congr_right (a := qMul (qOfInt (8 : Int)) e) (bt2n_add_self e)))
    (bt2n_const_sum_le 8 2 256 e he0
      (by decide : qLe (qOfInt ((8 : Int) + 2)) (qOfInt (256 : Int))))

set_option linter.unusedSimpArgs false in
theorem bt2n_chir_g_rearr (A G e : RatV3) :
    qEq (qAdd (qSub (qAdd A e) (qSub G e)) qOne)
      (qSub (qAdd (qAdd A (qAdd e e)) qOne) G) := by
  simp only [qEq, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

/-- The square is monotone on a bracket around zero. -/
theorem bt2n_sq_le_sq_of_abs (u b : RatV3) (_hb0 : qLe qZero b) (hlo : qLe (qNeg b) u)
    (hhi : qLe u b) : qLe (qMul u u) (qMul b b) := by
  by_cases h : qLt qZero u
  · exact bt2m_k_mul_le_mul (bt2m_qLe_of_lt h) hhi (bt2m_qLe_of_lt h) hhi
  · have h1 : qLe qZero (qNeg u) :=
      bt2m_qLe_congr (bt2_qNeg_zero) (bt2n_qEq_refl _)
        (bt2m_qLe_neg (bt2_qLe_of_not_lt h))
    have hlo' : qLe (qNeg u) b :=
      bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg b) (bt2m_qLe_neg hlo)
    exact bt2m_qLe_congr (bt2n_qMul_neg_neg u) (bt2n_qEq_refl _)
      (bt2m_k_mul_le_mul h1 hlo' h1 hlo')

/-- The first coordinate square is bounded by the slack 256*e. -/
theorem bt2n_chir_u_sq (U e : RatV3) (hu : qLe (qNeg (qAdd e e)) U)
    (hu' : qLe U (qAdd e e)) (he0 : qLe qZero e) (he2 : qLe (qAdd e e) qHalf) :
    qLe (qMul U U) (qMul (qOfInt (256 : Int)) e) := by
  have hb0 : qLe qZero (qAdd e e) := bt2m_v_qLe_add2 he0 he0
  have h16a : qLe (qMul (qAdd e e) (qAdd e e)) (qMul (qAdd e e) (qOfInt (8 : Int))) :=
    bt2m_qLe_mul_left (a := qAdd e e) (b := qOfInt (8 : Int)) (c := qAdd e e)
      (bt2n_qLe_mul_two e he2) hb0
  have h16 : qLe (qMul U U) (qMul (qOfInt (16 : Int)) e) :=
    bt2_qLe_trans (bt2n_sq_le_sq_of_abs U (qAdd e e) hb0 hu hu')
      (bt2_qLe_trans h16a (bt2m_qLe_of_qEq (bt2n_two_eight e)))
  exact bt2_qLe_trans h16
    (bt2m_qLe_mul_right (a := qOfInt (16 : Int)) (b := qOfInt (256 : Int)) (c := e)
      (by decide : qLe (qOfInt (16 : Int)) (qOfInt (256 : Int))) he0)

/-- The second chirality inequality read as an upper bound on the square of the
imaginary coordinate. -/
theorem bt2n_chir_g_sq (U G e : RatV3)
    (h2 : qLe (qNeg qOne) (qSub (qAdd (qMul U U) e) (qSub (qMul G G) e)))
    (hU : qLe (qMul U U) (qMul (qOfInt (8 : Int)) e)) (he0 : qLe qZero e) :
    qLe (qMul G G) (qAdd qOne (qMul (qOfInt (256 : Int)) e)) := by
  have h1 : qLe (qAdd (qNeg qOne) qOne)
      (qAdd (qSub (qAdd (qMul U U) e) (qSub (qMul G G) e)) qOne) :=
    bt2m_qLe_add_right (a := qNeg qOne) (b := qSub (qAdd (qMul U U) e) (qSub (qMul G G) e))
      (c := qOne) h2
  have e1 : qEq (qAdd (qNeg qOne) qOne) qZero :=
    bt2_qEq_trans (bt2_qAdd_comm (qNeg qOne) qOne) (bt2_qAdd_neg qOne)
  have h3 : qLe qZero (qSub (qAdd (qAdd (qMul U U) (qAdd e e)) qOne) (qMul G G)) :=
    bt2m_qLe_congr e1 (bt2n_chir_g_rearr (qMul U U) (qMul G G) e) h1
  have h4 : qLe (qMul G G) (qAdd (qAdd (qMul U U) (qAdd e e)) qOne) :=
    bt2n_qLe_of_zero_sub _ _ h3
  have s1 : qLe (qAdd (qMul U U) (qAdd e e)) (qAdd (qMul (qOfInt (8 : Int)) e) (qAdd e e)) :=
    bt2m_v_qLe_add2 hU (bt2n_qLe_refl _)
  have s2 : qLe (qAdd (qMul (qOfInt (8 : Int)) e) (qAdd e e)) (qMul (qOfInt (256 : Int)) e) :=
    bt2n_eight_add_two e he0
  have s3 : qLe (qAdd (qAdd (qMul U U) (qAdd e e)) qOne)
      (qAdd (qMul (qOfInt (256 : Int)) e) qOne) :=
    bt2m_qLe_add_right (a := qAdd (qMul U U) (qAdd e e)) (b := qMul (qOfInt (256 : Int)) e)
      (c := qOne) (bt2_qLe_trans s1 s2)
  exact bt2_qLe_trans h4
    (bt2_qLe_trans s3
      (bt2m_qLe_of_qEq (bt2n_qEq_symm (qAdd qOne (qMul (qOfInt (256 : Int)) e))
        (qAdd (qMul (qOfInt (256 : Int)) e) qOne)
        (bt2_qAdd_comm qOne (qMul (qOfInt (256 : Int)) e)))))

set_option linter.unusedSimpArgs false in
theorem bt2n_sub_add_self (X B : RatV3) : qEq (qAdd (qSub X B) B) X := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_one_sub_two (e : RatV3) :
    qEq (qAdd qOne (qNeg (qSub qOne (qAdd e e)))) (qAdd e e) := by
  simp only [qEq, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_one_sub_sq (G : RatV3) :
    qEq (qMul (qSub qOne G) (qAdd G qOne)) (qSub qOne (qMul G G)) := by
  simp only [qEq, qSub, qMul, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

/-- From g^2 >= 1 - 2e and g >= 0 conclude 1 - g <= 2e. -/
theorem bt2n_chir_one_sub_g (g e : RatV3) (hg0 : qLe qZero g)
    (hg2 : qLe (qSub qOne (qAdd e e)) (qMul g g)) (he0 : qLe qZero e) :
    qLe (qSub qOne g) (qAdd e e) := by
  have hG1 : qLe qOne (qAdd g qOne) :=
    bt2m_qLe_congr (bt2_qAdd_zero qOne) (bt2_qAdd_comm qOne g)
      (bt2m_qLe_add_left (c := qOne) hg0)
  have hpos : qLt qZero (qAdd g qOne) := bt2_qLt_of_lt_le bt2m_qOne_pos hG1
  have h2e0 : qLe qZero (qAdd e e) := bt2m_v_qLe_add2 he0 he0
  refine bt2n_qLe_of_not_qLt (qAdd e e) (qSub qOne g) (fun hlt => ?_)
  have hlt2 : qLt (qMul (qAdd e e) (qAdd g qOne)) (qMul (qSub qOne g) (qAdd g qOne)) :=
    bt2_qMul_lt_mul_right_pos hlt hpos
  have hge : qLe (qAdd e e) (qMul (qAdd e e) (qAdd g qOne)) :=
    bt2m_qLe_congr (bt2_qMul_one (qAdd e e)) (bt2n_qEq_refl _)
      (bt2m_qLe_mul_left (a := qOne) (b := qAdd g qOne) (c := qAdd e e) hG1 h2e0)
  have hfac : qEq (qMul (qSub qOne g) (qAdd g qOne)) (qSub qOne (qMul g g)) :=
    bt2n_one_sub_sq g
  have h1 : qLe (qSub qOne (qMul g g)) (qAdd qOne (qNeg (qSub qOne (qAdd e e)))) :=
    bt2m_qLe_add_left (a := qNeg (qMul g g)) (b := qNeg (qSub qOne (qAdd e e))) (c := qOne)
      (bt2m_qLe_neg hg2)
  have hle : qLe (qMul (qSub qOne g) (qAdd g qOne)) (qAdd e e) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hfac)
      (bt2_qLe_trans h1 (bt2m_qLe_of_qEq (bt2n_one_sub_two e)))
  exact bt2n_qLt_irrefl (qAdd e e)
    (bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hge hlt2) hle)

set_option linter.unusedSimpArgs false in
theorem bt2n_g_sq_sub (G : RatV3) :
    qEq (qMul (qSub G qOne) (qAdd G qOne)) (qSub (qMul G G) qOne) := by
  simp only [qEq, qSub, qMul, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_two_e (e : RatV3) : qEq (qAdd e e) (qMul (qOfInt (2 : Int)) e) :=
  bt2n_add_self e

/-- The imaginary coordinate itself is within 256*e of one. -/
theorem bt2n_chir_g_one (G e : RatV3) (hg : qLe qZero G)
    (hlo : qLe (qSub qOne (qAdd e e)) (qMul G G))
    (hhi : qLe (qMul G G) (qAdd qOne (qMul (qOfInt (256 : Int)) e)))
    (he0 : qLe qZero e) :
    qLe (qSub qOne (qMul (qOfInt (256 : Int)) e)) G ∧
      qLe G (qAdd qOne (qMul (qOfInt (256 : Int)) e)) := by
  have hG0 : qLe qZero G := hg
  have hG1 : qLe qOne (qAdd G qOne) :=
    bt2m_qLe_congr (bt2_qAdd_zero qOne) (bt2_qAdd_comm qOne G)
      (bt2m_qLe_add_left (c := qOne) hG0)
  have hge2 : qLe (qAdd e e) (qMul (qOfInt (256 : Int)) e) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_two_e e))
      (bt2m_qLe_mul_right (a := qOfInt (2 : Int)) (b := qOfInt (256 : Int)) (c := e)
        (by decide : qLe (qOfInt (2 : Int)) (qOfInt (256 : Int))) he0)
  have hsub : qLe (qSub (qMul G G) qOne) (qMul (qOfInt (256 : Int)) e) :=
    bt2m_qLe_sub_of_add (a := qMul G G) (b := qOne) (c := qMul (qOfInt (256 : Int)) e) hhi
  constructor
  · have h1 : qLe (qSub qOne G) (qAdd e e) := bt2n_chir_one_sub_g G e hg hlo he0
    have h2 : qLe (qSub qOne G) (qMul (qOfInt (256 : Int)) e) := bt2_qLe_trans h1 hge2
    exact bt2m_qLe_sub_of_add (a := qOne) (b := qMul (qOfInt (256 : Int)) e) (c := G)
      (bt2m_qLe_congr (bt2n_sub_add_self qOne G) (bt2n_qEq_refl _)
        (bt2m_qLe_add_right (a := qSub qOne G) (b := qMul (qOfInt (256 : Int)) e) (c := G) h2))
  · by_cases h : qLt qOne G
    · have hpos : qLe qZero (qSub G qOne) :=
        bt2m_qLe_zero_sub (bt2m_qLe_of_lt h)
      have hmul : qLe (qSub G qOne) (qMul (qSub G qOne) (qAdd G qOne)) :=
        bt2m_qLe_congr (bt2_qMul_one (qSub G qOne)) (bt2n_qEq_refl _)
          (bt2m_qLe_mul_left (a := qOne) (b := qAdd G qOne) (c := qSub G qOne) hG1 hpos)
      have h3 : qLe (qSub G qOne) (qMul (qOfInt (256 : Int)) e) :=
        bt2_qLe_trans (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_g_sq_sub G) hmul) hsub
      exact bt2m_qLe_of_sub h3
    · have h1 : qLe G qOne := bt2_qLe_of_not_lt h
      have h2 : qLe qOne (qAdd qOne (qMul (qOfInt (256 : Int)) e)) :=
        bt2m_qLe_self_add (a := qOne) (d := qMul (qOfInt (256 : Int)) e)
          (bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (256 : Int))) he0)
      exact bt2_qLe_trans h1 h2

set_option linter.unusedSimpArgs false in
/-- A quarter, as a share. -/
@[reducible] def bt2n_qQ : RatV3 := ⟨1, 4, by decide⟩

theorem bt2n_qQ_half : qEq (qAdd bt2n_qQ bt2n_qQ) qHalf := by decide

theorem bt2n_qQ_four : qEq (qAdd (qAdd bt2n_qQ bt2n_qQ) (qAdd bt2n_qQ bt2n_qQ)) qOne := by decide

theorem bt2n_qQ_nonneg : qLe qZero bt2n_qQ := bt2m_qLe_of_lt (by decide : qLt qZero bt2n_qQ)

/-- In the branch 4*g >= 1 the product bound forces u <= 4e, division-free: if 4e < u
then u*(4g) > (4e)*(4g) >= 4e while u*(4g) = 4*(u*g) <= 4e. -/
theorem bt2n_le_four_e (u g e : RatV3) (hg : qLe bt2n_qQ g) (hP : qLe (qMul u g) e)
    (he0 : qLe qZero e) :
    qLe u (qAdd (qAdd e e) (qAdd e e)) := by
  have hc : qLe (qAdd (qAdd bt2n_qQ bt2n_qQ) (qAdd bt2n_qQ bt2n_qQ))
      (qAdd (qAdd g g) (qAdd g g)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 hg hg) (bt2m_v_qLe_add2 hg hg)
  have hG4 : qLe qOne (qAdd (qAdd g g) (qAdd g g)) :=
    bt2m_qLe_congr bt2n_qQ_four (bt2n_qEq_refl _) hc
  have hpos : qLt qZero (qAdd (qAdd g g) (qAdd g g)) :=
    bt2_qLt_of_lt_le bt2m_qOne_pos hG4
  have hE0 : qLe qZero (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 he0 he0) (bt2m_v_qLe_add2 he0 he0)
  refine bt2n_qLe_of_not_qLt (qAdd (qAdd e e) (qAdd e e)) u (fun hlt => ?_)
  have hlt2 : qLt (qMul (qAdd (qAdd e e) (qAdd e e)) (qAdd (qAdd g g) (qAdd g g)))
      (qMul u (qAdd (qAdd g g) (qAdd g g))) :=
    bt2_qMul_lt_mul_right_pos hlt hpos
  have hge : qLe (qAdd (qAdd e e) (qAdd e e))
      (qMul (qAdd (qAdd e e) (qAdd e e)) (qAdd (qAdd g g) (qAdd g g))) :=
    bt2m_qLe_congr (bt2_qMul_one (qAdd (qAdd e e) (qAdd e e))) (bt2n_qEq_refl _)
      (bt2m_qLe_mul_left (a := qOne) (b := qAdd (qAdd g g) (qAdd g g))
        (c := qAdd (qAdd e e) (qAdd e e)) hG4 hE0)
  have hsplit : qEq (qAdd (qMul u (qAdd g g)) (qMul u (qAdd g g)))
      (qMul u (qAdd (qAdd g g) (qAdd g g))) :=
    bt2n_qEq_symm _ _ (bt2_qMul_distrib u (qAdd g g) (qAdd g g))
  have htwo : qEq (qAdd (qMul u g) (qMul u g)) (qMul u (qAdd g g)) := bt2n_qMul_two u g
  have hle0 : qLe (qAdd (qMul u (qAdd g g)) (qMul u (qAdd g g)))
      (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_qLe_congr
      (bt2n_qEq_qAdd_congr (qAdd (qMul u g) (qMul u g)) (qMul u (qAdd g g))
        (qAdd (qMul u g) (qMul u g)) (qMul u (qAdd g g)) htwo htwo)
      (bt2n_qEq_refl _)
      (bt2m_v_qLe_add2 (bt2m_v_qLe_add2 hP hP) (bt2m_v_qLe_add2 hP hP))
  have hle : qLe (qMul u (qAdd (qAdd g g) (qAdd g g)))
      (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_qLe_congr hsplit (bt2n_qEq_refl _) hle0
  exact bt2n_qLt_irrefl (qAdd (qAdd e e) (qAdd e e))
    (bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hge hlt2) hle)

/-- Mirror image of bt2n_le_four_e. -/
theorem bt2n_le_four_e_neg (u g e : RatV3) (hg : qLe bt2n_qQ g) (hPn : qLe (qNeg e) (qMul u g))
    (he0 : qLe qZero e) :
    qLe (qNeg u) (qAdd (qAdd e e) (qAdd e e)) := by
  have hc : qLe (qAdd (qAdd bt2n_qQ bt2n_qQ) (qAdd bt2n_qQ bt2n_qQ))
      (qAdd (qAdd g g) (qAdd g g)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 hg hg) (bt2m_v_qLe_add2 hg hg)
  have hG4 : qLe qOne (qAdd (qAdd g g) (qAdd g g)) :=
    bt2m_qLe_congr bt2n_qQ_four (bt2n_qEq_refl _) hc
  have hpos : qLt qZero (qAdd (qAdd g g) (qAdd g g)) :=
    bt2_qLt_of_lt_le bt2m_qOne_pos hG4
  have hE0 : qLe qZero (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 he0 he0) (bt2m_v_qLe_add2 he0 he0)
  refine bt2n_qLe_of_not_qLt (qAdd (qAdd e e) (qAdd e e)) (qNeg u) (fun hlt => ?_)
  have hlt2 : qLt (qMul (qAdd (qAdd e e) (qAdd e e)) (qAdd (qAdd g g) (qAdd g g)))
      (qMul (qNeg u) (qAdd (qAdd g g) (qAdd g g))) :=
    bt2_qMul_lt_mul_right_pos hlt hpos
  have hge : qLe (qAdd (qAdd e e) (qAdd e e))
      (qMul (qAdd (qAdd e e) (qAdd e e)) (qAdd (qAdd g g) (qAdd g g))) :=
    bt2m_qLe_congr (bt2_qMul_one (qAdd (qAdd e e) (qAdd e e))) (bt2n_qEq_refl _)
      (bt2m_qLe_mul_left (a := qOne) (b := qAdd (qAdd g g) (qAdd g g))
        (c := qAdd (qAdd e e) (qAdd e e)) hG4 hE0)
  have hPn' : qLe (qMul (qNeg u) g) e :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2n_qMul_neg_left u g)) (bt2_qNeg_neg e)
      (bt2m_qLe_neg hPn)
  have hsplit : qEq (qAdd (qMul (qNeg u) (qAdd g g)) (qMul (qNeg u) (qAdd g g)))
      (qMul (qNeg u) (qAdd (qAdd g g) (qAdd g g))) :=
    bt2n_qEq_symm _ _ (bt2_qMul_distrib (qNeg u) (qAdd g g) (qAdd g g))
  have htwo : qEq (qAdd (qMul (qNeg u) g) (qMul (qNeg u) g))
      (qMul (qNeg u) (qAdd g g)) := bt2n_qMul_two (qNeg u) g
  have hle0 : qLe (qAdd (qMul (qNeg u) (qAdd g g)) (qMul (qNeg u) (qAdd g g)))
      (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_qLe_congr
      (bt2n_qEq_qAdd_congr (qAdd (qMul (qNeg u) g) (qMul (qNeg u) g))
        (qMul (qNeg u) (qAdd g g)) (qAdd (qMul (qNeg u) g) (qMul (qNeg u) g))
        (qMul (qNeg u) (qAdd g g)) htwo htwo)
      (bt2n_qEq_refl _)
      (bt2m_v_qLe_add2 (bt2m_v_qLe_add2 hPn' hPn') (bt2m_v_qLe_add2 hPn' hPn'))
  have hle : qLe (qMul (qNeg u) (qAdd (qAdd g g) (qAdd g g)))
      (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_qLe_congr hsplit (bt2n_qEq_refl _) hle0
  exact bt2n_qLt_irrefl (qAdd (qAdd e e) (qAdd e e))
    (bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hge hlt2) hle)

/-- The numeric branch of the dichotomy, in final form: the first coordinate is
within S of zero and the second within S of one, where S = 16384*e. -/
theorem bt2n_chir_branch (u g e : RatV3)
    (h1 : qLe (qSub (qSub (qMul u u) e) (qAdd (qMul g g) e)) (qNeg qOne))
    (h2 : qLe (qNeg qOne) (qSub (qAdd (qMul u u) e) (qSub (qMul g g) e)))
    (hP : qLe (qMul u g) e) (hPn : qLe (qNeg e) (qMul u g))
    (hg : qLe bt2n_qQ g) (he0 : qLe qZero e) (he16 : qLe (qMul (qOfInt (16 : Int)) e) qOne) :
    qLe (qNeg (qMul (qOfInt (16384 : Int)) e)) u ∧
      qLe u (qMul (qOfInt (16384 : Int)) e) ∧
      qLe (qSub qOne (qMul (qOfInt (16384 : Int)) e)) g ∧
      qLe g (qAdd qOne (qMul (qOfInt (16384 : Int)) e)) := by
  have hE0 : qLe qZero (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 he0 he0) (bt2m_v_qLe_add2 he0 he0)
  have hc1 : qEq (qAdd (qAdd e e) (qAdd e e))
      (qAdd (qMul (qOfInt (2 : Int)) e) (qMul (qOfInt (2 : Int)) e)) :=
    bt2n_qEq_qAdd_congr (qAdd e e) (qMul (qOfInt (2 : Int)) e) (qAdd e e)
      (qMul (qOfInt (2 : Int)) e) (bt2n_two_e e) (bt2n_two_e e)
  have hE4S : qLe (qAdd (qAdd e e) (qAdd e e)) (qMul (qOfInt (16384 : Int)) e) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hc1)
      (bt2n_const_sum_le 2 2 16384 e he0
        (by decide : qLe (qOfInt ((2 : Int) + 2)) (qOfInt (16384 : Int))))
  have hE48 : qLe (qAdd (qAdd e e) (qAdd e e)) (qMul (qOfInt (8 : Int)) e) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hc1)
      (bt2n_const_sum_le 2 2 8 e he0
        (by decide : qLe (qOfInt ((2 : Int) + 2)) (qOfInt (8 : Int))))
  have hE416 : qLe (qAdd (qAdd e e) (qAdd e e)) (qMul (qOfInt (16 : Int)) e) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hc1)
      (bt2n_const_sum_le 2 2 16 e he0
        (by decide : qLe (qOfInt ((2 : Int) + 2)) (qOfInt (16 : Int))))
  have hE1 : qLe (qAdd (qAdd e e) (qAdd e e)) qOne := bt2_qLe_trans hE416 he16
  have hu : qLe u (qAdd (qAdd e e) (qAdd e e)) := bt2n_le_four_e u g e hg hP he0
  have hu' : qLe (qNeg u) (qAdd (qAdd e e) (qAdd e e)) := bt2n_le_four_e_neg u g e hg hPn he0
  have hlo : qLe (qNeg (qAdd (qAdd e e) (qAdd e e))) u :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg u)
      (bt2m_qLe_neg (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_refl _) hu'))
  have hEE : qLe (qMul (qAdd (qAdd e e) (qAdd e e)) (qAdd (qAdd e e) (qAdd e e)))
      (qAdd (qAdd e e) (qAdd e e)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qMul_one (qAdd (qAdd e e) (qAdd e e)))
      (bt2m_qLe_mul_left (a := qAdd (qAdd e e) (qAdd e e)) (b := qOne)
        (c := qAdd (qAdd e e) (qAdd e e)) hE1 hE0)
  have hU4 : qLe (qMul u u) (qAdd (qAdd e e) (qAdd e e)) :=
    bt2_qLe_trans (bt2n_sq_le_sq_of_abs u (qAdd (qAdd e e) (qAdd e e)) hE0 hlo hu) hEE
  have hU16 : qLe (qMul u u) (qMul (qOfInt (8 : Int)) e) := bt2_qLe_trans hU4 hE48
  have hglow : qLe (qSub qOne (qAdd e e)) (qMul g g) :=
    bt2n_chir_sq_lower (qMul u u) (qMul g g) e (bt2n_sq_nonneg u) h1
  have hghigh : qLe (qMul g g) (qAdd qOne (qMul (qOfInt (256 : Int)) e)) :=
    bt2n_chir_g_sq u g e h2 hU16 he0
  have hg0 : qLe qZero g := bt2_qLe_trans bt2n_qQ_nonneg hg
  have hgone := bt2n_chir_g_one g e hg0 hglow hghigh he0
  have h256 : qLe (qMul (qOfInt (256 : Int)) e) (qMul (qOfInt (16384 : Int)) e) :=
    bt2m_qLe_mul_right (a := qOfInt (256 : Int)) (b := qOfInt (16384 : Int)) (c := e)
      (by decide : qLe (qOfInt (256 : Int)) (qOfInt (16384 : Int))) he0
  refine ⟨?_, bt2_qLe_trans hu hE4S, ?_, ?_⟩
  · have hu1 : qLe (qNeg (qAdd (qAdd e e) (qAdd e e))) u :=
      bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg u) (bt2m_qLe_neg hu')
    exact bt2_qLe_trans (bt2m_qLe_neg hE4S) hu1
  · exact bt2_qLe_trans (bt2n_qLe_sub_of_le qOne (qMul (qOfInt (256 : Int)) e)
      (qMul (qOfInt (16384 : Int)) e) h256) hgone.1
  · exact bt2_qLe_trans hgone.2
      (bt2m_qLe_add_left (a := qMul (qOfInt (256 : Int)) e)
        (b := qMul (qOfInt (16384 : Int)) e) (c := qOne) h256)

theorem bt2n_qLe_sub_of_add_right (a b c : RatV3) (h : qLe (qAdd a b) c) :
    qLe a (qSub c b) :=
  bt2m_qLe_congr (bt2n_pp_cancel a b) (bt2n_qEq_refl _)
    (bt2m_qLe_add_right (a := qAdd a b) (b := c) (c := qNeg b) h)

theorem bt2n_qMul_congr_left (a a' b : RatV3) (h : qEq a a') : qEq (qMul a b) (qMul a' b) :=
  bt2_qEq_trans (bt2_qMul_comm a b)
    (bt2_qEq_trans (bt2_qMul_congr_right (a := b) h) (bt2_qMul_comm b a'))

/-- Three integer coefficients collapse into one. -/
theorem bt2n_of_mul3 (m n : Int) (X : RatV3) :
    qEq (qMul (qOfInt m) (qMul (qOfInt n) X)) (qMul (qOfInt (m * n)) X) :=
  bt2_qEq_trans (bt2n_mul_assoc3 (qOfInt m) (qOfInt n) X)
    (bt2n_qMul_congr_left (qMul (qOfInt m) (qOfInt n)) (qOfInt (m * n)) X
      (bt2n_qEq_symm _ _ (bt2n_ofInt_mul m n)))

/-- An eighth, as a share. -/
@[reducible] def bt2n_qE : RatV3 := ⟨1, 8, by decide⟩

theorem bt2n_qE_pos : qLt qZero bt2n_qE := by decide
theorem bt2n_qE_lt_qQ : qLt bt2n_qE bt2n_qQ := by decide
theorem bt2n_qE_nonneg : qLe qZero bt2n_qE := bt2m_qLe_of_lt bt2n_qE_pos

/-- For every positive width there is a positive width below it and below a quarter. -/
theorem bt2n_eps_small (eps : RatV3) (heps : qLt qZero eps) :
    ∃ eps', qLt qZero eps' ∧ qLe eps' eps ∧ qLt eps' bt2n_qQ := by
  by_cases h : qLt eps bt2n_qQ
  · exact ⟨eps, heps, bt2n_qLe_refl eps, h⟩
  · exact ⟨bt2n_qE, bt2n_qE_pos, bt2_qLe_trans (bt2m_qLe_of_lt bt2n_qE_lt_qQ)
      (bt2_qLe_of_not_lt h), bt2n_qE_lt_qQ⟩

/-- A quarter is below a half minus a quarter. -/
theorem bt2n_qLe_half_sub (d : RatV3) (hd : qLe (qAdd d d) qHalf) :
    qLe bt2n_qQ (qSub qHalf d) :=
  bt2n_qLe_sub_of_add_right bt2n_qQ d qHalf
    (bt2_qLe_trans
      (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_refl _)
        (bt2m_qLe_add_left (a := d) (b := bt2n_qQ) (c := bt2n_qQ)
          (bt2n_qLe_of_double d bt2n_qQ
            (bt2_qLe_trans hd (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ bt2n_qQ_half))))))
      (bt2m_qLe_of_qEq bt2n_qQ_half))

set_option linter.unusedSimpArgs false in
theorem bt2n_centre_end (y d : RatV3) :
    qEq (qAdd (qSub y d) (qAdd d d)) (qAdd y d) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_add_swap3 (a b c : RatV3) : qEq (qAdd a (qAdd b c)) (qAdd b (qAdd a c)) := by
  simp only [qEq, qAdd, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- From z <= a - b and b <= d conclude z <= a.  Equivalently: subtracting a larger
width on the right only lowers the left side. -/
theorem bt2n_qLe_sub_swap (a b d : RatV3) (h : qLe (qSub a b) d) : qLe (qSub a d) b := by
  have h1 : qLe (qAdd (qSub a b) b) (qAdd d b) := bt2m_qLe_add_right (c := b) h
  have h2 : qLe a (qAdd d b) :=
    bt2m_qLe_congr (bt2n_sub_add_self a b) (bt2n_qEq_refl _) h1
  exact bt2m_qLe_sub_of_add h2

theorem bt2n_qQ_le_half : qLe bt2n_qQ qHalf := bt2m_qLe_of_lt (by decide : qLt bt2n_qQ qHalf)

/-- The fixed bracket locks the sign for every finer bracket of the same cut. -/
theorem bt2n_chir_sign_pos (A : Cut) (g₀ δ₀ x2 dd : RatV3)
    (hbr0l : cLe (ofRat (qSub g₀ δ₀)) A) (hbr0u : cLe A (ofRat (qAdd g₀ δ₀)))
    (hbrl : cLe (ofRat x2) A) (hbru : cLe A (ofRat (qAdd x2 dd)))
    (hg₀ : qLe qHalf g₀) (hsum : qLe (qAdd δ₀ dd) bt2n_qQ) : qLe bt2n_qQ x2 := by
  have hu0 : cLe A (ofRat (qAdd (qSub g₀ δ₀) (qAdd δ₀ δ₀))) :=
    bt2_cLe_of_cEq_right (bt2m_ofRat_congr (bt2n_qEq_symm _ _ (bt2n_centre_end g₀ δ₀))) hbr0u
  have hsh := bt2n_bracket_shift A (qSub g₀ δ₀) x2 (qAdd δ₀ δ₀) dd
    hbr0l hu0 hbrl hbru
  have s3 : qLe (qSub (qSub g₀ δ₀) x2) dd := hsh.1
  have s4 : qLe (qSub (qSub g₀ δ₀) dd) x2 := bt2n_qLe_sub_swap (qSub g₀ δ₀) x2 dd s3
  have hgd : qEq (qSub (qSub g₀ δ₀) dd) (qSub g₀ (qAdd δ₀ dd)) :=
    bt2n_qSub_sub_swap g₀ δ₀ dd
  have s8 : qLe (qSub g₀ (qAdd δ₀ dd)) x2 :=
    bt2m_qLe_congr hgd (bt2n_qEq_refl _) s4
  have hq1 : qLe (qAdd bt2n_qQ (qAdd δ₀ dd)) g₀ :=
    bt2_qLe_trans
      (bt2m_qLe_add_left (a := qAdd δ₀ dd) (b := bt2n_qQ) (c := bt2n_qQ) hsum)
      (bt2_qLe_trans (bt2m_qLe_of_qEq bt2n_qQ_half) hg₀)
  exact bt2_qLe_trans (bt2n_qLe_sub_of_add_right bt2n_qQ (qAdd δ₀ dd) g₀ hq1) s8

/-- A sixty-fourth, as a share. -/
@[reducible] def bt2n_qS64 : RatV3 := ⟨1, 64, by decide⟩

theorem bt2n_qS64_pos : qLt qZero bt2n_qS64 := by decide
theorem bt2n_qS64_lt : qLt bt2n_qS64 bt2n_qE := by decide
theorem bt2n_qS64_four : qLe (qMul (qOfInt (4 : Int)) bt2n_qS64) bt2n_qE := by decide
theorem bt2n_qS64_half_lt : qLt bt2n_qS64 qHalf := by decide

/-- The quarter of a quarter of a share is the fourth part: 4*(1/2*(1/2*d)) = d. -/
theorem bt2n_four_quarter (d : RatV3) :
    qEq (qMul (qOfInt (4 : Int)) (qMul qHalf (qMul qHalf d))) d :=
  bt2_qEq_trans (bt2n_mul_assoc3 (qOfInt (4 : Int)) qHalf (qMul qHalf d))
    (bt2_qEq_trans
      (bt2n_qMul_congr_left (qMul (qOfInt (4 : Int)) qHalf) (qOfInt (2 : Int))
        (qMul qHalf d) (by decide : qEq (qMul (qOfInt (4 : Int)) qHalf) (qOfInt (2 : Int))))
      (bt2_qEq_trans
        (bt2n_mul_assoc3 (qOfInt (2 : Int)) qHalf d)
        (bt2_qEq_trans
          (bt2n_qMul_congr_left (qMul (qOfInt (2 : Int)) qHalf) qOne d
            (by decide : qEq (qMul (qOfInt (2 : Int)) qHalf) qOne))
          (bt2_qEq_trans (bt2_qMul_comm qOne d) (bt2_qMul_one d)))))

theorem bt2n_half_le_self (e : RatV3) (he : qLe qZero e) : qLe (qMul qHalf e) e :=
  bt2m_qLe_congr (bt2n_qEq_refl _) (bt2m_v_one_mul e)
    (bt2m_qLe_mul_right (a := qHalf) (b := qOne) (c := e)
      (by decide : qLe qHalf qOne) he)

/-- A positive width with four times it below eps and itself below an eighth. -/
theorem bt2n_eps_tiny (eps : RatV3) (heps : qLt qZero eps) :
    ∃ eps', qLt qZero eps' ∧ qLe (qMul (qOfInt (4 : Int)) eps') eps ∧ qLt eps' bt2n_qE := by
  have he0 : qLe qZero eps := bt2m_qLe_of_lt heps
  by_cases h : qLt eps bt2n_qE
  · refine ⟨qMul qHalf (qMul qHalf eps), ?_, ?_, ?_⟩
    · exact bt2_qLt_zero_mul (by decide : qLt qZero qHalf)
        (bt2_qLt_zero_mul (by decide : qLt qZero qHalf) heps)
    · exact bt2m_qLe_of_qEq (bt2n_four_quarter eps)
    · exact bt2m_qLt_of_le_lt
        (bt2_qLe_trans (bt2n_half_le_self (qMul qHalf eps)
          (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt (by decide : qLt qZero qHalf)) he0)) 
          (bt2n_half_le_self eps he0)) h
  · refine ⟨bt2n_qS64, bt2n_qS64_pos, ?_, bt2n_qS64_lt⟩
    exact bt2_qLe_trans bt2n_qS64_four (bt2_qLe_of_not_lt h)

theorem bt2n_envMb_ge_M (xa Ma xb Mb dd : RatV3) (hdd : qLt dd qOne) :
    qLe (bt2n_envM xa Ma xb Mb xa Ma xb Mb dd) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) :=
  bt2n_envM_le xa Ma xb Mb xa Ma xb Mb dd hdd

theorem bt2n_cEq_zero_ofRat : cEq zero (ofRat qZero) := fun _ => Iff.rfl

theorem bt2n_cpxNeg_one_im : cEq (cpxNeg cpxOne).im (ofRat qZero) := by
  show cEq (cNeg zero) (ofRat qZero)
  exact bt2n_cEq_trans _ _ _ bt2n_cNeg_zero bt2n_cEq_zero_ofRat

theorem bt2n_envMb_ge_one (xa Ma xb Mb : RatV3) : qLe qOne (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) :=
  bt2_qLe_trans (by decide : qLe qOne (qOfInt (32 : Int)))
    (bt2m_le_sum_2 (a := qAdd (bt2n_envZ xa Ma xb Mb xa Ma xb Mb) (bt2n_envZ xa Ma xb Mb xa Ma xb Mb)) (b := qOfInt (32 : Int))
      (bt2m_v_qLe_add2 (bt2n_envZ_nonneg xa Ma xb Mb xa Ma xb Mb)
        (bt2n_envZ_nonneg xa Ma xb Mb xa Ma xb Mb)))

/-- The per-width data of the positive branch. -/
theorem bt2n_chir_data_pos (φ : ComplexV3 → ComplexV3) (hhom : IsCpxRingHom φ)
    (hfix : FixesReals φ) (hcpx : IsComplex (φ iUnit))
    (xa Ma xb Mb g₀ δ₀ : RatV3) (hxa : (φ iUnit).re.L xa) (hMa : upper (φ iUnit).re Ma)
    (hxb : (φ iUnit).im.L xb) (hMb : upper (φ iUnit).im Mb)
    (hbr0l : cLe (ofRat (qSub g₀ δ₀)) (φ iUnit).im)
    (hbr0u : cLe (φ iUnit).im (ofRat (qAdd g₀ δ₀)))
    (hg₀ : qLe qHalf g₀) (hδ₀ : qLt δ₀ bt2n_qE)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ x1 x2 S dd : RatV3, qLt qZero S ∧ qLt qZero dd ∧ qLe (qAdd S dd) eps ∧
      cLe (ofRat x1) (φ iUnit).re ∧ cLe (φ iUnit).re (ofRat (qAdd x1 dd)) ∧
      qLe (qNeg S) x1 ∧ qLe x1 S ∧
      cLe (ofRat x2) (φ iUnit).im ∧ cLe (φ iUnit).im (ofRat (qAdd x2 dd)) ∧
      qLe (qSub qOne S) x2 ∧ qLe x2 (qAdd qOne S) := by
  obtain ⟨epsP, hepsP0, h4eps, hepsPE⟩ := bt2n_eps_tiny eps heps
  have hepsP0le : qLe qZero epsP := bt2m_qLe_of_lt hepsP0
  have hepsP1 : qLt epsP qOne :=
    bt2_qLt_trans hepsPE (by decide : qLt bt2n_qE qOne)
  let Cbig : RatV3 := qMul (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb)
  have hCbig0 : qLt qZero Cbig :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (1048576 : Int)))
      (bt2n_envMb_pos xa Ma xb Mb xa Ma xb Mb)
  obtain ⟨dd, hdd0, hdd1, hddC⟩ := bt2n_small_delta_lt_one hCbig0 hepsP0
  have hdd0le : qLe qZero dd := bt2m_qLe_of_lt hdd0
  have hCbig1 : qLe qOne Cbig :=
    bt2m_qLe_congr (bt2m_v_one_mul qOne) (bt2n_qEq_refl _)
      (bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos)
        (by decide : qLe qOne (qOfInt (1048576 : Int))) (bt2m_qLe_of_lt bt2m_qOne_pos)
        (bt2n_envMb_ge_one xa Ma xb Mb))
  have hdd_le : qLe dd epsP :=
    bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qMul_one dd) (bt2_qMul_comm dd Cbig)
        (bt2m_qLe_mul_left (a := qOne) (b := Cbig) (c := dd) hCbig1 hdd0le))
      (bt2m_qLe_of_lt hddC)
  have hddPE : qLt dd bt2n_qE := bt2m_qLt_of_le_lt hdd_le hepsPE
  have hddq : qLe (qAdd dd dd) qHalf :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hddPE) (bt2m_qLe_of_lt hddPE))
      (by decide : qLe (qAdd bt2n_qE bt2n_qE) qHalf)
  let M : RatV3 := bt2n_envM xa Ma xb Mb xa Ma xb Mb dd
  obtain ⟨x1, x2, x3, x4, hM0, hddM, hx1M, hx1M', hx2M, hx2M', hx3M, hx3M', hx4M, hx4M',
    _hs2l, _hs2u, _hs4l, _hs4u, hb1l, hb1u, hb2l, hb2u, hb3l, hb3u, hb4l, hb4u⟩ :=
    bt2n_conj_mul_env (φ iUnit) (φ iUnit) hcpx hcpx xa Ma xb Mb xa Ma xb Mb dd
      hxa hMa hxb hMb hxa hMa hxb hMb hdd0
  let e : RatV3 := qMul (qOfInt (8 : Int)) (qMul M dd)
  let S : RatV3 := qMul (qOfInt (16384 : Int)) e
  have hE1 : cLe (ofRat (qSub (qMul x1 x1) e)) (cMul (φ iUnit).re (φ iUnit).re) ∧
      cLe (cMul (φ iUnit).re (φ iUnit).re) (ofRat (qAdd (qMul x1 x1) e)) :=
    cMul_near_ofRat (φ iUnit).re (φ iUnit).re hcpx.1.1 hcpx.1.1 x1 x1 dd M hb1l hb1u hb1l hb1u
      hdd0 hddM hM0 hx1M hx1M' hx1M hx1M'
  have hE2 : cLe (ofRat (qSub (qMul x2 x2) e)) (cMul (φ iUnit).im (φ iUnit).im) ∧
      cLe (cMul (φ iUnit).im (φ iUnit).im) (ofRat (qAdd (qMul x2 x2) e)) :=
    cMul_near_ofRat (φ iUnit).im (φ iUnit).im hcpx.2.1 hcpx.2.1 x2 x2 dd M hb2l hb2u hb2l hb2u
      hdd0 hddM hM0 hx2M hx2M' hx2M hx2M'
  have hE3 : cLe (ofRat (qSub (qMul x1 x2) e)) (cMul (φ iUnit).re (φ iUnit).im) ∧
      cLe (cMul (φ iUnit).re (φ iUnit).im) (ofRat (qAdd (qMul x1 x2) e)) :=
    cMul_near_ofRat (φ iUnit).re (φ iUnit).im hcpx.1.1 hcpx.2.1 x1 x2 dd M hb1l hb1u hb2l hb2u
      hdd0 hddM hM0 hx1M hx1M' hx2M hx2M'
  have hE4 : cLe (ofRat (qSub (qMul x2 x1) e)) (cMul (φ iUnit).im (φ iUnit).re) ∧
      cLe (cMul (φ iUnit).im (φ iUnit).re) (ofRat (qAdd (qMul x2 x1) e)) :=
    cMul_near_ofRat (φ iUnit).im (φ iUnit).re hcpx.2.1 hcpx.1.1 x2 x1 dd M hb2l hb2u hb1l hb1u
      hdd0 hddM hM0 hx2M hx2M' hx1M hx1M'
  have hsq := bt2n_chirality_sq φ hhom hfix
  have hid1 : cEq (cSub (cMul (φ iUnit).re (φ iUnit).re) (cMul (φ iUnit).im (φ iUnit).im))
      (ofRat (qNeg qOne)) := bt2n_cEq_trans _ _ _ hsq.1 (bt2n_cNeg_ofRat qOne)
  have hid2 : cEq (cAdd (cMul (φ iUnit).re (φ iUnit).im) (cMul (φ iUnit).im (φ iUnit).re))
      (ofRat qZero) := bt2n_cEq_trans _ _ _ hsq.2 bt2n_cpxNeg_one_im
  have hbd := bt2n_chirality_bounds (cMul (φ iUnit).re (φ iUnit).re)
    (cMul (φ iUnit).im (φ iUnit).im) (cMul (φ iUnit).re (φ iUnit).im)
    (cMul (φ iUnit).im (φ iUnit).re) x1 x2 e hE1.1 hE1.2 hE2.1 hE2.2 hE3.1 hE3.2 hE4.1 hE4.2
    hid1 hid2
  have hprod := bt2n_prod2_le (qMul x1 x2) (qMul x2 x1) e
    (bt2n_qEq_symm _ _ (bt2_qMul_comm x1 x2))
    hbd.2.2.1 hbd.2.2.2
  have hsum : qLe (qAdd δ₀ dd) bt2n_qQ :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hδ₀) (bt2m_qLe_of_lt hddPE))
      (bt2m_qLe_of_qEq (by decide : qEq (qAdd bt2n_qE bt2n_qE) bt2n_qQ))
  have hgq : qLe bt2n_qQ x2 :=
    bt2n_chir_sign_pos (φ iUnit).im g₀ δ₀ x2 dd hbr0l hbr0u hb2l hb2u hg₀ hsum
  have he0 : qLe qZero e :=
    bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (8 : Int)))
      (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt hM0) hdd0le)
  have hbound : qLe S (qMul Cbig dd) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_of_mul3 (16384 : Int) (8 : Int) (qMul M dd)))
      (bt2_qLe_trans
        (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (c := qOfInt ((16384 : Int) * 8))
          (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
            (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
          (by decide : qLe qZero (qOfInt ((16384 : Int) * 8))))
        (bt2_qLe_trans
          (bt2m_qLe_mul_right (a := qOfInt ((16384 : Int) * 8))
            (b := qOfInt (1048576 : Int)) (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
            (by decide : qLe (qOfInt ((16384 : Int) * 8)) (qOfInt (1048576 : Int)))
            (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
          (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd))))
  have hSe : qLe S epsP := bt2_qLe_trans hbound (bt2m_qLe_of_lt hddC)
  have h2eps : qLe (qAdd epsP epsP) eps :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_add_self epsP))
      (bt2_qLe_trans
        (bt2m_qLe_mul_right (a := qOfInt (2 : Int)) (b := qOfInt (4 : Int))
          (c := epsP) (by decide : qLe (qOfInt (2 : Int)) (qOfInt (4 : Int))) hepsP0le)
        h4eps)
  have hSdd : qLe (qAdd S dd) eps :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hSe hdd_le) h2eps
  have he16 : qLe (qMul (qOfInt (16 : Int)) e) qOne :=
    bt2_qLe_trans
      (bt2m_qLe_of_qEq (bt2n_of_mul3 (16 : Int) (8 : Int) (qMul M dd)))
      (bt2_qLe_trans
        (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (c := qOfInt ((16 : Int) * 8))
          (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
            (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
          (by decide : qLe qZero (qOfInt ((16 : Int) * 8))))
        (bt2_qLe_trans
          (bt2m_qLe_mul_right (a := qOfInt ((16 : Int) * 8))
            (b := qOfInt (1048576 : Int)) (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
            (by decide : qLe (qOfInt ((16 : Int) * 8)) (qOfInt (1048576 : Int)))
            (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
          (bt2_qLe_trans
            (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd))
            (bt2m_qLe_of_lt (bt2_qLt_trans hddC hepsP1)))))
  have hres := bt2n_chir_branch x1 x2 e hbd.1 hbd.2.1 hprod.1 hprod.2 hgq he0 he16
  have hS0 : qLt qZero S :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (16384 : Int)))
      (bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (8 : Int)))
        (bt2_qLt_zero_mul hM0 hdd0))
  exact ⟨x1, x2, S, dd, hS0, hdd0, hSdd, hb1l, hb1u, hres.1, hres.2.1, hb2l, hb2u,
    hres.2.2.1, hres.2.2.2⟩

set_option linter.unusedSimpArgs false in
theorem bt2n_neg_add_sub (a b : RatV3) : qEq (qNeg (qAdd a b)) (qSub (qNeg a) b) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
theorem bt2n_neg_one_add (S : RatV3) :
    qEq (qNeg (qSub qOne S)) (qAdd (qNeg qOne) S) := by
  simp only [qEq, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_neg_one_sub (S : RatV3) :
    qEq (qNeg (qAdd qOne S)) (qSub (qNeg qOne) S) := by
  simp only [qEq, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]

/-- The fixed bracket locks the sign of the negated coordinate in the negative branch. -/
theorem bt2n_chir_sign_neg (A : Cut) (g₀ δ₀ x2 dd : RatV3)
    (hbr0l : cLe (ofRat (qSub g₀ δ₀)) A) (hbr0u : cLe A (ofRat (qAdd g₀ δ₀)))
    (hbrl : cLe (ofRat x2) A) (hbru : cLe A (ofRat (qAdd x2 dd)))
    (hg₀ : qLe g₀ (qNeg qHalf)) (hδ₀ : qLt δ₀ bt2n_qE) : qLe bt2n_qQ (qNeg x2) := by
  have hu0 : cLe A (ofRat (qAdd (qSub g₀ δ₀) (qAdd δ₀ δ₀))) :=
    bt2_cLe_of_cEq_right (bt2m_ofRat_congr (bt2n_qEq_symm _ _ (bt2n_centre_end g₀ δ₀))) hbr0u
  have hsh := bt2n_bracket_shift A (qSub g₀ δ₀) x2 (qAdd δ₀ δ₀) dd hbr0l hu0 hbrl hbru
  have h1 : qLe x2 (qAdd g₀ δ₀) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_centre_end g₀ δ₀) (bt2m_qLe_of_sub hsh.2)
  have h2 : qLe (qNeg (qAdd g₀ δ₀)) (qNeg x2) := bt2m_qLe_neg h1
  have hg' : qLe qHalf (qNeg g₀) :=
    bt2m_qLe_congr (bt2_qNeg_neg qHalf) (bt2n_qEq_refl _) (bt2m_qLe_neg hg₀)
  have hδq : qLe (qAdd δ₀ δ₀) qHalf :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hδ₀) (bt2m_qLe_of_lt hδ₀))
      (by decide : qLe (qAdd bt2n_qE bt2n_qE) qHalf)
  have h3 : qLe (qSub qHalf δ₀) (qSub (qNeg g₀) δ₀) :=
    bt2m_qLe_add_right (a := qHalf) (b := qNeg g₀) (c := qNeg δ₀) hg'
  exact bt2_qLe_trans
    (bt2_qLe_trans (bt2n_qLe_half_sub δ₀ hδq) h3)
    (bt2m_qLe_congr (bt2n_neg_add_sub g₀ δ₀) (bt2n_qEq_refl _) h2)

theorem bt2n_qMul_neg_neg2 (a b : RatV3) :
    qEq (qMul (qNeg a) (qNeg b)) (qMul a b) :=
  bt2_qEq_trans (bt2n_qMul_neg_left a (qNeg b))
    (bt2_qEq_trans (bt2m_qNeg_congr (bt2n_qEq_symm _ _ (bt2_qNeg_mul a b)))
      (bt2_qNeg_neg (qMul a b)))

theorem bt2n_qSub_congr_left (a a' b : RatV3) (h : qEq a a') :
    qEq (qSub a b) (qSub a' b) :=
  bt2_qAdd_congr_left (a := a) (a' := a') (b := qNeg b) h

theorem bt2n_qSub_congr_right (a b b' : RatV3) (h : qEq b b') :
    qEq (qSub a b) (qSub a b') :=
  bt2_qAdd_congr_right (a := a) (bt2m_qNeg_congr h)

theorem bt2n_hbd_neg (x1 x2 e : RatV3) :
    qEq (qSub (qSub (qMul (qNeg x1) (qNeg x1)) e) (qAdd (qMul (qNeg x2) (qNeg x2)) e))
      (qSub (qSub (qMul x1 x1) e) (qAdd (qMul x2 x2) e)) :=
  bt2_qEq_trans
    (bt2n_qSub_congr_left (qSub (qMul (qNeg x1) (qNeg x1)) e) (qSub (qMul x1 x1) e)
      (qAdd (qMul (qNeg x2) (qNeg x2)) e)
      (bt2n_qSub_congr_left (qMul (qNeg x1) (qNeg x1)) (qMul x1 x1) e
        (bt2n_qMul_neg_neg x1)))
    (bt2n_qSub_congr_right (qSub (qMul x1 x1) e) (qAdd (qMul (qNeg x2) (qNeg x2)) e)
      (qAdd (qMul x2 x2) e)
      (bt2n_qEq_qAdd_congr (qMul (qNeg x2) (qNeg x2)) (qMul x2 x2) e e
        (bt2n_qMul_neg_neg x2) (bt2n_qEq_refl e)))

theorem bt2n_hbd2_neg (x1 x2 e : RatV3) :
    qEq (qSub (qAdd (qMul (qNeg x1) (qNeg x1)) e) (qSub (qMul (qNeg x2) (qNeg x2)) e))
      (qSub (qAdd (qMul x1 x1) e) (qSub (qMul x2 x2) e)) :=
  bt2_qEq_trans
    (bt2n_qSub_congr_left (qAdd (qMul (qNeg x1) (qNeg x1)) e) (qAdd (qMul x1 x1) e)
      (qSub (qMul (qNeg x2) (qNeg x2)) e)
      (bt2n_qEq_qAdd_congr (qMul (qNeg x1) (qNeg x1)) (qMul x1 x1) e e
        (bt2n_qMul_neg_neg x1) (bt2n_qEq_refl e)))
    (bt2n_qSub_congr_right (qAdd (qMul x1 x1) e) (qSub (qMul (qNeg x2) (qNeg x2)) e)
      (qSub (qMul x2 x2) e)
      (bt2n_qSub_congr_left (qMul (qNeg x2) (qNeg x2)) (qMul x2 x2) e
        (bt2n_qMul_neg_neg x2)))

/-- The numeric branch in the negative chirality: the first coordinate is still within
S of zero, and the second is within S of minus one. -/
theorem bt2n_chir_branch_neg (u g e : RatV3)
    (h1 : qLe (qSub (qSub (qMul u u) e) (qAdd (qMul g g) e)) (qNeg qOne))
    (h2 : qLe (qNeg qOne) (qSub (qAdd (qMul u u) e) (qSub (qMul g g) e)))
    (hP : qLe (qMul u g) e) (hPn : qLe (qNeg e) (qMul u g))
    (hg : qLe bt2n_qQ (qNeg g)) (he0 : qLe qZero e) (he16 : qLe (qMul (qOfInt (16 : Int)) e) qOne) :
    qLe (qNeg (qMul (qOfInt (16384 : Int)) e)) u ∧
      qLe u (qMul (qOfInt (16384 : Int)) e) ∧
      qLe (qSub (qNeg qOne) (qMul (qOfInt (16384 : Int)) e)) g ∧
      qLe g (qAdd (qNeg qOne) (qMul (qOfInt (16384 : Int)) e)) := by
  have h1' : qLe (qSub (qSub (qMul (qNeg u) (qNeg u)) e) (qAdd (qMul (qNeg g) (qNeg g)) e))
      (qNeg qOne) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2n_hbd_neg u g e)) (bt2n_qEq_refl _) h1
  have h2' : qLe (qNeg qOne)
      (qSub (qAdd (qMul (qNeg u) (qNeg u)) e) (qSub (qMul (qNeg g) (qNeg g)) e)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_symm _ _ (bt2n_hbd2_neg u g e)) h2
  have hP' : qLe (qMul (qNeg u) (qNeg g)) e :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2n_qMul_neg_neg2 u g)) (bt2n_qEq_refl _) hP
  have hPn' : qLe (qNeg e) (qMul (qNeg u) (qNeg g)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_symm _ _ (bt2n_qMul_neg_neg2 u g)) hPn
  have hres := bt2n_chir_branch (qNeg u) (qNeg g) e h1' h2' hP' hPn' hg he0 he16
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg u) (bt2m_qLe_neg hres.2.1)
  · exact bt2m_qLe_congr (bt2_qNeg_neg u) (bt2_qNeg_neg (qMul (qOfInt (16384 : Int)) e))
      (bt2m_qLe_neg hres.1)
  · exact bt2m_qLe_congr (bt2n_neg_one_sub (qMul (qOfInt (16384 : Int)) e)) (bt2_qNeg_neg g)
      (bt2m_qLe_neg hres.2.2.2)
  · exact bt2m_qLe_congr (bt2_qNeg_neg g)
      (bt2n_neg_one_add (qMul (qOfInt (16384 : Int)) e))
      (bt2m_qLe_neg hres.2.2.1)

theorem bt2n_chir_data_neg (φ : ComplexV3 → ComplexV3) (hhom : IsCpxRingHom φ)
    (hfix : FixesReals φ) (hcpx : IsComplex (φ iUnit))
    (xa Ma xb Mb g₀ δ₀ : RatV3) (hxa : (φ iUnit).re.L xa) (hMa : upper (φ iUnit).re Ma)
    (hxb : (φ iUnit).im.L xb) (hMb : upper (φ iUnit).im Mb)
    (hbr0l : cLe (ofRat (qSub g₀ δ₀)) (φ iUnit).im)
    (hbr0u : cLe (φ iUnit).im (ofRat (qAdd g₀ δ₀)))
    (hg₀ : qLe g₀ (qNeg qHalf)) (hδ₀ : qLt δ₀ bt2n_qE)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ x1 x2 S dd : RatV3, qLt qZero S ∧ qLt qZero dd ∧ qLe (qAdd S dd) eps ∧
      cLe (ofRat x1) (φ iUnit).re ∧ cLe (φ iUnit).re (ofRat (qAdd x1 dd)) ∧
      qLe (qNeg S) x1 ∧ qLe x1 S ∧
      cLe (ofRat x2) (φ iUnit).im ∧ cLe (φ iUnit).im (ofRat (qAdd x2 dd)) ∧
      qLe (qSub (qNeg qOne) S) x2 ∧ qLe x2 (qAdd (qNeg qOne) S) := by
  obtain ⟨epsP, hepsP0, h4eps, hepsPE⟩ := bt2n_eps_tiny eps heps
  have hepsP0le : qLe qZero epsP := bt2m_qLe_of_lt hepsP0
  have hepsP1 : qLt epsP qOne :=
    bt2_qLt_trans hepsPE (by decide : qLt bt2n_qE qOne)
  let Cbig : RatV3 := qMul (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb)
  have hCbig0 : qLt qZero Cbig :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (1048576 : Int)))
      (bt2n_envMb_pos xa Ma xb Mb xa Ma xb Mb)
  obtain ⟨dd, hdd0, hdd1, hddC⟩ := bt2n_small_delta_lt_one hCbig0 hepsP0
  have hdd0le : qLe qZero dd := bt2m_qLe_of_lt hdd0
  have hCbig1 : qLe qOne Cbig :=
    bt2m_qLe_congr (bt2m_v_one_mul qOne) (bt2n_qEq_refl _)
      (bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos)
        (by decide : qLe qOne (qOfInt (1048576 : Int))) (bt2m_qLe_of_lt bt2m_qOne_pos)
        (bt2n_envMb_ge_one xa Ma xb Mb))
  have hdd_le : qLe dd epsP :=
    bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qMul_one dd) (bt2_qMul_comm dd Cbig)
        (bt2m_qLe_mul_left (a := qOne) (b := Cbig) (c := dd) hCbig1 hdd0le))
      (bt2m_qLe_of_lt hddC)
  have hddPE : qLt dd bt2n_qE := bt2m_qLt_of_le_lt hdd_le hepsPE
  have hddq : qLe (qAdd dd dd) qHalf :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hddPE) (bt2m_qLe_of_lt hddPE))
      (by decide : qLe (qAdd bt2n_qE bt2n_qE) qHalf)
  let M : RatV3 := bt2n_envM xa Ma xb Mb xa Ma xb Mb dd
  obtain ⟨x1, x2, x3, x4, hM0, hddM, hx1M, hx1M', hx2M, hx2M', hx3M, hx3M', hx4M, hx4M',
    _hs2l, _hs2u, _hs4l, _hs4u, hb1l, hb1u, hb2l, hb2u, hb3l, hb3u, hb4l, hb4u⟩ :=
    bt2n_conj_mul_env (φ iUnit) (φ iUnit) hcpx hcpx xa Ma xb Mb xa Ma xb Mb dd
      hxa hMa hxb hMb hxa hMa hxb hMb hdd0
  let e : RatV3 := qMul (qOfInt (8 : Int)) (qMul M dd)
  let S : RatV3 := qMul (qOfInt (16384 : Int)) e
  have hE1 : cLe (ofRat (qSub (qMul x1 x1) e)) (cMul (φ iUnit).re (φ iUnit).re) ∧
      cLe (cMul (φ iUnit).re (φ iUnit).re) (ofRat (qAdd (qMul x1 x1) e)) :=
    cMul_near_ofRat (φ iUnit).re (φ iUnit).re hcpx.1.1 hcpx.1.1 x1 x1 dd M hb1l hb1u hb1l hb1u
      hdd0 hddM hM0 hx1M hx1M' hx1M hx1M'
  have hE2 : cLe (ofRat (qSub (qMul x2 x2) e)) (cMul (φ iUnit).im (φ iUnit).im) ∧
      cLe (cMul (φ iUnit).im (φ iUnit).im) (ofRat (qAdd (qMul x2 x2) e)) :=
    cMul_near_ofRat (φ iUnit).im (φ iUnit).im hcpx.2.1 hcpx.2.1 x2 x2 dd M hb2l hb2u hb2l hb2u
      hdd0 hddM hM0 hx2M hx2M' hx2M hx2M'
  have hE3 : cLe (ofRat (qSub (qMul x1 x2) e)) (cMul (φ iUnit).re (φ iUnit).im) ∧
      cLe (cMul (φ iUnit).re (φ iUnit).im) (ofRat (qAdd (qMul x1 x2) e)) :=
    cMul_near_ofRat (φ iUnit).re (φ iUnit).im hcpx.1.1 hcpx.2.1 x1 x2 dd M hb1l hb1u hb2l hb2u
      hdd0 hddM hM0 hx1M hx1M' hx2M hx2M'
  have hE4 : cLe (ofRat (qSub (qMul x2 x1) e)) (cMul (φ iUnit).im (φ iUnit).re) ∧
      cLe (cMul (φ iUnit).im (φ iUnit).re) (ofRat (qAdd (qMul x2 x1) e)) :=
    cMul_near_ofRat (φ iUnit).im (φ iUnit).re hcpx.2.1 hcpx.1.1 x2 x1 dd M hb2l hb2u hb1l hb1u
      hdd0 hddM hM0 hx2M hx2M' hx1M hx1M'
  have hsq := bt2n_chirality_sq φ hhom hfix
  have hid1 : cEq (cSub (cMul (φ iUnit).re (φ iUnit).re) (cMul (φ iUnit).im (φ iUnit).im))
      (ofRat (qNeg qOne)) := bt2n_cEq_trans _ _ _ hsq.1 (bt2n_cNeg_ofRat qOne)
  have hid2 : cEq (cAdd (cMul (φ iUnit).re (φ iUnit).im) (cMul (φ iUnit).im (φ iUnit).re))
      (ofRat qZero) := bt2n_cEq_trans _ _ _ hsq.2 bt2n_cpxNeg_one_im
  have hbd := bt2n_chirality_bounds (cMul (φ iUnit).re (φ iUnit).re)
    (cMul (φ iUnit).im (φ iUnit).im) (cMul (φ iUnit).re (φ iUnit).im)
    (cMul (φ iUnit).im (φ iUnit).re) x1 x2 e hE1.1 hE1.2 hE2.1 hE2.2 hE3.1 hE3.2 hE4.1 hE4.2
    hid1 hid2
  have hprod := bt2n_prod2_le (qMul x1 x2) (qMul x2 x1) e
    (bt2n_qEq_symm _ _ (bt2_qMul_comm x1 x2))
    hbd.2.2.1 hbd.2.2.2
  have hgq : qLe bt2n_qQ (qNeg x2) :=
    bt2n_chir_sign_neg (φ iUnit).im g₀ δ₀ x2 dd hbr0l hbr0u hb2l hb2u hg₀ hδ₀
  have he0 : qLe qZero e :=
    bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (8 : Int)))
      (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt hM0) hdd0le)
  have hbound : qLe S (qMul Cbig dd) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_of_mul3 (16384 : Int) (8 : Int) (qMul M dd)))
      (bt2_qLe_trans
        (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (c := qOfInt ((16384 : Int) * 8))
          (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
            (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
          (by decide : qLe qZero (qOfInt ((16384 : Int) * 8))))
        (bt2_qLe_trans
          (bt2m_qLe_mul_right (a := qOfInt ((16384 : Int) * 8))
            (b := qOfInt (1048576 : Int)) (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
            (by decide : qLe (qOfInt ((16384 : Int) * 8)) (qOfInt (1048576 : Int)))
            (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
          (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd))))
  have hSe : qLe S epsP := bt2_qLe_trans hbound (bt2m_qLe_of_lt hddC)
  have h2eps : qLe (qAdd epsP epsP) eps :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_add_self epsP))
      (bt2_qLe_trans
        (bt2m_qLe_mul_right (a := qOfInt (2 : Int)) (b := qOfInt (4 : Int))
          (c := epsP) (by decide : qLe (qOfInt (2 : Int)) (qOfInt (4 : Int))) hepsP0le)
        h4eps)
  have hSdd : qLe (qAdd S dd) eps :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hSe hdd_le) h2eps
  have he16 : qLe (qMul (qOfInt (16 : Int)) e) qOne :=
    bt2_qLe_trans
      (bt2m_qLe_of_qEq (bt2n_of_mul3 (16 : Int) (8 : Int) (qMul M dd)))
      (bt2_qLe_trans
        (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (c := qOfInt ((16 : Int) * 8))
          (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
            (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
          (by decide : qLe qZero (qOfInt ((16 : Int) * 8))))
        (bt2_qLe_trans
          (bt2m_qLe_mul_right (a := qOfInt ((16 : Int) * 8))
            (b := qOfInt (1048576 : Int)) (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
            (by decide : qLe (qOfInt ((16 : Int) * 8)) (qOfInt (1048576 : Int)))
            (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
          (bt2_qLe_trans
            (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd))
            (bt2m_qLe_of_lt (bt2_qLt_trans hddC hepsP1)))))
  have hres := bt2n_chir_branch_neg x1 x2 e hbd.1 hbd.2.1 hprod.1 hprod.2 hgq he0 he16
  have hS0 : qLt qZero S :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (16384 : Int)))
      (bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (8 : Int)))
        (bt2_qLt_zero_mul hM0 hdd0))
  exact ⟨x1, x2, S, dd, hS0, hdd0, hSdd, hb1l, hb1u, hres.1, hres.2.1, hb2l, hb2u,
    hres.2.2.1, hres.2.2.2⟩

theorem bt2n_zero_add (e : RatV3) : qEq e (qAdd qZero e) :=
  bt2_qEq_trans (bt2n_qEq_symm _ _ (bt2_qAdd_zero e)) (bt2_qAdd_comm e qZero)

theorem bt2n_neg_eq_zero_sub (e : RatV3) : qEq (qNeg e) (qSub qZero e) :=
  bt2n_zero_add (qNeg e)

theorem bt2n_qSub_self_le (a d : RatV3) (hd : qLe qZero d) : qLe (qSub a d) a :=
  bt2m_qLe_sub_of_add (a := a) (b := d) (c := a) (bt2m_le_sum_2 (a := d) (b := a) hd)

/-- The branch of the dichotomy is locked at a width that depends only on the a-priori
bounds of the two components, never on eps. -/
theorem bt2n_chir_data_raw (φ : ComplexV3 → ComplexV3) (hhom : IsCpxRingHom φ)
    (hfix : FixesReals φ) (hcpx : IsComplex (φ iUnit))
    (xa Ma xb Mb : RatV3) (hxa : (φ iUnit).re.L xa) (hMa : upper (φ iUnit).re Ma)
    (hxb : (φ iUnit).im.L xb) (hMb : upper (φ iUnit).im Mb)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ x1 x2 S dd : RatV3, qLt qZero S ∧ qLt qZero dd ∧ qLt dd bt2n_qE ∧
      qLe (qAdd S dd) eps ∧
      cLe (ofRat x1) (φ iUnit).re ∧ cLe (φ iUnit).re (ofRat (qAdd x1 dd)) ∧
      qLe (qNeg S) x1 ∧ qLe x1 S ∧
      cLe (ofRat x2) (φ iUnit).im ∧ cLe (φ iUnit).im (ofRat (qAdd x2 dd)) ∧
      ((qLe (qSub qOne S) x2 ∧ qLe x2 (qAdd qOne S)) ∨
        (qLe (qSub (qNeg qOne) S) x2 ∧ qLe x2 (qAdd (qNeg qOne) S))) := by
  obtain ⟨epsP, hepsP0, h4eps, hepsPE⟩ := bt2n_eps_tiny eps heps
  have hepsP0le : qLe qZero epsP := bt2m_qLe_of_lt hepsP0
  have hepsP1 : qLt epsP qOne :=
    bt2_qLt_trans hepsPE (by decide : qLt bt2n_qE qOne)
  let Cbig : RatV3 := qMul (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb)
  have hCbig0 : qLt qZero Cbig :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (1048576 : Int)))
      (bt2n_envMb_pos xa Ma xb Mb xa Ma xb Mb)
  obtain ⟨dd, hdd0, hdd1, hddC⟩ := bt2n_small_delta_lt_one hCbig0 hepsP0
  have hdd0le : qLe qZero dd := bt2m_qLe_of_lt hdd0
  have hCbig1 : qLe qOne Cbig :=
    bt2m_qLe_congr (bt2m_v_one_mul qOne) (bt2n_qEq_refl _)
      (bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos)
        (by decide : qLe qOne (qOfInt (1048576 : Int))) (bt2m_qLe_of_lt bt2m_qOne_pos)
        (bt2n_envMb_ge_one xa Ma xb Mb))
  have hdd_le : qLe dd epsP :=
    bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qMul_one dd) (bt2_qMul_comm dd Cbig)
        (bt2m_qLe_mul_left (a := qOne) (b := Cbig) (c := dd) hCbig1 hdd0le))
      (bt2m_qLe_of_lt hddC)
  have hddPE : qLt dd bt2n_qE := bt2m_qLt_of_le_lt hdd_le hepsPE
  have hddq : qLe (qAdd dd dd) qHalf :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hddPE) (bt2m_qLe_of_lt hddPE))
      (by decide : qLe (qAdd bt2n_qE bt2n_qE) qHalf)
  let M : RatV3 := bt2n_envM xa Ma xb Mb xa Ma xb Mb dd
  obtain ⟨x1, x2, x3, x4, hM0, hddM, hx1M, hx1M', hx2M, hx2M', hx3M, hx3M', hx4M, hx4M',
    _hs2l, _hs2u, _hs4l, _hs4u, hb1l, hb1u, hb2l, hb2u, hb3l, hb3u, hb4l, hb4u⟩ :=
    bt2n_conj_mul_env (φ iUnit) (φ iUnit) hcpx hcpx xa Ma xb Mb xa Ma xb Mb dd
      hxa hMa hxb hMb hxa hMa hxb hMb hdd0
  let e : RatV3 := qMul (qOfInt (8 : Int)) (qMul M dd)
  let S : RatV3 := qMul (qOfInt (16384 : Int)) e
  have hE1 : cLe (ofRat (qSub (qMul x1 x1) e)) (cMul (φ iUnit).re (φ iUnit).re) ∧
      cLe (cMul (φ iUnit).re (φ iUnit).re) (ofRat (qAdd (qMul x1 x1) e)) :=
    cMul_near_ofRat (φ iUnit).re (φ iUnit).re hcpx.1.1 hcpx.1.1 x1 x1 dd M hb1l hb1u hb1l hb1u
      hdd0 hddM hM0 hx1M hx1M' hx1M hx1M'
  have hE2 : cLe (ofRat (qSub (qMul x2 x2) e)) (cMul (φ iUnit).im (φ iUnit).im) ∧
      cLe (cMul (φ iUnit).im (φ iUnit).im) (ofRat (qAdd (qMul x2 x2) e)) :=
    cMul_near_ofRat (φ iUnit).im (φ iUnit).im hcpx.2.1 hcpx.2.1 x2 x2 dd M hb2l hb2u hb2l hb2u
      hdd0 hddM hM0 hx2M hx2M' hx2M hx2M'
  have hE3 : cLe (ofRat (qSub (qMul x1 x2) e)) (cMul (φ iUnit).re (φ iUnit).im) ∧
      cLe (cMul (φ iUnit).re (φ iUnit).im) (ofRat (qAdd (qMul x1 x2) e)) :=
    cMul_near_ofRat (φ iUnit).re (φ iUnit).im hcpx.1.1 hcpx.2.1 x1 x2 dd M hb1l hb1u hb2l hb2u
      hdd0 hddM hM0 hx1M hx1M' hx2M hx2M'
  have hE4 : cLe (ofRat (qSub (qMul x2 x1) e)) (cMul (φ iUnit).im (φ iUnit).re) ∧
      cLe (cMul (φ iUnit).im (φ iUnit).re) (ofRat (qAdd (qMul x2 x1) e)) :=
    cMul_near_ofRat (φ iUnit).im (φ iUnit).re hcpx.2.1 hcpx.1.1 x2 x1 dd M hb2l hb2u hb1l hb1u
      hdd0 hddM hM0 hx2M hx2M' hx1M hx1M'
  have hsq := bt2n_chirality_sq φ hhom hfix
  have hid1 : cEq (cSub (cMul (φ iUnit).re (φ iUnit).re) (cMul (φ iUnit).im (φ iUnit).im))
      (ofRat (qNeg qOne)) := bt2n_cEq_trans _ _ _ hsq.1 (bt2n_cNeg_ofRat qOne)
  have hid2 : cEq (cAdd (cMul (φ iUnit).re (φ iUnit).im) (cMul (φ iUnit).im (φ iUnit).re))
      (ofRat qZero) := bt2n_cEq_trans _ _ _ hsq.2 bt2n_cpxNeg_one_im
  have hbd := bt2n_chirality_bounds (cMul (φ iUnit).re (φ iUnit).re)
    (cMul (φ iUnit).im (φ iUnit).im) (cMul (φ iUnit).re (φ iUnit).im)
    (cMul (φ iUnit).im (φ iUnit).re) x1 x2 e hE1.1 hE1.2 hE2.1 hE2.2 hE3.1 hE3.2 hE4.1 hE4.2
    hid1 hid2
  have hprod := bt2n_prod2_le (qMul x1 x2) (qMul x2 x1) e
    (bt2n_qEq_symm _ _ (bt2_qMul_comm x1 x2))
    hbd.2.2.1 hbd.2.2.2
  have heS : qLe e (qMul Cbig dd) :=
    bt2_qLe_trans
      (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
        (c := qOfInt (8 : Int))
        (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
          (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
        (by decide : qLe qZero (qOfInt (8 : Int))))
      (bt2_qLe_trans
        (bt2m_qLe_mul_right (a := qOfInt (8 : Int)) (b := qOfInt (1048576 : Int))
          (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (by decide : qLe (qOfInt (8 : Int)) (qOfInt (1048576 : Int)))
          (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
        (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int))
          (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)))
  have hEh : qLt e bt2n_qE := bt2m_qLt_of_le_lt heS (bt2_qLt_trans hddC hepsPE)
  have he0 : qLe qZero e :=
    bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (8 : Int)))
      (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt hM0) hdd0le)
  have hbound : qLe S (qMul Cbig dd) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_of_mul3 (16384 : Int) (8 : Int) (qMul M dd)))
      (bt2_qLe_trans
        (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (c := qOfInt ((16384 : Int) * 8))
          (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
            (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
          (by decide : qLe qZero (qOfInt ((16384 : Int) * 8))))
        (bt2_qLe_trans
          (bt2m_qLe_mul_right (a := qOfInt ((16384 : Int) * 8))
            (b := qOfInt (1048576 : Int)) (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
            (by decide : qLe (qOfInt ((16384 : Int) * 8)) (qOfInt (1048576 : Int)))
            (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
          (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd))))
  have hSe : qLe S epsP := bt2_qLe_trans hbound (bt2m_qLe_of_lt hddC)
  have h2eps : qLe (qAdd epsP epsP) eps :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_add_self epsP))
      (bt2_qLe_trans
        (bt2m_qLe_mul_right (a := qOfInt (2 : Int)) (b := qOfInt (4 : Int))
          (c := epsP) (by decide : qLe (qOfInt (2 : Int)) (qOfInt (4 : Int))) hepsP0le)
        h4eps)
  have hSdd : qLe (qAdd S dd) eps :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hSe hdd_le) h2eps
  have he16 : qLe (qMul (qOfInt (16 : Int)) e) qOne :=
    bt2_qLe_trans
      (bt2m_qLe_of_qEq (bt2n_of_mul3 (16 : Int) (8 : Int) (qMul M dd)))
      (bt2_qLe_trans
        (bt2m_qLe_mul_left (a := qMul M dd) (b := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
          (c := qOfInt ((16 : Int) * 8))
          (bt2m_qLe_mul_right (a := M) (b := bt2n_envMb xa Ma xb Mb xa Ma xb Mb) (c := dd)
            (bt2n_envMb_ge_M xa Ma xb Mb dd hdd1) hdd0le)
          (by decide : qLe qZero (qOfInt ((16 : Int) * 8))))
        (bt2_qLe_trans
          (bt2m_qLe_mul_right (a := qOfInt ((16 : Int) * 8))
            (b := qOfInt (1048576 : Int)) (c := qMul (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd)
            (by decide : qLe (qOfInt ((16 : Int) * 8)) (qOfInt (1048576 : Int)))
            (bt2m_qLe_mul_nonneg (bt2n_envMb_nonneg xa Ma xb Mb xa Ma xb Mb) hdd0le))
          (bt2_qLe_trans
            (bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (1048576 : Int)) (bt2n_envMb xa Ma xb Mb xa Ma xb Mb) dd))
            (bt2m_qLe_of_lt (bt2_qLt_trans hddC hepsP1)))))
  have hlow := bt2n_chir_sq_lower (qMul x1 x1) (qMul x2 x2) e (bt2n_sq_nonneg x1) hbd.1
  have h2e4 : qLe (qAdd e e) (qMul qHalf qHalf) :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hEh) (bt2m_qLe_of_lt hEh))
      (by decide : qLe (qAdd bt2n_qE bt2n_qE) (qMul qHalf qHalf))
  have hq4 : qLe (qMul qHalf qHalf) (qSub qOne (qAdd e e)) :=
    bt2n_qLe_sub_of_add_right (qMul qHalf qHalf) (qAdd e e) qOne
      (bt2_qLe_trans
        (bt2m_v_qLe_add2 (bt2n_qLe_refl (qMul qHalf qHalf)) h2e4)
        (by decide : qLe (qAdd (qMul qHalf qHalf) (qMul qHalf qHalf)) qOne))
  have hS0 : qLt qZero S :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (16384 : Int)))
      (bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (8 : Int)))
        (bt2_qLt_zero_mul hM0 hdd0))
  rcases bt2n_half_split x2 (bt2_qLe_trans hq4 hlow) with hpos | hneg
  · have hgq : qLe bt2n_qQ x2 :=
      bt2_qLe_trans (by decide : qLe bt2n_qQ qHalf) hpos
    have hres := bt2n_chir_branch x1 x2 e hbd.1 hbd.2.1 hprod.1 hprod.2 hgq he0 he16
    exact ⟨x1, x2, S, dd, hS0, hdd0, hddPE, hSdd, hb1l, hb1u, hres.1, hres.2.1, hb2l, hb2u,
      Or.inl ⟨hres.2.2.1, hres.2.2.2⟩⟩
  · have hgq : qLe bt2n_qQ (qNeg x2) :=
      bt2_qLe_trans (by decide : qLe bt2n_qQ qHalf) (bt2n_neg_half_le x2 hneg)
    have hres := bt2n_chir_branch_neg x1 x2 e hbd.1 hbd.2.1 hprod.1 hprod.2 hgq he0 he16
    exact ⟨x1, x2, S, dd, hS0, hdd0, hddPE, hSdd, hb1l, hb1u, hres.1, hres.2.1, hb2l, hb2u,
      Or.inr ⟨hres.2.2.1, hres.2.2.2⟩⟩

/-- The chirality of the image of the imaginary unit: one of the two roots. -/
theorem bt2n_chir_disjunction (φ : ComplexV3 → ComplexV3) (hhom : IsCpxRingHom φ)
    (hfix : FixesReals φ) (hcpx : IsComplex (φ iUnit)) :
    cpxEq (φ iUnit) iUnit ∨ cpxEq (φ iUnit) (cpxNeg iUnit) := by
  have hxnm : no_max (φ iUnit).re := hcpx.1.1.2.2.2.2
  have hynm : no_max (φ iUnit).im := hcpx.2.1.2.2.2.2
  obtain ⟨xa, hxa⟩ := hcpx.1.1.2.1
  obtain ⟨Ma, hMa⟩ := hcpx.1.1.2.2.1
  obtain ⟨xb, hxb⟩ := hcpx.2.1.2.1
  obtain ⟨Mb, hMb⟩ := hcpx.2.1.2.2.1
  have hx0 : cEq (φ iUnit).re zero := by
    refine bt2n_cEq_of_bracket_near hxnm bt2n_no_max_zero ?_
    intro eps heps
    obtain ⟨x1, x2, S, dd, hS0, hdd0, _hddE, hSdd, hbxl, hbxu, hx1l, hx1u, _hbyl, _hbyu, _⟩ :=
      bt2n_chir_data_raw φ hhom hfix hcpx xa Ma xb Mb hxa hMa hxb hMb eps heps
    have hddle : qLe qZero dd := bt2m_qLe_of_lt hdd0
    have hSle : qLe S eps :=
      bt2_qLe_trans (bt2m_le_sum_1 (a := S) (b := dd) hddle) hSdd
    refine ⟨qZero, ?_, ?_, ?_, ?_⟩
    · have h1 : qLe (qNeg eps) (qNeg S) := bt2m_qLe_neg hSle
      have h2 : qLe (qNeg eps) x1 := bt2_qLe_trans h1 hx1l
      exact T_BT_2_2_cLe_trans _ _ _
        (T_BT_2_2_ofRat_le _ _ (bt2m_qLe_congr (bt2n_neg_eq_zero_sub eps) (bt2n_qEq_refl _) h2))
        hbxl
    · have h4 : qLe (qAdd x1 dd) eps :=
        bt2_qLe_trans (bt2m_qLe_add_right (a := x1) (b := S) (c := dd) hx1u) hSdd
      exact T_BT_2_2_cLe_trans _ _ _
        hbxu (T_BT_2_2_ofRat_le _ _
          (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_zero_add eps) h4))
    · exact T_BT_2_2_ofRat_le _ _ (bt2n_qSub_self_le qZero eps (bt2m_qLe_of_lt heps))
    · exact T_BT_2_2_ofRat_le _ _
        (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_zero_add eps) (bt2m_qLe_of_lt heps))
  obtain ⟨x1₀, g₀, S₀, δ₀, _hS₀, hδ₀0, hδ₀E, _hSδ₀, _hb1₀, _hb2₀, _hx1l₀, _hx1u₀,
    hbyl₀, hbyu₀, hbr₀⟩ :=
    bt2n_chir_data_raw φ hhom hfix hcpx xa Ma xb Mb hxa hMa hxb hMb bt2n_qE bt2n_qE_pos
  have hδ₀le : qLe qZero δ₀ := bt2m_qLe_of_lt hδ₀0
  have hbr0l : cLe (ofRat (qSub g₀ δ₀)) (φ iUnit).im :=
    T_BT_2_2_cLe_trans _ _ _
      (T_BT_2_2_ofRat_le _ _ (bt2n_qSub_self_le g₀ δ₀ hδ₀le)) hbyl₀
  have hbr0u : cLe (φ iUnit).im (ofRat (qAdd g₀ δ₀)) := hbyu₀
  have hS₀le : qLe S₀ bt2n_qE :=
    bt2_qLe_trans (bt2m_le_sum_1 (a := S₀) (b := δ₀) hδ₀le) _hSδ₀
  have hhalf_le : qLe qHalf (qSub qOne S₀) :=
    bt2n_qLe_sub_of_add_right qHalf S₀ qOne
      (bt2_qLe_trans
        (bt2m_v_qLe_add2 (bt2n_qLe_refl qHalf)
          (bt2_qLe_trans hS₀le (by decide : qLe bt2n_qE qHalf)))
        (by decide : qLe (qAdd qHalf qHalf) qOne))
  have hneg_le : qLe (qAdd (qNeg qOne) S₀) (qNeg qHalf) :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 (bt2n_qLe_refl (qNeg qOne))
        (bt2_qLe_trans hS₀le (by decide : qLe bt2n_qE qHalf)))
      (by decide : qLe (qAdd (qNeg qOne) qHalf) (qNeg qHalf))
  rcases hbr₀ with ⟨hhi, _⟩ | ⟨_, hlo⟩
  · have hhi' : qLe qHalf g₀ := bt2_qLe_trans hhalf_le hhi
    refine Or.inl ⟨hx0, ?_⟩
    refine bt2n_cEq_of_bracket_near hynm (bt2n_no_max_ofRat qOne) ?_
    intro eps heps
    obtain ⟨x1, x2, S, dd, hS0, hdd0, hSdd, hbxl, hbxu, hx1l, hx1u, hbyl, hbyu,
      ⟨h2l, h2u⟩⟩ :=
      bt2n_chir_data_pos φ hhom hfix hcpx xa Ma xb Mb g₀ δ₀ hxa hMa hxb hMb hbr0l hbr0u
        hhi' hδ₀E eps heps
    have hddle : qLe qZero dd := bt2m_qLe_of_lt hdd0
    have hSle : qLe S eps :=
      bt2_qLe_trans (bt2m_le_sum_1 (a := S) (b := dd) hddle) hSdd
    refine ⟨qOne, ?_, ?_, ?_, ?_⟩
    · have h1 : qLe (qSub qOne eps) (qSub qOne S) := bt2n_qLe_sub_of_le qOne S eps hSle
      exact T_BT_2_2_cLe_trans _ _ _ (T_BT_2_2_ofRat_le _ _ (bt2_qLe_trans h1 h2l)) hbyl
    · have h4 : qLe (qAdd x2 dd) (qAdd qOne eps) :=
        bt2_qLe_trans
          (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qAdd_assoc qOne S dd)
            (bt2m_qLe_add_right (a := x2) (b := qAdd qOne S) (c := dd) h2u))
          (bt2m_qLe_add_left (a := qAdd S dd) (b := eps) (c := qOne) hSdd)
      exact T_BT_2_2_cLe_trans _ _ _ hbyu (T_BT_2_2_ofRat_le _ _ h4)
    · exact T_BT_2_2_ofRat_le _ _ (bt2n_qSub_self_le qOne eps (bt2m_qLe_of_lt heps))
    · exact T_BT_2_2_ofRat_le _ _
        (bt2m_le_sum_1 (a := qOne) (b := eps) (bt2m_qLe_of_lt heps))
  · have hlo' : qLe g₀ (qNeg qHalf) := bt2_qLe_trans hlo hneg_le
    refine Or.inr ⟨?_, ?_⟩
    · exact bt2n_cEq_trans _ _ _ hx0 (bt2n_cEq_symm _ _ bt2n_cNeg_zero)
    refine bt2n_cEq_trans _ _ _ ?_ (bt2n_cEq_symm _ _ (bt2n_cNeg_ofRat qOne))
    refine bt2n_cEq_of_bracket_near hynm (bt2n_no_max_ofRat (qNeg qOne)) ?_
    intro eps heps
    obtain ⟨x1, x2, S, dd, hS0, hdd0, hSdd, hbxl, hbxu, hx1l, hx1u, hbyl, hbyu,
      ⟨h2l, h2u⟩⟩ :=
      bt2n_chir_data_neg φ hhom hfix hcpx xa Ma xb Mb g₀ δ₀ hxa hMa hxb hMb hbr0l hbr0u
        hlo' hδ₀E eps heps
    have hddle : qLe qZero dd := bt2m_qLe_of_lt hdd0
    have hSle : qLe S eps :=
      bt2_qLe_trans (bt2m_le_sum_1 (a := S) (b := dd) hddle) hSdd
    refine ⟨qNeg qOne, ?_, ?_, ?_, ?_⟩
    · have h1 : qLe (qSub (qNeg qOne) eps) (qSub (qNeg qOne) S) :=
        bt2n_qLe_sub_of_le (qNeg qOne) S eps hSle
      exact T_BT_2_2_cLe_trans _ _ _ (T_BT_2_2_ofRat_le _ _ (bt2_qLe_trans h1 h2l)) hbyl
    · have h4 : qLe (qAdd x2 dd) (qAdd (qNeg qOne) eps) :=
        bt2_qLe_trans
          (bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qAdd_assoc (qNeg qOne) S dd)
            (bt2m_qLe_add_right (a := x2) (b := qAdd (qNeg qOne) S) (c := dd) h2u))
          (bt2m_qLe_add_left (a := qAdd S dd) (b := eps) (c := qNeg qOne) hSdd)
      exact T_BT_2_2_cLe_trans _ _ _ hbyu (T_BT_2_2_ofRat_le _ _ h4)
    · exact T_BT_2_2_ofRat_le _ _ (bt2n_qSub_self_le (qNeg qOne) eps (bt2m_qLe_of_lt heps))
    · exact T_BT_2_2_ofRat_le _ _
        (bt2m_le_sum_1 (a := qNeg qOne) (b := eps) (bt2m_qLe_of_lt heps))

/-- (iii) the chirality dichotomy: a unital ring self-map of the located complex
numbers that fixes the real line sends the imaginary unit to a square root of minus one,
and that root is one of the two chiralities. -/
theorem T_BT_2_3_chirality : T_BT_2_3_chirality_stmt := by
  intro φ hhom hfix hcpx
  have hsq : cpxEq (cpxMul (φ iUnit) (φ iUnit)) (cpxNeg cpxOne) :=
    bt2n_chirality_sq φ hhom hfix
  have hdichotomy : cpxEq (cpxMul (φ iUnit) (φ iUnit)) (cpxNeg cpxOne) ∧
      (cpxEq (φ iUnit) iUnit ∨ cpxEq (φ iUnit) (cpxNeg iUnit)) :=
    ⟨hsq, bt2n_chir_disjunction φ hhom hfix hcpx⟩
  exact hdichotomy

end Qubiticks
