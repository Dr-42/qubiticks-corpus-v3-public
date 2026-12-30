import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-! Era 0 - Strata 0 (Bitic) - T.BT.3 - the Pauli span of the Hermitian pair algebra.

Every Hermitian 4x4 matrix over the Gaussian rationals is a real combination of the
sixteen pair operators P mu nu (block T.BT.3.3).  The proof is constructive: the
sixteen coefficients are read off block by block from the entries of the matrix, the
four blocks being the four ways the two row bits of a position can agree or differ
from its two column bits.  On each block the sixteen-term sum collapses to four
terms, because the other twelve pair operators vanish at that position, and the
resulting 2x2 systems are inverted with the exact half. -/

namespace Qubiticks

/-! ### The coefficient map and the share-line vocabulary -/

def rp (A : Mat4) (i j : Fin 4) : RatV3 := (A i j).1
def ip (A : Mat4) (i j : Fin 4) : RatV3 := (A i j).2
def av (x y : RatV3) : RatV3 := qMul qHalf (qAdd x y)
def dv (x y : RatV3) : RatV3 := qMul qHalf (qSub x y)
def nn (x : RatV3) : RatV3 := qNeg x

/-- The sixteen real Pauli coefficients of a Hermitian 4x4 matrix: the blockwise
inverse of the pair expansion.  The two row bits of a position decide whether the
coefficient carries the sigma0/sigma3 pair of the first factor or the sigma1/sigma2
pair, and the two column bits do the same for the second factor, so the sixteen
coefficients split into four independent 2x2 systems. -/
def sc (A : Mat4) : Fin 4 → Fin 4 → RatV3 := fun mu nu =>
  match mu.val, nu.val with
  | 0, 0 => av (av (rp A 0 0) (rp A 1 1)) (av (rp A 2 2) (rp A 3 3))
  | 0, 1 => av (rp A 0 1) (rp A 2 3)
  | 0, 2 => av (nn (ip A 0 1)) (nn (ip A 2 3))
  | 0, 3 => av (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3))
  | 1, 0 => av (rp A 0 2) (rp A 1 3)
  | 1, 1 => av (rp A 0 3) (rp A 1 2)
  | 1, 2 => dv (ip A 1 2) (ip A 0 3)
  | 1, 3 => dv (rp A 0 2) (rp A 1 3)
  | 2, 0 => av (nn (ip A 0 2)) (nn (ip A 1 3))
  | 2, 1 => dv (nn (ip A 1 2)) (ip A 0 3)
  | 2, 2 => dv (rp A 1 2) (rp A 0 3)
  | 2, 3 => dv (nn (ip A 0 2)) (nn (ip A 1 3))
  | 3, 0 => dv (av (rp A 0 0) (rp A 1 1)) (av (rp A 2 2) (rp A 3 3))
  | 3, 1 => dv (rp A 0 1) (rp A 2 3)
  | 3, 2 => dv (nn (ip A 0 1)) (nn (ip A 2 3))
  | 3, 3 => dv (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3))
  | _, _ => qZero

/-! ### The share-level toolkit -/


theorem qDen_ne_zero_local (a : RatV3) : (a.den : Int) ≠ 0 := by
  have hp : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  exact Int.ne_of_gt hp

set_option linter.unusedSimpArgs false in
/-- Negation passes through the right factor of a product. -/
theorem sp_mul_neg (a b : RatV3) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  simp only [qMul, qNeg, qEq, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one,
    Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.add_assoc, Int.add_comm, Int.add_left_comm] <;> try omega

set_option linter.unusedSimpArgs false in
/-- (x + y) + (x - y) = x + x. -/
theorem sp_sum_sub (x y : RatV3) : qEq (qAdd (qAdd x y) (qSub x y)) (qAdd x x) := by
  simp only [qSub, qAdd, qNeg, qEq, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one,
    Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega

set_option linter.unusedSimpArgs false in
/-- The difference with the arguments swapped is the negation. -/
theorem sp_sub_neg (x y : RatV3) : qEq (qSub x y) (qNeg (qSub y x)) := by
  simp only [qSub, qAdd, qNeg, qEq, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one,
    Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega

/-- Halving commutes with swapping the arguments. -/
theorem sp_av_comm (x y : RatV3) : qEq (av x y) (av y x) :=
  bt3_qMul_congr2 (bt2n_qEq_refl qHalf) (bt2_qAdd_comm x y)

/-- The average of two shares plus the half difference is the first share. -/
theorem sp_half_add (x y : RatV3) : qEq (qAdd (av x y) (dv x y)) x :=
  bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib qHalf (qAdd x y) (qSub x y)))
    (bt2_qEq_trans (bt3_qMul_congr2 (bt2n_qEq_refl qHalf) (sp_sum_sub x y)) (bt2m_qq_half x))

/-- The average plus the (swapped) half difference is the second share. -/
theorem sp_half_add_swap (x y : RatV3) : qEq (qAdd (av x y) (dv y x)) y :=
  bt2_qEq_trans (bt2_qAdd_congr_left (sp_av_comm x y)) (sp_half_add y x)

/-- The negation of the half difference is the half difference with the arguments swapped. -/
theorem sp_neg_dv (x y : RatV3) : qEq (qNeg (dv y x)) (dv x y) :=
  bt2_qEq_trans (bt2_qEq_symm (sp_mul_neg qHalf (qSub y x)))
    (bt3_qMul_congr2 (bt2n_qEq_refl qHalf) (bt2_qEq_symm (sp_sub_neg x y)))

/-- The average minus the half difference is the second share. -/
theorem sp_half_sub (x y : RatV3) : qEq (qAdd (av x y) (qNeg (dv x y))) y :=
  bt2_qEq_trans (bt3_qAdd_congr2 (bt2n_qEq_refl (av x y)) (sp_neg_dv y x)) (sp_half_add_swap x y)

/-- The average minus the (swapped) half difference is the first share. -/
theorem sp_half_sub_x (x y : RatV3) : qEq (qAdd (av x y) (qNeg (dv y x))) x :=
  bt2_qEq_trans (bt3_qAdd_congr2 (bt2n_qEq_refl (av x y)) (sp_neg_dv x y)) (sp_half_add x y)

/-- (-y - x)/2 is the negation of the average of x and y. -/
theorem sp_neg_av (y x : RatV3) : qEq (dv (nn y) x) (qNeg (av y x)) :=
  bt2_qEq_trans (bt2_qEq_symm (bt3_qMul_congr2 (bt2n_qEq_refl qHalf) (bt2m_qNeg_add y x)))
    (sp_mul_neg qHalf (qAdd y x))

/-- (y - x)/2 + (-y - x)/2 = -x. -/
theorem sp_dv_nn_add (y x : RatV3) : qEq (qAdd (dv y x) (dv (nn y) x)) (qNeg x) :=
  bt2_qEq_trans (bt3_qAdd_congr2 (bt2_qEq_symm (sp_neg_dv y x)) (sp_neg_av y x))
    (bt2_qEq_trans (bt2_qEq_symm (bt2m_qNeg_add (dv x y) (av y x)))
      (bt2m_qNeg_congr (bt2_qEq_trans (bt2_qAdd_comm (dv x y) (av y x))
        (bt2_qEq_trans (bt3_qAdd_congr2 (bt2_qEq_symm (sp_av_comm x y)) (bt2n_qEq_refl (dv x y)))
          (sp_half_add x y)))))

/-- (y - x)/2 - (-y - x)/2 = y. -/
theorem sp_dv_nn_sub (y x : RatV3) : qEq (qAdd (dv y x) (qNeg (dv (nn y) x))) y :=
  bt2_qEq_trans (bt3_qAdd_congr2 (bt2n_qEq_refl (dv y x))
      (bt2_qEq_trans (bt2m_qNeg_congr (sp_neg_av y x)) (bt2_qNeg_neg (av y x))))
    (bt2_qEq_trans (bt2_qAdd_comm (dv y x) (av y x))
      (bt2_qEq_trans (bt3_qAdd_congr2 (bt2_qEq_symm (sp_av_comm x y)) (bt2n_qEq_refl (dv y x)))
        (sp_half_add_swap x y)))

/-- A share equal to its own negation is zero. -/
theorem sp_imag_self_zero (x : RatV3) (h : qEq x (qNeg x)) : qEq x qZero := by
  have h2 : x.num * (x.den : Int) = (-x.num) * (x.den : Int) := h
  have e : (-x.num) * (x.den : Int) = -(x.num * (x.den : Int)) := Int.neg_mul _ _
  have h2' : x.num * (x.den : Int) = -(x.num * (x.den : Int)) := by rw [← e]; exact h2
  have h3 : x.num * (x.den : Int) = 0 := by omega
  have hn : x.num = 0 := by
    rcases Int.mul_eq_zero.mp h3 with h0 | h0
    · exact h0
    · exact absurd h0 (qDen_ne_zero_local x)
  show x.num * (qZero.den : Int) = qZero.num * (x.den : Int)
  simp [hn, qZero]

theorem sp_herm_real (A : Mat4) (hA : IsHerm4 A) (i j : Fin 4) : qEq (rp A i j) (rp A j i) :=
  (hA i j).1

theorem sp_herm_imag (A : Mat4) (hA : IsHerm4 A) (i j : Fin 4) :
    qEq (ip A i j) (qNeg (ip A j i)) := (hA i j).2

theorem sp_herm_imag_neg (A : Mat4) (hA : IsHerm4 A) (i j : Fin 4) :
    qEq (qNeg (ip A i j)) (ip A j i) :=
  bt2_qEq_trans (bt2m_qNeg_congr (sp_herm_imag A hA i j)) (bt2_qNeg_neg (ip A j i))

theorem sp_herm_imag_self (A : Mat4) (hA : IsHerm4 A) (i : Fin 4) : qEq (ip A i i) qZero :=
  sp_imag_self_zero (ip A i i) (sp_herm_imag A hA i i)
/-! ### The pair operators, entry by entry -/

theorem Pv_0_0_0_0 : P 0 0 0 0 = gOne := by decide

theorem Pv_0_0_0_1 : P 0 0 0 1 = gZero := by decide

theorem Pv_0_0_0_2 : P 0 0 0 2 = gZero := by decide

theorem Pv_0_0_0_3 : P 0 0 0 3 = gZero := by decide

theorem Pv_0_0_1_0 : P 0 0 1 0 = gZero := by decide

theorem Pv_0_0_1_1 : P 0 0 1 1 = gOne := by decide

theorem Pv_0_0_1_2 : P 0 0 1 2 = gZero := by decide

theorem Pv_0_0_1_3 : P 0 0 1 3 = gZero := by decide

theorem Pv_0_0_2_0 : P 0 0 2 0 = gZero := by decide

theorem Pv_0_0_2_1 : P 0 0 2 1 = gZero := by decide

theorem Pv_0_0_2_2 : P 0 0 2 2 = gOne := by decide

theorem Pv_0_0_2_3 : P 0 0 2 3 = gZero := by decide

theorem Pv_0_0_3_0 : P 0 0 3 0 = gZero := by decide

theorem Pv_0_0_3_1 : P 0 0 3 1 = gZero := by decide

theorem Pv_0_0_3_2 : P 0 0 3 2 = gZero := by decide

theorem Pv_0_0_3_3 : P 0 0 3 3 = gOne := by decide

theorem Pv_0_1_0_0 : P 0 1 0 0 = gZero := by decide

theorem Pv_0_1_0_1 : P 0 1 0 1 = gOne := by decide

theorem Pv_0_1_0_2 : P 0 1 0 2 = gZero := by decide

theorem Pv_0_1_0_3 : P 0 1 0 3 = gZero := by decide

theorem Pv_0_1_1_0 : P 0 1 1 0 = gOne := by decide

theorem Pv_0_1_1_1 : P 0 1 1 1 = gZero := by decide

theorem Pv_0_1_1_2 : P 0 1 1 2 = gZero := by decide

theorem Pv_0_1_1_3 : P 0 1 1 3 = gZero := by decide

theorem Pv_0_1_2_0 : P 0 1 2 0 = gZero := by decide

theorem Pv_0_1_2_1 : P 0 1 2 1 = gZero := by decide

theorem Pv_0_1_2_2 : P 0 1 2 2 = gZero := by decide

theorem Pv_0_1_2_3 : P 0 1 2 3 = gOne := by decide

theorem Pv_0_1_3_0 : P 0 1 3 0 = gZero := by decide

theorem Pv_0_1_3_1 : P 0 1 3 1 = gZero := by decide

theorem Pv_0_1_3_2 : P 0 1 3 2 = gOne := by decide

theorem Pv_0_1_3_3 : P 0 1 3 3 = gZero := by decide

theorem Pv_0_2_0_0 : P 0 2 0 0 = gZero := by decide

theorem Pv_0_2_0_1 : P 0 2 0 1 = (gNeg gI) := by decide

theorem Pv_0_2_0_2 : P 0 2 0 2 = gZero := by decide

theorem Pv_0_2_0_3 : P 0 2 0 3 = gZero := by decide

theorem Pv_0_2_1_0 : P 0 2 1 0 = gI := by decide

theorem Pv_0_2_1_1 : P 0 2 1 1 = gZero := by decide

theorem Pv_0_2_1_2 : P 0 2 1 2 = gZero := by decide

theorem Pv_0_2_1_3 : P 0 2 1 3 = gZero := by decide

theorem Pv_0_2_2_0 : P 0 2 2 0 = gZero := by decide

theorem Pv_0_2_2_1 : P 0 2 2 1 = gZero := by decide

theorem Pv_0_2_2_2 : P 0 2 2 2 = gZero := by decide

theorem Pv_0_2_2_3 : P 0 2 2 3 = (gNeg gI) := by decide

theorem Pv_0_2_3_0 : P 0 2 3 0 = gZero := by decide

theorem Pv_0_2_3_1 : P 0 2 3 1 = gZero := by decide

theorem Pv_0_2_3_2 : P 0 2 3 2 = gI := by decide

theorem Pv_0_2_3_3 : P 0 2 3 3 = gZero := by decide

theorem Pv_0_3_0_0 : P 0 3 0 0 = gOne := by decide

theorem Pv_0_3_0_1 : P 0 3 0 1 = gZero := by decide

theorem Pv_0_3_0_2 : P 0 3 0 2 = gZero := by decide

theorem Pv_0_3_0_3 : P 0 3 0 3 = gZero := by decide

theorem Pv_0_3_1_0 : P 0 3 1 0 = gZero := by decide

theorem Pv_0_3_1_1 : P 0 3 1 1 = (gNeg gOne) := by decide

theorem Pv_0_3_1_2 : P 0 3 1 2 = gZero := by decide

theorem Pv_0_3_1_3 : P 0 3 1 3 = gZero := by decide

theorem Pv_0_3_2_0 : P 0 3 2 0 = gZero := by decide

theorem Pv_0_3_2_1 : P 0 3 2 1 = gZero := by decide

theorem Pv_0_3_2_2 : P 0 3 2 2 = gOne := by decide

theorem Pv_0_3_2_3 : P 0 3 2 3 = gZero := by decide

theorem Pv_0_3_3_0 : P 0 3 3 0 = gZero := by decide

theorem Pv_0_3_3_1 : P 0 3 3 1 = gZero := by decide

theorem Pv_0_3_3_2 : P 0 3 3 2 = gZero := by decide

theorem Pv_0_3_3_3 : P 0 3 3 3 = (gNeg gOne) := by decide

theorem Pv_1_0_0_0 : P 1 0 0 0 = gZero := by decide

theorem Pv_1_0_0_1 : P 1 0 0 1 = gZero := by decide

theorem Pv_1_0_0_2 : P 1 0 0 2 = gOne := by decide

theorem Pv_1_0_0_3 : P 1 0 0 3 = gZero := by decide

theorem Pv_1_0_1_0 : P 1 0 1 0 = gZero := by decide

theorem Pv_1_0_1_1 : P 1 0 1 1 = gZero := by decide

theorem Pv_1_0_1_2 : P 1 0 1 2 = gZero := by decide

theorem Pv_1_0_1_3 : P 1 0 1 3 = gOne := by decide

theorem Pv_1_0_2_0 : P 1 0 2 0 = gOne := by decide

theorem Pv_1_0_2_1 : P 1 0 2 1 = gZero := by decide

theorem Pv_1_0_2_2 : P 1 0 2 2 = gZero := by decide

theorem Pv_1_0_2_3 : P 1 0 2 3 = gZero := by decide

theorem Pv_1_0_3_0 : P 1 0 3 0 = gZero := by decide

theorem Pv_1_0_3_1 : P 1 0 3 1 = gOne := by decide

theorem Pv_1_0_3_2 : P 1 0 3 2 = gZero := by decide

theorem Pv_1_0_3_3 : P 1 0 3 3 = gZero := by decide

theorem Pv_1_1_0_0 : P 1 1 0 0 = gZero := by decide

theorem Pv_1_1_0_1 : P 1 1 0 1 = gZero := by decide

theorem Pv_1_1_0_2 : P 1 1 0 2 = gZero := by decide

theorem Pv_1_1_0_3 : P 1 1 0 3 = gOne := by decide

theorem Pv_1_1_1_0 : P 1 1 1 0 = gZero := by decide

theorem Pv_1_1_1_1 : P 1 1 1 1 = gZero := by decide

theorem Pv_1_1_1_2 : P 1 1 1 2 = gOne := by decide

theorem Pv_1_1_1_3 : P 1 1 1 3 = gZero := by decide

theorem Pv_1_1_2_0 : P 1 1 2 0 = gZero := by decide

theorem Pv_1_1_2_1 : P 1 1 2 1 = gOne := by decide

theorem Pv_1_1_2_2 : P 1 1 2 2 = gZero := by decide

theorem Pv_1_1_2_3 : P 1 1 2 3 = gZero := by decide

theorem Pv_1_1_3_0 : P 1 1 3 0 = gOne := by decide

theorem Pv_1_1_3_1 : P 1 1 3 1 = gZero := by decide

theorem Pv_1_1_3_2 : P 1 1 3 2 = gZero := by decide

theorem Pv_1_1_3_3 : P 1 1 3 3 = gZero := by decide

theorem Pv_1_2_0_0 : P 1 2 0 0 = gZero := by decide

theorem Pv_1_2_0_1 : P 1 2 0 1 = gZero := by decide

theorem Pv_1_2_0_2 : P 1 2 0 2 = gZero := by decide

theorem Pv_1_2_0_3 : P 1 2 0 3 = (gNeg gI) := by decide

theorem Pv_1_2_1_0 : P 1 2 1 0 = gZero := by decide

theorem Pv_1_2_1_1 : P 1 2 1 1 = gZero := by decide

theorem Pv_1_2_1_2 : P 1 2 1 2 = gI := by decide

theorem Pv_1_2_1_3 : P 1 2 1 3 = gZero := by decide

theorem Pv_1_2_2_0 : P 1 2 2 0 = gZero := by decide

theorem Pv_1_2_2_1 : P 1 2 2 1 = (gNeg gI) := by decide

theorem Pv_1_2_2_2 : P 1 2 2 2 = gZero := by decide

theorem Pv_1_2_2_3 : P 1 2 2 3 = gZero := by decide

theorem Pv_1_2_3_0 : P 1 2 3 0 = gI := by decide

theorem Pv_1_2_3_1 : P 1 2 3 1 = gZero := by decide

theorem Pv_1_2_3_2 : P 1 2 3 2 = gZero := by decide

theorem Pv_1_2_3_3 : P 1 2 3 3 = gZero := by decide

theorem Pv_1_3_0_0 : P 1 3 0 0 = gZero := by decide

theorem Pv_1_3_0_1 : P 1 3 0 1 = gZero := by decide

theorem Pv_1_3_0_2 : P 1 3 0 2 = gOne := by decide

theorem Pv_1_3_0_3 : P 1 3 0 3 = gZero := by decide

theorem Pv_1_3_1_0 : P 1 3 1 0 = gZero := by decide

theorem Pv_1_3_1_1 : P 1 3 1 1 = gZero := by decide

theorem Pv_1_3_1_2 : P 1 3 1 2 = gZero := by decide

theorem Pv_1_3_1_3 : P 1 3 1 3 = (gNeg gOne) := by decide

theorem Pv_1_3_2_0 : P 1 3 2 0 = gOne := by decide

theorem Pv_1_3_2_1 : P 1 3 2 1 = gZero := by decide

theorem Pv_1_3_2_2 : P 1 3 2 2 = gZero := by decide

theorem Pv_1_3_2_3 : P 1 3 2 3 = gZero := by decide

theorem Pv_1_3_3_0 : P 1 3 3 0 = gZero := by decide

theorem Pv_1_3_3_1 : P 1 3 3 1 = (gNeg gOne) := by decide

theorem Pv_1_3_3_2 : P 1 3 3 2 = gZero := by decide

theorem Pv_1_3_3_3 : P 1 3 3 3 = gZero := by decide

theorem Pv_2_0_0_0 : P 2 0 0 0 = gZero := by decide

theorem Pv_2_0_0_1 : P 2 0 0 1 = gZero := by decide

theorem Pv_2_0_0_2 : P 2 0 0 2 = (gNeg gI) := by decide

theorem Pv_2_0_0_3 : P 2 0 0 3 = gZero := by decide

theorem Pv_2_0_1_0 : P 2 0 1 0 = gZero := by decide

theorem Pv_2_0_1_1 : P 2 0 1 1 = gZero := by decide

theorem Pv_2_0_1_2 : P 2 0 1 2 = gZero := by decide

theorem Pv_2_0_1_3 : P 2 0 1 3 = (gNeg gI) := by decide

theorem Pv_2_0_2_0 : P 2 0 2 0 = gI := by decide

theorem Pv_2_0_2_1 : P 2 0 2 1 = gZero := by decide

theorem Pv_2_0_2_2 : P 2 0 2 2 = gZero := by decide

theorem Pv_2_0_2_3 : P 2 0 2 3 = gZero := by decide

theorem Pv_2_0_3_0 : P 2 0 3 0 = gZero := by decide

theorem Pv_2_0_3_1 : P 2 0 3 1 = gI := by decide

theorem Pv_2_0_3_2 : P 2 0 3 2 = gZero := by decide

theorem Pv_2_0_3_3 : P 2 0 3 3 = gZero := by decide

theorem Pv_2_1_0_0 : P 2 1 0 0 = gZero := by decide

theorem Pv_2_1_0_1 : P 2 1 0 1 = gZero := by decide

theorem Pv_2_1_0_2 : P 2 1 0 2 = gZero := by decide

theorem Pv_2_1_0_3 : P 2 1 0 3 = (gNeg gI) := by decide

theorem Pv_2_1_1_0 : P 2 1 1 0 = gZero := by decide

theorem Pv_2_1_1_1 : P 2 1 1 1 = gZero := by decide

theorem Pv_2_1_1_2 : P 2 1 1 2 = (gNeg gI) := by decide

theorem Pv_2_1_1_3 : P 2 1 1 3 = gZero := by decide

theorem Pv_2_1_2_0 : P 2 1 2 0 = gZero := by decide

theorem Pv_2_1_2_1 : P 2 1 2 1 = gI := by decide

theorem Pv_2_1_2_2 : P 2 1 2 2 = gZero := by decide

theorem Pv_2_1_2_3 : P 2 1 2 3 = gZero := by decide

theorem Pv_2_1_3_0 : P 2 1 3 0 = gI := by decide

theorem Pv_2_1_3_1 : P 2 1 3 1 = gZero := by decide

theorem Pv_2_1_3_2 : P 2 1 3 2 = gZero := by decide

theorem Pv_2_1_3_3 : P 2 1 3 3 = gZero := by decide

theorem Pv_2_2_0_0 : P 2 2 0 0 = gZero := by decide

theorem Pv_2_2_0_1 : P 2 2 0 1 = gZero := by decide

theorem Pv_2_2_0_2 : P 2 2 0 2 = gZero := by decide

theorem Pv_2_2_0_3 : P 2 2 0 3 = (gNeg gOne) := by decide

theorem Pv_2_2_1_0 : P 2 2 1 0 = gZero := by decide

theorem Pv_2_2_1_1 : P 2 2 1 1 = gZero := by decide

theorem Pv_2_2_1_2 : P 2 2 1 2 = gOne := by decide

theorem Pv_2_2_1_3 : P 2 2 1 3 = gZero := by decide

theorem Pv_2_2_2_0 : P 2 2 2 0 = gZero := by decide

theorem Pv_2_2_2_1 : P 2 2 2 1 = gOne := by decide

theorem Pv_2_2_2_2 : P 2 2 2 2 = gZero := by decide

theorem Pv_2_2_2_3 : P 2 2 2 3 = gZero := by decide

theorem Pv_2_2_3_0 : P 2 2 3 0 = (gNeg gOne) := by decide

theorem Pv_2_2_3_1 : P 2 2 3 1 = gZero := by decide

theorem Pv_2_2_3_2 : P 2 2 3 2 = gZero := by decide

theorem Pv_2_2_3_3 : P 2 2 3 3 = gZero := by decide

theorem Pv_2_3_0_0 : P 2 3 0 0 = gZero := by decide

theorem Pv_2_3_0_1 : P 2 3 0 1 = gZero := by decide

theorem Pv_2_3_0_2 : P 2 3 0 2 = (gNeg gI) := by decide

theorem Pv_2_3_0_3 : P 2 3 0 3 = gZero := by decide

theorem Pv_2_3_1_0 : P 2 3 1 0 = gZero := by decide

theorem Pv_2_3_1_1 : P 2 3 1 1 = gZero := by decide

theorem Pv_2_3_1_2 : P 2 3 1 2 = gZero := by decide

theorem Pv_2_3_1_3 : P 2 3 1 3 = gI := by decide

theorem Pv_2_3_2_0 : P 2 3 2 0 = gI := by decide

theorem Pv_2_3_2_1 : P 2 3 2 1 = gZero := by decide

theorem Pv_2_3_2_2 : P 2 3 2 2 = gZero := by decide

theorem Pv_2_3_2_3 : P 2 3 2 3 = gZero := by decide

theorem Pv_2_3_3_0 : P 2 3 3 0 = gZero := by decide

theorem Pv_2_3_3_1 : P 2 3 3 1 = (gNeg gI) := by decide

theorem Pv_2_3_3_2 : P 2 3 3 2 = gZero := by decide

theorem Pv_2_3_3_3 : P 2 3 3 3 = gZero := by decide

theorem Pv_3_0_0_0 : P 3 0 0 0 = gOne := by decide

theorem Pv_3_0_0_1 : P 3 0 0 1 = gZero := by decide

theorem Pv_3_0_0_2 : P 3 0 0 2 = gZero := by decide

theorem Pv_3_0_0_3 : P 3 0 0 3 = gZero := by decide

theorem Pv_3_0_1_0 : P 3 0 1 0 = gZero := by decide

theorem Pv_3_0_1_1 : P 3 0 1 1 = gOne := by decide

theorem Pv_3_0_1_2 : P 3 0 1 2 = gZero := by decide

theorem Pv_3_0_1_3 : P 3 0 1 3 = gZero := by decide

theorem Pv_3_0_2_0 : P 3 0 2 0 = gZero := by decide

theorem Pv_3_0_2_1 : P 3 0 2 1 = gZero := by decide

theorem Pv_3_0_2_2 : P 3 0 2 2 = (gNeg gOne) := by decide

theorem Pv_3_0_2_3 : P 3 0 2 3 = gZero := by decide

theorem Pv_3_0_3_0 : P 3 0 3 0 = gZero := by decide

theorem Pv_3_0_3_1 : P 3 0 3 1 = gZero := by decide

theorem Pv_3_0_3_2 : P 3 0 3 2 = gZero := by decide

theorem Pv_3_0_3_3 : P 3 0 3 3 = (gNeg gOne) := by decide

theorem Pv_3_1_0_0 : P 3 1 0 0 = gZero := by decide

theorem Pv_3_1_0_1 : P 3 1 0 1 = gOne := by decide

theorem Pv_3_1_0_2 : P 3 1 0 2 = gZero := by decide

theorem Pv_3_1_0_3 : P 3 1 0 3 = gZero := by decide

theorem Pv_3_1_1_0 : P 3 1 1 0 = gOne := by decide

theorem Pv_3_1_1_1 : P 3 1 1 1 = gZero := by decide

theorem Pv_3_1_1_2 : P 3 1 1 2 = gZero := by decide

theorem Pv_3_1_1_3 : P 3 1 1 3 = gZero := by decide

theorem Pv_3_1_2_0 : P 3 1 2 0 = gZero := by decide

theorem Pv_3_1_2_1 : P 3 1 2 1 = gZero := by decide

theorem Pv_3_1_2_2 : P 3 1 2 2 = gZero := by decide

theorem Pv_3_1_2_3 : P 3 1 2 3 = (gNeg gOne) := by decide

theorem Pv_3_1_3_0 : P 3 1 3 0 = gZero := by decide

theorem Pv_3_1_3_1 : P 3 1 3 1 = gZero := by decide

theorem Pv_3_1_3_2 : P 3 1 3 2 = (gNeg gOne) := by decide

theorem Pv_3_1_3_3 : P 3 1 3 3 = gZero := by decide

theorem Pv_3_2_0_0 : P 3 2 0 0 = gZero := by decide

theorem Pv_3_2_0_1 : P 3 2 0 1 = (gNeg gI) := by decide

theorem Pv_3_2_0_2 : P 3 2 0 2 = gZero := by decide

theorem Pv_3_2_0_3 : P 3 2 0 3 = gZero := by decide

theorem Pv_3_2_1_0 : P 3 2 1 0 = gI := by decide

theorem Pv_3_2_1_1 : P 3 2 1 1 = gZero := by decide

theorem Pv_3_2_1_2 : P 3 2 1 2 = gZero := by decide

theorem Pv_3_2_1_3 : P 3 2 1 3 = gZero := by decide

theorem Pv_3_2_2_0 : P 3 2 2 0 = gZero := by decide

theorem Pv_3_2_2_1 : P 3 2 2 1 = gZero := by decide

theorem Pv_3_2_2_2 : P 3 2 2 2 = gZero := by decide

theorem Pv_3_2_2_3 : P 3 2 2 3 = gI := by decide

theorem Pv_3_2_3_0 : P 3 2 3 0 = gZero := by decide

theorem Pv_3_2_3_1 : P 3 2 3 1 = gZero := by decide

theorem Pv_3_2_3_2 : P 3 2 3 2 = (gNeg gI) := by decide

theorem Pv_3_2_3_3 : P 3 2 3 3 = gZero := by decide

theorem Pv_3_3_0_0 : P 3 3 0 0 = gOne := by decide

theorem Pv_3_3_0_1 : P 3 3 0 1 = gZero := by decide

theorem Pv_3_3_0_2 : P 3 3 0 2 = gZero := by decide

theorem Pv_3_3_0_3 : P 3 3 0 3 = gZero := by decide

theorem Pv_3_3_1_0 : P 3 3 1 0 = gZero := by decide

theorem Pv_3_3_1_1 : P 3 3 1 1 = (gNeg gOne) := by decide

theorem Pv_3_3_1_2 : P 3 3 1 2 = gZero := by decide

theorem Pv_3_3_1_3 : P 3 3 1 3 = gZero := by decide

theorem Pv_3_3_2_0 : P 3 3 2 0 = gZero := by decide

theorem Pv_3_3_2_1 : P 3 3 2 1 = gZero := by decide

theorem Pv_3_3_2_2 : P 3 3 2 2 = (gNeg gOne) := by decide

theorem Pv_3_3_2_3 : P 3 3 2 3 = gZero := by decide

theorem Pv_3_3_3_0 : P 3 3 3 0 = gZero := by decide

theorem Pv_3_3_3_1 : P 3 3 3 1 = gZero := by decide

theorem Pv_3_3_3_2 : P 3 3 3 2 = gZero := by decide

theorem Pv_3_3_3_3 : P 3 3 3 3 = gOne := by decide

set_option linter.unusedSimpArgs false in
theorem pComb_nested (c : Fin 4 → Fin 4 → RatV3) (i j : Fin 4) :
    gEq (pComb c i j) (gAdd (gMul (gOfRat (c 0 0)) (P 0 0 i j)) (gAdd (gMul (gOfRat (c 0 1)) (P 0 1 i j)) (gAdd (gMul (gOfRat (c 0 2)) (P 0 2 i j)) (gAdd (gMul (gOfRat (c 0 3)) (P 0 3 i j)) (gAdd (gMul (gOfRat (c 1 0)) (P 1 0 i j)) (gAdd (gMul (gOfRat (c 1 1)) (P 1 1 i j)) (gAdd (gMul (gOfRat (c 1 2)) (P 1 2 i j)) (gAdd (gMul (gOfRat (c 1 3)) (P 1 3 i j)) (gAdd (gMul (gOfRat (c 2 0)) (P 2 0 i j)) (gAdd (gMul (gOfRat (c 2 1)) (P 2 1 i j)) (gAdd (gMul (gOfRat (c 2 2)) (P 2 2 i j)) (gAdd (gMul (gOfRat (c 2 3)) (P 2 3 i j)) (gAdd (gMul (gOfRat (c 3 0)) (P 3 0 i j)) (gAdd (gMul (gOfRat (c 3 1)) (P 3 1 i j)) (gAdd (gMul (gOfRat (c 3 2)) (P 3 2 i j)) (gAdd (gMul (gOfRat (c 3 3)) (P 3 3 i j)) (gZero))))))))))))))))) := by
  simp only [pComb, mSum, bt3_finRange4, List.foldr, List.map, List.cons, List.nil, List.append,
    List.nil_append, List.cons_append] <;>
  exact bt3_gEq_refl _

theorem fold16A (x00 : GaussianRat) (x01 : GaussianRat) (x02 : GaussianRat) (x03 : GaussianRat) (x10 : GaussianRat) (x11 : GaussianRat) (x12 : GaussianRat) (x13 : GaussianRat) (x20 : GaussianRat) (x21 : GaussianRat) (x22 : GaussianRat) (x23 : GaussianRat) (x30 : GaussianRat) (x31 : GaussianRat) (x32 : GaussianRat) (x33 : GaussianRat) (h01 : gEq x01 gZero) (h02 : gEq x02 gZero) (h10 : gEq x10 gZero) (h11 : gEq x11 gZero) (h12 : gEq x12 gZero) (h13 : gEq x13 gZero) (h20 : gEq x20 gZero) (h21 : gEq x21 gZero) (h22 : gEq x22 gZero) (h23 : gEq x23 gZero) (h31 : gEq x31 gZero) (h32 : gEq x32 gZero) :
    gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x00) (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero))))) := by
  have s15 : gEq (gAdd (x33) (gZero)) (gAdd (x33) (gZero)) := bt3_gAdd_congr (bt3_gEq_refl x33) (bt3_gEq_refl gZero)
  have s14 : gEq (gAdd (x32) (gAdd (x33) (gZero))) (gAdd (x33) (gZero)) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x32) (s15)) (bt3_gEq_trans (bt3_gAdd_congr (h32) (bt3_gEq_refl (gAdd (x33) (gZero)))) (bt3_gAdd_zero_l (gAdd (x33) (gZero))))
  have s13 : gEq (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))) (gAdd (x33) (gZero)) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x31) (s14)) (bt3_gEq_trans (bt3_gAdd_congr (h31) (bt3_gEq_refl (gAdd (x33) (gZero)))) (bt3_gAdd_zero_l (gAdd (x33) (gZero))))
  have s12 : gEq (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gAdd_congr (bt3_gEq_refl x30) (s13)
  have s11 : gEq (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x23) (s12)) (bt3_gEq_trans (bt3_gAdd_congr (h23) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s10 : gEq (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x22) (s11)) (bt3_gEq_trans (bt3_gAdd_congr (h22) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s9 : gEq (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x21) (s10)) (bt3_gEq_trans (bt3_gAdd_congr (h21) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s8 : gEq (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x20) (s9)) (bt3_gEq_trans (bt3_gAdd_congr (h20) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s7 : gEq (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x13) (s8)) (bt3_gEq_trans (bt3_gAdd_congr (h13) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s6 : gEq (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x12) (s7)) (bt3_gEq_trans (bt3_gAdd_congr (h12) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s5 : gEq (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x11) (s6)) (bt3_gEq_trans (bt3_gAdd_congr (h11) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s4 : gEq (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))) (gAdd (x30) (gAdd (x33) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x10) (s5)) (bt3_gEq_trans (bt3_gAdd_congr (h10) (bt3_gEq_refl (gAdd (x30) (gAdd (x33) (gZero))))) (bt3_gAdd_zero_l (gAdd (x30) (gAdd (x33) (gZero)))))
  have s3 : gEq (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))) (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero)))) := bt3_gAdd_congr (bt3_gEq_refl x03) (s4)
  have s2 : gEq (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))) (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero)))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x02) (s3)) (bt3_gEq_trans (bt3_gAdd_congr (h02) (bt3_gEq_refl (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero)))))) (bt3_gAdd_zero_l (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero))))))
  have s1 : gEq (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))))) (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero)))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x01) (s2)) (bt3_gEq_trans (bt3_gAdd_congr (h01) (bt3_gEq_refl (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero)))))) (bt3_gAdd_zero_l (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero))))))
  have s0 : gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x00) (gAdd (x03) (gAdd (x30) (gAdd (x33) (gZero))))) := bt3_gAdd_congr (bt3_gEq_refl x00) (s1)
  exact s0

theorem fold16B (x00 : GaussianRat) (x01 : GaussianRat) (x02 : GaussianRat) (x03 : GaussianRat) (x10 : GaussianRat) (x11 : GaussianRat) (x12 : GaussianRat) (x13 : GaussianRat) (x20 : GaussianRat) (x21 : GaussianRat) (x22 : GaussianRat) (x23 : GaussianRat) (x30 : GaussianRat) (x31 : GaussianRat) (x32 : GaussianRat) (x33 : GaussianRat) (h00 : gEq x00 gZero) (h03 : gEq x03 gZero) (h10 : gEq x10 gZero) (h11 : gEq x11 gZero) (h12 : gEq x12 gZero) (h13 : gEq x13 gZero) (h20 : gEq x20 gZero) (h21 : gEq x21 gZero) (h22 : gEq x22 gZero) (h23 : gEq x23 gZero) (h30 : gEq x30 gZero) (h33 : gEq x33 gZero) :
    gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x01) (gAdd (x02) (gAdd (x31) (gAdd (x32) (gZero))))) := by
  have s15 : gEq (gAdd (x33) (gZero)) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x33) (bt3_gEq_refl gZero)) (bt3_gEq_trans (bt3_gAdd_congr (h33) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s14 : gEq (gAdd (x32) (gAdd (x33) (gZero))) (gAdd (x32) (gZero)) := bt3_gAdd_congr (bt3_gEq_refl x32) (s15)
  have s13 : gEq (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gAdd_congr (bt3_gEq_refl x31) (s14)
  have s12 : gEq (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x30) (s13)) (bt3_gEq_trans (bt3_gAdd_congr (h30) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s11 : gEq (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x23) (s12)) (bt3_gEq_trans (bt3_gAdd_congr (h23) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s10 : gEq (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x22) (s11)) (bt3_gEq_trans (bt3_gAdd_congr (h22) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s9 : gEq (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x21) (s10)) (bt3_gEq_trans (bt3_gAdd_congr (h21) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s8 : gEq (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x20) (s9)) (bt3_gEq_trans (bt3_gAdd_congr (h20) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s7 : gEq (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x13) (s8)) (bt3_gEq_trans (bt3_gAdd_congr (h13) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s6 : gEq (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x12) (s7)) (bt3_gEq_trans (bt3_gAdd_congr (h12) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s5 : gEq (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x11) (s6)) (bt3_gEq_trans (bt3_gAdd_congr (h11) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s4 : gEq (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x10) (s5)) (bt3_gEq_trans (bt3_gAdd_congr (h10) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s3 : gEq (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))) (gAdd (x31) (gAdd (x32) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x03) (s4)) (bt3_gEq_trans (bt3_gAdd_congr (h03) (bt3_gEq_refl (gAdd (x31) (gAdd (x32) (gZero))))) (bt3_gAdd_zero_l (gAdd (x31) (gAdd (x32) (gZero)))))
  have s2 : gEq (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))) (gAdd (x02) (gAdd (x31) (gAdd (x32) (gZero)))) := bt3_gAdd_congr (bt3_gEq_refl x02) (s3)
  have s1 : gEq (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))))) (gAdd (x01) (gAdd (x02) (gAdd (x31) (gAdd (x32) (gZero))))) := bt3_gAdd_congr (bt3_gEq_refl x01) (s2)
  have s0 : gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x01) (gAdd (x02) (gAdd (x31) (gAdd (x32) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x00) (s1)) (bt3_gEq_trans (bt3_gAdd_congr (h00) (bt3_gEq_refl (gAdd (x01) (gAdd (x02) (gAdd (x31) (gAdd (x32) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x01) (gAdd (x02) (gAdd (x31) (gAdd (x32) (gZero)))))))
  exact s0

theorem fold16C (x00 : GaussianRat) (x01 : GaussianRat) (x02 : GaussianRat) (x03 : GaussianRat) (x10 : GaussianRat) (x11 : GaussianRat) (x12 : GaussianRat) (x13 : GaussianRat) (x20 : GaussianRat) (x21 : GaussianRat) (x22 : GaussianRat) (x23 : GaussianRat) (x30 : GaussianRat) (x31 : GaussianRat) (x32 : GaussianRat) (x33 : GaussianRat) (h00 : gEq x00 gZero) (h01 : gEq x01 gZero) (h02 : gEq x02 gZero) (h03 : gEq x03 gZero) (h11 : gEq x11 gZero) (h12 : gEq x12 gZero) (h21 : gEq x21 gZero) (h22 : gEq x22 gZero) (h30 : gEq x30 gZero) (h31 : gEq x31 gZero) (h32 : gEq x32 gZero) (h33 : gEq x33 gZero) :
    gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))) := by
  have s15 : gEq (gAdd (x33) (gZero)) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x33) (bt3_gEq_refl gZero)) (bt3_gEq_trans (bt3_gAdd_congr (h33) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s14 : gEq (gAdd (x32) (gAdd (x33) (gZero))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x32) (s15)) (bt3_gEq_trans (bt3_gAdd_congr (h32) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s13 : gEq (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x31) (s14)) (bt3_gEq_trans (bt3_gAdd_congr (h31) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s12 : gEq (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x30) (s13)) (bt3_gEq_trans (bt3_gAdd_congr (h30) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s11 : gEq (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))) (gAdd (x23) (gZero)) := bt3_gAdd_congr (bt3_gEq_refl x23) (s12)
  have s10 : gEq (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))) (gAdd (x23) (gZero)) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x22) (s11)) (bt3_gEq_trans (bt3_gAdd_congr (h22) (bt3_gEq_refl (gAdd (x23) (gZero)))) (bt3_gAdd_zero_l (gAdd (x23) (gZero))))
  have s9 : gEq (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))) (gAdd (x23) (gZero)) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x21) (s10)) (bt3_gEq_trans (bt3_gAdd_congr (h21) (bt3_gEq_refl (gAdd (x23) (gZero)))) (bt3_gAdd_zero_l (gAdd (x23) (gZero))))
  have s8 : gEq (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))) (gAdd (x20) (gAdd (x23) (gZero))) := bt3_gAdd_congr (bt3_gEq_refl x20) (s9)
  have s7 : gEq (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))) := bt3_gAdd_congr (bt3_gEq_refl x13) (s8)
  have s6 : gEq (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x12) (s7)) (bt3_gEq_trans (bt3_gAdd_congr (h12) (bt3_gEq_refl (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))))) (bt3_gAdd_zero_l (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))))
  have s5 : gEq (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x11) (s6)) (bt3_gEq_trans (bt3_gAdd_congr (h11) (bt3_gEq_refl (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))))) (bt3_gAdd_zero_l (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))))
  have s4 : gEq (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))) (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))) := bt3_gAdd_congr (bt3_gEq_refl x10) (s5)
  have s3 : gEq (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))) (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x03) (s4)) (bt3_gEq_trans (bt3_gAdd_congr (h03) (bt3_gEq_refl (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))))))
  have s2 : gEq (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))) (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x02) (s3)) (bt3_gEq_trans (bt3_gAdd_congr (h02) (bt3_gEq_refl (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))))))
  have s1 : gEq (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))))) (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x01) (s2)) (bt3_gEq_trans (bt3_gAdd_congr (h01) (bt3_gEq_refl (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))))))
  have s0 : gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x00) (s1)) (bt3_gEq_trans (bt3_gAdd_congr (h00) (bt3_gEq_refl (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x10) (gAdd (x13) (gAdd (x20) (gAdd (x23) (gZero)))))))
  exact s0

theorem fold16D (x00 : GaussianRat) (x01 : GaussianRat) (x02 : GaussianRat) (x03 : GaussianRat) (x10 : GaussianRat) (x11 : GaussianRat) (x12 : GaussianRat) (x13 : GaussianRat) (x20 : GaussianRat) (x21 : GaussianRat) (x22 : GaussianRat) (x23 : GaussianRat) (x30 : GaussianRat) (x31 : GaussianRat) (x32 : GaussianRat) (x33 : GaussianRat) (h00 : gEq x00 gZero) (h01 : gEq x01 gZero) (h02 : gEq x02 gZero) (h03 : gEq x03 gZero) (h10 : gEq x10 gZero) (h13 : gEq x13 gZero) (h20 : gEq x20 gZero) (h23 : gEq x23 gZero) (h30 : gEq x30 gZero) (h31 : gEq x31 gZero) (h32 : gEq x32 gZero) (h33 : gEq x33 gZero) :
    gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := by
  have s15 : gEq (gAdd (x33) (gZero)) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x33) (bt3_gEq_refl gZero)) (bt3_gEq_trans (bt3_gAdd_congr (h33) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s14 : gEq (gAdd (x32) (gAdd (x33) (gZero))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x32) (s15)) (bt3_gEq_trans (bt3_gAdd_congr (h32) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s13 : gEq (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x31) (s14)) (bt3_gEq_trans (bt3_gAdd_congr (h31) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s12 : gEq (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x30) (s13)) (bt3_gEq_trans (bt3_gAdd_congr (h30) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s11 : gEq (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))) (gZero) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x23) (s12)) (bt3_gEq_trans (bt3_gAdd_congr (h23) (bt3_gEq_refl (gZero))) (bt3_gAdd_zero_l (gZero)))
  have s10 : gEq (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))) (gAdd (x22) (gZero)) := bt3_gAdd_congr (bt3_gEq_refl x22) (s11)
  have s9 : gEq (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))) (gAdd (x21) (gAdd (x22) (gZero))) := bt3_gAdd_congr (bt3_gEq_refl x21) (s10)
  have s8 : gEq (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))) (gAdd (x21) (gAdd (x22) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x20) (s9)) (bt3_gEq_trans (bt3_gAdd_congr (h20) (bt3_gEq_refl (gAdd (x21) (gAdd (x22) (gZero))))) (bt3_gAdd_zero_l (gAdd (x21) (gAdd (x22) (gZero)))))
  have s7 : gEq (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))) (gAdd (x21) (gAdd (x22) (gZero))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x13) (s8)) (bt3_gEq_trans (bt3_gAdd_congr (h13) (bt3_gEq_refl (gAdd (x21) (gAdd (x22) (gZero))))) (bt3_gAdd_zero_l (gAdd (x21) (gAdd (x22) (gZero)))))
  have s6 : gEq (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero)))) := bt3_gAdd_congr (bt3_gEq_refl x12) (s7)
  have s5 : gEq (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := bt3_gAdd_congr (bt3_gEq_refl x11) (s6)
  have s4 : gEq (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x10) (s5)) (bt3_gEq_trans (bt3_gAdd_congr (h10) (bt3_gEq_refl (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero)))))))
  have s3 : gEq (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x03) (s4)) (bt3_gEq_trans (bt3_gAdd_congr (h03) (bt3_gEq_refl (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero)))))))
  have s2 : gEq (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x02) (s3)) (bt3_gEq_trans (bt3_gAdd_congr (h02) (bt3_gEq_refl (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero)))))))
  have s1 : gEq (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero)))))))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x01) (s2)) (bt3_gEq_trans (bt3_gAdd_congr (h01) (bt3_gEq_refl (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero)))))))
  have s0 : gEq (gAdd (x00) (gAdd (x01) (gAdd (x02) (gAdd (x03) (gAdd (x10) (gAdd (x11) (gAdd (x12) (gAdd (x13) (gAdd (x20) (gAdd (x21) (gAdd (x22) (gAdd (x23) (gAdd (x30) (gAdd (x31) (gAdd (x32) (gAdd (x33) (gZero))))))))))))))))) (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))) := bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x00) (s1)) (bt3_gEq_trans (bt3_gAdd_congr (h00) (bt3_gEq_refl (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero))))))) (bt3_gAdd_zero_l (gAdd (x11) (gAdd (x12) (gAdd (x21) (gAdd (x22) (gZero)))))))
  exact s0
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_00 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gOne)) (gAdd (gMul (gOfRat (c)) (gOne)) (gAdd (gMul (gOfRat (d)) (gOne)) (gZero)))))
      ((qAdd (qAdd a c) (qAdd b d), qZero) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_11 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gOne))) (gAdd (gMul (gOfRat (c)) (gOne)) (gAdd (gMul (gOfRat (d)) ((gNeg gOne))) (gZero)))))
      ((qAdd (qAdd a c) (qNeg (qAdd b d)), qZero) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_22 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gOne)) (gAdd (gMul (gOfRat (c)) ((gNeg gOne))) (gAdd (gMul (gOfRat (d)) ((gNeg gOne))) (gZero)))))
      ((qAdd (qAdd a b) (qNeg (qAdd c d)), qZero) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_33 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gOne))) (gAdd (gMul (gOfRat (c)) ((gNeg gOne))) (gAdd (gMul (gOfRat (d)) (gOne)) (gZero)))))
      ((qAdd (qAdd a d) (qNeg (qAdd b c)), qZero) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_01 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gI))) (gAdd (gMul (gOfRat (c)) (gOne)) (gAdd (gMul (gOfRat (d)) ((gNeg gI))) (gZero)))))
      ((qAdd a c, qNeg (qAdd b d)) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_10 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gI)) (gAdd (gMul (gOfRat (c)) (gOne)) (gAdd (gMul (gOfRat (d)) (gI)) (gZero)))))
      ((qAdd a c, qAdd b d) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_23 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gI))) (gAdd (gMul (gOfRat (c)) ((gNeg gOne))) (gAdd (gMul (gOfRat (d)) (gI)) (gZero)))))
      ((qSub a c, qNeg (qSub b d)) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_32 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gI)) (gAdd (gMul (gOfRat (c)) ((gNeg gOne))) (gAdd (gMul (gOfRat (d)) ((gNeg gI))) (gZero)))))
      ((qSub a c, qSub b d) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_02 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gOne)) (gAdd (gMul (gOfRat (c)) ((gNeg gI))) (gAdd (gMul (gOfRat (d)) ((gNeg gI))) (gZero)))))
      ((qAdd a b, qNeg (qAdd c d)) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_20 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gOne)) (gAdd (gMul (gOfRat (c)) (gI)) (gAdd (gMul (gOfRat (d)) (gI)) (gZero)))))
      ((qAdd a b, qAdd c d) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_13 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gOne))) (gAdd (gMul (gOfRat (c)) ((gNeg gI))) (gAdd (gMul (gOfRat (d)) (gI)) (gZero)))))
      ((qSub a b, qNeg (qSub c d)) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_31 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gOne))) (gAdd (gMul (gOfRat (c)) (gI)) (gAdd (gMul (gOfRat (d)) ((gNeg gI))) (gZero)))))
      ((qSub a b, qSub c d) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_03 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gI))) (gAdd (gMul (gOfRat (c)) ((gNeg gI))) (gAdd (gMul (gOfRat (d)) ((gNeg gOne))) (gZero)))))
      ((qSub a d, qNeg (qAdd b c)) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_12 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gI)) (gAdd (gMul (gOfRat (c)) ((gNeg gI))) (gAdd (gMul (gOfRat (d)) (gOne)) (gZero)))))
      ((qAdd a d, qSub b c) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_21 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) ((gNeg gI))) (gAdd (gMul (gOfRat (c)) (gI)) (gAdd (gMul (gOfRat (d)) (gOne)) (gZero)))))
      ((qAdd a d, qSub c b) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem sp_col_30 (a b c d : RatV3) :
    gEq (gAdd (gMul (gOfRat (a)) (gOne)) (gAdd (gMul (gOfRat (b)) (gI)) (gAdd (gMul (gOfRat (c)) (gI)) (gAdd (gMul (gOfRat (d)) ((gNeg gOne))) (gZero)))))
      ((qSub a d, qAdd b c) : GaussianRat) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [qHalf, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gI, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)


/-! ### The sixteen positions -/

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p00 (A : Mat4) (hA : IsHerm4 A) : gEq (A 0 0) (pComb (sc A) 0 0) := by
  have h1 := pComb_nested (sc A) 0 0
  have h2 := fold16A (gMul (gOfRat (sc A 0 0)) (P 0 0 0 0)) (gMul (gOfRat (sc A 0 1)) (P 0 1 0 0)) (gMul (gOfRat (sc A 0 2)) (P 0 2 0 0)) (gMul (gOfRat (sc A 0 3)) (P 0 3 0 0)) (gMul (gOfRat (sc A 1 0)) (P 1 0 0 0)) (gMul (gOfRat (sc A 1 1)) (P 1 1 0 0)) (gMul (gOfRat (sc A 1 2)) (P 1 2 0 0)) (gMul (gOfRat (sc A 1 3)) (P 1 3 0 0)) (gMul (gOfRat (sc A 2 0)) (P 2 0 0 0)) (gMul (gOfRat (sc A 2 1)) (P 2 1 0 0)) (gMul (gOfRat (sc A 2 2)) (P 2 2 0 0)) (gMul (gOfRat (sc A 2 3)) (P 2 3 0 0)) (gMul (gOfRat (sc A 3 0)) (P 3 0 0 0)) (gMul (gOfRat (sc A 3 1)) (P 3 1 0 0)) (gMul (gOfRat (sc A 3 2)) (P 3 2 0 0)) (gMul (gOfRat (sc A 3 3)) (P 3 3 0 0))
    (by rw [Pv_0_1_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_0_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_0_0]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 3)) (gOne)) (gAdd (gMul (gOfRat (sc A 3 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 3 3)) (gOne)) (gZero))))) ((qAdd (qAdd (sc A 0 0) (sc A 3 0)) (qAdd (sc A 0 3) (sc A 3 3)), qZero) : GaussianRat) :=
    sp_col_00 (sc A 0 0) (sc A 0 3) (sc A 3 0) (sc A 3 3)
  have h4 : gEq ((qAdd (qAdd (sc A 0 0) (sc A 3 0)) (qAdd (sc A 0 3) (sc A 3 3)), qZero) : GaussianRat) (A 0 0) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (bt3_qAdd_congr2 (sp_half_add (av (rp A 0 0) (rp A 1 1)) (av (rp A 2 2) (rp A 3 3))) (sp_half_add (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3)))) (sp_half_add (rp A 0 0) (rp A 1 1))
    · exact bt2_qEq_symm (sp_herm_imag_self A hA 0)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p11 (A : Mat4) (hA : IsHerm4 A) : gEq (A 1 1) (pComb (sc A) 1 1) := by
  have h1 := pComb_nested (sc A) 1 1
  have h2 := fold16A (gMul (gOfRat (sc A 0 0)) (P 0 0 1 1)) (gMul (gOfRat (sc A 0 1)) (P 0 1 1 1)) (gMul (gOfRat (sc A 0 2)) (P 0 2 1 1)) (gMul (gOfRat (sc A 0 3)) (P 0 3 1 1)) (gMul (gOfRat (sc A 1 0)) (P 1 0 1 1)) (gMul (gOfRat (sc A 1 1)) (P 1 1 1 1)) (gMul (gOfRat (sc A 1 2)) (P 1 2 1 1)) (gMul (gOfRat (sc A 1 3)) (P 1 3 1 1)) (gMul (gOfRat (sc A 2 0)) (P 2 0 1 1)) (gMul (gOfRat (sc A 2 1)) (P 2 1 1 1)) (gMul (gOfRat (sc A 2 2)) (P 2 2 1 1)) (gMul (gOfRat (sc A 2 3)) (P 2 3 1 1)) (gMul (gOfRat (sc A 3 0)) (P 3 0 1 1)) (gMul (gOfRat (sc A 3 1)) (P 3 1 1 1)) (gMul (gOfRat (sc A 3 2)) (P 3 2 1 1)) (gMul (gOfRat (sc A 3 3)) (P 3 3 1 1))
    (by rw [Pv_0_1_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_1_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_1_1]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 3)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 3 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 3 3)) ((gNeg gOne))) (gZero))))) ((qAdd (qAdd (sc A 0 0) (sc A 3 0)) (qNeg (qAdd (sc A 0 3) (sc A 3 3))), qZero) : GaussianRat) :=
    sp_col_11 (sc A 0 0) (sc A 0 3) (sc A 3 0) (sc A 3 3)
  have h4 : gEq ((qAdd (qAdd (sc A 0 0) (sc A 3 0)) (qNeg (qAdd (sc A 0 3) (sc A 3 3))), qZero) : GaussianRat) (A 1 1) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (bt3_qAdd_congr2 (sp_half_add (av (rp A 0 0) (rp A 1 1)) (av (rp A 2 2) (rp A 3 3))) (bt2m_qNeg_congr (sp_half_add (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3))))) (sp_half_sub (rp A 0 0) (rp A 1 1))
    · exact bt2_qEq_symm (sp_herm_imag_self A hA 1)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p22 (A : Mat4) (hA : IsHerm4 A) : gEq (A 2 2) (pComb (sc A) 2 2) := by
  have h1 := pComb_nested (sc A) 2 2
  have h2 := fold16A (gMul (gOfRat (sc A 0 0)) (P 0 0 2 2)) (gMul (gOfRat (sc A 0 1)) (P 0 1 2 2)) (gMul (gOfRat (sc A 0 2)) (P 0 2 2 2)) (gMul (gOfRat (sc A 0 3)) (P 0 3 2 2)) (gMul (gOfRat (sc A 1 0)) (P 1 0 2 2)) (gMul (gOfRat (sc A 1 1)) (P 1 1 2 2)) (gMul (gOfRat (sc A 1 2)) (P 1 2 2 2)) (gMul (gOfRat (sc A 1 3)) (P 1 3 2 2)) (gMul (gOfRat (sc A 2 0)) (P 2 0 2 2)) (gMul (gOfRat (sc A 2 1)) (P 2 1 2 2)) (gMul (gOfRat (sc A 2 2)) (P 2 2 2 2)) (gMul (gOfRat (sc A 2 3)) (P 2 3 2 2)) (gMul (gOfRat (sc A 3 0)) (P 3 0 2 2)) (gMul (gOfRat (sc A 3 1)) (P 3 1 2 2)) (gMul (gOfRat (sc A 3 2)) (P 3 2 2 2)) (gMul (gOfRat (sc A 3 3)) (P 3 3 2 2))
    (by rw [Pv_0_1_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_2_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_2_2]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 3)) (gOne)) (gAdd (gMul (gOfRat (sc A 3 0)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 3 3)) ((gNeg gOne))) (gZero))))) ((qAdd (qAdd (sc A 0 0) (sc A 0 3)) (qNeg (qAdd (sc A 3 0) (sc A 3 3))), qZero) : GaussianRat) :=
    sp_col_22 (sc A 0 0) (sc A 0 3) (sc A 3 0) (sc A 3 3)
  have h4 : gEq ((qAdd (qAdd (sc A 0 0) (sc A 0 3)) (qNeg (qAdd (sc A 3 0) (sc A 3 3))), qZero) : GaussianRat) (A 2 2) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (bt3_qSub_quad (sc A 0 0) (sc A 0 3) (sc A 3 0) (sc A 3 3)) (bt2_qEq_trans (bt3_qAdd_congr2 (sp_half_sub (av (rp A 0 0) (rp A 1 1)) (av (rp A 2 2) (rp A 3 3))) (sp_half_sub (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3)))) (sp_half_add (rp A 2 2) (rp A 3 3)))
    · exact bt2_qEq_symm (sp_herm_imag_self A hA 2)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p33 (A : Mat4) (hA : IsHerm4 A) : gEq (A 3 3) (pComb (sc A) 3 3) := by
  have h1 := pComb_nested (sc A) 3 3
  have h2 := fold16A (gMul (gOfRat (sc A 0 0)) (P 0 0 3 3)) (gMul (gOfRat (sc A 0 1)) (P 0 1 3 3)) (gMul (gOfRat (sc A 0 2)) (P 0 2 3 3)) (gMul (gOfRat (sc A 0 3)) (P 0 3 3 3)) (gMul (gOfRat (sc A 1 0)) (P 1 0 3 3)) (gMul (gOfRat (sc A 1 1)) (P 1 1 3 3)) (gMul (gOfRat (sc A 1 2)) (P 1 2 3 3)) (gMul (gOfRat (sc A 1 3)) (P 1 3 3 3)) (gMul (gOfRat (sc A 2 0)) (P 2 0 3 3)) (gMul (gOfRat (sc A 2 1)) (P 2 1 3 3)) (gMul (gOfRat (sc A 2 2)) (P 2 2 3 3)) (gMul (gOfRat (sc A 2 3)) (P 2 3 3 3)) (gMul (gOfRat (sc A 3 0)) (P 3 0 3 3)) (gMul (gOfRat (sc A 3 1)) (P 3 1 3 3)) (gMul (gOfRat (sc A 3 2)) (P 3 2 3 3)) (gMul (gOfRat (sc A 3 3)) (P 3 3 3 3))
    (by rw [Pv_0_1_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_3_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_3_3]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 3)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 3 0)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 3 3)) (gOne)) (gZero))))) ((qAdd (qAdd (sc A 0 0) (sc A 3 3)) (qNeg (qAdd (sc A 0 3) (sc A 3 0))), qZero) : GaussianRat) :=
    sp_col_33 (sc A 0 0) (sc A 0 3) (sc A 3 0) (sc A 3 3)
  have h4 : gEq ((qAdd (qAdd (sc A 0 0) (sc A 3 3)) (qNeg (qAdd (sc A 0 3) (sc A 3 0))), qZero) : GaussianRat) (A 3 3) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (bt3_qAdd_congr2 (bt2n_qEq_refl (qAdd (sc A 0 0) (sc A 3 3))) (bt2m_qNeg_congr (bt2_qAdd_comm (sc A 0 3) (sc A 3 0)))) (bt2_qEq_trans (bt3_qSub_quad (sc A 0 0) (sc A 3 3) (sc A 3 0) (sc A 0 3)) (bt2_qEq_trans (bt3_qAdd_congr2 (sp_half_sub (av (rp A 0 0) (rp A 1 1)) (av (rp A 2 2) (rp A 3 3))) (bt2_qEq_trans (sp_sub_neg (dv (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3))) (av (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3)))) (bt2m_qNeg_congr (sp_half_sub (dv (rp A 0 0) (rp A 1 1)) (dv (rp A 2 2) (rp A 3 3)))))) (sp_half_sub (rp A 2 2) (rp A 3 3))))
    · exact bt2_qEq_symm (sp_herm_imag_self A hA 3)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p01 (A : Mat4) (hA : IsHerm4 A) : gEq (A 0 1) (pComb (sc A) 0 1) := by
  have h1 := pComb_nested (sc A) 0 1
  have h2 := fold16B (gMul (gOfRat (sc A 0 0)) (P 0 0 0 1)) (gMul (gOfRat (sc A 0 1)) (P 0 1 0 1)) (gMul (gOfRat (sc A 0 2)) (P 0 2 0 1)) (gMul (gOfRat (sc A 0 3)) (P 0 3 0 1)) (gMul (gOfRat (sc A 1 0)) (P 1 0 0 1)) (gMul (gOfRat (sc A 1 1)) (P 1 1 0 1)) (gMul (gOfRat (sc A 1 2)) (P 1 2 0 1)) (gMul (gOfRat (sc A 1 3)) (P 1 3 0 1)) (gMul (gOfRat (sc A 2 0)) (P 2 0 0 1)) (gMul (gOfRat (sc A 2 1)) (P 2 1 0 1)) (gMul (gOfRat (sc A 2 2)) (P 2 2 0 1)) (gMul (gOfRat (sc A 2 3)) (P 2 3 0 1)) (gMul (gOfRat (sc A 3 0)) (P 3 0 0 1)) (gMul (gOfRat (sc A 3 1)) (P 3 1 0 1)) (gMul (gOfRat (sc A 3 2)) (P 3 2 0 1)) (gMul (gOfRat (sc A 3 3)) (P 3 3 0 1))
    (by rw [Pv_0_0_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_0_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_0_1]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 2)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 3 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 3 2)) ((gNeg gI))) (gZero))))) ((qAdd (sc A 0 1) (sc A 3 1), qNeg (qAdd (sc A 0 2) (sc A 3 2))) : GaussianRat) :=
    sp_col_01 (sc A 0 1) (sc A 0 2) (sc A 3 1) (sc A 3 2)
  have h4 : gEq ((qAdd (sc A 0 1) (sc A 3 1), qNeg (qAdd (sc A 0 2) (sc A 3 2))) : GaussianRat) (A 0 1) := by
    refine ⟨?_, ?_⟩
    · exact sp_half_add (rp A 0 1) (rp A 2 3)
    · exact bt2_qEq_trans (bt2m_qNeg_congr (sp_half_add (nn (ip A 0 1)) (nn (ip A 2 3)))) (bt2_qNeg_neg (ip A 0 1))
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p10 (A : Mat4) (hA : IsHerm4 A) : gEq (A 1 0) (pComb (sc A) 1 0) := by
  have h1 := pComb_nested (sc A) 1 0
  have h2 := fold16B (gMul (gOfRat (sc A 0 0)) (P 0 0 1 0)) (gMul (gOfRat (sc A 0 1)) (P 0 1 1 0)) (gMul (gOfRat (sc A 0 2)) (P 0 2 1 0)) (gMul (gOfRat (sc A 0 3)) (P 0 3 1 0)) (gMul (gOfRat (sc A 1 0)) (P 1 0 1 0)) (gMul (gOfRat (sc A 1 1)) (P 1 1 1 0)) (gMul (gOfRat (sc A 1 2)) (P 1 2 1 0)) (gMul (gOfRat (sc A 1 3)) (P 1 3 1 0)) (gMul (gOfRat (sc A 2 0)) (P 2 0 1 0)) (gMul (gOfRat (sc A 2 1)) (P 2 1 1 0)) (gMul (gOfRat (sc A 2 2)) (P 2 2 1 0)) (gMul (gOfRat (sc A 2 3)) (P 2 3 1 0)) (gMul (gOfRat (sc A 3 0)) (P 3 0 1 0)) (gMul (gOfRat (sc A 3 1)) (P 3 1 1 0)) (gMul (gOfRat (sc A 3 2)) (P 3 2 1 0)) (gMul (gOfRat (sc A 3 3)) (P 3 3 1 0))
    (by rw [Pv_0_0_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_1_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_1_0]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 2)) (gI)) (gAdd (gMul (gOfRat (sc A 3 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 3 2)) (gI)) (gZero))))) ((qAdd (sc A 0 1) (sc A 3 1), qAdd (sc A 0 2) (sc A 3 2)) : GaussianRat) :=
    sp_col_10 (sc A 0 1) (sc A 0 2) (sc A 3 1) (sc A 3 2)
  have h4 : gEq ((qAdd (sc A 0 1) (sc A 3 1), qAdd (sc A 0 2) (sc A 3 2)) : GaussianRat) (A 1 0) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (sp_half_add (rp A 0 1) (rp A 2 3)) (sp_herm_real A hA 0 1)
    · exact bt2_qEq_trans (sp_half_add (nn (ip A 0 1)) (nn (ip A 2 3))) (sp_herm_imag_neg A hA 0 1)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p23 (A : Mat4) (hA : IsHerm4 A) : gEq (A 2 3) (pComb (sc A) 2 3) := by
  have h1 := pComb_nested (sc A) 2 3
  have h2 := fold16B (gMul (gOfRat (sc A 0 0)) (P 0 0 2 3)) (gMul (gOfRat (sc A 0 1)) (P 0 1 2 3)) (gMul (gOfRat (sc A 0 2)) (P 0 2 2 3)) (gMul (gOfRat (sc A 0 3)) (P 0 3 2 3)) (gMul (gOfRat (sc A 1 0)) (P 1 0 2 3)) (gMul (gOfRat (sc A 1 1)) (P 1 1 2 3)) (gMul (gOfRat (sc A 1 2)) (P 1 2 2 3)) (gMul (gOfRat (sc A 1 3)) (P 1 3 2 3)) (gMul (gOfRat (sc A 2 0)) (P 2 0 2 3)) (gMul (gOfRat (sc A 2 1)) (P 2 1 2 3)) (gMul (gOfRat (sc A 2 2)) (P 2 2 2 3)) (gMul (gOfRat (sc A 2 3)) (P 2 3 2 3)) (gMul (gOfRat (sc A 3 0)) (P 3 0 2 3)) (gMul (gOfRat (sc A 3 1)) (P 3 1 2 3)) (gMul (gOfRat (sc A 3 2)) (P 3 2 2 3)) (gMul (gOfRat (sc A 3 3)) (P 3 3 2 3))
    (by rw [Pv_0_0_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_2_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_2_3]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 2)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 3 1)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 3 2)) (gI)) (gZero))))) ((qSub (sc A 0 1) (sc A 3 1), qNeg (qSub (sc A 0 2) (sc A 3 2))) : GaussianRat) :=
    sp_col_23 (sc A 0 1) (sc A 0 2) (sc A 3 1) (sc A 3 2)
  have h4 : gEq ((qSub (sc A 0 1) (sc A 3 1), qNeg (qSub (sc A 0 2) (sc A 3 2))) : GaussianRat) (A 2 3) := by
    refine ⟨?_, ?_⟩
    · exact sp_half_sub (rp A 0 1) (rp A 2 3)
    · exact bt2_qEq_trans (bt2m_qNeg_congr (sp_half_sub (nn (ip A 0 1)) (nn (ip A 2 3)))) (bt2_qNeg_neg (ip A 2 3))
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p32 (A : Mat4) (hA : IsHerm4 A) : gEq (A 3 2) (pComb (sc A) 3 2) := by
  have h1 := pComb_nested (sc A) 3 2
  have h2 := fold16B (gMul (gOfRat (sc A 0 0)) (P 0 0 3 2)) (gMul (gOfRat (sc A 0 1)) (P 0 1 3 2)) (gMul (gOfRat (sc A 0 2)) (P 0 2 3 2)) (gMul (gOfRat (sc A 0 3)) (P 0 3 3 2)) (gMul (gOfRat (sc A 1 0)) (P 1 0 3 2)) (gMul (gOfRat (sc A 1 1)) (P 1 1 3 2)) (gMul (gOfRat (sc A 1 2)) (P 1 2 3 2)) (gMul (gOfRat (sc A 1 3)) (P 1 3 3 2)) (gMul (gOfRat (sc A 2 0)) (P 2 0 3 2)) (gMul (gOfRat (sc A 2 1)) (P 2 1 3 2)) (gMul (gOfRat (sc A 2 2)) (P 2 2 3 2)) (gMul (gOfRat (sc A 2 3)) (P 2 3 3 2)) (gMul (gOfRat (sc A 3 0)) (P 3 0 3 2)) (gMul (gOfRat (sc A 3 1)) (P 3 1 3 2)) (gMul (gOfRat (sc A 3 2)) (P 3 2 3 2)) (gMul (gOfRat (sc A 3 3)) (P 3 3 3 2))
    (by rw [Pv_0_0_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_3_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_3_2]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 0 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 0 2)) (gI)) (gAdd (gMul (gOfRat (sc A 3 1)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 3 2)) ((gNeg gI))) (gZero))))) ((qSub (sc A 0 1) (sc A 3 1), qSub (sc A 0 2) (sc A 3 2)) : GaussianRat) :=
    sp_col_32 (sc A 0 1) (sc A 0 2) (sc A 3 1) (sc A 3 2)
  have h4 : gEq ((qSub (sc A 0 1) (sc A 3 1), qSub (sc A 0 2) (sc A 3 2)) : GaussianRat) (A 3 2) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (sp_half_sub (rp A 0 1) (rp A 2 3)) (sp_herm_real A hA 2 3)
    · exact bt2_qEq_trans (sp_half_sub (nn (ip A 0 1)) (nn (ip A 2 3))) (sp_herm_imag_neg A hA 2 3)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p02 (A : Mat4) (hA : IsHerm4 A) : gEq (A 0 2) (pComb (sc A) 0 2) := by
  have h1 := pComb_nested (sc A) 0 2
  have h2 := fold16C (gMul (gOfRat (sc A 0 0)) (P 0 0 0 2)) (gMul (gOfRat (sc A 0 1)) (P 0 1 0 2)) (gMul (gOfRat (sc A 0 2)) (P 0 2 0 2)) (gMul (gOfRat (sc A 0 3)) (P 0 3 0 2)) (gMul (gOfRat (sc A 1 0)) (P 1 0 0 2)) (gMul (gOfRat (sc A 1 1)) (P 1 1 0 2)) (gMul (gOfRat (sc A 1 2)) (P 1 2 0 2)) (gMul (gOfRat (sc A 1 3)) (P 1 3 0 2)) (gMul (gOfRat (sc A 2 0)) (P 2 0 0 2)) (gMul (gOfRat (sc A 2 1)) (P 2 1 0 2)) (gMul (gOfRat (sc A 2 2)) (P 2 2 0 2)) (gMul (gOfRat (sc A 2 3)) (P 2 3 0 2)) (gMul (gOfRat (sc A 3 0)) (P 3 0 0 2)) (gMul (gOfRat (sc A 3 1)) (P 3 1 0 2)) (gMul (gOfRat (sc A 3 2)) (P 3 2 0 2)) (gMul (gOfRat (sc A 3 3)) (P 3 3 0 2))
    (by rw [Pv_0_0_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_0_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_0_2]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 3)) (gOne)) (gAdd (gMul (gOfRat (sc A 2 0)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 2 3)) ((gNeg gI))) (gZero))))) ((qAdd (sc A 1 0) (sc A 1 3), qNeg (qAdd (sc A 2 0) (sc A 2 3))) : GaussianRat) :=
    sp_col_02 (sc A 1 0) (sc A 1 3) (sc A 2 0) (sc A 2 3)
  have h4 : gEq ((qAdd (sc A 1 0) (sc A 1 3), qNeg (qAdd (sc A 2 0) (sc A 2 3))) : GaussianRat) (A 0 2) := by
    refine ⟨?_, ?_⟩
    · exact sp_half_add (rp A 0 2) (rp A 1 3)
    · exact bt2_qEq_trans (bt2m_qNeg_congr (sp_half_add (nn (ip A 0 2)) (nn (ip A 1 3)))) (bt2_qNeg_neg (ip A 0 2))
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p20 (A : Mat4) (hA : IsHerm4 A) : gEq (A 2 0) (pComb (sc A) 2 0) := by
  have h1 := pComb_nested (sc A) 2 0
  have h2 := fold16C (gMul (gOfRat (sc A 0 0)) (P 0 0 2 0)) (gMul (gOfRat (sc A 0 1)) (P 0 1 2 0)) (gMul (gOfRat (sc A 0 2)) (P 0 2 2 0)) (gMul (gOfRat (sc A 0 3)) (P 0 3 2 0)) (gMul (gOfRat (sc A 1 0)) (P 1 0 2 0)) (gMul (gOfRat (sc A 1 1)) (P 1 1 2 0)) (gMul (gOfRat (sc A 1 2)) (P 1 2 2 0)) (gMul (gOfRat (sc A 1 3)) (P 1 3 2 0)) (gMul (gOfRat (sc A 2 0)) (P 2 0 2 0)) (gMul (gOfRat (sc A 2 1)) (P 2 1 2 0)) (gMul (gOfRat (sc A 2 2)) (P 2 2 2 0)) (gMul (gOfRat (sc A 2 3)) (P 2 3 2 0)) (gMul (gOfRat (sc A 3 0)) (P 3 0 2 0)) (gMul (gOfRat (sc A 3 1)) (P 3 1 2 0)) (gMul (gOfRat (sc A 3 2)) (P 3 2 2 0)) (gMul (gOfRat (sc A 3 3)) (P 3 3 2 0))
    (by rw [Pv_0_0_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_2_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_2_0]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 3)) (gOne)) (gAdd (gMul (gOfRat (sc A 2 0)) (gI)) (gAdd (gMul (gOfRat (sc A 2 3)) (gI)) (gZero))))) ((qAdd (sc A 1 0) (sc A 1 3), qAdd (sc A 2 0) (sc A 2 3)) : GaussianRat) :=
    sp_col_20 (sc A 1 0) (sc A 1 3) (sc A 2 0) (sc A 2 3)
  have h4 : gEq ((qAdd (sc A 1 0) (sc A 1 3), qAdd (sc A 2 0) (sc A 2 3)) : GaussianRat) (A 2 0) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (sp_half_add (rp A 0 2) (rp A 1 3)) (sp_herm_real A hA 0 2)
    · exact bt2_qEq_trans (sp_half_add (nn (ip A 0 2)) (nn (ip A 1 3))) (sp_herm_imag_neg A hA 0 2)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p13 (A : Mat4) (hA : IsHerm4 A) : gEq (A 1 3) (pComb (sc A) 1 3) := by
  have h1 := pComb_nested (sc A) 1 3
  have h2 := fold16C (gMul (gOfRat (sc A 0 0)) (P 0 0 1 3)) (gMul (gOfRat (sc A 0 1)) (P 0 1 1 3)) (gMul (gOfRat (sc A 0 2)) (P 0 2 1 3)) (gMul (gOfRat (sc A 0 3)) (P 0 3 1 3)) (gMul (gOfRat (sc A 1 0)) (P 1 0 1 3)) (gMul (gOfRat (sc A 1 1)) (P 1 1 1 3)) (gMul (gOfRat (sc A 1 2)) (P 1 2 1 3)) (gMul (gOfRat (sc A 1 3)) (P 1 3 1 3)) (gMul (gOfRat (sc A 2 0)) (P 2 0 1 3)) (gMul (gOfRat (sc A 2 1)) (P 2 1 1 3)) (gMul (gOfRat (sc A 2 2)) (P 2 2 1 3)) (gMul (gOfRat (sc A 2 3)) (P 2 3 1 3)) (gMul (gOfRat (sc A 3 0)) (P 3 0 1 3)) (gMul (gOfRat (sc A 3 1)) (P 3 1 1 3)) (gMul (gOfRat (sc A 3 2)) (P 3 2 1 3)) (gMul (gOfRat (sc A 3 3)) (P 3 3 1 3))
    (by rw [Pv_0_0_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_1_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_1_3]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 3)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 2 0)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 2 3)) (gI)) (gZero))))) ((qSub (sc A 1 0) (sc A 1 3), qNeg (qSub (sc A 2 0) (sc A 2 3))) : GaussianRat) :=
    sp_col_13 (sc A 1 0) (sc A 1 3) (sc A 2 0) (sc A 2 3)
  have h4 : gEq ((qSub (sc A 1 0) (sc A 1 3), qNeg (qSub (sc A 2 0) (sc A 2 3))) : GaussianRat) (A 1 3) := by
    refine ⟨?_, ?_⟩
    · exact sp_half_sub (rp A 0 2) (rp A 1 3)
    · exact bt2_qEq_trans (bt2m_qNeg_congr (sp_half_sub (nn (ip A 0 2)) (nn (ip A 1 3)))) (bt2_qNeg_neg (ip A 1 3))
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p31 (A : Mat4) (hA : IsHerm4 A) : gEq (A 3 1) (pComb (sc A) 3 1) := by
  have h1 := pComb_nested (sc A) 3 1
  have h2 := fold16C (gMul (gOfRat (sc A 0 0)) (P 0 0 3 1)) (gMul (gOfRat (sc A 0 1)) (P 0 1 3 1)) (gMul (gOfRat (sc A 0 2)) (P 0 2 3 1)) (gMul (gOfRat (sc A 0 3)) (P 0 3 3 1)) (gMul (gOfRat (sc A 1 0)) (P 1 0 3 1)) (gMul (gOfRat (sc A 1 1)) (P 1 1 3 1)) (gMul (gOfRat (sc A 1 2)) (P 1 2 3 1)) (gMul (gOfRat (sc A 1 3)) (P 1 3 3 1)) (gMul (gOfRat (sc A 2 0)) (P 2 0 3 1)) (gMul (gOfRat (sc A 2 1)) (P 2 1 3 1)) (gMul (gOfRat (sc A 2 2)) (P 2 2 3 1)) (gMul (gOfRat (sc A 2 3)) (P 2 3 3 1)) (gMul (gOfRat (sc A 3 0)) (P 3 0 3 1)) (gMul (gOfRat (sc A 3 1)) (P 3 1 3 1)) (gMul (gOfRat (sc A 3 2)) (P 3 2 3 1)) (gMul (gOfRat (sc A 3 3)) (P 3 3 3 1))
    (by rw [Pv_0_0_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_1_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_2_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_1_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_2_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_3_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_3_1]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 0)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 3)) ((gNeg gOne))) (gAdd (gMul (gOfRat (sc A 2 0)) (gI)) (gAdd (gMul (gOfRat (sc A 2 3)) ((gNeg gI))) (gZero))))) ((qSub (sc A 1 0) (sc A 1 3), qSub (sc A 2 0) (sc A 2 3)) : GaussianRat) :=
    sp_col_31 (sc A 1 0) (sc A 1 3) (sc A 2 0) (sc A 2 3)
  have h4 : gEq ((qSub (sc A 1 0) (sc A 1 3), qSub (sc A 2 0) (sc A 2 3)) : GaussianRat) (A 3 1) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (sp_half_sub (rp A 0 2) (rp A 1 3)) (sp_herm_real A hA 1 3)
    · exact bt2_qEq_trans (sp_half_sub (nn (ip A 0 2)) (nn (ip A 1 3))) (sp_herm_imag_neg A hA 1 3)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p03 (A : Mat4) (hA : IsHerm4 A) : gEq (A 0 3) (pComb (sc A) 0 3) := by
  have h1 := pComb_nested (sc A) 0 3
  have h2 := fold16D (gMul (gOfRat (sc A 0 0)) (P 0 0 0 3)) (gMul (gOfRat (sc A 0 1)) (P 0 1 0 3)) (gMul (gOfRat (sc A 0 2)) (P 0 2 0 3)) (gMul (gOfRat (sc A 0 3)) (P 0 3 0 3)) (gMul (gOfRat (sc A 1 0)) (P 1 0 0 3)) (gMul (gOfRat (sc A 1 1)) (P 1 1 0 3)) (gMul (gOfRat (sc A 1 2)) (P 1 2 0 3)) (gMul (gOfRat (sc A 1 3)) (P 1 3 0 3)) (gMul (gOfRat (sc A 2 0)) (P 2 0 0 3)) (gMul (gOfRat (sc A 2 1)) (P 2 1 0 3)) (gMul (gOfRat (sc A 2 2)) (P 2 2 0 3)) (gMul (gOfRat (sc A 2 3)) (P 2 3 0 3)) (gMul (gOfRat (sc A 3 0)) (P 3 0 0 3)) (gMul (gOfRat (sc A 3 1)) (P 3 1 0 3)) (gMul (gOfRat (sc A 3 2)) (P 3 2 0 3)) (gMul (gOfRat (sc A 3 3)) (P 3 3 0 3))
    (by rw [Pv_0_0_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_0_3]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_0_3]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 2)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 2 1)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 2 2)) ((gNeg gOne))) (gZero))))) ((qSub (sc A 1 1) (sc A 2 2), qNeg (qAdd (sc A 1 2) (sc A 2 1))) : GaussianRat) :=
    sp_col_03 (sc A 1 1) (sc A 1 2) (sc A 2 1) (sc A 2 2)
  have h4 : gEq ((qSub (sc A 1 1) (sc A 2 2), qNeg (qAdd (sc A 1 2) (sc A 2 1))) : GaussianRat) (A 0 3) := by
    refine ⟨?_, ?_⟩
    · exact sp_half_sub_x (rp A 0 3) (rp A 1 2)
    · exact bt2_qEq_trans (bt2m_qNeg_congr (sp_dv_nn_add (ip A 1 2) (ip A 0 3))) (bt2_qNeg_neg (ip A 0 3))
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p12 (A : Mat4) (hA : IsHerm4 A) : gEq (A 1 2) (pComb (sc A) 1 2) := by
  have h1 := pComb_nested (sc A) 1 2
  have h2 := fold16D (gMul (gOfRat (sc A 0 0)) (P 0 0 1 2)) (gMul (gOfRat (sc A 0 1)) (P 0 1 1 2)) (gMul (gOfRat (sc A 0 2)) (P 0 2 1 2)) (gMul (gOfRat (sc A 0 3)) (P 0 3 1 2)) (gMul (gOfRat (sc A 1 0)) (P 1 0 1 2)) (gMul (gOfRat (sc A 1 1)) (P 1 1 1 2)) (gMul (gOfRat (sc A 1 2)) (P 1 2 1 2)) (gMul (gOfRat (sc A 1 3)) (P 1 3 1 2)) (gMul (gOfRat (sc A 2 0)) (P 2 0 1 2)) (gMul (gOfRat (sc A 2 1)) (P 2 1 1 2)) (gMul (gOfRat (sc A 2 2)) (P 2 2 1 2)) (gMul (gOfRat (sc A 2 3)) (P 2 3 1 2)) (gMul (gOfRat (sc A 3 0)) (P 3 0 1 2)) (gMul (gOfRat (sc A 3 1)) (P 3 1 1 2)) (gMul (gOfRat (sc A 3 2)) (P 3 2 1 2)) (gMul (gOfRat (sc A 3 3)) (P 3 3 1 2))
    (by rw [Pv_0_0_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_1_2]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_1_2]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 2)) (gI)) (gAdd (gMul (gOfRat (sc A 2 1)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 2 2)) (gOne)) (gZero))))) ((qAdd (sc A 1 1) (sc A 2 2), qSub (sc A 1 2) (sc A 2 1)) : GaussianRat) :=
    sp_col_12 (sc A 1 1) (sc A 1 2) (sc A 2 1) (sc A 2 2)
  have h4 : gEq ((qAdd (sc A 1 1) (sc A 2 2), qSub (sc A 1 2) (sc A 2 1)) : GaussianRat) (A 1 2) := by
    refine ⟨?_, ?_⟩
    · exact sp_half_add_swap (rp A 0 3) (rp A 1 2)
    · exact sp_dv_nn_sub (ip A 1 2) (ip A 0 3)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p21 (A : Mat4) (hA : IsHerm4 A) : gEq (A 2 1) (pComb (sc A) 2 1) := by
  have h1 := pComb_nested (sc A) 2 1
  have h2 := fold16D (gMul (gOfRat (sc A 0 0)) (P 0 0 2 1)) (gMul (gOfRat (sc A 0 1)) (P 0 1 2 1)) (gMul (gOfRat (sc A 0 2)) (P 0 2 2 1)) (gMul (gOfRat (sc A 0 3)) (P 0 3 2 1)) (gMul (gOfRat (sc A 1 0)) (P 1 0 2 1)) (gMul (gOfRat (sc A 1 1)) (P 1 1 2 1)) (gMul (gOfRat (sc A 1 2)) (P 1 2 2 1)) (gMul (gOfRat (sc A 1 3)) (P 1 3 2 1)) (gMul (gOfRat (sc A 2 0)) (P 2 0 2 1)) (gMul (gOfRat (sc A 2 1)) (P 2 1 2 1)) (gMul (gOfRat (sc A 2 2)) (P 2 2 2 1)) (gMul (gOfRat (sc A 2 3)) (P 2 3 2 1)) (gMul (gOfRat (sc A 3 0)) (P 3 0 2 1)) (gMul (gOfRat (sc A 3 1)) (P 3 1 2 1)) (gMul (gOfRat (sc A 3 2)) (P 3 2 2 1)) (gMul (gOfRat (sc A 3 3)) (P 3 3 2 1))
    (by rw [Pv_0_0_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_2_1]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_2_1]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 2)) ((gNeg gI))) (gAdd (gMul (gOfRat (sc A 2 1)) (gI)) (gAdd (gMul (gOfRat (sc A 2 2)) (gOne)) (gZero))))) ((qAdd (sc A 1 1) (sc A 2 2), qSub (sc A 2 1) (sc A 1 2)) : GaussianRat) :=
    sp_col_21 (sc A 1 1) (sc A 1 2) (sc A 2 1) (sc A 2 2)
  have h4 : gEq ((qAdd (sc A 1 1) (sc A 2 2), qSub (sc A 2 1) (sc A 1 2)) : GaussianRat) (A 2 1) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (sp_half_add_swap (rp A 0 3) (rp A 1 2)) (sp_herm_real A hA 1 2)
    · exact bt2_qEq_trans (sp_sub_neg (sc A 2 1) (sc A 1 2)) (bt2_qEq_trans (bt2m_qNeg_congr (sp_dv_nn_sub (ip A 1 2) (ip A 0 3))) (sp_herm_imag_neg A hA 1 2))
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
theorem p30 (A : Mat4) (hA : IsHerm4 A) : gEq (A 3 0) (pComb (sc A) 3 0) := by
  have h1 := pComb_nested (sc A) 3 0
  have h2 := fold16D (gMul (gOfRat (sc A 0 0)) (P 0 0 3 0)) (gMul (gOfRat (sc A 0 1)) (P 0 1 3 0)) (gMul (gOfRat (sc A 0 2)) (P 0 2 3 0)) (gMul (gOfRat (sc A 0 3)) (P 0 3 3 0)) (gMul (gOfRat (sc A 1 0)) (P 1 0 3 0)) (gMul (gOfRat (sc A 1 1)) (P 1 1 3 0)) (gMul (gOfRat (sc A 1 2)) (P 1 2 3 0)) (gMul (gOfRat (sc A 1 3)) (P 1 3 3 0)) (gMul (gOfRat (sc A 2 0)) (P 2 0 3 0)) (gMul (gOfRat (sc A 2 1)) (P 2 1 3 0)) (gMul (gOfRat (sc A 2 2)) (P 2 2 3 0)) (gMul (gOfRat (sc A 2 3)) (P 2 3 3 0)) (gMul (gOfRat (sc A 3 0)) (P 3 0 3 0)) (gMul (gOfRat (sc A 3 1)) (P 3 1 3 0)) (gMul (gOfRat (sc A 3 2)) (P 3 2 3 0)) (gMul (gOfRat (sc A 3 3)) (P 3 3 3 0))
    (by rw [Pv_0_0_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_1_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_2_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_0_3_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_0_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_1_3_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_0_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_2_3_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_0_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_1_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_2_3_0]; exact bt3_gMul_zero_r _)
    (by rw [Pv_3_3_3_0]; exact bt3_gMul_zero_r _)
  have h3 : gEq (gAdd (gMul (gOfRat (sc A 1 1)) (gOne)) (gAdd (gMul (gOfRat (sc A 1 2)) (gI)) (gAdd (gMul (gOfRat (sc A 2 1)) (gI)) (gAdd (gMul (gOfRat (sc A 2 2)) ((gNeg gOne))) (gZero))))) ((qSub (sc A 1 1) (sc A 2 2), qAdd (sc A 1 2) (sc A 2 1)) : GaussianRat) :=
    sp_col_30 (sc A 1 1) (sc A 1 2) (sc A 2 1) (sc A 2 2)
  have h4 : gEq ((qSub (sc A 1 1) (sc A 2 2), qAdd (sc A 1 2) (sc A 2 1)) : GaussianRat) (A 3 0) := by
    refine ⟨?_, ?_⟩
    · exact bt2_qEq_trans (sp_half_sub_x (rp A 0 3) (rp A 1 2)) (sp_herm_real A hA 0 3)
    · exact bt2_qEq_trans (sp_dv_nn_add (ip A 1 2) (ip A 0 3)) (sp_herm_imag_neg A hA 0 3)
  exact bt3_gEq_symm (bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4)))

/-! ### The span theorem -/

set_option maxHeartbeats 2000000 in
theorem sp_entry (A : Mat4) (hA : IsHerm4 A) (i j : Fin 4) : gEq (A i j) (pComb (sc A) i j) := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha4 with h0 | h1 | h2 | h3 <;> rcases hb4 with k0 | k1 | k2 | k3
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact p00 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact p01 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact p02 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact p03 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact p10 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact p11 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact p12 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact p13 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact p20 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact p21 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact p22 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact p23 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact p30 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact p31 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact p32 A hA
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact p33 A hA

set_option maxHeartbeats 2000000 in
theorem T_BT_3_3_pauli_span : T_BT_3_3_pauli_span_stmt := by
  intro A hA
  exact ⟨sc A, fun i j => sp_entry A hA i j⟩

end Qubiticks
