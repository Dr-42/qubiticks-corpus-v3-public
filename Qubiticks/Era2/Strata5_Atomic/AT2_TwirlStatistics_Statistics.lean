import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - auxiliary proof file: the statistics layer.

Exchange signs, the baryon parity criterion, exterior-algebra exclusion, shell
sums, and the drag statistics-flip law with the exact 2x2 matrices.
-/

set_option maxHeartbeats 16000000

namespace Qubiticks

namespace AT2

open QB0

theorem mEq_refl {n : Nat} (A : GMat n) : mEq A A := fun _ _ => bt3_gEq_refl _

theorem mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

/-! ### Exchange sign -/

theorem eps_mul : eps_mul_stmt := by
  intro m n
  induction n with
  | zero =>
    show epsNat (m + 0) = epsNat m * epsNat 0
    rw [Nat.add_zero]
    show epsNat m = epsNat m * 1
    rw [Int.mul_one]
  | succ n ih =>
    show epsNat (m + (n + 1)) = epsNat m * (-(epsNat n))
    rw [Nat.add_succ]
    show -(epsNat (m + n)) = epsNat m * (-(epsNat n))
    rw [ih]
    exact Int.neg_mul_eq_mul_neg (epsNat m) (epsNat n)

theorem epsNat_val : ∀ k : Nat, epsNat k = 1 ∨ epsNat k = -1 := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · right; show -(epsNat k) = -1; rw [h]
    · left; show -(epsNat k) = 1; rw [h]; decide

theorem epsNat_sq (k : Nat) : epsNat k * epsNat k = 1 := by
  rcases epsNat_val k with h | h <;> rw [h] <;> decide

theorem epsNat_two_mul (k : Nat) : epsNat (2 * k) = 1 := by
  rw [Nat.two_mul, eps_mul]
  exact epsNat_sq k

theorem epsNat_neg_iff_odd (k : Nat) : epsNat k = -1 ↔ k % 2 = 1 := by
  have hdecomp : k = 2 * (k / 2) + k % 2 := by
    exact (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have hk : k = 2 * (k / 2) := by omega
    have hpos : epsNat k = 1 := by
      rw [hk]
      exact epsNat_two_mul (k / 2)
    rw [hpos]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; rw [h0] at h; exact absurd h (by decide)
  · have hk : k = 2 * (k / 2) + 1 := by omega
    have hneg : epsNat k = -1 := by
      rw [hk, eps_mul, epsNat_two_mul]
      decide
    rw [hneg]
    constructor
    · intro _; exact h1
    · intro _; rfl

theorem eps_meson : eps_meson_stmt := by
  intro k dP
  refine ⟨rfl, ?_, ?_⟩
  · show epsNat (2 * k + dP) = epsNat dP
    rw [eps_mul (2 * k) dP, epsNat_two_mul, Int.one_mul]
  · intro h; rw [h]; rfl

/-! ### Baryon parity and the floor sector -/

/-- The sign of a Bool: true means -1, false means +1. -/
def signB (b : Bool) : Int := if b then -1 else 1

theorem epsNat_eq_signB (k : Nat) : epsNat k = signB (oddBool k) := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have hb : oddBool k = false := by
      unfold oddBool
      rw [h0]
      decide
    have hval : epsNat k = 1 := by
      rcases epsNat_val k with h | h
      · exact h
      · exfalso
        have hodd := (epsNat_neg_iff_odd k).mp h
        rw [h0] at hodd
        exact absurd hodd (by decide)
    rw [hb, hval]
    rfl
  · have hb : oddBool k = true := by
      unfold oddBool
      rw [h1]
      decide
    have hval : epsNat k = -1 := (epsNat_neg_iff_odd k).mpr h1
    rw [hb, hval]
    rfl

theorem signB_three (p q r : Bool) :
    signB p * signB q * signB r = -1 ↔
      (((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) = 1) ∨
       ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) = 3)) := by
  cases p <;> cases q <;> cases r <;> decide

theorem eps_baryon : eps_baryon_stmt := by
  intro k1 k2 k3
  have hmul : epsBaryon k1 k2 k3 = epsNat k1 * epsNat k2 * epsNat k3 := by
    unfold epsBaryon
    rw [eps_mul (k1 + k2) k3, eps_mul k1 k2]
  rw [hmul, epsNat_eq_signB k1, epsNat_eq_signB k2, epsNat_eq_signB k3]
  unfold oddWindCount
  exact signB_three (oddBool k1) (oddBool k2) (oddBool k3)

theorem eps_baryon_floor : eps_baryon_floor_stmt := by
  unfold eps_baryon_floor_stmt
  constructor
  · decide
  · unfold spinOfWinding qThreeHalves
    decide

/-! ### Exterior algebra, shell capacity and shell sums -/

theorem wedge_exclusion : wedge_exclusion_stmt := by
  unfold wedge_exclusion_stmt wedgeDim
  decide

theorem shell_capacity : shell_capacity_stmt := by
  intro n
  rfl

theorem shell_sum : shell_sum_stmt := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumOdd n + (2 * n + 1) = (n + 1) * (n + 1)
    rw [ih]
    have h1 : (n + 1) * (n + 1) = n * n + n + (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    rw [h1, Nat.add_assoc]
    have h2 : 2 * n + 1 = n + (n + 1) := by
      rw [Nat.two_mul, Nat.add_assoc]
    rw [h2]

/-! ### Exact 2x2 diagonal and off-diagonal matrices -/

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases h0 : i.val = 0
  · left; exact Fin.ext h0
  · right; apply Fin.ext; omega

theorem diag2_00 (a b : GaussianRat) : gEq (diag2 a b 0 0) a := by
  unfold diag2
  rw [ite_eq_left (by decide : (0 : Fin 2).val = 0 ∧ (0 : Fin 2).val = 0)]
  exact bt3_gEq_refl a

theorem diag2_11 (a b : GaussianRat) : gEq (diag2 a b 1 1) b := by
  unfold diag2
  rw [ite_eq_right (by decide : ¬ ((1 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 0))]
  rw [ite_eq_left (by decide : (1 : Fin 2).val = 1 ∧ (1 : Fin 2).val = 1)]
  exact bt3_gEq_refl b

theorem diag2_01 (a b : GaussianRat) : gEq (diag2 a b 0 1) gZero := by
  unfold diag2
  rw [ite_eq_right (by decide : ¬ ((0 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 0))]
  rw [ite_eq_right (by decide : ¬ ((0 : Fin 2).val = 1 ∧ (1 : Fin 2).val = 1))]
  exact bt3_gEq_refl gZero

theorem diag2_10 (a b : GaussianRat) : gEq (diag2 a b 1 0) gZero := by
  unfold diag2
  rw [ite_eq_right (by decide : ¬ ((1 : Fin 2).val = 0 ∧ (0 : Fin 2).val = 0))]
  rw [ite_eq_right (by decide : ¬ ((1 : Fin 2).val = 1 ∧ (0 : Fin 2).val = 1))]
  exact bt3_gEq_refl gZero

/-- A fixed off-diagonal 2x2 matrix: entries u at (0,1) and v at (1,0). -/
def offDiag (u v : GaussianRat) : Mat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then u
    else if i.val = 1 ∧ j.val = 0 then v
    else gZero

theorem offDiag_01 (u v : GaussianRat) : gEq (offDiag u v 0 1) u := by
  unfold offDiag
  rw [ite_eq_left (by decide : (0 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 1)]
  exact bt3_gEq_refl u

theorem offDiag_10 (u v : GaussianRat) : gEq (offDiag u v 1 0) v := by
  unfold offDiag
  rw [ite_eq_right (by decide : ¬ ((1 : Fin 2).val = 0 ∧ (0 : Fin 2).val = 1))]
  rw [ite_eq_left (by decide : (1 : Fin 2).val = 1 ∧ (0 : Fin 2).val = 0)]
  exact bt3_gEq_refl v

theorem offDiag_00 (u v : GaussianRat) : gEq (offDiag u v 0 0) gZero := by
  unfold offDiag
  rw [ite_eq_right (by decide : ¬ ((0 : Fin 2).val = 0 ∧ (0 : Fin 2).val = 1))]
  rw [ite_eq_right (by decide : ¬ ((0 : Fin 2).val = 1 ∧ (0 : Fin 2).val = 0))]
  exact bt3_gEq_refl gZero

theorem offDiag_11 (u v : GaussianRat) : gEq (offDiag u v 1 1) gZero := by
  unfold offDiag
  rw [ite_eq_right (by decide : ¬ ((1 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 1))]
  rw [ite_eq_right (by decide : ¬ ((1 : Fin 2).val = 1 ∧ (1 : Fin 2).val = 0))]
  exact bt3_gEq_refl gZero

theorem diag2_congr {a a' b b' : GaussianRat} (ha : gEq a a') (hb : gEq b b') :
    mEq (diag2 a b) (diag2 a' b') := by
  intro i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · exact bt3_gEq_trans (diag2_00 a b)
      (bt3_gEq_trans ha (bt3_gEq_symm (diag2_00 a' b')))
  · exact bt3_gEq_trans (diag2_01 a b)
      (bt3_gEq_trans (bt3_gEq_refl gZero) (bt3_gEq_symm (diag2_01 a' b')))
  · exact bt3_gEq_trans (diag2_10 a b)
      (bt3_gEq_trans (bt3_gEq_refl gZero) (bt3_gEq_symm (diag2_10 a' b')))
  · exact bt3_gEq_trans (diag2_11 a b)
      (bt3_gEq_trans hb (bt3_gEq_symm (diag2_11 a' b')))

/-! ### The explicit 2x2 product formula -/

def mul2 (A B : Mat2) : Mat2 := fun i j =>
  gAdd (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j))

theorem mul2_eq_mMul (A B : Mat2) : mEq (mul2 A B) (mMul A B) := by
  intro i j
  have hfin : List.finRange 2 = [0, 1] := by decide
  unfold mul2 mMul
  rw [hfin]
  exact bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gEq_symm (bt3_gAdd_zero_r _))

theorem mul2_congr {A A' B B' : Mat2} (hA : mEq A A') (hB : mEq B B') :
    mEq (mul2 A B) (mul2 A' B') := by
  intro i j
  exact bt3_gAdd_congr (bt3_gMul_congr (hA i 0) (hB 0 j))
    (bt3_gMul_congr (hA i 1) (hB 1 j))

theorem mMul2_congr {A A' B B' : Mat2} (hA : mEq A A') (hB : mEq B B') :
    mEq (mMul A B) (mMul A' B') := by
  intro i j
  exact qb0_foldr_congr (List.finRange 2)
    (fun k => gMul (A i k) (B k j))
    (fun k => gMul (A' i k) (B' k j)) gZero
    (fun k _ => bt3_gMul_congr (hA i k) (hB k j))

theorem mMul2_eq_mul2 (A B C : Mat2) :
    mEq (mMul (mMul A B) C) (mul2 (mul2 A B) C) := by
  refine mEq_trans
    (mMul2_congr (mEq_symm (mul2_eq_mMul A B)) (mEq_refl C)) ?_
  exact mEq_symm (mul2_eq_mMul (mul2 A B) C)

theorem mul2_diag2 (a b c d : GaussianRat) :
    mEq (mul2 (diag2 a b) (diag2 c d)) (diag2 (gMul a c) (gMul b d)) := by
  intro i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gMul_congr (diag2_00 a b) (diag2_00 c d))
      (bt3_gEq_trans (bt3_gMul_congr (diag2_01 a b) (diag2_10 c d))
        (bt3_gMul_zero_l gZero))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_r (gMul a c)) ?_
    exact bt3_gEq_symm (diag2_00 (gMul a c) (gMul b d))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (diag2_00 a b) (diag2_01 c d))
        (bt3_gMul_zero_r a))
      (bt3_gEq_trans (bt3_gMul_congr (diag2_01 a b) (diag2_11 c d))
        (bt3_gMul_zero_l d))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l gZero) ?_
    exact bt3_gEq_symm (diag2_01 (gMul a c) (gMul b d))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (diag2_10 a b) (diag2_00 c d))
        (bt3_gMul_zero_l c))
      (bt3_gEq_trans (bt3_gMul_congr (diag2_11 a b) (diag2_10 c d))
        (bt3_gMul_zero_r b))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l gZero) ?_
    exact bt3_gEq_symm (diag2_10 (gMul a c) (gMul b d))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (diag2_10 a b) (diag2_01 c d))
        (bt3_gMul_zero_l gZero))
      (bt3_gMul_congr (diag2_11 a b) (diag2_11 c d))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l (gMul b d)) ?_
    exact bt3_gEq_symm (diag2_11 (gMul a c) (gMul b d))

theorem mul2_offDiag_diag2 (u v a b : GaussianRat) :
    mEq (mul2 (offDiag u v) (diag2 a b)) (offDiag (gMul u b) (gMul v a)) := by
  intro i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_00 u v) (diag2_00 a b))
        (bt3_gMul_zero_l a))
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_01 u v) (diag2_10 a b))
        (bt3_gMul_zero_r u))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l gZero) ?_
    exact bt3_gEq_symm (offDiag_00 (gMul u b) (gMul v a))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_00 u v) (diag2_01 a b))
        (bt3_gMul_zero_l gZero))
      (bt3_gMul_congr (offDiag_01 u v) (diag2_11 a b))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l (gMul u b)) ?_
    exact bt3_gEq_symm (offDiag_01 (gMul u b) (gMul v a))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gMul_congr (offDiag_10 u v) (diag2_00 a b))
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_11 u v) (diag2_10 a b))
        (bt3_gMul_zero_l gZero))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_r (gMul v a)) ?_
    exact bt3_gEq_symm (offDiag_10 (gMul u b) (gMul v a))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_10 u v) (diag2_01 a b))
        (bt3_gMul_zero_r v))
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_11 u v) (diag2_11 a b))
        (bt3_gMul_zero_l b))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l gZero) ?_
    exact bt3_gEq_symm (offDiag_11 (gMul u b) (gMul v a))

theorem mul2_offDiag_offDiag (u v p q : GaussianRat) :
    mEq (mul2 (offDiag u v) (offDiag p q)) (diag2 (gMul u q) (gMul v p)) := by
  intro i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_00 u v) (offDiag_00 p q))
        (bt3_gMul_zero_l gZero))
      (bt3_gMul_congr (offDiag_01 u v) (offDiag_10 p q))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l (gMul u q)) ?_
    exact bt3_gEq_symm (diag2_00 (gMul u q) (gMul v p))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_00 u v) (offDiag_01 p q))
        (bt3_gMul_zero_l p))
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_01 u v) (offDiag_11 p q))
        (bt3_gMul_zero_r u))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l gZero) ?_
    exact bt3_gEq_symm (diag2_01 (gMul u q) (gMul v p))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_10 u v) (offDiag_00 p q))
        (bt3_gMul_zero_r v))
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_11 u v) (offDiag_10 p q))
        (bt3_gMul_zero_l q))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_l gZero) ?_
    exact bt3_gEq_symm (diag2_10 (gMul u q) (gMul v p))
  · unfold mul2
    refine bt3_gEq_trans (bt3_gAdd_congr
      (bt3_gMul_congr (offDiag_10 u v) (offDiag_01 p q))
      (bt3_gEq_trans (bt3_gMul_congr (offDiag_11 u v) (offDiag_11 p q))
        (bt3_gMul_zero_l gZero))) ?_
    refine bt3_gEq_trans (bt3_gAdd_zero_r (gMul v p)) ?_
    exact bt3_gEq_symm (diag2_11 (gMul u q) (gMul v p))

theorem mul2_offDiag_diag2_offDiag (u v a b : GaussianRat) :
    mEq (mul2 (mul2 (offDiag u v) (diag2 a b)) (offDiag u v))
      (diag2 (gMul (gMul u b) v) (gMul (gMul v a) u)) := by
  refine mEq_trans
    (mul2_congr (mul2_offDiag_diag2 u v a b) (mEq_refl (offDiag u v))) ?_
  exact mul2_offDiag_offDiag (gMul u b) (gMul v a) u v

/-! ### Powers of i and the diagonal drag matrix -/

theorem mod4_cases (n : Nat) :
    n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  have h : n % 4 < 4 := Nat.mod_lt n (by decide : 0 < 4)
  omega

theorem iPow_mod0 (k : Nat) (h : k % 4 = 0) : iPow k = gOne := by
  unfold iPow
  rw [h]
  rw [ite_eq_left rfl]

theorem iPow_mod1 (k : Nat) (h : k % 4 = 1) : iPow k = gI := by
  unfold iPow
  rw [h]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

theorem iPow_mod2 (k : Nat) (h : k % 4 = 2) : iPow k = gNeg gOne := by
  unfold iPow
  rw [h]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

theorem iPow_mod3 (k : Nat) (h : k % 4 = 3) : iPow k = gNeg gI := by
  unfold iPow
  rw [h]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]

theorem iPow_unitary (k : Nat) :
    gEq (gMul (iPow k) (gConj (iPow k))) gOne := by
  rcases mod4_cases k with h | h | h | h
  · rw [iPow_mod0 k h]; decide
  · rw [iPow_mod1 k h]; decide
  · rw [iPow_mod2 k h]; decide
  · rw [iPow_mod3 k h]; decide

theorem I2_diag2 : mEq I2 (diag2 gOne gOne) := by decide

theorem drag_inverse : drag_inverse_stmt := by
  intro Theta
  have ha : gEq (gMul (iPow Theta) (gConj (iPow Theta))) gOne := iPow_unitary Theta
  have hb : gEq (gMul (gConj (iPow Theta)) (iPow Theta)) gOne :=
    bt3_gEq_trans (bt3_gMul_comm_l (gConj (iPow Theta)) (iPow Theta)) ha
  constructor
  · refine mEq_trans
      (mEq_symm (mul2_eq_mMul (D_drag Theta) (D_dragInv Theta))) ?_
    refine mEq_trans
      (mul2_diag2 (iPow Theta) (gConj (iPow Theta))
        (gConj (iPow Theta)) (iPow Theta)) ?_
    refine mEq_trans (diag2_congr ha hb) ?_
    exact mEq_symm I2_diag2
  · refine mEq_trans
      (mEq_symm (mul2_eq_mMul (D_dragInv Theta) (D_drag Theta))) ?_
    refine mEq_trans
      (mul2_diag2 (gConj (iPow Theta)) (iPow Theta)
        (iPow Theta) (gConj (iPow Theta))) ?_
    refine mEq_trans (diag2_congr hb ha) ?_
    exact mEq_symm I2_diag2

/-! ### Conjugation by chirality and omega -/

theorem gI_negI : gEq (gMul gI (gNeg gI)) gOne := by decide

theorem gNegI_I : gEq (gMul (gNeg gI) gI) gOne := by decide

theorem gI_sandwich (z : GaussianRat) :
    gEq (gMul (gMul gI z) (gNeg gI)) z := by
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_comm_l gI z) (bt3_gEq_refl (gNeg gI))) ?_
  refine bt3_gEq_trans (bt3_gMul_assoc_l z gI (gNeg gI)) ?_
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl z) gI_negI) ?_
  exact bt3_gMul_one_r z

theorem gNegI_sandwich (z : GaussianRat) :
    gEq (gMul (gMul (gNeg gI) z) gI) z := by
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_comm_l (gNeg gI) z) (bt3_gEq_refl gI)) ?_
  refine bt3_gEq_trans (bt3_gMul_assoc_l z (gNeg gI) gI) ?_
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl z) gNegI_I) ?_
  exact bt3_gMul_one_r z

theorem gOne_sandwich (z : GaussianRat) :
    gEq (gMul (gMul gOne z) gOne) z := by
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_one_l z) (bt3_gEq_refl gOne)) ?_
  exact bt3_gMul_one_r z

theorem hatChi_eq : mEq LP1.hatChi (offDiag gI (gNeg gI)) := by
  decide

theorem hatOmega_eq : mEq LP1.hatOmega (offDiag gOne gOne) := by
  decide

theorem drag_flip : drag_flip_stmt := by
  intro Theta
  constructor
  · have h1 : mEq (mMul (mMul LP1.hatChi (D_drag Theta)) LP1.hatChi)
        (mMul (mMul (offDiag gI (gNeg gI)) (D_drag Theta))
              (offDiag gI (gNeg gI))) :=
      mMul2_congr (mMul2_congr hatChi_eq (mEq_refl (D_drag Theta))) hatChi_eq
    refine mEq_trans h1 ?_
    refine mEq_trans
      (mMul2_eq_mul2 (offDiag gI (gNeg gI)) (D_drag Theta) (offDiag gI (gNeg gI))) ?_
    refine mEq_trans
      (mul2_offDiag_diag2_offDiag gI (gNeg gI)
        (iPow Theta) (gConj (iPow Theta))) ?_
    exact diag2_congr (gI_sandwich (gConj (iPow Theta)))
      (gNegI_sandwich (iPow Theta))
  · have h1 : mEq (mMul (mMul LP1.hatOmega (D_drag Theta)) LP1.hatOmega)
        (mMul (mMul (offDiag gOne gOne) (D_drag Theta))
              (offDiag gOne gOne)) :=
      mMul2_congr (mMul2_congr hatOmega_eq (mEq_refl (D_drag Theta))) hatOmega_eq
    refine mEq_trans h1 ?_
    refine mEq_trans
      (mMul2_eq_mul2 (offDiag gOne gOne) (D_drag Theta) (offDiag gOne gOne)) ?_
    refine mEq_trans
      (mul2_offDiag_diag2_offDiag gOne gOne
        (iPow Theta) (gConj (iPow Theta))) ?_
    exact diag2_congr (gOne_sandwich (gConj (iPow Theta)))
      (gOne_sandwich (iPow Theta))

/-! ### The statistics flip -/

theorem ipow_conj_equal_iff_mod4 (k : Nat) :
    gEq (iPow k) (gConj (iPow k)) ↔ (k % 4 = 0 ∨ k % 4 = 2) := by
  rcases mod4_cases k with h | h | h | h
  · have heq : gEq (iPow k) (gConj (iPow k)) := by
      rw [iPow_mod0 k h]
      decide
    exact ⟨fun _ => Or.inl h, fun _ => heq⟩
  · have hne : ¬ gEq (iPow k) (gConj (iPow k)) := by
      rw [iPow_mod1 k h]
      decide
    exact ⟨fun he => absurd he hne, fun hmod => by
      rcases hmod with h0 | h2m
      · rw [h0] at h; exact absurd h (by decide)
      · rw [h2m] at h; exact absurd h (by decide)⟩
  · have heq : gEq (iPow k) (gConj (iPow k)) := by
      rw [iPow_mod2 k h]
      decide
    exact ⟨fun _ => Or.inr h, fun _ => heq⟩
  · have hne : ¬ gEq (iPow k) (gConj (iPow k)) := by
      rw [iPow_mod3 k h]
      decide
    exact ⟨fun he => absurd he hne, fun hmod => by
      rcases hmod with h0 | h2m
      · rw [h0] at h; exact absurd h (by decide)
      · rw [h2m] at h; exact absurd h (by decide)⟩

theorem mod4_even_iff_mod2 (k : Nat) :
    (k % 4 = 0 ∨ k % 4 = 2) ↔ k % 2 = 0 := by
  have h2 : (k % 4) % 2 = k % 2 := Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)
  rcases mod4_cases k with h | h | h | h
  · rw [h] at h2
    constructor
    · intro _; rw [← h2]
    · intro _; exact Or.inl h
  · rw [h] at h2
    constructor
    · intro hmod
      rcases hmod with h0 | h2m
      · rw [h0] at h; exact absurd h (by decide)
      · rw [h2m] at h; exact absurd h (by decide)
    · intro hk
      exfalso
      have hk1 : k % 2 = 1 := by rw [← h2]
      rw [hk] at hk1
      exact absurd hk1 (by decide)
  · rw [h] at h2
    constructor
    · intro _; rw [← h2]
    · intro _; exact Or.inr h
  · rw [h] at h2
    constructor
    · intro hmod
      rcases hmod with h0 | h2m
      · rw [h0] at h; exact absurd h (by decide)
      · rw [h2m] at h; exact absurd h (by decide)
    · intro hk
      exfalso
      have hk1 : k % 2 = 1 := by rw [← h2]
      rw [hk] at hk1
      exact absurd hk1 (by decide)

theorem drag_statistics_flip : drag_statistics_flip_stmt := by
  intro Theta
  unfold epsPlus epsMinus
  rw [ipow_conj_equal_iff_mod4 Theta, mod4_even_iff_mod2 Theta]
  exact Nat.mod_two_ne_zero

end AT2

end Qubiticks
