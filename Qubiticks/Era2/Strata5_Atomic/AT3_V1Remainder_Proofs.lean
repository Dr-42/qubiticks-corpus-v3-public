import Qubiticks.Era2.Strata5_Atomic.AT3_V1Remainder_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_LinAlg_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.3 - the V1 remainder: PROOFS.

Closes the six deferred lemmas of AT3_V1Remainder_Spec.lean exactly.  No choice
principle and no unproved goal anywhere; every polynomial share identity is
closed by reflection (qRing_eq / gRing_eq) or by explicit integer expansion, and
every finite computation by a closed decision.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Qubiticks
namespace AT3

open Qubiticks
open Qubiticks.RingKit

/-! ## Generic matrix equality helpers (polymorphic over the order) -/

theorem at3_mEq_refl {n : Nat} (A : GMat n) : mEq A A := fun i j => bt3_gEq_refl _
theorem at3_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)
theorem at3_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem at3_mAdd_congr {n : Nat} {A A' B B' : GMat n} (hA : mEq A A') (hB : mEq B B') :
    mEq (mAdd A B) (mAdd A' B') := fun i j => bt3_gAdd_congr (hA i j) (hB i j)

theorem at3_mMul_congr {n : Nat} {A A' B B' : GMat n} (hA : mEq A A') (hB : mEq B B') :
    mEq (mMul A B) (mMul A' B') :=
  fun i j => Qubiticks.QB0.qb0_foldr_congr (List.finRange n) (fun k => gMul (A i k) (B k j))
    (fun k => gMul (A' i k) (B' k j)) gZero (fun k _ => bt3_gMul_congr (hA i k) (hB k j))

/-! ## (1) The zig-zag fourth-moment rigidity ratio -/

theorem at3_pow_four (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : Nat) = 2 ^ 2 by decide]
  exact (Nat.pow_mul 2 2 k).symm

theorem at3_zigN_two (m : Nat) : zigN 2 m = 2 ^ (2 * m - 1) := by
  simp [zigN]

theorem at3_zigN_four (m : Nat) : zigN 4 m = 2 ^ (4 * m - 3) + 2 ^ (2 * m - 1) := by
  simp [zigN]

theorem at3_zigN_one (m : Nat) : zigN 1 m = 1 := by
  simp [zigN]

theorem T_AT3_zig_low : T_AT3_zig_low_stmt :=
  ⟨fun m _ => at3_zigN_two m, fun m => at3_zigN_one m⟩

theorem at3_zig_exp (m : Nat) : 2 * (m - 1) + (2 * m - 1) = 4 * m - 3 := by omega

theorem T_AT3_zig_ratio : T_AT3_zig_ratio_stmt := by
  intro m hm
  rw [at3_zigN_four m, at3_zigN_two m, at3_pow_four (m - 1), Nat.add_mul, Nat.one_mul]
  have hp : 2 ^ (2 * (m - 1)) * 2 ^ (2 * m - 1) = 2 ^ (4 * m - 3) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hp]

theorem T_AT3_zig_witness : T_AT3_zig_witness_stmt := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## (2) The sharp floor <= mid fuzziness bound -/

theorem at3_int_expand (n : Int) : (n + 1) * (2 * n + 1) = 2 * n * n + 3 * n + 1 := by
  have e1 : (n + 1) * (2 * n + 1) = (n + 1) * (2 * n) + (n + 1) * 1 := Int.mul_add _ _ _
  rw [e1, Int.mul_one]
  have e2 : (n + 1) * (2 * n) = ((n + 1) * 2) * n := (Int.mul_assoc _ _ _).symm
  rw [e2]
  have e3 : (n + 1) * 2 = 2 * (n + 1) := Int.mul_comm _ _
  rw [e3]
  have e4 : 2 * (n + 1) = 2 * n + 2 * 1 := Int.mul_add _ _ _
  rw [e4, Int.mul_one]
  have e5 : (2 * n + 2) * n = (2 * n) * n + 2 * n := Int.add_mul _ _ _
  rw [e5]
  omega

theorem at3_int_eq2 (n : Int) : (n + 1) * (2 * n + 1) + 3 * (n * n - n) = 5 * n * n + 1 := by
  rw [at3_int_expand n]
  have hs : 3 * (n * n - n) = (3 * n) * n - 3 * n := by
    rw [Int.mul_sub]
    congr 1
    exact (Int.mul_assoc 3 n n).symm
  rw [hs]
  have hfac : (2 * n) * n + (3 * n) * n = (5 * n) * n := by
    rw [← Int.add_mul]
    congr 1
    omega
  rw [← hfac]
  omega

theorem T_AT3_sharp_floor : T_AT3_sharp_floor_stmt := by
  intro n l hn hl0 hl
  refine ⟨?_, ?_, ?_⟩
  · have ha : (2 : Int) ≤ n + 1 := by omega
    have hb : (0 : Int) ≤ 2 * n + 1 := by omega
    have h1 : (2 : Int) * (2 * n + 1) ≤ (n + 1) * (2 * n + 1) :=
      Int.mul_le_mul_of_nonneg_right ha hb
    have h2 : (6 : Int) ≤ 2 * (2 * n + 1) := by omega
    exact Int.le_trans h2 h1
  · have hB : l + 1 ≤ n := by omega
    have hl1nn : (0 : Int) ≤ l + 1 := by omega
    have hnm1 : (0 : Int) ≤ n - 1 := by omega
    have hll : l * (l + 1) ≤ (n - 1) * n := by
      calc l * (l + 1) ≤ (n - 1) * (l + 1) := Int.mul_le_mul_of_nonneg_right hl hl1nn
        _ ≤ (n - 1) * n := Int.mul_le_mul_of_nonneg_left hB hnm1
    have hnn : (n - 1) * n = n * n - n := by
      rw [Int.sub_mul, Int.one_mul]
    have hll2 : l * (l + 1) ≤ n * n - n := by rw [← hnn]; exact hll
    have h3' : 3 * l * (l + 1) ≤ 3 * (n * n - n) := by
      have hthis : 3 * l * (l + 1) = 3 * (l * (l + 1)) := by rw [Int.mul_assoc]
      rw [hthis]
      exact Int.mul_le_mul_of_nonneg_left hll2 (by omega)
    have hsum : (n + 1) * (2 * n + 1) + 3 * l * (l + 1) ≤ 5 * n * n + 1 := by
      have hle := Int.add_le_add_left h3' ((n + 1) * (2 * n + 1))
      have heq := at3_int_eq2 n
      omega
    omega
  · have hnn0 : (0 : Int) ≤ 3 * l * (l + 1) := by
      have hA : (0 : Int) ≤ 3 * l := Int.mul_nonneg (by omega) hl0
      have hB2 : (0 : Int) ≤ l + 1 := by omega
      have hAb : 0 ≤ 3 * (l * (l + 1)) := Int.mul_nonneg (by omega) (Int.mul_nonneg hl0 hB2)
      have hthis : 3 * l * (l + 1) = 3 * (l * (l + 1)) := by rw [Int.mul_assoc]
      rw [hthis]; exact hAb
    omega

/-! ## (4) The width-bracket floor -/

theorem T_AT3_width_floor : T_AT3_width_floor_stmt := by
  intro tau htau
  show (1 : Int) * ((6 : Nat) : Int) ≤ (1 : Int) * (((2 * tau : Nat)) : Int)
  simp only [Int.one_mul]
  have h : 6 ≤ 2 * tau := by omega
  exact Int.ofNat_le.mpr h

/-! ## (5) Graph handshaking parity -/

theorem at3_list_sum_cons (x : Nat) (xs : List Nat) : (x :: xs).sum = x + xs.sum := rfl

theorem T_AT3_handshaking : T_AT3_handshaking_stmt := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rw [at3_list_sum_cons]
    cases hx with
    | inl h0 =>
        have hc : countOdd (x :: xs) = countOdd xs := by simp [countOdd, h0]
        rw [hc, Nat.add_mod, h0]
        have hs : ((0 + xs.sum % 2) % 2) = xs.sum % 2 := by omega
        rw [hs]
        exact ih
    | inr h1 =>
        have hc : countOdd (x :: xs) = countOdd xs + 1 := by simp [countOdd, h1]
        rw [hc, Nat.add_mod, h1, Nat.add_mod]
        omega

theorem T_AT3_handshaking_even : T_AT3_handshaking_even_stmt := by
  intro l hl
  have h := T_AT3_handshaking l
  rw [h] at hl
  exact hl

theorem at3_countOdd_eq3 (l : List Nat) (hin : ∀ x : Nat, x ∈ l → x = 0 ∨ x = 2 ∨ x = 3) :
    countOdd l = (l.filter (fun x => x = 3)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hsub : ∀ y : Nat, y ∈ xs → y = 0 ∨ y = 2 ∨ y = 3 :=
      fun y hy => hin y (List.Mem.tail x hy)
    have hix : x % 2 = 1 ∨ x % 2 ≠ 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · exact Or.inr (fun h => by rw [h0] at h; exact Nat.noConfusion h)
      · exact Or.inl h1
    rw [List.filter_cons]
    cases hix with
    | inl hod =>
        have hx3 : x = 3 := by
          rcases (hin x (List.Mem.head xs)) with h0 | h2 | h3
          · omega
          · omega
          · exact h3
        simp [hx3, countOdd, hod]
        rw [ih hsub]
    | inr hno =>
        have hx02 : x = 0 ∨ x = 2 := by
          rcases (hin x (List.Mem.head xs)) with h0 | h2 | h3
          · exact Or.inl h0
          · exact Or.inr h2
          · exact absurd (by omega : x % 2 = 1) hno
        cases hx02 with
        | inl h0 =>
            simp [h0, countOdd, hno]
            exact ih hsub
        | inr h2 =>
            simp [h2, countOdd, hno]
            exact ih hsub

theorem T_AT3_trivalent_top : T_AT3_trivalent_top_stmt := by
  intro l hl hin
  rw [← at3_countOdd_eq3 l hin]
  rw [← T_AT3_handshaking l]
  exact hl

/-! ## (3) The lepton price bound -/

/-- The integer-coefficient form: 4 eps (1 - 4 eps) = 4 eps - 16 eps^2. -/
theorem at3_lept_poly (eps : RatV3) :
    qEq (qMul qFour (qMul eps (qSub qOne (qMul qFour eps))))
      (qSub (qMul qFour eps) (qMul (qOfInt 16) (qMul eps eps))) :=
  qRing_eq (fun i => if i = 0 then eps else qZero)
    (RExpr.mul (RExpr.const 4)
      (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))))
    (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0))
      (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) rfl

/-- The binary-square expansion of 16 (e - w)(e - w). -/
theorem at3_16_sq_int (e w : RatV3) :
    qEq (qMul (qOfInt 16) (qMul (qSub e w) (qSub e w)))
      (qAdd (qSub (qMul (qOfInt 16) (qMul e e))
              (qMul (qOfInt 16) (qAdd (qMul e w) (qMul e w))))
            (qMul (qOfInt 16) (qMul w w))) :=
  qRing_eq (fun i => if i = 0 then e else w)
    (RExpr.mul (RExpr.const 16)
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
        (RExpr.sub (RExpr.var 0) (RExpr.var 1))))
    (RExpr.add
      (RExpr.sub (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
        (RExpr.mul (RExpr.const 16)
          (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 1))
            (RExpr.mul (RExpr.var 0) (RExpr.var 1)))))
      (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

/-- Two copies of eps/8 sum to eps/4. -/
theorem at3_two_eighth (eps : RatV3) :
    qEq (qAdd (qMul eps qEighth) (qMul eps qEighth)) (qMul qQuarter eps) := by
  have h1 : qEq (qAdd (qMul eps qEighth) (qMul eps qEighth))
      (qMul eps (qAdd qEighth qEighth)) :=
    qEq_symm (qMul_distrib eps qEighth qEighth)
  have h2 : qEq (qMul eps (qAdd qEighth qEighth)) (qMul eps qQuarter) :=
    qEq_congr_mul (qEq_refl eps) (by decide)
  have h3 : qEq (qMul eps qQuarter) (qMul qQuarter eps) := qMul_comm eps qQuarter
  exact qEq_trans h1 (qEq_trans h2 h3)

/-- 16 times (eps / 4) is 4 eps. -/
theorem at3_16_quarter (eps : RatV3) :
    qEq (qMul (qOfInt 16) (qMul qQuarter eps)) (qMul qFour eps) := by
  refine qEq_trans (qEq_symm (qMul_assoc (qOfInt 16) qQuarter eps)) ?_
  exact qEq_congr_mul (by decide) (qEq_refl eps)

/-- 16 (eps - 1/8)^2 = 16 eps^2 - 4 eps + 1/4. -/
theorem at3_16_sq (eps : RatV3) :
    qEq (qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth)))
      (qAdd (qSub (qMul (qOfInt 16) (qMul eps eps)) (qMul qFour eps)) qQuarter) := by
  refine qEq_trans (at3_16_sq_int eps qEighth) ?_
  have h1 : qEq (qMul (qOfInt 16) (qAdd (qMul eps qEighth) (qMul eps qEighth)))
      (qMul qFour eps) :=
    qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 16)) (at3_two_eighth eps))
      (at3_16_quarter eps)
  have h2 : qEq (qMul (qOfInt 16) (qMul qEighth qEighth)) qQuarter := by decide
  exact qEq_congr_add (qEq_congr_add (qEq_refl _) (qEq_congr_neg h1)) h2

/-- A difference is the negative of the swapped difference. -/
theorem at3_neg_sub_swap (a b : RatV3) : qEq (qSub a b) (qNeg (qSub b a)) :=
  qRing_eq (fun i => if i = 0 then a else b)
    (RExpr.sub (RExpr.var 0) (RExpr.var 1))
    (RExpr.neg (RExpr.sub (RExpr.var 1) (RExpr.var 0))) rfl

/-- The bridge: 4 eps - 16 eps^2 = 1/4 - ((16 eps^2 - 4 eps) + 1/4). -/
theorem at3_lept_bridge (eps : RatV3) :
    qEq (qSub (qMul qFour eps) (qMul (qOfInt 16) (qMul eps eps)))
      (qSub qQuarter
        (qAdd (qSub (qMul (qOfInt 16) (qMul eps eps)) (qMul qFour eps)) qQuarter)) :=
  qRing_eq (fun i => if i = 0 then eps else qQuarter)
    (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0))
      (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 0) (RExpr.var 0))))
    (RExpr.sub (RExpr.var 1)
      (RExpr.add
        (RExpr.sub (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
          (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
        (RExpr.var 1))) rfl

/-- The completed square: 4 eps (1 - 4 eps) = 1/4 - 16 (eps - 1/8)^2. -/
theorem T_AT3_lept_square : T_AT3_lept_square_stmt := by
  intro eps
  refine qEq_trans (at3_lept_poly eps) ?_
  refine qEq_trans (at3_lept_bridge eps) ?_
  exact qEq_congr_add (qEq_refl qQuarter) (qEq_congr_neg (qEq_symm (at3_16_sq eps)))

/-- A square of an integer is non-negative. -/
theorem at3_int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Subtracting a non-negative share does not increase a share. -/
theorem at3_sub_self_sub (a b : RatV3) : qEq (qSub a (qSub a b)) b :=
  qRing_eq (fun i => if i = 0 then a else b)
    (RExpr.sub (RExpr.var 0) (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
    (RExpr.var 1) rfl

theorem at3_le_sub_self (a b : RatV3) (h : qLe qZero b) : qLe (qSub a b) a :=
  qLe_of_qLe_qZero_qSub
    (bt2m_qLe_congr (qEq_refl qZero) (qEq_symm (at3_sub_self_sub a b)) h)

/-- The square term of the completed square is non-negative. -/
theorem at3_nonneg_T (eps : RatV3) :
    qLe qZero (qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth))) := by
  show (0 : Int) * ((qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth))).den : Int)
      ≤ (qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth))).num * (1 : Int)
  simp only [Int.zero_mul, Int.mul_one]
  show (0 : Int) ≤ (qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth))).num
  have h := at3_int_sq_nonneg (qSub eps qEighth).num
  show (0 : Int) ≤ 16 * ((qSub eps qEighth).num * (qSub eps qEighth).num)
  exact Int.mul_nonneg (by decide) h

/-- The bound: 4 eps (1 - 4 eps) <= 1/4. -/
theorem T_AT3_lept_bound : T_AT3_lept_bound_stmt := by
  intro eps _ _
  rw [qLe_congr (T_AT3_lept_square eps) (qEq_refl qQuarter)]
  exact at3_le_sub_self qQuarter (qMul (qOfInt 16)
    (qMul (qSub eps qEighth) (qSub eps qEighth))) (at3_nonneg_T eps)

/-- A share whose square vanishes is zero. -/
theorem at3_sq_zero (z : RatV3) (h : qEq (qMul z z) qZero) : qEq z qZero := by
  have hnum : z.num * z.num = 0 := by
    have hh := h
    unfold qEq qMul qZero at hh
    simpa using hh
  have hz : z.num = 0 := by
    rcases Int.mul_eq_zero.mp hnum with h0 | h0
    · exact h0
    · exact h0
  unfold qEq qZero
  simp only [Int.mul_one, Int.zero_mul]
  omega

/-- 16 w = 0 forces w = 0. -/
theorem at3_sixteen_mul_zero (w : RatV3) (h : qEq (qMul (qOfInt 16) w) qZero) :
    qEq w qZero := by
  have hnum : (16 : Int) * w.num = 0 := by
    have hh := h
    unfold qEq qMul qOfInt qZero at hh
    simpa using hh
  have hw : w.num = 0 := by
    rcases Int.mul_eq_zero.mp hnum with h0 | h0
    · exact absurd h0 (by decide)
    · exact h0
  unfold qEq qZero
  simp only [Int.mul_one, Int.zero_mul]
  omega

/-- a - T = a forces T = 0. -/
theorem at3_T_zero_of (a T : RatV3) (h : qEq (qSub a T) a) : qEq T qZero := by
  have hneg : qEq (qNeg T) qZero := by
    have h2 : qEq (qAdd (qSub a T) (qNeg a)) (qAdd a (qNeg a)) :=
      qEq_congr_add h (qEq_refl (qNeg a))
    have h3 : qEq (qAdd (qSub a T) (qNeg a)) (qNeg T) :=
      qRing_eq (fun i => if i = 0 then a else T)
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))
        (RExpr.neg (RExpr.var 1)) rfl
    have h4 : qEq (qAdd a (qNeg a)) qZero := qAdd_neg a
    exact qEq_trans (qEq_symm h3) (qEq_trans h2 h4)
  have hnum : -T.num = 0 := by
    have hh := hneg
    unfold qEq qNeg qZero at hh
    simpa using hh
  have hT : T.num = 0 := by omega
  unfold qEq qZero
  simp only [Int.mul_one, Int.zero_mul]
  omega

/-- eps - 1/8 = 0 forces eps = 1/8. -/
theorem at3_eps_of_sub_zero (eps : RatV3) (h : qEq (qSub eps qEighth) qZero) :
    qEq eps qEighth := by
  have h2 : qEq (qAdd (qSub eps qEighth) qEighth) (qAdd qZero qEighth) :=
    qEq_congr_add h (qEq_refl qEighth)
  have h3 : qEq (qAdd (qSub eps qEighth) qEighth) eps :=
    qRing_eq (fun i => if i = 0 then eps else qEighth)
      (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
      (RExpr.var 0) rfl
  have h4 : qEq (qAdd qZero qEighth) qEighth := by
    refine qEq_trans ?_ (qEq_refl qEighth)
    exact qEq_symm (qAdd_zero qEighth)
  exact qEq_trans (qEq_symm h3) (qEq_trans h2 h4)

/-- 4 * (1/8) * (1 - 4 * (1/8)) = 1/4. -/
theorem at3_eighth_value :
    qEq (qMul qFour (qMul qEighth (qSub qOne (qMul qFour qEighth)))) qQuarter := by
  decide

/-- Equality is attained exactly at eps = 1/8. -/
theorem T_AT3_lept_max : T_AT3_lept_max_stmt := by
  intro eps _ _ 
  constructor
  · intro heq
    have hT0 : qEq (qSub qQuarter
        (qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth)))) qQuarter :=
      qEq_trans (qEq_symm (T_AT3_lept_square eps)) heq
    have hT : qEq (qMul (qOfInt 16) (qMul (qSub eps qEighth) (qSub eps qEighth))) qZero :=
      at3_T_zero_of qQuarter _ hT0
    have hW : qEq (qMul (qSub eps qEighth) (qSub eps qEighth)) qZero :=
      at3_sixteen_mul_zero _ hT
    have hz : qEq (qSub eps qEighth) qZero := at3_sq_zero _ hW
    exact at3_eps_of_sub_zero eps hz
  · intro heps
    refine qEq_trans ?_ at3_eighth_value
    exact qEq_congr_mul (qEq_refl qFour)
      (qEq_congr_mul heps
        (qEq_congr_add (qEq_refl qOne) (qEq_congr_neg (qEq_congr_mul (qEq_refl qFour) heps))))

/-! ## (6) The compressed K4 tetrahedral floor Dirac operator -/

theorem at3_mNeg_congr {n : Nat} {A A' : GMat n} (hA : mEq A A') : mEq (mNeg A) (mNeg A') :=
  fun i j => bt3_gNeg_congr (hA i j)

theorem at3_gConj_gZero : gEq (gConj gZero) gZero := by decide

theorem at3_dagger_mZero : mEq (dagger (mZero 2)) (mZero 2) := by
  intro i j
  exact at3_gConj_gZero

theorem at3_mNeg_mZero : mEq (mNeg (mZero 2)) (mZero 2) := by
  intro i j
  exact bt3_gNeg_zero

theorem at3_mAdd_mZero_l {n : Nat} (M : GMat n) : mEq (mAdd (mZero n) M) M :=
  fun i j => bt3_gAdd_zero_l (M i j)

theorem at3_mAdd_mZero_r {n : Nat} (M : GMat n) : mEq (mAdd M (mZero n)) M :=
  fun i j => bt3_gAdd_zero_r (M i j)

/-- A right-nested sum of zeros is zero. -/
theorem at3_foldr_zero {α : Type} (L : List α) (f : α → GaussianRat)
    (h : ∀ x ∈ L, gEq (f x) gZero) :
    gEq (L.foldr (fun k a => gAdd (f k) a) gZero) gZero := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih =>
    exact bt3_gEq_trans
      (bt3_gAdd_congr (h x (List.Mem.head xs))
        (ih (fun y hy => h y (List.Mem.tail x hy))))
      (bt3_gAdd_zero_l gZero)

theorem at3_mMul_mZero_l (A : Mat2) : mEq (mMul (mZero 2) A) (mZero 2) := by
  intro i j
  have h : ∀ k ∈ List.finRange 2, gEq (gMul (mZero 2 i k) (A k j)) gZero :=
    fun k _ => bt3_gMul_zero_l (A k j)
  exact at3_foldr_zero (List.finRange 2) (fun k => gMul (mZero 2 i k) (A k j)) h

theorem at3_mMul_mZero_r (A : Mat2) : mEq (mMul A (mZero 2)) (mZero 2) := by
  intro i j
  have h : ∀ k ∈ List.finRange 2, gEq (gMul (A i k) (mZero 2 k j)) gZero :=
    fun k _ => bt3_gMul_zero_r (A i k)
  exact at3_foldr_zero (List.finRange 2) (fun k => gMul (A i k) (mZero 2 k j)) h

/-- The one-entry block: the diagonal edge block is zero, the edge block is the
identity (by the unitary transport law). -/
theorem at3_entry (U : UnitTransportC) (v w : Fin 4) :
    mEq (mMul (Dfloor U v w) (Dfloor U w v)) (if v = w then mZero 2 else I2) := by
  by_cases h : v = w
  · rw [if_pos h]
    have hd1 : Dfloor U v w = mZero 2 := by simp [Dfloor, h]
    have hd2 : Dfloor U w v = mZero 2 := by simp [Dfloor, h]
    rw [hd1, hd2]
    exact at3_mMul_mZero_l (mZero 2)
  · rw [if_neg h]
    have hd1 : Dfloor U v w = U.T v w := by simp [Dfloor, h]
    have hd2 : Dfloor U w v = U.T w v := by simp [Dfloor, Ne.symm h]
    rw [hd1, hd2]
    exact at3_mEq_trans
      (at3_mMul_congr (at3_mEq_refl (U.T v w)) (at3_mEq_symm (U.herm v w)))
      (U.unit v w)

theorem at3_mSum2_map_congr (L : List (Fin 4)) (f g : Fin 4 → Mat2)
    (h : ∀ x ∈ L, mEq (f x) (g x)) :
    mEq (mSum2 (L.map f)) (mSum2 (L.map g)) := by
  induction L with
  | nil => exact at3_mEq_refl _
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, mEq (f y) (g y) := fun y hy => h y (List.Mem.tail x hy)
    show mEq (mAdd (f x) (mSum2 (xs.map f))) (mAdd (g x) (mSum2 (xs.map g)))
    exact at3_mAdd_congr (h x (List.Mem.head xs)) (ih hxs)

/-- Concrete corners: a zero in one of the four slots still sums to 3 I2. -/
theorem at3_c0 :
    mEq (mAdd (mZero 2) (mAdd I2 (mAdd I2 I2))) (mScale (gOfRat qThree) I2) := by
  decide
theorem at3_c1 :
    mEq (mAdd I2 (mAdd (mZero 2) (mAdd I2 I2))) (mScale (gOfRat qThree) I2) := by
  decide
theorem at3_c2 :
    mEq (mAdd I2 (mAdd I2 (mAdd (mZero 2) I2))) (mScale (gOfRat qThree) I2) := by
  decide
theorem at3_c3 :
    mEq (mAdd I2 (mAdd I2 (mAdd I2 (mZero 2)))) (mScale (gOfRat qThree) I2) := by
  decide

/-- The diagonal block sum is 3 I2 (blockwise, no lists). -/
theorem at3_threeI2_diag (U : UnitTransportC) (v : Fin 4) :
    mEq (mAdd (mMul (Dfloor U v 0) (Dfloor U 0 v))
          (mAdd (mMul (Dfloor U v 1) (Dfloor U 1 v))
            (mAdd (mMul (Dfloor U v 2) (Dfloor U 2 v))
              (mMul (Dfloor U v 3) (Dfloor U 3 v)))))
      (mScale (gOfRat qThree) I2) := by
  refine at3_mEq_trans (at3_mAdd_congr (at3_entry U v 0)
    (at3_mAdd_congr (at3_entry U v 1)
      (at3_mAdd_congr (at3_entry U v 2) (at3_entry U v 3)))) ?_
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by revert v; decide
  rcases hv with h | h | h | h
  · rw [h]; exact at3_c0
  · rw [h]; exact at3_c1
  · rw [h]; exact at3_c2
  · rw [h]; exact at3_c3

/-- Hermiticity of the block operator. -/
theorem T_AT3_dirac_herm : T_AT3_dirac_herm_stmt := by
  intro U v w
  by_cases h : v = w
  · have hd1 : Dfloor U v w = mZero 2 := by simp [Dfloor, h]
    have hd2 : Dfloor U w v = mZero 2 := by simp [Dfloor, h]
    rw [hd1, hd2]
    exact at3_mEq_trans at3_dagger_mZero (at3_mEq_symm at3_dagger_mZero)
  · have hd1 : Dfloor U v w = U.T v w := by simp [Dfloor, h]
    have hd2 : Dfloor U w v = U.T w v := by simp [Dfloor, Ne.symm h]
    rw [hd1, hd2]
    exact U.herm v w

/-- Chiral anticommutation with the fibre chirality. -/
theorem T_AT3_dirac_chiral : T_AT3_dirac_chiral_stmt := by
  intro U v w
  by_cases h : v = w
  · have hd1 : Dfloor U v w = mZero 2 := by simp [Dfloor, h]
    rw [hd1]
    have hL : mEq (mMul gammaBase (mZero 2)) (mZero 2) := at3_mMul_mZero_r gammaBase
    have hR : mEq (mMul (mZero 2) gammaBase) (mZero 2) := at3_mMul_mZero_l gammaBase
    have hRn : mEq (mNeg (mMul (mZero 2) gammaBase)) (mZero 2) :=
      at3_mEq_trans (at3_mNeg_congr hR) at3_mNeg_mZero
    exact at3_mEq_trans hL (at3_mEq_symm hRn)
  · have hd1 : Dfloor U v w = U.T v w := by simp [Dfloor, h]
    rw [hd1]
    exact U.anti v w

/-- Every vertex of K4 has degree three. -/
theorem T_AT3_degree3 : T_AT3_degree3_stmt := by
  unfold T_AT3_degree3_stmt
  decide

/-- The exact Weitzenboeck square diagonal: Dfloor^2 on the diagonal is 3 I2. -/
theorem T_AT3_weitzen_square : T_AT3_weitzen_square_stmt := by
  intro U v
  exact at3_threeI2_diag U v

/-- Each two-path candidate block equals the corresponding matrix product. -/
theorem at3_pathblock (U : UnitTransportC) (v z : Fin 4) :
    ∀ w : Fin 4, mEq (mMul (Dfloor U v w) (Dfloor U w z)) (pathBlock U v z w) := by
  intro w
  by_cases hwv : w = v
  · have hd : Dfloor U v w = mZero 2 := by simp [Dfloor, hwv]
    rw [hd, show pathBlock U v z w = mZero 2 by simp [pathBlock, hwv]]
    exact at3_mMul_mZero_l (Dfloor U w z)
  · by_cases hwz : w = z
    · have hdw : Dfloor U w z = mZero 2 := by simp [Dfloor, hwz]
      rw [hdw, show pathBlock U v z w = mZero 2 by simp [pathBlock, hwz]]
      exact at3_mMul_mZero_r (Dfloor U v w)
    · have hdwv : Dfloor U v w = U.T v w := by simp [Dfloor, Ne.symm hwv]
      have hdwz : Dfloor U w z = U.T w z := by simp [Dfloor, hwz]
      rw [hdwv, hdwz, show pathBlock U v z w = mMul (U.T v w) (U.T w z) by
        simp [pathBlock, hwv, hwz]]
      exact at3_mEq_refl _

/-- The triangle two-path block sum. -/
theorem T_AT3_twopath : T_AT3_twopath_stmt := by
  intro U v z hvz
  unfold blockMul
  exact at3_mAdd_congr (at3_pathblock U v z 0)
    (at3_mAdd_congr (at3_pathblock U v z 1)
      (at3_mAdd_congr (at3_pathblock U v z 2) (at3_pathblock U v z 3)))

end AT3
end Qubiticks