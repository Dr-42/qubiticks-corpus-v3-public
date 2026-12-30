import Qubiticks.Era0.Strata0_Bitic.BT2_Cut_Proofs

/-!
Era 0 • Stratum 1 (Qubitic) — a positive rational square between two separated
non-negative rationals.

Scale both endpoints to a common natural denominator, choose a natural counter
large enough that the gap dominates the cross term, set the numerator to one
plus the natural square root, and return the corresponding rational.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Qubiticks

namespace QB1RatSq


/-- Every natural number has a natural integer square root, proved by induction
without the classical square-root lemmas. -/
theorem nat_sqrt_exists (n : Nat) :
    ∃ k : Nat, k * k ≤ n ∧ n < (k + 1) * (k + 1) := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_refl 0, by decide⟩
  | succ n ih =>
    rcases ih with ⟨k, hk_le, hk_lt⟩
    by_cases h : n + 1 = (k + 1) * (k + 1)
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [h]
        exact Nat.le_refl _
      · rw [h]
        have h1 : (k + 1) * (k + 1) ≤ (k + 1) * (k + 2) :=
          Nat.mul_le_mul_left (k + 1) (Nat.le_succ (k + 1))
        have h2 : (k + 1) * (k + 2) < (k + 2) * (k + 2) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (k + 1)) (Nat.succ_pos (k + 1))
        exact Nat.lt_of_le_of_lt h1 h2
    · refine ⟨k, Nat.le_trans hk_le (Nat.le_add_right n 1), ?_⟩
      have hle : n + 1 ≤ (k + 1) * (k + 1) := Nat.succ_le_of_lt hk_lt
      exact Nat.lt_of_le_of_ne hle h

theorem rat_sq_between {q r : RatV3} (hq : qLe qZero q) (hqr : qLt q r) :
    ∃ a : RatV3, qLt qZero a ∧ qLt q (qMul a a) ∧ qLt (qMul a a) r := by
  have hq_nonneg : (0 : Int) ≤ q.num := by
    have h := hq
    simp only [qLe, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] at h
    exact h
  have hq_den_pos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
  have hr_den_pos : (0 : Int) < (r.den : Int) := Int.natCast_pos.mpr r.den_pos
  have hqr' : q.num * (r.den : Int) < r.num * (q.den : Int) := hqr
  have hr_num_pos : (0 : Int) < r.num := by
    refine Int.lt_of_not_ge ?_
    intro hle
    have hmul : r.num * (q.den : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hq_den_pos)
    have hqrd : (0 : Int) ≤ q.num * (r.den : Int) :=
      Int.mul_nonneg hq_nonneg (Int.le_of_lt hr_den_pos)
    omega

  let bN : Nat := q.den * r.den
  let aN : Nat := q.num.natAbs * r.den
  let cN : Nat := r.num.natAbs * q.den
  have hbN_pos : 0 < bN := by
    dsimp only [bN]
    exact Nat.mul_pos q.den_pos r.den_pos
  have hQnum_cast : ((q.num.natAbs : Nat) : Int) = q.num :=
    Int.natAbs_of_nonneg hq_nonneg
  have hRnum_cast : ((r.num.natAbs : Nat) : Int) = r.num :=
    Int.natAbs_of_nonneg (Int.le_of_lt hr_num_pos)
  have haN_lt_cN : aN < cN := by
    rw [← Int.ofNat_lt]
    simp only [aN, cN, Int.natCast_mul, hQnum_cast, hRnum_cast]
    exact hqr'

  let D : Nat := cN - aN
  have hDpos : 0 < D := by
    dsimp only [D]
    exact Nat.sub_pos_of_lt haN_lt_cN

  let bound : RatV3 :=
    ⟨((2 * aN * bN + 1 : Nat) : Int), D * bN, Nat.mul_pos hDpos hbN_pos⟩
  have hBoundPos : qLt qZero bound := by
    have hnum : (0 : Int) < ((2 * aN * bN + 1 : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.succ_pos (2 * aN * bN))
    dsimp only [qLt, qZero, bound]
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact hnum
  have hNegOne : qLt (qNeg qOne) qZero := by decide
  have hcount := bt2_count_lt hBoundPos hNegOne

  let S : Nat := bt2_count bound (qNeg qOne)
  have hgap_int : ((2 * aN * bN + 1 : Nat) : Int)
      < (S : Int) * ((D * bN : Nat) : Int) := by
    have h := hcount
    change qLt bound (qMul (qOfInt ((S : Nat) : Int)) (qNeg (qNeg qOne))) at h
    dsimp only [qLt, qMul, qOfInt, qNeg, qOne, bound] at h
    simpa only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.neg_neg, Nat.one_mul] using h
  have hSpos : 0 < S := by
    dsimp only [S, bt2_count]
    exact Nat.succ_pos (bound.num.natAbs * (qNeg qOne).den)
  have hSge1 : 1 ≤ S := Nat.succ_le_of_lt hSpos
  have hgapNat : 2 * aN * bN + 1 < S * (D * bN) := by
    have h := hgap_int
    rw [← Int.natCast_mul] at h
    exact Int.ofNat_lt.mp h

  let prod : Nat := aN * bN
  have hgapN : 2 * prod + 1 < S * (D * bN) := by
    have h := hgapNat
    rwa [Nat.mul_assoc 2 aN bN] at h
  have hgapS := Nat.mul_lt_mul_of_pos_right hgapN hSpos
  have hgapS' : (2 * prod + 1) * S < D * bN * S * S := by
    rw [Nat.mul_comm S (D * bN)] at hgapS
    exact hgapS

  let m : Nat := prod * S
  have hLower : 2 * m + 1 ≤ (2 * prod + 1) * S := by
    have hEq : (2 * prod + 1) * S = 2 * m + S := by
      calc
        (2 * prod + 1) * S = (2 * prod) * S + S := by
          rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * (prod * S) + S := by
          rw [Nat.mul_assoc]
        _ = 2 * m + S := rfl
    rw [hEq]
    exact Nat.add_le_add_left hSge1 (2 * m)
  have hgapFinal : 2 * m + 1 < D * bN * S * S :=
    Nat.lt_of_le_of_lt hLower hgapS'

  let n : Nat := m * S
  have hn_le_mm : n ≤ m * m := by
    by_cases hprod : prod = 0
    · have hm0 : m = 0 := by
        dsimp only [m]
        rw [hprod]
        exact Nat.zero_mul S
      have hn0 : n = 0 := by
        dsimp only [n]
        rw [hm0]
        exact Nat.zero_mul S
      rw [hn0, hm0, Nat.zero_mul]
      exact Nat.le_refl 0
    · have hprod_pos : 0 < prod := Nat.pos_of_ne_zero hprod
      have hprod_ge1 : 1 ≤ prod := Nat.succ_le_of_lt hprod_pos
      have hSm : S ≤ m := by
        have h1 : 1 * S ≤ prod * S := Nat.mul_le_mul_right S hprod_ge1
        simpa only [m, Nat.one_mul] using h1
      exact Nat.mul_le_mul_left m hSm
  obtain ⟨root, hroot_le, hroot_lt⟩ := nat_sqrt_exists n
  let k : Nat := root + 1
  have hn_lt_k2 : n < k * k := hroot_lt
  have hroot_le_m : root ≤ m := by
    refine Nat.le_of_not_lt ?_
    intro hmroot
    have hm1root : m + 1 ≤ root := Nat.succ_le_of_lt hmroot
    have hsq1 : (m + 1) * (m + 1) ≤ root * root := Nat.mul_le_mul hm1root hm1root
    have hsq2 : root * root ≤ n := hroot_le
    have hle : (m + 1) * (m + 1) ≤ m * m :=
      Nat.le_trans hsq1 (Nat.le_trans hsq2 hn_le_mm)
    have hgt : m * m < (m + 1) * (m + 1) := by
      have h1 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (Nat.le_succ m)
      have h2 : m * (m + 1) = (m + 1) * m := Nat.mul_comm m (m + 1)
      have h3 : (m + 1) * m < (m + 1) * (m + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) (Nat.succ_pos m)
      rw [h2] at h1
      exact Nat.lt_of_le_of_lt h1 h3
    exact (Nat.not_le_of_gt hgt) hle

  have h_expand : (root + 1) * (root + 1) = root * root + root + root + 1 := by
    calc
      (root + 1) * (root + 1) = root * (root + 1) + 1 * (root + 1) := Nat.add_mul root 1 (root + 1)
      _ = root * (root + 1) + (root + 1) := by rw [Nat.one_mul]
      _ = (root * root + root * 1) + (root + 1) := by rw [Nat.mul_add]
      _ = (root * root + root) + (root + 1) := by rw [Nat.mul_one]
      _ = root * root + root + root + 1 := by ac_rfl
  have hk_sq : k * k = root * root + 2 * root + 1 := by
    have h2root : 2 * root = root + root := Nat.two_mul root
    calc
      k * k = (root + 1) * (root + 1) := rfl
      _ = root * root + root + root + 1 := h_expand
      _ = root * root + 2 * root + 1 := by
        rw [h2root]
        ac_rfl
  have hk_sq_le : k * k ≤ n + 2 * m + 1 := by
    rw [hk_sq]
    have h1 : root * root + 2 * root ≤ n + 2 * m :=
      Nat.add_le_add hroot_le (Nat.mul_le_mul_left 2 hroot_le_m)
    have h2 : root * root + 2 * root + 1 ≤ n + 2 * m + 1 :=
      Nat.add_le_add_right h1 1
    exact h2

  have hgap_add : n + 2 * m + 1 < n + D * bN * S * S := by
    have h := Nat.add_lt_add_left hgapFinal n
    rwa [← Nat.add_assoc n (2 * m) 1] at h
  have hsplit : n + D * bN * S * S = cN * bN * S * S := by
    have hDadd : aN + D = cN := by
      dsimp only [D]
      exact Nat.add_sub_of_le (Nat.le_of_lt haN_lt_cN)
    calc
      n + D * bN * S * S = aN * bN * S * S + D * bN * S * S := rfl
      _ = (aN + D) * bN * S * S := by
        simp only [Nat.add_mul]
      _ = cN * bN * S * S := by
        rw [hDadd]
  have hk_sq_lt_cn : k * k < cN * bN * S * S := by
    have h2 : n + 2 * m + 1 < cN * bN * S * S := by
      have h := hgap_add
      rwa [hsplit] at h
    exact Nat.lt_of_le_of_lt hk_sq_le h2

  let a : RatV3 := ⟨(k : Int), bN * S, Nat.mul_pos hbN_pos hSpos⟩
  have ha_pos : qLt qZero a := by
    have hkint : (0 : Int) < (k : Int) :=
      Int.natCast_pos.mpr (Nat.succ_pos root)
    show (0 : Int) * (((bN * S : Nat)) : Int)
      < (k : Int) * ((1 : Nat) : Int)
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact hkint

  have hleftEq : q.num * (((bN * S) * (bN * S) : Nat) : Int)
      = ((n : Nat) : Int) * (q.den : Int) := by
    rw [← hQnum_cast]
    simp only [← Int.natCast_mul]
    rw [Int.natCast_inj]
    dsimp only [n, m, prod, aN, bN]
    ac_rfl
  have hmain_nat : n * q.den < (k * k) * q.den :=
    Nat.mul_lt_mul_of_pos_right hn_lt_k2 q.den_pos
  have hq_lt_aa : qLt q (qMul a a) := by
    show q.num * (((bN * S) * (bN * S) : Nat) : Int)
      < ((k : Int) * (k : Int)) * (q.den : Int)
    rw [hleftEq]
    simp only [← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hmain_nat

  have hrightEq : r.num * (((bN * S) * (bN * S) : Nat) : Int)
      = ((cN * bN * S * S : Nat) : Int) * (r.den : Int) := by
    rw [← hRnum_cast]
    simp only [← Int.natCast_mul]
    rw [Int.natCast_inj]
    dsimp only [cN, bN]
    ac_rfl
  have hmain_r_nat : (k * k) * r.den < (cN * bN * S * S) * r.den :=
    Nat.mul_lt_mul_of_pos_right hk_sq_lt_cn r.den_pos
  have haa_lt_r : qLt (qMul a a) r := by
    show ((k : Int) * (k : Int)) * (r.den : Int)
      < r.num * (((bN * S) * (bN * S) : Nat) : Int)
    rw [hrightEq]
    simp only [← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hmain_r_nat

  exact ⟨a, ha_pos, hq_lt_aa, haa_lt_r⟩

end QB1RatSq

end Qubiticks
