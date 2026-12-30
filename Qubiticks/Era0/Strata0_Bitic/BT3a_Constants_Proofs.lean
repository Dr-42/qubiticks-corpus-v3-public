import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib

/-!
Era 0 · Stratum 0 (Bitic) — T.BT.3.1 — proofs of the transcendental constants.

SCRATCH DEVELOPMENT FILE.  Targets: the nine theorems of tier BT.3a plus the
respect lemma of the logarithmic cut.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
Factorial lower bounds (side conditions for the Archimedean tail bounds).
--------------------------------------------------------------------------- -/

theorem bt3a_fact_ge (n : Nat) : n ≤ bt3Fact n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      show n + 1 ≤ (n + 1) * bt3Fact n
      simpa [Nat.mul_one] using Nat.mul_le_mul_left (n + 1) (bt3Fact_pos n)

/-! ---------------------------------------------------------------------------
Unit fractions: positivity of 1/d and the comparison 2/A <= 1/B when 2*B <= A.
--------------------------------------------------------------------------- -/

theorem bt3a_inv_pos (d : Nat) (h : 0 < d) : qLt qZero (⟨1, d, h⟩ : RatV3) :=
  (bt2_qLt_zero_iff _).mpr (by decide : (0 : Int) < 1)

theorem bt3a_two_inv_le (A B : Nat) (hA : 0 < A) (hB : 0 < B) (h : 2 * B ≤ A) :
    qLe (qAdd (⟨1, A, hA⟩ : RatV3) (⟨1, A, hA⟩ : RatV3)) (⟨1, B, hB⟩ : RatV3) := by
  have hAi : (0 : Int) ≤ (A : Int) := Int.natCast_nonneg A
  have hh : (2 : Int) * (B : Int) ≤ (A : Int) := by
    have h' : ((2 * B : Nat) : Int) ≤ ((A : Nat) : Int) := Int.ofNat_le.mpr h
    have h'' : ((2 : Nat) : Int) * (B : Int) ≤ (A : Int) := by
      rw [← Int.natCast_mul]
      exact h'
    exact h''
  have hL : (1 * (A : Int) + 1 * (A : Int)) * (B : Int) = (A : Int) * (2 * (B : Int)) := by
    rw [Int.one_mul]
    have h2A : (A : Int) + (A : Int) = 2 * (A : Int) := by omega
    rw [h2A]
    ac_rfl
  have hR : (1 : Int) * ((A : Int) * (A : Int)) = (A : Int) * (A : Int) := Int.one_mul _
  simp only [qLe, qAdd, Int.natCast_mul]
  rw [hL, hR]
  exact Int.mul_le_mul_of_nonneg_left hh hAi

/-! ---------------------------------------------------------------------------
e = sup of the partial sums of 1/k!
--------------------------------------------------------------------------- -/

theorem bt3a_e_ratio (n : Nat) :
    qLe (qAdd (bt3TermE (n + 2)) (bt3TermE (n + 2))) (bt3TermE (n + 1)) := by
  have hB : 0 < bt3Fact (n + 1) := bt3Fact_pos (n + 1)
  have hA : 0 < bt3Fact (n + 2) := bt3Fact_pos (n + 2)
  have h : 2 * bt3Fact (n + 1) ≤ bt3Fact (n + 2) := by
    have h2 : (2 : Nat) ≤ n + 2 := by omega
    have hm := Nat.mul_le_mul_right (bt3Fact (n + 1)) h2
    rw [bt3Fact]
    exact hm
  exact bt3a_two_inv_le (bt3Fact (n + 2)) (bt3Fact (n + 1)) hA hB h

theorem bt3a_e_pos (n : Nat) : qLt qZero (bt3TermE (n + 1)) := bt3a_inv_pos _ (bt3Fact_pos (n + 1))

theorem bt3a_e_mono (n : Nat) : qLe (eSum n) (eSum (n + 1)) := by
  show qLe (eSum n) (qAdd (eSum n) (bt3TermE (n + 1)))
  have h1 : qLe qZero (bt3TermE (n + 1)) := bt2m_qLe_of_lt (bt3a_e_pos n)
  exact bt2m_qLe_self_add h1

/-- Tail bound of the exponential series: the tail after n is dominated by twice
the first omitted term. -/
theorem bt3a_e_tail (n k : Nat) :
    qLe (eSum (n + k)) (qAdd (eSum n) (qAdd (bt3TermE (n + 1)) (bt3TermE (n + 1)))) := by
  have key : ∀ j, qLe (qAdd (eSum (n + j)) (qAdd (bt3TermE (n + j + 1)) (bt3TermE (n + j + 1))))
      (qAdd (eSum n) (qAdd (bt3TermE (n + 1)) (bt3TermE (n + 1)))) := by
    intro j
    induction j with
    | zero => exact bt3a_qLe_refl _
    | succ j ih =>
      have hr : qLe (qAdd (bt3TermE (n + j + 2)) (bt3TermE (n + j + 2))) (bt3TermE (n + j + 1)) :=
        bt3a_e_ratio (n + j)
      have h1 : qLe (qAdd (qAdd (eSum (n + j)) (bt3TermE (n + j + 1)))
          (qAdd (bt3TermE (n + j + 2)) (bt3TermE (n + j + 2))))
          (qAdd (qAdd (eSum (n + j)) (bt3TermE (n + j + 1))) (bt3TermE (n + j + 1))) :=
        bt2m_qLe_add_left hr
      have h2 : qEq (qAdd (qAdd (eSum (n + j)) (bt3TermE (n + j + 1))) (bt3TermE (n + j + 1)))
          (qAdd (eSum (n + j)) (qAdd (bt3TermE (n + j + 1)) (bt3TermE (n + j + 1)))) :=
        bt2_qAdd_assoc (eSum (n + j)) (bt3TermE (n + j + 1)) (bt3TermE (n + j + 1))
      have h3 : qLe (qAdd (qAdd (eSum (n + j)) (bt3TermE (n + j + 1)))
          (qAdd (bt3TermE (n + j + 2)) (bt3TermE (n + j + 2))))
          (qAdd (eSum (n + j)) (qAdd (bt3TermE (n + j + 1)) (bt3TermE (n + j + 1)))) :=
        bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
      exact bt2_qLe_trans h3 ih
  have keyk := key k
  have hpos : qLe qZero (qAdd (bt3TermE (n + k + 1)) (bt3TermE (n + k + 1))) := by
    have h1 : qLe qZero (bt3TermE (n + k + 1)) := bt2m_qLe_of_lt (bt3a_e_pos (n + k))
    exact bt2m_v_qLe_add2 h1 h1
  exact bt2_qLe_trans (bt2m_qLe_self_add hpos) keyk

theorem bt3a_e_arch (eps : RatV3) (hpos : qLt qZero eps) :
    ∃ N, qLt (qAdd (bt3TermE (N + 1)) (bt3TermE (N + 1))) eps := by
  have hp : 0 < eps.num := (bt2_qLt_zero_iff eps).mp hpos
  refine ⟨2 * eps.den, ?_⟩
  exact bt3a_two_inv_lt_of (bt3Fact (2 * eps.den + 1)) eps (bt3Fact_pos _) hp
    (by have h := bt3a_fact_ge (2 * eps.den + 1); omega)

theorem bt3a_e_isReal : IsReal eCut :=
  bt3a_series_isReal eSum (fun n => qAdd (bt3TermE (n + 1)) (bt3TermE (n + 1)))
    bt3a_e_mono bt3a_e_tail bt3a_e_arch

/-! ---------------------------------------------------------------------------
ln 2 = sup of the partial sums of 1/(k 2^k)
--------------------------------------------------------------------------- -/

theorem bt3a_ln2_ratio (n : Nat) :
    qLe (qAdd (bt3TermLn2 (n + 1)) (bt3TermLn2 (n + 1))) (bt3TermLn2 n) := by
  have hA : 0 < (n + 2) * bt3Pow2 (n + 2) :=
    Nat.mul_pos (by omega) (bt3Pow2_pos (n + 2))
  have hB : 0 < (n + 1) * bt3Pow2 (n + 1) :=
    Nat.mul_pos (by omega) (bt3Pow2_pos (n + 1))
  have h : 2 * ((n + 1) * bt3Pow2 (n + 1)) ≤ (n + 2) * bt3Pow2 (n + 2) := by
    have hP : bt3Pow2 (n + 2) = 2 * bt3Pow2 (n + 1) := rfl
    rw [hP]
    have hp : 2 * ((n + 1) * bt3Pow2 (n + 1)) = (2 * (n + 1)) * bt3Pow2 (n + 1) := by ac_rfl
    have hq : (n + 2) * (2 * bt3Pow2 (n + 1)) = (2 * (n + 2)) * bt3Pow2 (n + 1) := by ac_rfl
    rw [hp, hq]
    exact Nat.mul_le_mul_right _ (by omega : 2 * (n + 1) ≤ 2 * (n + 2))
  exact bt3a_two_inv_le ((n + 2) * bt3Pow2 (n + 2)) ((n + 1) * bt3Pow2 (n + 1)) hA hB h

theorem bt3a_ln2_pos (n : Nat) : qLt qZero (bt3TermLn2 n) :=
  bt3a_inv_pos _ (Nat.mul_pos (by omega) (bt3Pow2_pos (n + 1)))

theorem bt3a_ln2_mono (n : Nat) : qLe (ln2Sum n) (ln2Sum (n + 1)) := by
  show qLe (ln2Sum n) (qAdd (ln2Sum n) (bt3TermLn2 n))
  exact bt2m_qLe_self_add (bt2m_qLe_of_lt (bt3a_ln2_pos n))

theorem bt3a_ln2_tail (n k : Nat) :
    qLe (ln2Sum (n + k)) (qAdd (ln2Sum n) (qAdd (bt3TermLn2 n) (bt3TermLn2 n))) := by
  have key : ∀ j, qLe (qAdd (ln2Sum (n + j)) (qAdd (bt3TermLn2 (n + j)) (bt3TermLn2 (n + j))))
      (qAdd (ln2Sum n) (qAdd (bt3TermLn2 n) (bt3TermLn2 n))) := by
    intro j
    induction j with
    | zero => exact bt3a_qLe_refl _
    | succ j ih =>
      have hr : qLe (qAdd (bt3TermLn2 (n + j + 1)) (bt3TermLn2 (n + j + 1))) (bt3TermLn2 (n + j)) :=
        bt3a_ln2_ratio (n + j)
      have h1 : qLe (qAdd (qAdd (ln2Sum (n + j)) (bt3TermLn2 (n + j)))
          (qAdd (bt3TermLn2 (n + j + 1)) (bt3TermLn2 (n + j + 1))))
          (qAdd (qAdd (ln2Sum (n + j)) (bt3TermLn2 (n + j))) (bt3TermLn2 (n + j))) :=
        bt2m_qLe_add_left hr
      have h2 : qEq (qAdd (qAdd (ln2Sum (n + j)) (bt3TermLn2 (n + j))) (bt3TermLn2 (n + j)))
          (qAdd (ln2Sum (n + j)) (qAdd (bt3TermLn2 (n + j)) (bt3TermLn2 (n + j)))) :=
        bt2_qAdd_assoc (ln2Sum (n + j)) (bt3TermLn2 (n + j)) (bt3TermLn2 (n + j))
      have h3 : qLe (qAdd (qAdd (ln2Sum (n + j)) (bt3TermLn2 (n + j)))
          (qAdd (bt3TermLn2 (n + j + 1)) (bt3TermLn2 (n + j + 1))))
          (qAdd (ln2Sum (n + j)) (qAdd (bt3TermLn2 (n + j)) (bt3TermLn2 (n + j)))) :=
        bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
      exact bt2_qLe_trans h3 ih
  have keyk := key k
  have hpos : qLe qZero (qAdd (bt3TermLn2 (n + k)) (bt3TermLn2 (n + k))) :=
    bt2m_v_qLe_add2 (bt2m_qLe_of_lt (bt3a_ln2_pos (n + k))) (bt2m_qLe_of_lt (bt3a_ln2_pos (n + k)))
  exact bt2_qLe_trans (bt2m_qLe_self_add hpos) keyk

theorem bt3a_ln2_arch (eps : RatV3) (hpos : qLt qZero eps) :
    ∃ N, qLt (qAdd (bt3TermLn2 N) (bt3TermLn2 N)) eps := by
  have hp : 0 < eps.num := (bt2_qLt_zero_iff eps).mp hpos
  refine ⟨2 * eps.den, ?_⟩
  refine bt3a_two_inv_lt_of ((2 * eps.den + 1) * bt3Pow2 (2 * eps.den + 1)) eps
    (Nat.mul_pos (by omega) (bt3Pow2_pos _)) hp ?_
  have h2 : 1 ≤ bt3Pow2 (2 * eps.den + 1) := bt3Pow2_pos _
  have h3 : 2 * eps.den + 1 ≤ (2 * eps.den + 1) * bt3Pow2 (2 * eps.den + 1) := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (2 * eps.den + 1) h2
  omega

theorem bt3a_ln2_isReal : IsReal ln2Cut :=
  bt3a_series_isReal ln2Sum (fun n => qAdd (bt3TermLn2 n) (bt3TermLn2 n))
    bt3a_ln2_mono bt3a_ln2_tail bt3a_ln2_arch

/-! ---------------------------------------------------------------------------
ln 3 = sup of the partial sums of 1/((2k+1) 4^k)
--------------------------------------------------------------------------- -/

theorem bt3a_ln3_ratio (n : Nat) :
    qLe (qAdd (bt3TermLn3 (n + 1)) (bt3TermLn3 (n + 1))) (bt3TermLn3 n) := by
  have hA : 0 < (2 * (n + 1) + 1) * bt3Pow4 (n + 1) :=
    Nat.mul_pos (by omega) (bt3Pow4_pos (n + 1))
  have hB : 0 < (2 * n + 1) * bt3Pow4 n := Nat.mul_pos (by omega) (bt3Pow4_pos n)
  have h : 2 * ((2 * n + 1) * bt3Pow4 n) ≤ (2 * (n + 1) + 1) * bt3Pow4 (n + 1) := by
    have hP : bt3Pow4 (n + 1) = 4 * bt3Pow4 n := rfl
    rw [hP]
    have hp : 2 * ((2 * n + 1) * bt3Pow4 n) = (2 * (2 * n + 1)) * bt3Pow4 n := by ac_rfl
    have hq : (2 * (n + 1) + 1) * (4 * bt3Pow4 n)
        = (4 * (2 * (n + 1) + 1)) * bt3Pow4 n := by ac_rfl
    rw [hp, hq]
    exact Nat.mul_le_mul_right _ (by omega : 2 * (2 * n + 1) ≤ 4 * (2 * (n + 1) + 1))
  exact bt3a_two_inv_le ((2 * (n + 1) + 1) * bt3Pow4 (n + 1)) ((2 * n + 1) * bt3Pow4 n) hA hB h

theorem bt3a_ln3_pos (n : Nat) : qLt qZero (bt3TermLn3 n) :=
  bt3a_inv_pos _ (Nat.mul_pos (by omega) (bt3Pow4_pos n))

theorem bt3a_ln3_mono (n : Nat) : qLe (ln3Sum n) (ln3Sum (n + 1)) := by
  show qLe (ln3Sum n) (qAdd (ln3Sum n) (bt3TermLn3 (n + 1)))
  exact bt2m_qLe_self_add (bt2m_qLe_of_lt (bt3a_ln3_pos (n + 1)))

theorem bt3a_ln3_tail (n k : Nat) :
    qLe (ln3Sum (n + k)) (qAdd (ln3Sum n) (qAdd (bt3TermLn3 (n + 1)) (bt3TermLn3 (n + 1)))) := by
  have key : ∀ j, qLe (qAdd (ln3Sum (n + j)) (qAdd (bt3TermLn3 (n + j + 1)) (bt3TermLn3 (n + j + 1))))
      (qAdd (ln3Sum n) (qAdd (bt3TermLn3 (n + 1)) (bt3TermLn3 (n + 1)))) := by
    intro j
    induction j with
    | zero => exact bt3a_qLe_refl _
    | succ j ih =>
      have hr : qLe (qAdd (bt3TermLn3 (n + j + 2)) (bt3TermLn3 (n + j + 2))) (bt3TermLn3 (n + j + 1)) :=
        bt3a_ln3_ratio (n + j + 1)
      have h1 : qLe (qAdd (qAdd (ln3Sum (n + j)) (bt3TermLn3 (n + j + 1)))
          (qAdd (bt3TermLn3 (n + j + 2)) (bt3TermLn3 (n + j + 2))))
          (qAdd (qAdd (ln3Sum (n + j)) (bt3TermLn3 (n + j + 1))) (bt3TermLn3 (n + j + 1))) :=
        bt2m_qLe_add_left hr
      have h2 : qEq (qAdd (qAdd (ln3Sum (n + j)) (bt3TermLn3 (n + j + 1))) (bt3TermLn3 (n + j + 1)))
          (qAdd (ln3Sum (n + j)) (qAdd (bt3TermLn3 (n + j + 1)) (bt3TermLn3 (n + j + 1)))) :=
        bt2_qAdd_assoc (ln3Sum (n + j)) (bt3TermLn3 (n + j + 1)) (bt3TermLn3 (n + j + 1))
      have h3 : qLe (qAdd (qAdd (ln3Sum (n + j)) (bt3TermLn3 (n + j + 1)))
          (qAdd (bt3TermLn3 (n + j + 2)) (bt3TermLn3 (n + j + 2))))
          (qAdd (ln3Sum (n + j)) (qAdd (bt3TermLn3 (n + j + 1)) (bt3TermLn3 (n + j + 1)))) :=
        bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
      exact bt2_qLe_trans h3 ih
  have keyk := key k
  have hpos : qLe qZero (qAdd (bt3TermLn3 (n + k + 1)) (bt3TermLn3 (n + k + 1))) :=
    bt2m_v_qLe_add2 (bt2m_qLe_of_lt (bt3a_ln3_pos (n + k + 1)))
      (bt2m_qLe_of_lt (bt3a_ln3_pos (n + k + 1)))
  exact bt2_qLe_trans (bt2m_qLe_self_add hpos) keyk

theorem bt3a_ln3_arch (eps : RatV3) (hpos : qLt qZero eps) :
    ∃ N, qLt (qAdd (bt3TermLn3 (N + 1)) (bt3TermLn3 (N + 1))) eps := by
  have hp : 0 < eps.num := (bt2_qLt_zero_iff eps).mp hpos
  refine ⟨2 * eps.den, ?_⟩
  refine bt3a_two_inv_lt_of ((2 * (2 * eps.den + 1) + 1) * bt3Pow4 (2 * eps.den + 1)) eps
    (Nat.mul_pos (by omega) (bt3Pow4_pos _)) hp ?_
  have h2 : 1 ≤ bt3Pow4 (2 * eps.den + 1) := bt3Pow4_pos _
  have h3 : 2 * eps.den + 1
      ≤ (2 * (2 * eps.den + 1) + 1) * bt3Pow4 (2 * eps.den + 1) := by
    have h4 : (2 * (2 * eps.den + 1) + 1) * 1
        ≤ (2 * (2 * eps.den + 1) + 1) * bt3Pow4 (2 * eps.den + 1) :=
      Nat.mul_le_mul_left _ h2
    omega
  omega

theorem bt3a_ln3_isReal : IsReal ln3Cut :=
  bt3a_series_isReal ln3Sum (fun n => qAdd (bt3TermLn3 (n + 1)) (bt3TermLn3 (n + 1)))
    bt3a_ln3_mono bt3a_ln3_tail bt3a_ln3_arch

/-! ---------------------------------------------------------------------------
Nonnegativity of the tail bound of each series (input to bt3a_bracket_high of
BT3a_RatLib).
--------------------------------------------------------------------------- -/

theorem bt3a_e_Te (n : Nat) : qLe qZero (qAdd (bt3TermE (n + 1)) (bt3TermE (n + 1))) :=
  bt2m_v_qLe_add2 (bt2m_qLe_of_lt (bt3a_e_pos n)) (bt2m_qLe_of_lt (bt3a_e_pos n))

theorem bt3a_ln2_Te (n : Nat) : qLe qZero (qAdd (bt3TermLn2 n) (bt3TermLn2 n)) :=
  bt2m_v_qLe_add2 (bt2m_qLe_of_lt (bt3a_ln2_pos n)) (bt2m_qLe_of_lt (bt3a_ln2_pos n))

theorem bt3a_ln3_Te (n : Nat) : qLe qZero (qAdd (bt3TermLn3 (n + 1)) (bt3TermLn3 (n + 1))) :=
  bt2m_v_qLe_add2 (bt2m_qLe_of_lt (bt3a_ln3_pos (n + 1))) (bt2m_qLe_of_lt (bt3a_ln3_pos (n + 1)))

/-! --- the three certified brackets --- -/

theorem T_BT_3_1_e_bracket : T_BT_3_1_e_bracket_stmt := by
  constructor
  · exact bt3a_bracket_low eSum 4 (bt3Ratio 27 10 (by decide)) (by decide)
  · exact bt3a_bracket_high eSum (fun n => qAdd (bt3TermE (n + 1)) (bt3TermE (n + 1)))
      bt3a_e_mono bt3a_e_Te bt3a_e_tail 4 (bt3Ratio 28 10 (by decide)) (by decide)

theorem T_BT_3_1_ln2_bracket : T_BT_3_1_ln2_bracket_stmt := by
  constructor
  · exact bt3a_bracket_low ln2Sum 6 (bt3Ratio 69 100 (by decide)) (by decide)
  · exact bt3a_bracket_high ln2Sum (fun n => qAdd (bt3TermLn2 n) (bt3TermLn2 n))
      bt3a_ln2_mono bt3a_ln2_Te bt3a_ln2_tail 6 (bt3Ratio 70 100 (by decide)) (by decide)

theorem T_BT_3_1_ln3_bracket : T_BT_3_1_ln3_bracket_stmt := by
  constructor
  · exact bt3a_bracket_low ln3Sum 6 (bt3Ratio 109 100 (by decide)) (by decide)
  · exact bt3a_bracket_high ln3Sum (fun n => qAdd (bt3TermLn3 (n + 1)) (bt3TermLn3 (n + 1)))
      bt3a_ln3_mono bt3a_ln3_Te bt3a_ln3_tail 6 (bt3Ratio 110 100 (by decide)) (by decide)

theorem T_BT_3_1_e_isReal : T_BT_3_1_e_isReal_stmt := bt3a_e_isReal

theorem T_BT_3_1_ln2_isReal : T_BT_3_1_ln2_isReal_stmt := bt3a_ln2_isReal

theorem T_BT_3_1_ln3_isReal : T_BT_3_1_ln3_isReal_stmt := bt3a_ln3_isReal

/-! ---------------------------------------------------------------------------
Natural-number powers: monotonicity, the growth 2 Q^n <= P^n, and parity.
--------------------------------------------------------------------------- -/

theorem bt3a_pow_lt_pos {a b k : Nat} (h : a ^ k < b ^ k) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have hle : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hge k
    exact absurd hle (Nat.not_le.mpr h)

theorem bt3a_pow_lt_mono {a b k : Nat} (hk : 0 < k) (h : a < b) : a ^ k < b ^ k :=
  Nat.pow_lt_pow_left h (Nat.ne_of_gt hk)

theorem bt3a_two_pow_lt {n N : Nat} (h : 2 ^ n < 2 ^ N) : n < N := by
  rcases Nat.lt_or_ge n N with hlt | hge
  · exact hlt
  · have hle : 2 ^ N ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (by decide : 2 > 0) hge
    exact absurd h (Nat.not_lt.mpr hle)

theorem bt3a_pow_iff_int {A d m : Nat} :
    ((2 : Int) ^ A < (m : Int) ^ d) ↔ 2 ^ A < m ^ d := by
  have h1 : ((2 : Int) ^ A) = ((2 ^ A : Nat) : Int) := (Int.natCast_pow 2 A).symm
  have h2 : ((m : Int) ^ d) = ((m ^ d : Nat) : Int) := (Int.natCast_pow m d).symm
  rw [h1, h2]
  exact Int.ofNat_lt

theorem bt3a_pow_lin_step (Q k : Nat) : Q * (Q + k + 2) ≤ (Q + k + 1) * (Q + 1) := by
  have h1 : Q * (Q + k + 2) = Q * (Q + k + 1) + Q := by
    show Q * ((Q + k + 1) + 1) = Q * (Q + k + 1) + Q
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : (Q + k + 1) * (Q + 1) = Q * (Q + k + 1) + (Q + k + 1) := by
    rw [Nat.mul_add (Q + k + 1) Q 1, Nat.mul_one, Nat.mul_comm (Q + k + 1) Q]
  rw [h1, h2]
  exact Nat.add_le_add_left (Nat.le_add_right Q (k + 1)) (Q * (Q + k + 1))

theorem bt3a_pow_lin (Q k : Nat) : Q ^ k * (Q + k + 1) ≤ (Q + 1) ^ (k + 1) := by
  induction k with
  | zero =>
      show 1 * (Q + 0 + 1) ≤ (Q + 1) ^ 1
      rw [Nat.one_mul, Nat.pow_one]
      omega
  | succ k ih =>
      show Q ^ (k + 1) * (Q + k + 2) ≤ (Q + 1) ^ (k + 2)
      calc Q ^ (k + 1) * (Q + k + 2)
          = Q ^ k * (Q * (Q + k + 2)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ Q ^ k * ((Q + k + 1) * (Q + 1)) :=
            Nat.mul_le_mul_left (Q ^ k) (bt3a_pow_lin_step Q k)
        _ = (Q ^ k * (Q + k + 1)) * (Q + 1) := by ac_rfl
        _ ≤ (Q + 1) ^ (k + 1) * (Q + 1) := Nat.mul_le_mul_right (Q + 1) ih
        _ = (Q + 1) ^ (k + 2) := (Nat.pow_succ (Q + 1) (k + 1)).symm

theorem bt3a_pow_two_le (Q : Nat) :
    ∀ j, 2 * Q ^ (Q + 1 + j) ≤ (Q + 1) ^ (Q + 1 + j) := by
  intro j
  induction j with
  | zero =>
      have hlin := bt3a_pow_lin Q Q
      have h2 : 2 * Q ^ (Q + 1) ≤ Q ^ Q * (Q + Q + 1) := by
        have hp : Q ^ (Q + 1) = Q ^ Q * Q := Nat.pow_succ Q Q
        rw [hp]
        have he : 2 * (Q ^ Q * Q) = Q ^ Q * (2 * Q) := by ac_rfl
        rw [he]
        exact Nat.mul_le_mul_left (Q ^ Q) (by omega : 2 * Q ≤ Q + Q + 1)
      exact Nat.le_trans h2 (by simpa using hlin)
  | succ j ih =>
      show 2 * Q ^ (Q + 1 + (j + 1)) ≤ (Q + 1) ^ (Q + 1 + (j + 1))
      have hm : Q + 1 + (j + 1) = (Q + 1 + j) + 1 := rfl
      rw [hm, Nat.pow_succ Q (Q + 1 + j), Nat.pow_succ (Q + 1) (Q + 1 + j)]
      calc 2 * (Q ^ (Q + 1 + j) * Q) = (2 * Q ^ (Q + 1 + j)) * Q := by ac_rfl
        _ ≤ (Q + 1) ^ (Q + 1 + j) * Q := Nat.mul_le_mul_right Q ih
        _ ≤ (Q + 1) ^ (Q + 1 + j) * (Q + 1) :=
            Nat.mul_le_mul_left ((Q + 1) ^ (Q + 1 + j)) (Nat.le_succ Q)

theorem bt3a_pow_growth_le (Q P : Nat) (hQP : Q < P) :
    2 * Q ^ (Q + 1) ≤ P ^ (Q + 1) :=
  Nat.le_trans (bt3a_pow_two_le Q 0)
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt hQP) (Q + 1))

/-! --- parity of the powers of two and three --- -/

theorem bt3a_three_pow_odd (b : Nat) : 3 ^ b % 2 = 1 := by
  induction b with
  | zero => decide
  | succ b ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem bt3a_two_pow_even (b : Nat) : 2 ^ (b + 1) % 2 = 0 := by
  rw [Nat.pow_succ, Nat.mul_mod]
  rw [show 2 % 2 = 0 from rfl, Nat.mul_zero, Nat.zero_mod]

theorem bt3a_two_pow_even' {n : Nat} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact bt3a_two_pow_even b

theorem bt3a_two_pow_ne_three_pow {b n : Nat} (hn : 1 ≤ n) (h : 2 ^ n = 3 ^ b) : False := by
  have h2 : 3 ^ b % 2 = 1 := bt3a_three_pow_odd b
  have h1 : 3 ^ b % 2 = 0 := by
    have he := bt3a_two_pow_even' hn
    rw [h] at he
    exact he
  rw [h2] at h1
  exact Nat.one_ne_zero h1

/-! ---------------------------------------------------------------------------
Conversions between the Int and Nat readings of a share inequality.
--------------------------------------------------------------------------- -/

/-- Constructive strict monotonicity of the powers of two in the exponent
(replaces Nat.pow_lt_pow_right, which carries Classical.choice in this toolchain). -/
theorem bt3a_pow2_lt_add (a j : Nat) : 2 ^ a < 2 ^ (a + (j + 1)) := by
  induction j with
  | zero =>
      show 2 ^ a < 2 ^ (a + 1)
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_add_of_pos_right (Nat.two_pow_pos a)
  | succ j ih =>
      show 2 ^ a < 2 ^ (a + (j + 1) + 1)
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem bt3a_pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt h)
  have hk1 : 0 < k := by omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk1).symm⟩
  rw [← hk]
  exact bt3a_pow2_lt_add a j

theorem bt3a_nat_of_int_lt {A B : Int} (hA : 0 ≤ A) (h : A < B) : A.toNat < B.toNat := by
  have hB : 0 ≤ B := Int.le_of_lt (Int.lt_of_le_of_lt hA h)
  exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB]; exact h)

theorem bt3a_qLe_zero_num {p : RatV3} (h : qLe qZero p) : (0 : Int) ≤ p.num := by
  have h' := h
  simp only [qLe, qZero, Int.zero_mul, Int.mul_one, Int.natCast_one] at h'
  exact h'

/-! ---------------------------------------------------------------------------
Cross-multiplied comparison of the integer powers that define the cut.
--------------------------------------------------------------------------- -/

theorem bt3a_log2_pow_cross (m A B dA dB : Nat)
    (h : A * dB = B * dA) (hA : 0 < dA) (hB : 0 < dB) :
    2 ^ A < m ^ dA ↔ 2 ^ B < m ^ dB := by
  constructor
  · intro hlt
    have h1 : (2 ^ A) ^ dB < (m ^ dA) ^ dB := bt3a_pow_lt_mono hB hlt
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    rw [h, Nat.mul_comm dA dB] at h1
    have h2 : (2 ^ B) ^ dA < (m ^ dB) ^ dA := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact h1
    exact bt3a_pow_lt_pos h2
  · intro hlt
    have h1 : (2 ^ B) ^ dA < (m ^ dB) ^ dA := bt3a_pow_lt_mono hA hlt
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    rw [← h, Nat.mul_comm dB dA] at h1
    have h2 : (2 ^ A) ^ dB < (m ^ dA) ^ dB := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact h1
    exact bt3a_pow_lt_pos h2

/-! ---------------------------------------------------------------------------
The logarithmic cut does not depend on the representative of the share.
--------------------------------------------------------------------------- -/

theorem bt3a_log2_respects (m : Nat) : log2Cut_respects_stmt m := by
  intro p q hpq
  have hlt0 : qLt p qZero ↔ qLt q qZero := bt2_qLt_congr_left hpq
  have hle0 : qLe qZero p ↔ qLe qZero q := by
    constructor
    · intro h
      exact bt2m_qLe_congr (bt2_qEq_refl _) hpq h
    · intro h
      exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hpq) h
  have hpow : ∀ (_ : qLe qZero p) (_ : qLe qZero q),
      ((2 : Int) ^ p.num.toNat < (m : Int) ^ p.den ↔
       (2 : Int) ^ q.num.toNat < (m : Int) ^ q.den) := by
    intro hp0 hq0
    have hpn : (0 : Int) ≤ p.num := bt3a_qLe_zero_num hp0
    have hqn : (0 : Int) ≤ q.num := bt3a_qLe_zero_num hq0
    have h1 : ((p.num.toNat : Int)) * ((q.den : Nat) : Int)
        = ((q.num.toNat : Int)) * ((p.den : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hpn, Int.toNat_of_nonneg hqn]
      exact hpq
    have h2 : ((p.num.toNat * q.den : Nat) : Int) = ((q.num.toNat * p.den : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]
      exact h1
    have hnat : p.num.toNat * q.den = q.num.toNat * p.den := Int.ofNat_inj.mp h2
    have hcross := bt3a_log2_pow_cross m p.num.toNat q.num.toNat p.den q.den hnat p.den_pos q.den_pos
    rw [bt3a_pow_iff_int (A := p.num.toNat) (d := p.den) (m := m),
      bt3a_pow_iff_int (A := q.num.toNat) (d := q.den) (m := m)]
    exact hcross
  constructor
  · intro hL
    rcases hL with hneg | ⟨hle, hpw⟩
    · exact Or.inl (hlt0.mp hneg)
    · exact Or.inr ⟨hle0.mp hle, (hpow hle (hle0.mp hle)).mp hpw⟩
  · intro hL
    rcases hL with hneg | ⟨hle, hpw⟩
    · exact Or.inl (hlt0.mpr hneg)
    · exact Or.inr ⟨hle0.mpr hle, (hpow (hle0.mpr hle) hle).mpr hpw⟩

theorem T_BT_3_1_log2Cut_respects (m : Nat) : log2Cut_respects_stmt m :=
  bt3a_log2_respects m

theorem bt3a_nat_mul_lt {A B : Int} {c d : Nat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A * ((d : Nat) : Int) < B * ((c : Nat) : Int)) : A.toNat * d < B.toNat * c := by
  have h1 : ((A.toNat : Int)) * ((d : Nat) : Int) < ((B.toNat : Int)) * ((c : Nat) : Int) := by
    rw [Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB]
    exact h
  have h2 : ((A.toNat * d : Nat) : Int) < ((B.toNat * c : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
    exact h1
  exact Int.ofNat_lt.mp h2

/-! ---------------------------------------------------------------------------
The five cut conditions and locatedness of log2Cut 3.
--------------------------------------------------------------------------- -/

theorem bt3a_log2_nonempty : nonempty (log2Cut 3) :=
  ⟨⟨-1, 1, by decide⟩, Or.inl (by decide)⟩

theorem bt3a_log2_bounded : bounded (log2Cut 3) := by
  refine ⟨qTwo, ?_⟩
  intro r hr
  rcases hr with hneg | ⟨hle, hpw⟩
  · exact bt2_qLt_trans hneg (by decide : qLt qZero qTwo)
  · have hr0 : (0 : Int) ≤ r.num := bt3a_qLe_zero_num hle
    have h1 : 2 ^ r.num.toNat < 3 ^ r.den :=
      (bt3a_pow_iff_int (A := r.num.toNat) (d := r.den) (m := 3)).mp hpw
    have h2 : 2 ^ r.num.toNat < 4 ^ r.den :=
      Nat.lt_trans h1 (bt3a_pow_lt_mono r.den_pos (by decide : 3 < 4))
    have h3 : (4 : Nat) ^ r.den = 2 ^ (2 * r.den) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl]
      exact (Nat.pow_mul 2 2 r.den).symm
    rw [h3] at h2
    have h4 : r.num.toNat < 2 * r.den := bt3a_two_pow_lt h2
    have h5 : r.num < (2 : Int) * ((r.den : Nat) : Int) := by
      have hh : ((r.num.toNat : Int)) < ((2 * r.den : Nat) : Int) := Int.ofNat_lt.mpr h4
      rw [Int.toNat_of_nonneg hr0, Int.natCast_mul] at hh
      exact hh
    show r.num * ((1 : Nat) : Int) < (2 : Int) * ((r.den : Nat) : Int)
    rw [Int.natCast_one, Int.mul_one]
    exact h5

theorem bt3a_log2_downward : downward (log2Cut 3) := by
  rintro q r hq hqr
  rcases hq with hneg | ⟨hle, hpw⟩
  · exact Or.inl (bt2_qLt_trans hqr hneg)
  · haveI : Decidable (qLt r qZero) := bt3a_dec_qLt r qZero
    by_cases hrneg : qLt r qZero
    · exact Or.inl hrneg
    · have hrle : qLe qZero r := bt2_qLe_of_not_lt hrneg
      refine Or.inr ⟨hrle, ?_⟩
      have hq0 : (0 : Int) ≤ q.num := bt3a_qLe_zero_num hle
      have hr0 : (0 : Int) ≤ r.num := bt3a_qLe_zero_num hrle
      have hpwN : 2 ^ q.num.toNat < 3 ^ q.den :=
        (bt3a_pow_iff_int (A := q.num.toNat) (d := q.den) (m := 3)).mp hpw
      have hnat : r.num.toNat * q.den < q.num.toNat * r.den :=
        bt3a_nat_mul_lt hr0 hq0 hqr
      have h1 : 2 ^ (r.num.toNat * q.den) < 2 ^ (q.num.toNat * r.den) :=
        bt3a_pow2_lt_pow2 hnat
      have h2 : 2 ^ (q.num.toNat * r.den) < 3 ^ (q.den * r.den) := by
        have hh : (2 ^ q.num.toNat) ^ r.den < (3 ^ q.den) ^ r.den :=
          bt3a_pow_lt_mono r.den_pos hpwN
        rw [← Nat.pow_mul, ← Nat.pow_mul] at hh
        exact hh
      have h3 : 2 ^ (r.num.toNat * q.den) < 3 ^ (q.den * r.den) := Nat.lt_trans h1 h2
      have h4 : (2 ^ r.num.toNat) ^ q.den < (3 ^ r.den) ^ q.den := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]
        rw [Nat.mul_comm q.den r.den] at h3
        exact h3
      have h5 : 2 ^ r.num.toNat < 3 ^ r.den := bt3a_pow_lt_pos h4
      exact (bt3a_pow_iff_int (A := r.num.toNat) (d := r.den) (m := 3)).mpr h5

theorem bt3a_qLe_zero_of_num {r : RatV3} (h : (0 : Int) ≤ r.num) : qLe qZero r := by
  show (0 : Int) * ((r.den : Nat) : Int) ≤ r.num * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact h

theorem bt3a_log2_no_max : no_max (log2Cut 3) := by
  intro q hq
  rcases hq with hneg | ⟨hle, hpw⟩
  · exact ⟨qZero, Or.inr ⟨bt3a_qLe_refl _, by decide⟩, hneg⟩
  · have hq0 : (0 : Int) ≤ q.num := bt3a_qLe_zero_num hle
    have hpwN : 2 ^ q.num.toNat < 3 ^ q.den :=
      (bt3a_pow_iff_int (A := q.num.toNat) (d := q.den) (m := 3)).mp hpw
    have hgrow := bt3a_pow_growth_le (2 ^ q.num.toNat) (3 ^ q.den) hpwN
    have hK : 0 < 2 ^ q.num.toNat + 1 := Nat.succ_pos _
    have hle2 : 2 ^ (q.num.toNat * (2 ^ q.num.toNat + 1) + 1)
        ≤ 3 ^ (q.den * (2 ^ q.num.toNat + 1)) := by
      have e1 : 2 ^ (q.num.toNat * (2 ^ q.num.toNat + 1) + 1)
          = 2 * (2 ^ q.num.toNat) ^ (2 ^ q.num.toNat + 1) := by
        calc 2 ^ (q.num.toNat * (2 ^ q.num.toNat + 1) + 1)
            = 2 ^ (q.num.toNat * (2 ^ q.num.toNat + 1)) * 2 := Nat.pow_succ 2 _
          _ = (2 ^ q.num.toNat) ^ (2 ^ q.num.toNat + 1) * 2 := by rw [Nat.pow_mul]
          _ = 2 * (2 ^ q.num.toNat) ^ (2 ^ q.num.toNat + 1) := Nat.mul_comm _ _
      have e2 : (3 ^ q.den) ^ (2 ^ q.num.toNat + 1)
          = 3 ^ (q.den * (2 ^ q.num.toNat + 1)) :=
        (Nat.pow_mul 3 q.den (2 ^ q.num.toNat + 1)).symm
      rw [e1, ← e2]
      exact hgrow
    have hlt : 2 ^ (q.num.toNat * (2 ^ q.num.toNat + 1) + 1)
        < 3 ^ (q.den * (2 ^ q.num.toNat + 1)) :=
      Nat.lt_of_le_of_ne hle2
        (fun heq => bt3a_two_pow_ne_three_pow (by omega) heq)
    have hnat : q.num.toNat * (q.den * (2 ^ q.num.toNat + 1))
        < (q.num.toNat * (2 ^ q.num.toNat + 1) + 1) * q.den := by
      have e : q.num.toNat * (q.den * (2 ^ q.num.toNat + 1))
          = (q.num.toNat * (2 ^ q.num.toNat + 1)) * q.den := by ac_rfl
      rw [e, Nat.add_mul, Nat.one_mul]
      exact Nat.lt_add_of_pos_right q.den_pos
    have hInt : ((q.num.toNat : Int)) * ((q.den * (2 ^ q.num.toNat + 1) : Nat) : Int)
        < (((q.num.toNat * (2 ^ q.num.toNat + 1) + 1 : Nat) : Int)) * ((q.den : Nat) : Int) := by
      have hh := Int.ofNat_lt.mpr hnat
      rw [Int.natCast_mul, Int.natCast_mul] at hh
      exact hh
    refine ⟨⟨((q.num.toNat * (2 ^ q.num.toNat + 1) + 1 : Nat) : Int),
      q.den * (2 ^ q.num.toNat + 1), Nat.mul_pos q.den_pos hK⟩, ?_, ?_⟩
    · refine Or.inr ⟨bt3a_qLe_zero_of_num (Int.natCast_nonneg _), ?_⟩
      have htoN : (((q.num.toNat * (2 ^ q.num.toNat + 1) + 1 : Nat) : Int)).toNat
          = q.num.toNat * (2 ^ q.num.toNat + 1) + 1 := Int.toNat_natCast _
      rw [htoN]
      exact (bt3a_pow_iff_int (A := q.num.toNat * (2 ^ q.num.toNat + 1) + 1)
        (d := q.den * (2 ^ q.num.toNat + 1)) (m := 3)).mpr hlt
    · rw [Int.toNat_of_nonneg hq0] at hInt
      exact hInt

def bt3a_log2_dec (r : RatV3) : Decidable ((log2Cut 3).L r) :=
  (inferInstance : Decidable (qLt r qZero ∨
    (qLe qZero r ∧ (2 : Int) ^ r.num.toNat < (3 : Int) ^ r.den)))

theorem bt3a_log2_located : Located (log2Cut 3) := by
  intro p q hpq
  haveI : Decidable ((log2Cut 3).L q) := bt3a_log2_dec q
  by_cases hq : (log2Cut 3).L q
  · exact Or.inl (bt3a_log2_downward q p hq hpq)
  · exact Or.inr hq

theorem T_BT_3_1_log2_isReal : T_BT_3_1_log2_isReal_stmt :=
  ⟨⟨bt3a_log2_respects 3, bt3a_log2_nonempty, bt3a_log2_bounded, bt3a_log2_downward,
    bt3a_log2_no_max⟩, bt3a_log2_located⟩

theorem T_BT_3_1_log2_bracket : T_BT_3_1_log2_bracket_stmt := by
  constructor
  · refine ⟨bt3Ratio 3 2 (by decide), ?_, ?_⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact bt2_qLt_irrefl _
  · refine ⟨bt3Ratio 159 100 (by decide), ?_, ?_⟩
    · show qLt _ _
      decide
    · show ¬ (qLt _ _ ∨ (qLe _ _ ∧ (2 : Int) ^ _ < (3 : Int) ^ _))
      decide

/-! ---------------------------------------------------------------------------
log_2 3 is not a rational share.
--------------------------------------------------------------------------- -/

theorem bt3a_two_pow_pred {c : Nat} (h : 1 ≤ c) : 2 * 2 ^ (c - 1) = 2 ^ c := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

theorem bt3a_not_qLt_zero_of_num {p : RatV3} (h : (0 : Int) ≤ p.num) : ¬ qLt p qZero := by
  intro hneg
  have hneg' := hneg
  simp only [qLt, qZero, Int.zero_mul] at hneg'
  omega

theorem T_BT_3_1_log2_irrational : T_BT_3_1_log2_irrational_stmt := by
  rintro ⟨r, hr⟩
  have hhalf : (log2Cut 3).L (bt3Ratio 1 2 (by decide)) := by
    show qLt _ _ ∨ (qLe _ _ ∧ (2 : Int) ^ _ < (3 : Int) ^ _)
    decide
  have hpos : qLt qZero r :=
    bt2_qLt_trans (by decide : qLt qZero (bt3Ratio 1 2 (by decide))) ((hr _).mp hhalf)
  have hrnum : 0 < r.num := (bt2_qLt_zero_iff r).mp hpos
  have hrle : qLe qZero r := bt2m_qLe_of_lt hpos
  have hrnu : ((r.num.toNat : Int)) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrnum)
  rcases Nat.lt_trichotomy (2 ^ r.num.toNat) (3 ^ r.den) with hlt | heq | hgt
  · have hpw : (2 : Int) ^ r.num.toNat < (3 : Int) ^ r.den :=
      (bt3a_pow_iff_int (A := r.num.toNat) (d := r.den) (m := 3)).mpr hlt
    have hcontra := (hr r).mp (Or.inr ⟨hrle, hpw⟩)
    exact bt2_qLt_irrefl r hcontra
  · have hone : 1 ≤ r.num.toNat := by
      have h2 : ((1 : Int)) ≤ ((r.num.toNat : Int)) := by
        rw [hrnu]
        exact hrnum
      exact Int.ofNat_le.mp h2
    exact bt3a_two_pow_ne_three_pow hone heq
  · have hk2 : 0 < 3 ^ r.den + 1 := Nat.succ_pos _
    have hapos : 0 < r.num.toNat :=
      Int.natCast_pos.mp (by rw [hrnu]; exact hrnum)
    have hN : 1 ≤ r.num.toNat * (3 ^ r.den + 1) := by
      have h := Nat.mul_pos hapos hk2
      omega
    have hgrow : 2 * (3 ^ r.den) ^ (3 ^ r.den + 1)
        ≤ (2 ^ r.num.toNat) ^ (3 ^ r.den + 1) := bt3a_pow_growth_le _ _ hgt
    have hg2 : 2 * 3 ^ (r.den * (3 ^ r.den + 1))
        ≤ 2 ^ (r.num.toNat * (3 ^ r.den + 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hgrow
      exact hgrow
    have hnotlt : ¬ (2 ^ (r.num.toNat * (3 ^ r.den + 1) - 1)
        < 3 ^ (r.den * (3 ^ r.den + 1))) := by
      intro hcon
      have e1 := bt3a_two_pow_pred hN
      have h2 : 2 ^ (r.num.toNat * (3 ^ r.den + 1))
          < 2 ^ (r.num.toNat * (3 ^ r.den + 1)) := by
        calc 2 ^ (r.num.toNat * (3 ^ r.den + 1))
            = 2 * 2 ^ (r.num.toNat * (3 ^ r.den + 1) - 1) := e1.symm
          _ < 2 * 3 ^ (r.den * (3 ^ r.den + 1)) :=
              Nat.mul_lt_mul_of_pos_left hcon (by decide : 0 < 2)
          _ ≤ 2 ^ (r.num.toNat * (3 ^ r.den + 1)) := hg2
      exact Nat.lt_irrefl _ h2
    have hmain : ((r.num.toNat * (3 ^ r.den + 1) - 1 : Nat) : Int) * ((r.den : Nat) : Int)
        < r.num * ((r.den * (3 ^ r.den + 1) : Nat) : Int) := by
      have e : ((r.num.toNat * (3 ^ r.den + 1) - 1 : Nat) : Int)
          = ((r.num.toNat * (3 ^ r.den + 1) : Nat) : Int) - 1 := by
        have hsum : ((r.num.toNat * (3 ^ r.den + 1) - 1 : Nat) : Int) + 1
            = ((r.num.toNat * (3 ^ r.den + 1) : Nat) : Int) := by
          rw [← Int.natCast_one, ← Int.natCast_add]
          rw [Nat.sub_add_cancel hN]
        omega
      have hbk : ((r.den * (3 ^ r.den + 1) : Nat) : Int)
          = ((r.den : Nat) : Int) * ((3 ^ r.den + 1 : Nat) : Int) := Int.natCast_mul _ _
      have hNk : ((r.num.toNat * (3 ^ r.den + 1) : Nat) : Int)
          = ((r.num.toNat : Int)) * ((3 ^ r.den + 1 : Nat) : Int) := Int.natCast_mul _ _
      rw [e, hbk, hNk, hrnu, Int.sub_mul, Int.one_mul]
      have he : r.num * (((r.den : Nat) : Int) * ((3 ^ r.den + 1 : Nat) : Int))
          = r.num * ((3 ^ r.den + 1 : Nat) : Int) * ((r.den : Nat) : Int) := by
        ac_rfl
      rw [he]
      have hbpos : (0 : Int) < ((r.den : Nat) : Int) := by
        have h := r.den_pos
        omega
      omega
    have hnotL : ¬ (log2Cut 3).L ⟨((r.num.toNat * (3 ^ r.den + 1) - 1 : Nat) : Int),
        r.den * (3 ^ r.den + 1), Nat.mul_pos r.den_pos (Nat.succ_pos _)⟩ := by
      intro hL
      rcases hL with hneg | ⟨_, hpw⟩
      · exact bt3a_not_qLt_zero_of_num (Int.natCast_nonneg _) hneg
      · have hc : 2 ^ (r.num.toNat * (3 ^ r.den + 1) - 1)
            < 3 ^ (r.den * (3 ^ r.den + 1)) := by
          have hh := hpw
          rw [Int.toNat_natCast] at hh
          exact (bt3a_pow_iff_int (A := r.num.toNat * (3 ^ r.den + 1) - 1)
            (d := r.den * (3 ^ r.den + 1)) (m := 3)).mp hh
        exact hnotlt hc
    exact hnotL ((hr _).mpr hmain)
end Qubiticks