import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 rational-series analysis (scratch).

Helpers carry the prefix btsr_.  Everything is over the share carrier RatV3.

Contents.
  * nonnegativity read off the numerator, absolute-value transport;
  * term magnitudes btsr_E / btsr_O / btsr_Codd / btsr_Sodd of the cosine and
    sine Taylor terms, with the one-step magnitude comparisons produced by the
    term step lemmas bt3t_cosTerm_step / bt3t_sinTerm_step;
  * monotonicity of the odd and even truncations on both sides of the window;
  * truncation magnitude bounds |cosSum| <= 32 and |sinSum| <= 32 on the window;
  * the tail bounds in the shape bt3a_series_isReal consumes, with
    interlacing rather than a geometric pairing;
  * the geometric vanishing of those bounds and the three IsReal statements;
  * the two-sided rational brackets.
-/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace Qubiticks

/-! ## Nonnegativity read off the numerator -/

theorem btsr_qLe_zero_iff (a : RatV3) : qLe qZero a ↔ (0 : Int) ≤ a.num := by
  show (0 : Int) * ((a.den : Nat) : Int) ≤ a.num * ((1 : Nat) : Int) ↔ (0 : Int) ≤ a.num
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem btsr_qLt_zero_iff (a : RatV3) : qLt qZero a ↔ (0 : Int) < a.num := by
  show (0 : Int) * ((a.den : Nat) : Int) < a.num * ((1 : Nat) : Int) ↔ (0 : Int) < a.num
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

/-! ## Absolute-value transport -/

/-- A non-negative share equals its own absolute value. -/
theorem btsr_qAbs_of_nonneg (a : RatV3) (h : qLe qZero a) : qEq (qAbs a) a := by
  have h0 : (0 : Int) ≤ a.num := (btsr_qLe_zero_iff a).mp h
  have h1 : (((a.num.natAbs : Nat)) : Int) = a.num := Int.natAbs_of_nonneg h0
  show ((a.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
      = a.num * ((a.den : Nat) : Int)
  rw [h1]

/-- A non-positive share's absolute value is its negation. -/
theorem btsr_qAbs_of_nonpos (a : RatV3) (h : qLe a qZero) : qEq (qAbs a) (qNeg a) := by
  have hneg : qLe qZero (qNeg a) := bt3t_qLe_neg_of_nonpos a h
  have h0 : (0 : Int) ≤ (-a.num) := (btsr_qLe_zero_iff (qNeg a)).mp hneg
  have h1 : ((-a.num).natAbs) = a.num.natAbs := Int.natAbs_neg a.num
  have h2 : ((((-a.num).natAbs : Nat)) : Int) = -a.num := Int.natAbs_of_nonneg h0
  have hk : (((a.num.natAbs : Nat)) : Int) = -a.num := by
    rw [← h1]; exact h2
  show ((a.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
      = (-a.num) * ((a.den : Nat) : Int)
  rw [← hk]

/-- The absolute value respects the cross-product equality of the shares. -/
theorem btsr_qAbs_congr {a b : RatV3} (h : qEq a b) : qEq (qAbs a) (qAbs b) := by
  have hbd : (0 : Int) ≤ ((b.den : Nat) : Int) := Int.natCast_nonneg _
  have had : (0 : Int) ≤ ((a.den : Nat) : Int) := Int.natCast_nonneg _
  have ha : ((((a.num * ((b.den : Nat) : Int)).natAbs : Nat)) : Int)
      = ((a.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg hbd]
  have hb : ((((b.num * ((a.den : Nat) : Int)).natAbs : Nat)) : Int)
      = ((b.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg had]
  show ((a.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int)
      = ((b.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
  rw [← ha, ← hb, h]

/-- Magnitude of a step: if t' = -(c * t) with 0 <= c <= 1 then |t'| <= |t|. -/
theorem btsr_abs_step_le (c t : RatV3) (hc0 : qLe qZero c) (hc1 : qLe c qOne) :
    qLe (qAbs (qNeg (qMul c t))) (qAbs t) := by
  have h1 : qEq (qAbs (qNeg (qMul c t))) (qAbs (qMul c t)) := bt3a_qAbs_neg (qMul c t)
  have h2 : qEq (qAbs (qMul c t)) (qMul (qAbs c) (qAbs t)) := bt3a_qAbs_mul c t
  have h3 : qEq (qMul (qAbs c) (qAbs t)) (qMul c (qAbs t)) :=
    bt2_qMul_congr_left (btsr_qAbs_of_nonneg c hc0)
  have h4 : qLe (qMul c (qAbs t)) (qMul qOne (qAbs t)) :=
    bt2m_qLe_mul_right hc1 (bt3a_qLe_qZero_qAbs t)
  have h5 : qEq (qMul qOne (qAbs t)) (qAbs t) := bt2m_v_one_mul (qAbs t)
  have hkey : qEq (qAbs (qNeg (qMul c t))) (qMul c (qAbs t)) :=
    bt2_qEq_trans h1 (bt2_qEq_trans h2 h3)
  exact bt2m_qLe_congr (bt2_qEq_symm hkey) h5 h4

/-- The same, stated with an explicit equation for the successor term. -/
theorem btsr_step_le_of (c t t' : RatV3) (hc0 : qLe qZero c) (hc1 : qLe c qOne)
    (hstep : qEq t' (qNeg (qMul c t))) : qLe (qAbs t') (qAbs t) :=
  bt2m_qLe_congr (bt2_qEq_symm (btsr_qAbs_congr hstep)) (bt2_qEq_refl (qAbs t))
    (btsr_abs_step_le c t hc0 hc1)

/-! ## The term magnitudes -/

/-- The magnitude of the even cosine term t_(2n). -/
def btsr_E (n : Nat) (theta : RatV3) : RatV3 := qAbs (bt3CosTerm (2 * n) theta)

/-- The magnitude of the even sine term t_(2n). -/
def btsr_O (n : Nat) (theta : RatV3) : RatV3 := qAbs (bt3SinTerm (2 * n) theta)

/-- The magnitude of the odd cosine term t_(2n+1). -/
def btsr_Codd (n : Nat) (theta : RatV3) : RatV3 := qAbs (bt3CosTerm (2 * n + 1) theta)

/-- The magnitude of the odd sine term t_(2n+1). -/
def btsr_Sodd (n : Nat) (theta : RatV3) : RatV3 := qAbs (bt3SinTerm (2 * n + 1) theta)

theorem btsr_E_nonneg (n : Nat) (theta : RatV3) : qLe qZero (btsr_E n theta) :=
  bt3a_qLe_qZero_qAbs _

theorem btsr_O_nonneg (n : Nat) (theta : RatV3) : qLe qZero (btsr_O n theta) :=
  bt3a_qLe_qZero_qAbs _

theorem btsr_Codd_nonneg (n : Nat) (theta : RatV3) : qLe qZero (btsr_Codd n theta) :=
  bt3a_qLe_qZero_qAbs _

theorem btsr_Sodd_nonneg (n : Nat) (theta : RatV3) : qLe qZero (btsr_Sodd n theta) :=
  bt3a_qLe_qZero_qAbs _

/-! ## The terms themselves, read off their magnitudes -/

theorem btsr_cosTerm_even_abs (k : Nat) (theta : RatV3) :
    qEq (btsr_E k theta) (bt3CosTerm (2 * k) theta) :=
  btsr_qAbs_of_nonneg _ (bt3t_cosTerm_even_nonneg k theta)

theorem btsr_cosTerm_odd_abs (k : Nat) (theta : RatV3) :
    qEq (btsr_Codd k theta) (qNeg (bt3CosTerm (2 * k + 1) theta)) :=
  btsr_qAbs_of_nonpos _ (bt3t_cosTerm_odd_nonpos k theta)

theorem btsr_sinTerm_even_abs_pos (k : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    qEq (btsr_O k theta) (bt3SinTerm (2 * k) theta) :=
  btsr_qAbs_of_nonneg _ (bt3t_sinTerm_even_nonneg k theta hθ)

theorem btsr_sinTerm_odd_abs_pos (k : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    qEq (btsr_Sodd k theta) (qNeg (bt3SinTerm (2 * k + 1) theta)) :=
  btsr_qAbs_of_nonpos _ (bt3t_sinTerm_odd_nonpos k theta hθ)

theorem btsr_sinTerm_odd_abs_neg (k : Nat) (theta : RatV3) (hθ : qLe theta qZero) :
    qEq (btsr_Sodd k theta) (bt3SinTerm (2 * k + 1) theta) :=
  btsr_qAbs_of_nonneg _ (bt3t_sinTerm_odd_nonneg k theta hθ)

/-- theta <= 0 makes the even-index sine terms non-positive. -/
theorem btsr_sinTerm_even_nonpos (k : Nat) (theta : RatV3) (hθ : qLe theta qZero) :
    qLe (bt3SinTerm (2 * k) theta) qZero := by
  show qLe (qMul (qMul (bt3AltSign (2 * k)) (qMul theta (bt3ThetaSqPow (2 * k) theta)))
    (bt3InvFact (2 * (2 * k) + 1))) qZero
  have hAS : qEq (qMul (bt3AltSign (2 * k)) (qMul theta (bt3ThetaSqPow (2 * k) theta)))
      (qMul theta (bt3ThetaSqPow (2 * k) theta)) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_even k)) (bt2m_v_one_mul _)
  have hP : qLe (qMul (qMul theta (bt3ThetaSqPow (2 * k) theta))
      (bt3InvFact (2 * (2 * k) + 1))) qZero :=
    bt2m_qMul_nonpos_of_le
      (bt2m_qMul_nonpos_of_le hθ (bt3t_thetaSqPow_nonneg (2 * k) theta))
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k) + 1)))
  exact bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_congr_left hAS)) (bt2_qEq_refl qZero) hP

theorem btsr_sinTerm_even_abs_neg (k : Nat) (theta : RatV3) (hθ : qLe theta qZero) :
    qEq (btsr_O k theta) (qNeg (bt3SinTerm (2 * k) theta)) :=
  btsr_qAbs_of_nonpos _ (btsr_sinTerm_even_nonpos k theta hθ)

/-! ## The one-step magnitude comparisons

Every comparison below is a single Taylor step: |t_(j+1)| <= |t_(j)| as soon as the
coefficient theta^2 / ((2j+2)(2j+1)) (cosine) resp. theta^2 / ((2j+3)(2j+2))
(sine) is at most one.  On the window theta^2 <= 16 that holds exactly when the
denominator is at least 16, which is what each hypothesis below records.
-/

/-- The Taylor coefficient theta^2 / M is non-negative. -/
theorem btsr_coeff_nonneg (theta : RatV3) (M : Nat) (hM : 0 < M) :
    qLe qZero (qMul (qMul theta theta) (bt3Ratio 1 M hM)) :=
  bt2m_qLe_mul_nonneg (bt3t_self_mul_nonneg theta) (bt2_qLe_of_lt (bt3t_ratio_pos M hM))

/-- Odd cosine terms are dominated by the preceding even one (k >= 1). -/
theorem btsr_cos_Codd_le_E (k : Nat) (theta : RatV3) (hk : 1 ≤ k)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_Codd k theta) (btsr_E k theta) := by
  have h16 : 16 ≤ (2 * (2 * k) + 2) * (2 * (2 * k) + 1) :=
    bt3t_den_ge _ _ (by omega) (by omega)
  have hM : 0 < (2 * (2 * k) + 2) * (2 * (2 * k) + 1) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 16) h16
  have hstep : qEq (bt3CosTerm (2 * k + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k) + 2) * (2 * (2 * k) + 1)) hM))
        (bt3CosTerm (2 * k) theta))) := bt3t_cosTerm_step (2 * k) theta hM
  exact btsr_step_le_of _ _ _ (btsr_coeff_nonneg theta _ hM)
    (bt3t_coeff_le_one _ hM h16 theta hth) hstep

/-- The even cosine term t_(2k+2) is dominated by the odd one t_(2k+1) (k >= 1). -/
theorem btsr_cos_E_le_Codd (k : Nat) (theta : RatV3) (hk : 1 ≤ k)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_E (k + 1) theta) (btsr_Codd k theta) := by
  have h16 : 16 ≤ (2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1) :=
    bt3t_den_ge _ _ (by omega) (by omega)
  have hM : 0 < (2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 16) h16
  have hstep : qEq (bt3CosTerm (2 * k + 1 + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1)) hM))
        (bt3CosTerm (2 * k + 1) theta))) := bt3t_cosTerm_step (2 * k + 1) theta hM
  exact btsr_step_le_of _ _ _ (btsr_coeff_nonneg theta _ hM)
    (bt3t_coeff_le_one _ hM h16 theta hth) hstep

/-- Odd sine terms are dominated by the preceding even one (k >= 1). -/
theorem btsr_sin_Sodd_le_O (k : Nat) (theta : RatV3) (hk : 1 ≤ k)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_Sodd k theta) (btsr_O k theta) := by
  have h16 : 16 ≤ (2 * (2 * k) + 3) * (2 * (2 * k) + 2) :=
    bt3t_den_ge _ _ (by omega) (by omega)
  have hM : 0 < (2 * (2 * k) + 3) * (2 * (2 * k) + 2) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 16) h16
  have hstep : qEq (bt3SinTerm (2 * k + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k) + 3) * (2 * (2 * k) + 2)) hM))
        (bt3SinTerm (2 * k) theta))) := bt3t_sinTerm_step (2 * k) theta hM
  exact btsr_step_le_of _ _ _ (btsr_coeff_nonneg theta _ hM)
    (bt3t_coeff_le_one _ hM h16 theta hth) hstep

/-- The even sine term t_(2k+2) is dominated by the odd one t_(2k+1) (all k). -/
theorem btsr_sin_O_le_Sodd (k : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_O (k + 1) theta) (btsr_Sodd k theta) := by
  have h16 : 16 ≤ (2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2) :=
    bt3t_den_ge _ _ (by omega) (by omega)
  have hM : 0 < (2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 16) h16
  have hstep : qEq (bt3SinTerm (2 * k + 1 + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2)) hM))
        (bt3SinTerm (2 * k + 1) theta))) := bt3t_sinTerm_step (2 * k + 1) theta hM
  exact btsr_step_le_of _ _ _ (btsr_coeff_nonneg theta _ hM)
    (bt3t_coeff_le_one _ hM h16 theta hth) hstep


/-! ## Elementary sum manipulations -/

/-- Adding a non-positive term does not increase a sum. -/
theorem btsr_sum_le_of_nonpos (A t : RatV3) (h : qLe t qZero) : qLe (qAdd A t) A := by
  have h1 : qLe (qAdd A t) (qAdd A qZero) := bt2m_qLe_add_left h
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qAdd_zero A) h1

/-- A difference is non-positive when the minuend is below the subtrahend. -/
theorem btsr_qSub_nonpos {a b : RatV3} (h : qLe a b) : qLe (qSub a b) qZero := by
  have h1 : qLe (qNeg b) (qNeg a) := bt2m_qLe_neg h
  have h2 : qLe (qAdd a (qNeg b)) (qAdd a (qNeg a)) := bt2m_qLe_add_left h1
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qAdd_neg a) h2

/-- -(A) + B <= 0 as soon as B <= A. -/
theorem btsr_pair_neg (A B : RatV3) (h : qLe B A) : qLe (qAdd (qNeg A) B) qZero := by
  have h1 : qLe (qAdd (qNeg A) B) (qAdd (qNeg A) A) := bt2m_qLe_add_left h
  have h2 : qEq (qAdd (qNeg A) A) qZero :=
    bt2_qEq_trans (bt2_qAdd_comm (qNeg A) A) (bt2_qAdd_neg A)
  exact bt2m_qLe_congr (bt2_qEq_refl _) h2 h1

/-- The same in the shape of an actual pair of terms: A is the magnitude of the
first term (which is -A) and B that of the second, and B <= A makes the pair
non-positive. -/
theorem btsr_pair_le_of (A B t1 t2 : RatV3) (h1 : qEq A (qNeg t1)) (h2 : qEq B t2)
    (h : qLe B A) : qLe (qAdd t1 t2) qZero := by
  have h1' : qEq t1 (qNeg A) :=
    bt2_qEq_trans (bt2_qEq_symm (bt2_qNeg_neg t1)) (bt2_qEq_symm (bt2m_qNeg_congr h1))
  have h2' : qEq t2 B := bt2_qEq_symm h2
  exact bt2m_qLe_congr (bt2_qEq_symm (bt3_qAdd_congr2 h1' h2')) (bt2_qEq_refl qZero)
    (btsr_pair_neg A B h)

/-! ## The Taylor sums one term at a time -/

theorem btsr_cosSum_step1 (j : Nat) (theta : RatV3) :
    qEq (cosSum (j + 1) theta) (qAdd (cosSum j theta) (bt3CosTerm (j + 1) theta)) :=
  bt2_qEq_refl _

theorem btsr_cosSum_step2 (j : Nat) (theta : RatV3) :
    qEq (cosSum (j + 2) theta)
      (qAdd (cosSum j theta) (qAdd (bt3CosTerm (j + 1) theta) (bt3CosTerm (j + 2) theta))) := by
  have e0 : qEq (cosSum (j + 2) theta)
      (qAdd (cosSum (j + 1) theta) (bt3CosTerm (j + 2) theta)) := bt2_qEq_refl _
  have e1 : qEq (qAdd (cosSum (j + 1) theta) (bt3CosTerm (j + 2) theta))
      (qAdd (qAdd (cosSum j theta) (bt3CosTerm (j + 1) theta)) (bt3CosTerm (j + 2) theta)) :=
    bt2_qAdd_congr_left (bt2_qEq_refl _)
  have e2 : qEq (qAdd (qAdd (cosSum j theta) (bt3CosTerm (j + 1) theta)) (bt3CosTerm (j + 2) theta))
      (qAdd (cosSum j theta) (qAdd (bt3CosTerm (j + 1) theta) (bt3CosTerm (j + 2) theta))) :=
    bt2_qAdd_assoc _ _ _
  exact bt2_qEq_trans e0 (bt2_qEq_trans e1 e2)

theorem btsr_sinSum_step1 (j : Nat) (theta : RatV3) :
    qEq (sinSum (j + 1) theta) (qAdd (sinSum j theta) (bt3SinTerm (j + 1) theta)) :=
  bt2_qEq_refl _

theorem btsr_sinSum_step2 (j : Nat) (theta : RatV3) :
    qEq (sinSum (j + 2) theta)
      (qAdd (sinSum j theta) (qAdd (bt3SinTerm (j + 1) theta) (bt3SinTerm (j + 2) theta))) := by
  have e0 : qEq (sinSum (j + 2) theta)
      (qAdd (sinSum (j + 1) theta) (bt3SinTerm (j + 2) theta)) := bt2_qEq_refl _
  have e1 : qEq (qAdd (sinSum (j + 1) theta) (bt3SinTerm (j + 2) theta))
      (qAdd (qAdd (sinSum j theta) (bt3SinTerm (j + 1) theta)) (bt3SinTerm (j + 2) theta)) :=
    bt2_qAdd_congr_left (bt2_qEq_refl _)
  have e2 : qEq (qAdd (qAdd (sinSum j theta) (bt3SinTerm (j + 1) theta)) (bt3SinTerm (j + 2) theta))
      (qAdd (sinSum j theta) (qAdd (bt3SinTerm (j + 1) theta) (bt3SinTerm (j + 2) theta))) :=
    bt2_qAdd_assoc _ _ _
  exact bt2_qEq_trans e0 (bt2_qEq_trans e1 e2)

/-! ## Interlacing of the odd and even truncations

The odd truncations increase on the whole window and the even ones decrease from
index two onwards; every odd truncation sits below the next even one and every even
one above the preceding odd one.  This is what replaces the geometric pairing.
-/

/-- Odd cosine truncations sit below the next even one. -/
theorem btsr_cosSum_odd_le_next (k : Nat) (theta : RatV3) :
    qLe (cosSum (2 * k + 1) theta) (cosSum (2 * k + 2) theta) := by
  have hstep : qEq (cosSum (2 * k + 2) theta)
      (qAdd (cosSum (2 * k + 1) theta) (bt3CosTerm (2 * k + 2) theta)) := bt2_qEq_refl _
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hstep)
    (bt2m_qLe_self_add (bt3t_cosTerm_even_nonneg (k + 1) theta))

/-- Every odd cosine truncation sits above the preceding even one. -/
theorem btsr_cosSum_even_ge_odd (k : Nat) (theta : RatV3) :
    qLe (cosSum (2 * k + 1) theta) (cosSum (2 * k) theta) := by
  have hstep : qEq (cosSum (2 * k + 1) theta)
      (qAdd (cosSum (2 * k) theta) (bt3CosTerm (2 * k + 1) theta)) := bt2_qEq_refl _
  exact bt2m_qLe_congr (bt2_qEq_symm hstep) (bt2_qEq_refl _)
    (btsr_sum_le_of_nonpos _ _ (bt3t_cosTerm_odd_nonpos k theta))

/-- The pair (2k+1, 2k+2) of the cosine series is non-positive (k >= 1). -/
theorem btsr_cos_pairB_nonpos (k : Nat) (theta : RatV3) (hk : 1 ≤ k)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (bt3CosTerm (2 * k + 1) theta) (bt3CosTerm (2 * k + 2) theta)) qZero :=
  btsr_pair_le_of _ _ _ _
    (btsr_cosTerm_odd_abs k theta) (btsr_cosTerm_even_abs (k + 1) theta)
    (btsr_cos_E_le_Codd k theta hk hth)

/-- Even cosine truncations decrease from index two onwards. -/
theorem btsr_cosSum_even_down (k : Nat) (theta : RatV3) (hk : 1 ≤ k)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * k + 2) theta) (cosSum (2 * k) theta) := by
  have hpair := btsr_cos_pairB_nonpos k theta hk hth
  have hstep : qEq (cosSum (2 * k + 2) theta)
      (qAdd (cosSum (2 * k) theta)
        (qAdd (bt3CosTerm (2 * k + 1) theta) (bt3CosTerm (2 * k + 2) theta))) :=
    btsr_cosSum_step2 (2 * k) theta
  exact bt2m_qLe_congr (bt2_qEq_symm hstep) (bt2_qEq_refl _)
    (btsr_sum_le_of_nonpos _ _ hpair)

/-! ### The same interlacing for the sine series, on each side of the origin -/

/-- theta >= 0: odd sine truncations sit below the next even one. -/
theorem btsr_sinSum_pos_odd_le_next (k : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    qLe (sinSum (2 * k + 1) theta) (sinSum (2 * k + 2) theta) := by
  have hstep : qEq (sinSum (2 * k + 2) theta)
      (qAdd (sinSum (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta)) := bt2_qEq_refl _
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hstep)
    (bt2m_qLe_self_add (bt3t_sinTerm_even_nonneg (k + 1) theta hθ))

/-- theta >= 0: every odd sine truncation sits above the preceding even one. -/
theorem btsr_sinSum_pos_even_ge_odd (k : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    qLe (sinSum (2 * k + 1) theta) (sinSum (2 * k) theta) := by
  have hstep : qEq (sinSum (2 * k + 1) theta)
      (qAdd (sinSum (2 * k) theta) (bt3SinTerm (2 * k + 1) theta)) := bt2_qEq_refl _
  exact bt2m_qLe_congr (bt2_qEq_symm hstep) (bt2_qEq_refl _)
    (btsr_sum_le_of_nonpos _ _ (bt3t_sinTerm_odd_nonpos k theta hθ))

/-- theta >= 0: the pair (2k+1, 2k+2) of the sine series is non-positive. -/
theorem btsr_sin_pairB_nonpos_pos (k : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (bt3SinTerm (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta)) qZero :=
  btsr_pair_le_of _ _ _ _
    (btsr_sinTerm_odd_abs_pos k theta hθ) (btsr_sinTerm_even_abs_pos (k + 1) theta hθ)
    (btsr_sin_O_le_Sodd k theta hth)

/-- theta >= 0: even sine truncations decrease. -/
theorem btsr_sinSum_pos_even_down (k : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * k + 2) theta) (sinSum (2 * k) theta) := by
  have hpair := btsr_sin_pairB_nonpos_pos k theta hθ hth
  have hstep : qEq (sinSum (2 * k + 2) theta)
      (qAdd (sinSum (2 * k) theta)
        (qAdd (bt3SinTerm (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta))) :=
    btsr_sinSum_step2 (2 * k) theta
  exact bt2m_qLe_congr (bt2_qEq_symm hstep) (bt2_qEq_refl _)
    (btsr_sum_le_of_nonpos _ _ hpair)

/-- theta <= 0: even sine truncations sit below the next odd one. -/
theorem btsr_sinSum_neg_even_le_next (k : Nat) (theta : RatV3) (hθ : qLe theta qZero) :
    qLe (sinSum (2 * k) theta) (sinSum (2 * k + 1) theta) := by
  have hstep : qEq (sinSum (2 * k + 1) theta)
      (qAdd (sinSum (2 * k) theta) (bt3SinTerm (2 * k + 1) theta)) := bt2_qEq_refl _
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hstep)
    (bt2m_qLe_self_add (bt3t_sinTerm_odd_nonneg k theta hθ))

/-- theta <= 0: every even sine truncation sits above the previous odd one. -/
theorem btsr_sinSum_neg_odd_ge_even (k : Nat) (theta : RatV3) (hθ : qLe theta qZero) :
    qLe (sinSum (2 * k) theta) (sinSum (2 * k + 1) theta) :=
  btsr_sinSum_neg_even_le_next k theta hθ

/-- theta <= 0: the pair (2k+2, 2k+3) of the sine series is non-positive. -/
theorem btsr_sin_pairC_nonpos (k : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 3) theta)) qZero :=
  btsr_pair_le_of _ _ _ _
    (btsr_sinTerm_even_abs_neg (k + 1) theta hθ) (btsr_sinTerm_odd_abs_neg (k + 1) theta hθ)
    (btsr_sin_Sodd_le_O (k + 1) theta (by omega) hth)

/-- theta <= 0: odd sine truncations decrease. -/
theorem btsr_sinSum_neg_odd_down (k : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * k + 3) theta) (sinSum (2 * k + 1) theta) := by
  have hpair := btsr_sin_pairC_nonpos k theta hθ hth
  have hstep : qEq (sinSum (2 * k + 3) theta)
      (qAdd (sinSum (2 * k + 1) theta)
        (qAdd (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 3) theta))) :=
    btsr_sinSum_step2 (2 * k + 1) theta
  exact bt2m_qLe_congr (bt2_qEq_symm hstep) (bt2_qEq_refl _)
    (btsr_sum_le_of_nonpos _ _ hpair)


/-! ## Integer-share arithmetic helpers -/

theorem btsr_qOfInt_mul (a b : Int) : qEq (qMul (qOfInt a) (qOfInt b)) (qOfInt (a * b)) :=
  bt2_qEq_refl _

theorem btsr_qOfInt_le (a b : Int) (h : a ≤ b) : qLe (qOfInt a) (qOfInt b) := by
  show a * ((1 : Nat) : Int) ≤ b * ((1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.mul_one]
  exact h

theorem btsr_qOfInt_lt (a b : Int) (h : a < b) : qLt (qOfInt a) (qOfInt b) := by
  show a * ((1 : Nat) : Int) < b * ((1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.mul_one]
  exact h

theorem btsr_qOfInt_nonneg (a : Int) (h : (0 : Int) ≤ a) : qLe qZero (qOfInt a) :=
  btsr_qOfInt_le 0 a h

/-- theta^4 <= 256 on the window. -/
theorem btsr_thetaSq_sq_le (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qMul (qMul theta theta) (qMul theta theta)) (qOfInt (256 : Int)) := by
  have h256 : qEq (qMul (qOfInt (16 : Int)) (qOfInt (16 : Int))) (qOfInt (256 : Int)) :=
    btsr_qOfInt_mul 16 16
  refine bt2_qLe_trans
    (a := qMul (qMul theta theta) (qMul theta theta))
    (b := qMul (qOfInt (16 : Int)) (qMul theta theta)) (c := qOfInt (256 : Int))
    (bt2m_qLe_mul_right hth (bt3t_self_mul_nonneg theta)) ?_
  refine bt2_qLe_trans
    (a := qMul (qOfInt (16 : Int)) (qMul theta theta))
    (b := qMul (qOfInt (16 : Int)) (qOfInt (16 : Int))) (c := qOfInt (256 : Int))
    (bt2m_qLe_mul_left hth (btsr_qOfInt_nonneg 16 (by decide))) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm h256)

/-- theta^(2j) <= 16^j on the window. -/
theorem btsr_thetaSqPow_le (j : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (bt3ThetaSqPow j theta) (qOfInt (((16 ^ j : Nat)) : Int)) := by
  induction j with
  | zero => exact btsr_qOfInt_le 1 1 (by decide)
  | succ j ih =>
      have h16j : qLe qZero (qOfInt (((16 ^ j : Nat)) : Int)) :=
        btsr_qOfInt_nonneg _ (Int.natCast_nonneg _)
      have hstep : qLe (qMul (bt3ThetaSqPow j theta) (qMul theta theta))
          (qMul (qOfInt (((16 ^ j : Nat)) : Int)) (qOfInt (16 : Int))) :=
        bt2_qLe_trans
          (bt2m_qLe_mul_right ih (bt3t_self_mul_nonneg theta))
          (bt2m_qLe_mul_left hth h16j)
      have hgoal : qLe (qMul (qOfInt (((16 ^ j : Nat)) : Int)) (qOfInt (16 : Int)))
          (qOfInt (((16 ^ (j + 1) : Nat)) : Int)) := by
        have hm : qEq (qMul (qOfInt (((16 ^ j : Nat)) : Int)) (qOfInt (16 : Int)))
            (qOfInt ((((16 ^ j : Nat)) : Int) * 16)) := btsr_qOfInt_mul _ _
        have hp : ((((16 ^ j : Nat)) : Int) * 16) = (((16 ^ (j + 1) : Nat)) : Int) := by
          rw [Nat.pow_succ]
          show ((((16 ^ j : Nat)) : Int) * ((16 : Nat) : Int)) = (((16 ^ j * 16 : Nat)) : Int)
          exact (Int.natCast_mul (16 ^ j) 16).symm
        rw [hp] at hm
        exact bt2m_qLe_of_qEq hm
      exact bt2_qLe_trans hstep hgoal

/-- theta^(4k) <= 256^k on the window. -/
theorem btsr_thetaSqPow_even_le (k : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (bt3ThetaSqPow (2 * k) theta) (qOfInt (((256 ^ k : Nat)) : Int)) := by
  have h := btsr_thetaSqPow_le (2 * k) theta hth
  have e : (((16 ^ (2 * k) : Nat)) : Int) = (((256 ^ k : Nat)) : Int) := by
    have h1 : (16 ^ (2 * k) : Nat) = ((16 ^ 2) ^ k : Nat) := Nat.pow_mul 16 2 k
    rw [h1]
  rw [e] at h
  exact h

/-- The square of the absolute value is the square. -/
theorem btsr_qAbs_sq (theta : RatV3) :
    qEq (qMul (qAbs theta) (qAbs theta)) (qMul theta theta) :=
  bt2_qEq_trans (bt2_qEq_symm (bt3a_qAbs_mul theta theta))
    (btsr_qAbs_of_nonneg _ (bt3t_self_mul_nonneg theta))

/-- If a * a <= b * b with b > 0 then a <= b. -/
theorem btsr_le_of_sq_le (a b : RatV3) (hb : qLt qZero b)
    (h : qLe (qMul a a) (qMul b b)) : qLe a b := by
  haveI : Decidable (qLt b a) := bt3a_dec_qLt b a
  by_cases hba : qLt b a
  · exact absurd (bt2_qMul_lt_mul_pos hb hba hb hba) (bt2m_not_qLt_of_qLe h)
  · exact bt2_qLe_of_not_lt hba

/-- |theta| <= 4 on the window. -/
theorem btsr_abs_theta_le (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAbs theta) (qOfInt (4 : Int)) := by
  have hsq : qLe (qMul (qAbs theta) (qAbs theta)) (qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) := by
    refine bt2_qLe_trans (a := qMul (qAbs theta) (qAbs theta)) (b := qMul theta theta)
      (c := qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) (bt2m_qLe_of_qEq (btsr_qAbs_sq theta)) ?_
    refine bt2_qLe_trans (a := qMul theta theta) (b := qOfInt (16 : Int))
      (c := qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) hth ?_
    exact bt2m_qLe_of_qEq (bt2_qEq_symm (btsr_qOfInt_mul 4 4))
  exact btsr_le_of_sq_le _ _ (by decide : qLt qZero (qOfInt (4 : Int))) hsq


/-! ## Doubling, and the geometric majorant sequence -/

theorem btsr_qAdd_self_two (a : RatV3) : qEq (qAdd a a) (qMul (qOfInt (2 : Int)) a) := by
  show (a.num * ((a.den : Nat) : Int) + a.num * ((a.den : Nat) : Int))
        * (((1 : Nat) * a.den : Nat) : Int)
      = (2 * a.num) * ((a.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
  rw [← Int.two_mul]
  ac_rfl

/-- The magnitude of the even cosine term t_(2n) is (theta^2)^(2n) / (4n)!. -/
theorem btsr_cosTerm_even_eq (n : Nat) (theta : RatV3) :
    qEq (btsr_E n theta) (qMul (bt3ThetaSqPow (2 * n) theta) (bt3InvFact (2 * (2 * n)))) := by
  have h1 : qEq (btsr_E n theta) (bt3CosTerm (2 * n) theta) := btsr_cosTerm_even_abs n theta
  have h2 : qEq (bt3CosTerm (2 * n) theta)
      (qMul (qMul (bt3AltSign (2 * n)) (bt3ThetaSqPow (2 * n) theta))
        (bt3InvFact (2 * (2 * n)))) := bt2_qEq_refl _
  have h3 : qEq (qMul (bt3AltSign (2 * n)) (bt3ThetaSqPow (2 * n) theta))
      (bt3ThetaSqPow (2 * n) theta) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_even n)) (bt2m_v_one_mul _)
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 (bt2_qMul_congr_left h3))

/-- (theta^2)^(2n) / (4n)! is at most 256^n / (4n)!. -/
theorem btsr_E_le_major (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_E n theta)
      (qMul (qOfInt (((256 ^ n : Nat)) : Int)) (bt3InvFact (2 * (2 * n)))) :=
  bt2_qLe_trans
    (a := btsr_E n theta)
    (b := qMul (bt3ThetaSqPow (2 * n) theta) (bt3InvFact (2 * (2 * n))))
    (c := qMul (qOfInt (((256 ^ n : Nat)) : Int)) (bt3InvFact (2 * (2 * n))))
    (bt2m_qLe_of_qEq (btsr_cosTerm_even_eq n theta))
    (bt2m_qLe_mul_right (btsr_thetaSqPow_even_le n theta hth)
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * n)))))

/-- The share 256^n / (4n)!. -/
def btsr_m (n : Nat) : RatV3 :=
  ⟨((256 ^ n : Nat) : Int), bt3Fact (4 * n), bt3Fact_pos (4 * n)⟩

/-- The geometric majorant s_N = 256^(N+1) / (4N)!. -/
def btsr_s (N : Nat) : RatV3 :=
  ⟨((256 ^ (N + 1) : Nat) : Int), bt3Fact (4 * N), bt3Fact_pos (4 * N)⟩

/-- Two shares with a common denominator are ordered by their numerators. -/
theorem btsr_ratio_le_ratio (x y : Int) (F : Nat) (hF : 0 < F) (h : x <= y) :
    qLe ((⟨x, F, hF⟩ : RatV3)) ((⟨y, F, hF⟩ : RatV3)) := by
  show x * ((F : Nat) : Int) <= y * ((F : Nat) : Int)
  exact Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg F)

/-- A constant multiple of a share over a fixed denominator. -/
theorem btsr_ratio_const (c : Nat) (x : Int) (F : Nat) (hF : 0 < F) :
    qEq (qMul (qOfInt ((c : Int))) ((⟨x, F, hF⟩ : RatV3)))
      ((⟨((c : Int)) * x, F, hF⟩ : RatV3)) := by
  show ((c : Int) * x) * ((F : Nat) : Int) = ((c : Int) * x) * (((1 : Nat) * F : Nat) : Int)
  rw [Nat.one_mul]

/-- (theta^2)^(2n+1) <= 16 * 256^n. -/
theorem btsr_thetaSqPow_odd_le (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (bt3ThetaSqPow (2 * n + 1) theta) (qOfInt (((16 * 256 ^ n : Nat)) : Int)) := by
  have h := btsr_thetaSqPow_le (2 * n + 1) theta hth
  have e : (((16 ^ (2 * n + 1) : Nat)) : Int) = (((16 * 256 ^ n : Nat)) : Int) := by
    have h2 : (16 ^ (2 * n + 1) : Nat) = 16 ^ (2 * n) * 16 := Nat.pow_succ 16 (2 * n)
    have h3 : (16 ^ (2 * n) : Nat) = 256 ^ n := by rw [Nat.pow_mul]
    have h4 : (16 * 256 ^ n : Nat) = 256 ^ n * 16 := Nat.mul_comm 16 _
    rw [h2, h3, h4]
  rw [e] at h
  exact h

/-- x / (4n)! for a bounded numerator, over the canonical denominator. -/
theorem btsr_mul_invFact_m (x : Nat) (n : Nat) :
    qEq (qMul (qOfInt ((x : Int))) (bt3InvFact (2 * (2 * n))))
      ((⟨((x : Int)), bt3Fact (2 * (2 * n)), bt3Fact_pos (2 * (2 * n))⟩ : RatV3)) := by
  show (x : Int) * ((1 : Nat) : Int) * ((bt3Fact (2 * (2 * n)) : Nat) : Int)
      = (x : Int) * (((1 : Nat) * bt3Fact (2 * (2 * n)) : Nat) : Int)
  rw [Nat.one_mul, Int.natCast_one, Int.mul_one]

/-- m_n is s_n divided by 256. -/
theorem btsr_m_mul (n : Nat) :
    qEq (qMul (qOfInt (256 : Int)) (btsr_m n)) (btsr_s n) := by
  refine bt2_qEq_trans (btsr_ratio_const 256 (((256 ^ n : Nat)) : Int) (bt3Fact (4 * n)) (bt3Fact_pos (4*n))) ?_
  have hpow : (256 ^ (n + 1) : Nat) = 256 ^ n * 256 := Nat.pow_succ 256 n
  show ((256 : Int) * (((256 ^ n : Nat)) : Int)) * ((bt3Fact (4*n) : Nat) : Int)
      = (((256 ^ (n+1) : Nat)) : Int) * ((bt3Fact (4*n) : Nat) : Int)
  rw [hpow, Int.natCast_mul, Int.mul_comm (256 : Int) (((256 ^ n : Nat)) : Int)]
  congr 1

/-- A constant multiple of m_n below s_n. -/
theorem btsr_const_le_s (c : Nat) (n : Nat) (h : c <= 256) :
    qLe (qMul (qOfInt ((c : Int))) (btsr_m n)) (btsr_s n) := by
  have hnat : c * 256 ^ n <= 256 ^ (n + 1) := by
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right (256 ^ n) h)
      (Nat.le_of_eq (Nat.mul_comm 256 (256 ^ n)))
  have hI : (((c * 256 ^ n : Nat)) : Int) <= (((256 ^ (n+1) : Nat)) : Int) := Int.ofNat_le.mpr hnat
  have hm : (((c * 256 ^ n : Nat)) : Int) = (c : Int) * (((256 ^ n : Nat)) : Int) :=
    Int.natCast_mul c (256 ^ n)
  have hF : (0 : Int) <= ((bt3Fact (4*n) : Nat) : Int) := Int.natCast_nonneg _
  have hkey := Int.mul_le_mul_of_nonneg_right hI hF
  rw [hm] at hkey
  show (c : Int) * (((256 ^ n : Nat)) : Int) * ((bt3Fact (4*n) : Nat) : Int)
      <= (((256 ^ (n+1) : Nat)) : Int) * (((1 : Nat) * bt3Fact (4*n) : Nat) : Int)
  rw [Nat.one_mul]
  exact hkey

theorem btsr_fact_succ_le (n : Nat) : bt3Fact n <= bt3Fact (n + 1) := by
  have h : bt3Fact (n + 1) = (n + 1) * bt3Fact n := bt3t_fact_succ n
  rw [h]
  refine Nat.le_trans (Nat.le_of_eq (Nat.one_mul (bt3Fact n)).symm) ?_
  exact Nat.mul_le_mul_right (bt3Fact n) (by omega : 1 <= n + 1)

theorem btsr_fact_mono (a b : Nat) (h : a <= b) : bt3Fact a <= bt3Fact b := by
  have key : forall k a : Nat, bt3Fact a <= bt3Fact (a + k) := by
    intro k
    induction k with
    | zero => intro a; exact Nat.le_refl _
    | succ k ih =>
        intro a
        have h1 : a + (k + 1) = (a + k) + 1 := by omega
        rw [h1]
        exact Nat.le_trans (ih a) (btsr_fact_succ_le (a + k))
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  exact key k a

/-- 1 / b! <= 1 / a! when a <= b. -/
theorem btsr_invFact_le (a b : Nat) (h : a <= b) : qLe (bt3InvFact b) (bt3InvFact a) := by
  show (1 : Int) * ((bt3Fact a : Nat) : Int) <= (1 : Int) * ((bt3Fact b : Nat) : Int)
  rw [Int.one_mul, Int.one_mul]
  exact Int.ofNat_le.mpr (btsr_fact_mono a b h)

theorem btsr_mul_invFact_m4 (x : Nat) (n : Nat) :
    qEq (qMul (qOfInt ((x : Int))) (bt3InvFact (2 * (2 * n))))
      ((⟨((x : Int)), bt3Fact (4 * n), bt3Fact_pos (4 * n)⟩ : RatV3)) := by
  have e : 2 * (2 * n) = 4 * n := by omega
  have h := btsr_mul_invFact_m x n
  rw [e] at h
  rw [e]
  exact h

/-- The even cosine term is at most m_n. -/
theorem btsr_E_le_m (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_E n theta) (btsr_m n) :=
  bt2_qLe_trans (btsr_E_le_major n theta hth) (bt2m_qLe_of_qEq (btsr_mul_invFact_m4 (256^n) n))

/-- The absolute value of an alternating sign is the unit. -/
theorem btsr_abs_altSign (j : Nat) : qEq (qAbs (bt3AltSign j)) qOne := by
  induction j with
  | zero => exact (by decide : qEq (qAbs (bt3AltSign 0)) qOne)
  | succ k ih => exact bt2_qEq_trans (bt3a_qAbs_neg (bt3AltSign k)) ih

/-- The even sine term is at most four times the even cosine term. -/
theorem btsr_O_le_E (m : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (btsr_O m theta) (qMul (qOfInt (4 : Int)) (btsr_E m theta)) := by
  have hP : qLe qZero (bt3ThetaSqPow (2 * m) theta) := bt3t_thetaSqPow_nonneg _ _
  have hIFpos : qLe qZero (bt3InvFact (2 * (2 * m) + 1)) :=
    bt2_qLe_of_lt (bt3t_invFact_pos _)
  have habs : qEq (btsr_O m theta)
      (qMul (qMul (qAbs theta) (bt3ThetaSqPow (2 * m) theta))
        (bt3InvFact (2 * (2 * m) + 1))) := by
    have e1 : qEq (qAbs (bt3SinTerm (2 * m) theta))
        (qAbs (qMul (qMul (bt3AltSign (2 * m)) (qMul theta (bt3ThetaSqPow (2 * m) theta)))
          (bt3InvFact (2 * (2 * m) + 1)))) := bt2_qEq_refl _
    have e2 : qEq (qAbs (qMul (qMul (bt3AltSign (2 * m)) (qMul theta (bt3ThetaSqPow (2 * m) theta)))
          (bt3InvFact (2 * (2 * m) + 1))))
        (qMul (qAbs (qMul (bt3AltSign (2 * m)) (qMul theta (bt3ThetaSqPow (2 * m) theta))))
          (qAbs (bt3InvFact (2 * (2 * m) + 1)))) := bt3a_qAbs_mul _ _
    have eP : qEq (qAbs (qMul theta (bt3ThetaSqPow (2 * m) theta)))
        (qMul (qAbs theta) (bt3ThetaSqPow (2 * m) theta)) :=
      bt2_qEq_trans (bt3a_qAbs_mul _ _) (bt2_qMul_congr_right (btsr_qAbs_of_nonneg _ hP))
    have e3 : qEq (qAbs (qMul (bt3AltSign (2 * m)) (qMul theta (bt3ThetaSqPow (2 * m) theta))))
        (qMul (qAbs theta) (bt3ThetaSqPow (2 * m) theta)) :=
      bt2_qEq_trans (bt3a_qAbs_mul _ _)
        (bt2_qEq_trans (bt2_qMul_congr_left (btsr_abs_altSign (2 * m)))
          (bt2_qEq_trans (bt2m_v_one_mul _) eP))
    have e4 : qEq (qAbs (bt3InvFact (2 * (2 * m) + 1))) (bt3InvFact (2 * (2 * m) + 1)) :=
      btsr_qAbs_of_nonneg _ hIFpos
    exact bt2_qEq_trans e1 (bt2_qEq_trans e2 (bt3_qMul_congr2 e3 e4))
  refine bt2_qLe_trans (bt2m_qLe_of_qEq habs) ?_
  have h1 : qLe (qMul (qAbs theta) (bt3ThetaSqPow (2 * m) theta))
      (qMul (qOfInt (4 : Int)) (bt3ThetaSqPow (2 * m) theta)) :=
    bt2m_qLe_mul_right (btsr_abs_theta_le theta hth) hP
  have h2 : qLe (qMul (qMul (qAbs theta) (bt3ThetaSqPow (2 * m) theta))
        (bt3InvFact (2 * (2 * m) + 1)))
      (qMul (qMul (qOfInt (4 : Int)) (bt3ThetaSqPow (2 * m) theta))
        (bt3InvFact (2 * (2 * m) + 1))) :=
    bt2m_qLe_mul_right h1 hIFpos
  refine bt2_qLe_trans h2 ?_
  have hIF : qLe (bt3InvFact (2 * (2 * m) + 1)) (bt3InvFact (2 * (2 * m))) :=
    btsr_invFact_le (2 * (2 * m)) (2 * (2 * m) + 1) (by omega)
  have h4 : qLe (qMul (qMul (qOfInt (4 : Int)) (bt3ThetaSqPow (2 * m) theta))
        (bt3InvFact (2 * (2 * m) + 1)))
      (qMul (qMul (qOfInt (4 : Int)) (bt3ThetaSqPow (2 * m) theta))
        (bt3InvFact (2 * (2 * m)))) :=
    bt2m_qLe_mul_left hIF
      (bt2m_qLe_mul_nonneg (btsr_qOfInt_nonneg 4 (by decide)) hP)
  refine bt2_qLe_trans h4 ?_
  have hE : qEq (btsr_E m theta)
      (qMul (bt3ThetaSqPow (2 * m) theta) (bt3InvFact (2 * (2 * m)))) :=
    btsr_cosTerm_even_eq m theta
  have heq : qEq (qMul (qMul (qOfInt (4 : Int)) (bt3ThetaSqPow (2 * m) theta))
        (bt3InvFact (2 * (2 * m))))
      (qMul (qOfInt (4 : Int)) (btsr_E m theta)) :=
    bt2_qEq_trans
      (bt2_qMul_assoc (qOfInt (4 : Int)) (bt3ThetaSqPow (2 * m) theta)
        (bt3InvFact (2 * (2 * m))))
      (bt2_qMul_congr_right (bt2_qEq_symm hE))
  exact bt2m_qLe_of_qEq heq

/-- c * x + c * x = 2c * x. -/
theorem btsr_two_const (c : Nat) (x : RatV3) :
    qEq (qAdd (qMul (qOfInt ((c : Int))) x) (qMul (qOfInt ((c : Int))) x))
      (qMul (qOfInt (((2 * c : Nat)) : Int)) x) := by
  have hpow : (((2 * c : Nat)) : Int) = 2 * (c : Int) := Int.natCast_mul 2 c
  refine bt2_qEq_trans (btsr_qAdd_self_two _) ?_
  refine bt2_qEq_trans
    (a := qMul (qOfInt (2 : Int)) (qMul (qOfInt ((c : Int))) x))
    (b := qMul (qMul (qOfInt (2 : Int)) (qOfInt ((c : Int)))) x)
    (c := qMul (qOfInt (((2 * c : Nat)) : Int)) x)
    (bt2_qEq_symm (bt2_qMul_assoc (qOfInt (2 : Int)) (qOfInt ((c : Int))) x)) ?_
  refine bt2_qMul_congr_left ?_
  have hm := btsr_qOfInt_mul 2 ((c : Int))
  rw [← hpow] at hm
  exact hm


theorem btsr_qOfInt_congr {a b : Int} (h : a = b) : qEq (qOfInt a) (qOfInt b) := by rw [h]

theorem btsr_pow2_pos (j : Nat) : 0 < 2 ^ j := by
  induction j with
  | zero => exact (by decide : 0 < 2 ^ 0)
  | succ k ih =>
      have h : 2 ^ (k+1) = 2^k * 2 := Nat.pow_succ 2 k
      rw [h]
      exact Nat.mul_pos ih (by decide)

/-- Twice the even cosine term is at most the majorant. -/
theorem btsr_two_E_le_s (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (btsr_E n theta) (btsr_E n theta)) (btsr_s n) := by
  have h := btsr_E_le_m n theta hth
  have h2 : qLe (qAdd (btsr_E n theta) (btsr_E n theta)) (qAdd (btsr_m n) (btsr_m n)) :=
    bt2m_v_qLe_add2 h h
  have h3 : qEq (qAdd (btsr_m n) (btsr_m n)) (qMul (qOfInt (2 : Int)) (btsr_m n)) :=
    btsr_qAdd_self_two _
  exact bt2_qLe_trans h2 (bt2_qLe_trans (bt2m_qLe_of_qEq h3) (btsr_const_le_s 2 n (by decide)))

/-- Eight times m_n is at most s_n. -/
theorem btsr_eight_m_le_s (n : Nat) :
    qLe (qMul (qOfInt (8 : Int)) (btsr_m n)) (btsr_s n) :=
  btsr_const_le_s 8 n (by decide)

/-- The positive sine tail bound is at most the majorant at the next index. -/
theorem btsr_two_O_le_s (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (btsr_O (n + 1) theta) (btsr_O (n + 1) theta)) (btsr_s (n + 1)) := by
  have h := btsr_O_le_E (n + 1) theta hth
  have h2 : qLe (qAdd (btsr_O (n + 1) theta) (btsr_O (n + 1) theta))
      (qAdd (qMul (qOfInt (4 : Int)) (btsr_E (n + 1) theta))
        (qMul (qOfInt (4 : Int)) (btsr_E (n + 1) theta))) := bt2m_v_qLe_add2 h h
  have h3 : qEq (qAdd (qMul (qOfInt (4 : Int)) (btsr_E (n + 1) theta))
        (qMul (qOfInt (4 : Int)) (btsr_E (n + 1) theta)))
      (qMul (qOfInt (8 : Int)) (btsr_E (n + 1) theta)) :=
    btsr_two_const 4 (btsr_E (n + 1) theta)
  have h4 : qLe (qMul (qOfInt (8 : Int)) (btsr_E (n + 1) theta))
      (qMul (qOfInt (8 : Int)) (btsr_m (n + 1))) :=
    bt2m_qLe_mul_left (btsr_E_le_m (n + 1) theta hth) (btsr_qOfInt_nonneg 8 (by decide))
  exact bt2_qLe_trans h2 (bt2_qLe_trans (bt2m_qLe_of_qEq h3)
    (bt2_qLe_trans h4 (btsr_eight_m_le_s (n + 1))))

/-- The negative sine tail bound is at most the majorant. -/
theorem btsr_two_Sodd_le_s (n : Nat) (theta : RatV3) (hn : 1 <= n)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (btsr_Sodd n theta) (btsr_Sodd n theta)) (btsr_s n) := by
  have h1 : qLe (btsr_Sodd n theta) (qMul (qOfInt (4 : Int)) (btsr_E n theta)) :=
    bt2_qLe_trans (btsr_sin_Sodd_le_O n theta hn hth) (btsr_O_le_E n theta hth)
  have h2 : qLe (qAdd (btsr_Sodd n theta) (btsr_Sodd n theta))
      (qAdd (qMul (qOfInt (4 : Int)) (btsr_E n theta))
        (qMul (qOfInt (4 : Int)) (btsr_E n theta))) := bt2m_v_qLe_add2 h1 h1
  have h3 : qEq (qAdd (qMul (qOfInt (4 : Int)) (btsr_E n theta))
        (qMul (qOfInt (4 : Int)) (btsr_E n theta)))
      (qMul (qOfInt (8 : Int)) (btsr_E n theta)) :=
    btsr_two_const 4 (btsr_E n theta)
  have h4 : qLe (qMul (qOfInt (8 : Int)) (btsr_E n theta))
      (qMul (qOfInt (8 : Int)) (btsr_m n)) :=
    bt2m_qLe_mul_left (btsr_E_le_m n theta hth) (btsr_qOfInt_nonneg 8 (by decide))
  exact bt2_qLe_trans h2 (bt2_qLe_trans (bt2m_qLe_of_qEq h3)
    (bt2_qLe_trans h4 (btsr_eight_m_le_s n)))


theorem btsr_fact_shift (m : Nat) :
    bt3Fact (m + 4) = (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * bt3Fact m))) := by
  have e1 : bt3Fact (m + 4) = (m + 4) * bt3Fact (m + 3) := by
    have h : m + 4 = (m + 3) + 1 := by omega
    rw [h]; exact bt3t_fact_succ (m + 3)
  have e2 : bt3Fact (m + 3) = (m + 3) * bt3Fact (m + 2) := by
    have h : m + 3 = (m + 2) + 1 := by omega
    rw [h]; exact bt3t_fact_succ (m + 2)
  have e3 : bt3Fact (m + 2) = (m + 2) * bt3Fact (m + 1) := by
    have h : m + 2 = (m + 1) + 1 := by omega
    rw [h]; exact bt3t_fact_succ (m + 1)
  have e4 : bt3Fact (m + 1) = (m + 1) * bt3Fact m := bt3t_fact_succ m
  rw [e1, e2, e3, e4]

theorem btsr_s_nonneg (N : Nat) : qLe qZero (btsr_s N) := by
  show (0 : Int) * ((bt3Fact (4 * N) : Nat) : Int)
      <= (((256 ^ (N+1) : Nat)) : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.natCast_nonneg _

/-- The majorant halves at every step from index two onwards. -/
theorem btsr_s_halves (K : Nat) (hK : 2 <= K) :
    qLe (qAdd (btsr_s (K + 1)) (btsr_s (K + 1))) (btsr_s K) := by
  have hP : 512 <= (4*K+4) * (4*K+3) * (4*K+2) * (4*K+1) := by
    have h1 : 512 <= 12 * 11 * 10 * 9 := by decide
    have h2 : 12 * 11 * 10 * 9 <= (4*K+4) * (4*K+3) * (4*K+2) * (4*K+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
        (by omega)
    exact Nat.le_trans h1 h2
  have hPF : bt3Fact (4 * (K + 1))
      = (4*K+4) * (4*K+3) * (4*K+2) * (4*K+1) * bt3Fact (4*K) := by
    have e : 4 * (K + 1) = 4 * K + 4 := by omega
    rw [e, btsr_fact_shift]
    ac_rfl
  have hp2 : (256 ^ ((K+1)+1) : Nat) = 256 * 256 ^ (K+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_comm (256 ^ (K+1)) 256
  have hpowI : (((256 ^ ((K+1)+1) : Nat)) : Int) = 256 * (((256 ^ (K+1) : Nat)) : Int) := by
    rw [hp2, Int.natCast_mul]
    congr 1
  have hPFI : (((bt3Fact (4*(K+1)) : Nat)) : Int)
      = (((4*K+4) * (4*K+3) * (4*K+2) * (4*K+1) : Nat) : Int)
        * (((bt3Fact (4*K) : Nat)) : Int) := by
    rw [hPF, Int.natCast_mul]
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (btsr_qAdd_self_two (btsr_s (K + 1)))) ?_
  show (2 * (((256 ^ ((K+1)+1) : Nat)) : Int)) * (((bt3Fact (4*K) : Nat)) : Int)
      <= (((256 ^ (K+1) : Nat)) : Int) * ((((1 : Nat) * bt3Fact (4*(K+1)) : Nat)) : Int)
  have eL : (2 * (((256 ^ ((K+1)+1) : Nat)) : Int)) * (((bt3Fact (4*K) : Nat)) : Int)
      = 512 * ((((256 ^ (K+1) : Nat)) : Int) * (((bt3Fact (4*K) : Nat)) : Int)) := by
    rw [hpowI]
    have hA1 : (2 : Int) * (256 * (((256 ^ (K+1) : Nat)) : Int)) * (((bt3Fact (4*K) : Nat)) : Int)
        = (2 * 256) * ((((256 ^ (K+1) : Nat)) : Int) * (((bt3Fact (4*K) : Nat)) : Int)) := by
      ac_rfl
    rw [hA1]
    have h512 : (2 : Int) * 256 = 512 := by decide
    rw [h512]
  have eR : (((256 ^ (K+1) : Nat)) : Int) * ((((1 : Nat) * bt3Fact (4*(K+1)) : Nat)) : Int)
      = ((((4*K+4) * (4*K+3) * (4*K+2) * (4*K+1) : Nat) : Int))
        * ((((256 ^ (K+1) : Nat)) : Int) * (((bt3Fact (4*K) : Nat)) : Int)) := by
    rw [Nat.one_mul, hPFI]
    ac_rfl
  rw [eL, eR]
  have hP2 : (512 : Int) <= (((4*K+4) * (4*K+3) * (4*K+2) * (4*K+1) : Nat) : Int) := by
    have h := Int.ofNat_le.mpr hP
    omega
  have hAF : (0 : Int) <= (((256 ^ (K+1) : Nat)) : Int) * (((bt3Fact (4*K) : Nat)) : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  exact Int.mul_le_mul_of_nonneg_right hP2 hAF

theorem btsr_s_step_le (N : Nat) (hN : 2 <= N) : qLe (btsr_s (N + 1)) (btsr_s N) :=
  bt2_qLe_trans (bt2m_qLe_self_add (btsr_s_nonneg (N + 1))) (btsr_s_halves N hN)


/-- 4^d >= 4 d. -/
theorem btsr_four_pow_ge : forall d : Nat, 4 * d <= 4 ^ d
  | 0 => by decide
  | 1 => by decide
  | d + 2 => by
      have ih : 4 * (d + 1) <= 4 ^ (d + 1) := btsr_four_pow_ge (d + 1)
      have step : 4 * (d + 1) * 4 <= 4 ^ (d + 1) * 4 := Nat.mul_le_mul_right 4 ih
      have e : 4 ^ (d + 1) * 4 = 4 ^ (d + 2) := (Nat.pow_succ 4 (d + 1)).symm
      rw [e] at step
      have h2 : 4 * (d + 2) <= 4 * (d + 1) * 4 := by omega
      exact Nat.le_trans h2 step

/-- The majorant rescaled by 2^j. -/
def btsr_r (j : Nat) : RatV3 := qMul (btsr_s (2 + j)) (qOfInt (((2 ^ j : Nat)) : Int))

theorem btsr_r_step (j : Nat) : qLe (btsr_r (j + 1)) (btsr_r j) := by
  show qLe (qMul (btsr_s (2 + (j+1))) (qOfInt (((2 ^ (j+1) : Nat)) : Int)))
    (qMul (btsr_s (2 + j)) (qOfInt (((2 ^ j : Nat)) : Int)))
  have hH : qLe (qAdd (btsr_s (2 + j + 1)) (btsr_s (2 + j + 1))) (btsr_s (2 + j)) :=
    btsr_s_halves (2 + j) (by omega)
  have hmid1 : qLe (qMul (qOfInt (2 : Int)) (btsr_s (2 + j + 1))) (btsr_s (2 + j)) :=
    bt2m_qLe_congr (btsr_qAdd_self_two (btsr_s (2 + j + 1)))
      (bt2_qEq_refl (btsr_s (2 + j))) hH
  have hmid : qLe (qMul (qMul (qOfInt (2 : Int)) (btsr_s (2 + j + 1)))
        (qOfInt (((2 ^ j : Nat)) : Int)))
      (qMul (btsr_s (2 + j)) (qOfInt (((2 ^ j : Nat)) : Int))) :=
    bt2m_qLe_mul_right hmid1 (btsr_qOfInt_nonneg _ (Int.natCast_nonneg _))
  have hpstep : (((2 ^ (j+1) : Nat)) : Int) = 2 * (((2 ^ j : Nat)) : Int) := by
    have hstep : (2 ^ (j+1) : Nat) = 2 * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hstep, Int.natCast_mul]
    congr 1
  have hpowstep : qEq (qOfInt (((2 ^ (j+1) : Nat)) : Int))
      (qMul (qOfInt (2 : Int)) (qOfInt (((2 ^ j : Nat)) : Int))) :=
    bt2_qEq_trans (btsr_qOfInt_congr hpstep)
      (bt2_qEq_symm (btsr_qOfInt_mul 2 (((2 ^ j : Nat)) : Int)))
  have hL : qEq (qMul (btsr_s (2 + (j+1))) (qOfInt (((2 ^ (j+1) : Nat)) : Int)))
      (qMul (qMul (qOfInt (2 : Int)) (btsr_s (2 + j + 1)))
        (qOfInt (((2 ^ j : Nat)) : Int))) :=
    bt2_qEq_trans (bt2_qMul_congr_right hpowstep)
      (bt2_qEq_trans
        (bt3t_qMul_mid4 (btsr_s (2 + j + 1)) (qOfInt (2 : Int))
          (qOfInt (((2 ^ j : Nat)) : Int)))
        (bt2_qEq_symm (bt2_qMul_assoc (qOfInt (2 : Int)) (btsr_s (2 + j + 1))
          (qOfInt (((2 ^ j : Nat)) : Int)))))
  exact bt2_qLe_trans (bt2m_qLe_of_qEq hL) hmid

theorem btsr_r_le (j : Nat) : qLe (btsr_r j) (btsr_s 2) := by
  induction j with
  | zero => exact bt2m_qLe_of_qEq (bt2_qMul_one (btsr_s 2))
  | succ j ih => exact bt2_qLe_trans (btsr_r_step j) ih


/-! ## Brick 1: the truncations are bounded by 32 on the window -/

theorem btsr_qAbs_le_of_bounds (a b : RatV3) (h1 : qLe (qNeg b) a) (h2 : qLe a b) :
    qLe (qAbs a) b := by
  have hbd : (0 : Int) <= ((b.den : Nat) : Int) := Int.natCast_nonneg _
  have had : (0 : Int) <= ((a.den : Nat) : Int) := Int.natCast_nonneg _
  have h1' : (-b.num) * ((a.den : Nat) : Int) <= a.num * ((b.den : Nat) : Int) := h1
  have h2' : a.num * ((b.den : Nat) : Int) <= b.num * ((a.den : Nat) : Int) := h2
  by_cases hpos : (0 : Int) <= a.num
  · have hk : (((a.num.natAbs : Nat)) : Int) = a.num := Int.natAbs_of_nonneg hpos
    show ((a.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int)
        <= b.num * ((a.den : Nat) : Int)
    rw [hk]
    exact h2'
  · have hneg : a.num < 0 := by omega
    have hk : (((a.num.natAbs : Nat)) : Int) = -a.num := by
      have h1n : ((-a.num).natAbs) = a.num.natAbs := Int.natAbs_neg a.num
      have h2n : ((((-a.num).natAbs : Nat)) : Int) = -a.num :=
        Int.natAbs_of_nonneg (by omega)
      rw [← h1n]; exact h2n
    show ((a.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int)
        <= b.num * ((a.den : Nat) : Int)
    rw [hk]
    have hnp := Int.neg_le_neg h1'
    have e1 : -(a.num * ((b.den : Nat) : Int)) = (-a.num) * ((b.den : Nat) : Int) := by
      rw [Int.neg_mul]
    have e2 : -((-b.num) * ((a.den : Nat) : Int)) = b.num * ((a.den : Nat) : Int) := by
      rw [Int.neg_mul, Int.neg_neg]
    rw [e1, e2] at hnp
    exact hnp

/-- The first cosine truncations, explicitly. -/
theorem btsr_cosSum_zero (theta : RatV3) : qEq (cosSum 0 theta) qOne := bt2_qEq_refl _

theorem btsr_cosSum_one_eq (theta : RatV3) :
    qEq (cosSum 1 theta)
      (qAdd qOne (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 (by decide))))) := by
  have hR : 0 < (2 * 0 + 2) * (2 * 0 + 1) := by decide
  have hstep : qEq (bt3CosTerm (0 + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * 0 + 2) * (2 * 0 + 1)) hR)) (bt3CosTerm 0 theta))) :=
    bt3t_cosTerm_step 0 theta hR
  have hc : qEq (qMul (qMul theta theta) (bt3Ratio 1 ((2 * 0 + 2) * (2 * 0 + 1)) hR))
      (qMul (qMul theta theta) (bt3Ratio 1 2 (by decide))) := bt2_qEq_refl _
  have e0 : qEq (cosSum 1 theta) (qAdd (cosSum 0 theta) (bt3CosTerm (0 + 1) theta)) :=
    btsr_cosSum_step1 0 theta
  have e1 : qEq (qAdd (cosSum 0 theta) (bt3CosTerm (0 + 1) theta))
      (qAdd qOne (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * 0 + 2) * (2 * 0 + 1)) hR)) (bt3CosTerm 0 theta)))) :=
    bt3_qAdd_congr2 (btsr_cosSum_zero theta) hstep
  have e2a : qEq (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * 0 + 2) * (2 * 0 + 1)) hR)) (bt3CosTerm 0 theta))
      (qMul (qMul theta theta) (bt3Ratio 1 2 (by decide))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (btsr_cosSum_zero theta))
      (bt2_qEq_trans (bt2_qMul_one _) hc)
  have e2 : qEq (qAdd qOne (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * 0 + 2) * (2 * 0 + 1)) hR)) (bt3CosTerm 0 theta))))
      (qAdd qOne (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 (by decide))))) :=
    bt2_qAdd_congr_right (bt2m_qNeg_congr e2a)
  exact bt2_qEq_trans e0 (bt2_qEq_trans e1 e2)

/-- 1 - theta^2/2 is at least -32. -/
theorem btsr_cosSum_one_low (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qOfInt (-32)) (cosSum 1 theta) := by
  have h2pos : 0 < 2 := by decide
  have hr : qLe qZero (bt3Ratio 1 2 h2pos) := bt2_qLe_of_lt (bt3t_ratio_pos 2 h2pos)
  have hhalf : qLe (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos))
      (qMul (qOfInt (16 : Int)) (bt3Ratio 1 2 h2pos)) := bt2m_qLe_mul_right hth hr
  have hsixteen : qEq (qMul (qOfInt (16 : Int)) (bt3Ratio 1 2 h2pos)) (qOfInt (8 : Int)) := by
    show (16 * 1 : Int) * ((1 : Nat) : Int) = (8 : Int) * ((1 * 2 : Nat) : Int)
    omega
  have hhalf' : qLe (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos)) (qOfInt (8 : Int)) :=
    bt2_qLe_trans hhalf (bt2m_qLe_of_qEq hsixteen)
  have hneg : qLe (qNeg (qOfInt (8 : Int))) (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos))) :=
    bt2m_qLe_neg hhalf'
  have hadd : qLe (qAdd qOne (qNeg (qOfInt (8 : Int))))
      (qAdd qOne (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos)))) :=
    bt2m_qLe_add_left hneg
  have hbase2 : qLe (qOfInt (-32)) (qAdd qOne (qNeg (qOfInt (8 : Int)))) := by decide
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm (btsr_cosSum_one_eq theta))
    (bt2_qLe_trans hbase2 hadd)

/-- 1 - theta^2/2 is at most one. -/
theorem btsr_cosSum_one_high (theta : RatV3) : qLe (cosSum 1 theta) qOne := by
  have h2pos : 0 < 2 := by decide
  have hc0 : qLe qZero (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos)) :=
    bt2m_qLe_mul_nonneg (bt3t_self_mul_nonneg theta) (bt2_qLe_of_lt (bt3t_ratio_pos 2 h2pos))
  have hnc : qLe (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos))) qZero :=
    bt3t_qLe_neg_of_nonneg _ hc0
  have hmono : qLe (qAdd qOne (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos))))
      (qAdd qOne qZero) := bt2m_qLe_add_left hnc
  have hbase : qLe (qAdd qOne (qNeg (qMul (qMul theta theta) (bt3Ratio 1 2 h2pos)))) qOne :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm (bt2_qAdd_zero qOne)) hmono
  exact bt2m_qLe_congr (bt2_qEq_symm (btsr_cosSum_one_eq theta)) (bt2_qEq_refl _) hbase

/-- 1 - theta^2/2 + theta^4/24 is at most 32. -/
theorem btsr_cosSum_two_high (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum 2 theta) (qOfInt (32 : Int)) := by
  have hE : qLe (btsr_E 1 theta) (qMul (qOfInt (((256 ^ 1 : Nat)) : Int)) (bt3InvFact (2 * (2 * 1)))) :=
    btsr_E_le_major 1 theta hth
  have hE' : qLe (btsr_E 1 theta) (qMul (qOfInt (256 : Int)) (bt3InvFact 4)) := hE
  have hE2 : qEq (btsr_E 1 theta) (bt3CosTerm 2 theta) := btsr_cosTerm_even_abs 1 theta
  have hadd : qLe (qAdd (cosSum 1 theta) (btsr_E 1 theta))
      (qAdd qOne (qMul (qOfInt (256 : Int)) (bt3InvFact 4))) :=
    bt2m_v_qLe_add2 (btsr_cosSum_one_high theta) hE'
  have hstep : qEq (cosSum 2 theta) (qAdd (cosSum 1 theta) (bt3CosTerm 2 theta)) :=
    btsr_cosSum_step1 1 theta
  have hcongr : qLe (cosSum 2 theta) (qAdd (cosSum 1 theta) (btsr_E 1 theta)) :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qAdd_congr_right (bt2_qEq_symm hE2))
      (bt2m_qLe_of_qEq hstep)
  have hclosing : qLe (qAdd qOne (qMul (qOfInt (256 : Int)) (bt3InvFact 4))) (qOfInt (32 : Int)) :=
    by decide
  exact bt2_qLe_trans hcongr (bt2_qLe_trans hadd hclosing)

/-! ## Iterated monotonicity -/

theorem btsr_cosSum_odd_up_mono (n k : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * n + 1) theta) (cosSum (2 * (n + k) + 1) theta) :=
  bt3a_mono_le (fun j => cosSum (2 * j + 1) theta)
    (fun j => bt3t_cosSum_odd_up j theta hth) n k

theorem btsr_cosSum_even_down_mono (n j : Nat) (theta : RatV3) (hn : 1 <= n)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * (n + j)) theta) (cosSum (2 * n) theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih =>
      have e : 2 * (n + (j + 1)) = 2 * (n + j) + 2 := by omega
      have hstep : qLe (cosSum (2 * (n + (j + 1))) theta) (cosSum (2 * (n + j)) theta) := by
        rw [e]
        exact btsr_cosSum_even_down (n + j) theta (by omega) hth
      exact bt2_qLe_trans hstep ih

/-- Every natural number is even or odd. -/
theorem btsr_two_cases (m : Nat) : (exists j, m = 2 * j) ∨ (exists j, m = 2 * j + 1) := by
  induction m with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ m ih =>
      rcases ih with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inr ⟨j, by rw [hj]⟩
      · exact Or.inl ⟨j + 1, by rw [hj]; omega⟩

theorem btsr_cosSum_even_le_32 (j : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * j) theta) (qOfInt (32 : Int)) := by
  induction j with
  | zero =>
      exact bt2m_qLe_congr (bt2_qEq_symm (btsr_cosSum_zero theta)) (bt2_qEq_refl _)
        (by decide : qLe qOne (qOfInt (32 : Int)))
  | succ i ih =>
      cases i with
      | zero => exact btsr_cosSum_two_high theta hth
      | succ k =>
          have e : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
          rw [e]
          exact bt2_qLe_trans (btsr_cosSum_even_down (k + 1) theta (by omega) hth) ih

theorem btsr_cosSum_odd_le_32 (j : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * j + 1) theta) (qOfInt (32 : Int)) := by
  have e : 2 * j + 2 = 2 * (j + 1) := by omega
  have h := btsr_cosSum_odd_le_next j theta
  rw [e] at h
  exact bt2_qLe_trans h (btsr_cosSum_even_le_32 (j + 1) theta hth)

/-- cosSum 1 <= cosSum (2j+1): the odd truncations increase from the first one. -/
theorem btsr_cosSum_one_le_odd (j : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum 1 theta) (cosSum (2 * j + 1) theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ i ih =>
      have e : 2 * i + 3 = 2 * (i + 1) + 1 := by omega
      have hstep : qLe (cosSum (2 * i + 1) theta) (cosSum (2 * (i + 1) + 1) theta) := by
        rw [← e]
        exact bt3t_cosSum_odd_up i theta hth
      exact bt2_qLe_trans ih hstep

theorem btsr_cosSum_odd_ge_neg32 (j : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qNeg (qOfInt (32 : Int))) (cosSum (2 * j + 1) theta) :=
  bt2_qLe_trans (btsr_cosSum_one_low theta hth) (btsr_cosSum_one_le_odd j theta hth)

theorem btsr_cosSum_le_32 (m : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum m theta) (qOfInt (32 : Int)) := by
  rcases btsr_two_cases m with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj]; exact btsr_cosSum_even_le_32 j theta hth
  · rw [hj]; exact btsr_cosSum_odd_le_32 j theta hth

theorem btsr_cosSum_ge_neg32 (m : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qNeg (qOfInt (32 : Int))) (cosSum m theta) := by
  rcases btsr_two_cases m with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj]
    cases j with
    | zero =>
        exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm (btsr_cosSum_zero theta))
          (by decide : qLe (qNeg (qOfInt (32 : Int))) qOne)
    | succ i =>
        exact bt2_qLe_trans (btsr_cosSum_odd_ge_neg32 (i + 1) theta hth)
          (btsr_cosSum_even_ge_odd (i + 1) theta)
  · rw [hj]; exact btsr_cosSum_odd_ge_neg32 j theta hth

/-- Brick 1, cosine: every truncation is within 32 of the origin on the window. -/
theorem btsr_cosSum_bound (m : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAbs (cosSum m theta)) (qOfInt (32 : Int)) :=
  btsr_qAbs_le_of_bounds _ _ (btsr_cosSum_ge_neg32 m theta hth) (btsr_cosSum_le_32 m theta hth)


/-! ## Brick 3: the tail bounds in the shape bt3a_series_isReal consumes -/

/-- The cosine tail bound: the first index is absorbed into a constant. -/
def btsr_Tc (n : Nat) (theta : RatV3) : RatV3 :=
  if n = 0 then qOfInt 64
  else qAdd (btsr_E (n + 1) theta) (btsr_E (n + 1) theta)

/-- The sine tail bound on the branch theta >= 0. -/
def btsr_To (n : Nat) (theta : RatV3) : RatV3 :=
  qAdd (btsr_O (n + 1) theta) (btsr_O (n + 1) theta)

/-- The sine tail bound on the branch theta <= 0. -/
def btsr_Tn (n : Nat) (theta : RatV3) : RatV3 :=
  qAdd (btsr_Sodd n theta) (btsr_Sodd n theta)

theorem btsr_cosSum_even_down_shift (n j : Nat) (theta : RatV3) (hn : 1 <= n)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * (n + j)) theta) (cosSum (2 * n) theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih =>
      have e : 2 * (n + (j + 1)) = 2 * (n + j) + 2 := by omega
      have hstep : qLe (cosSum (2 * (n + (j + 1))) theta) (cosSum (2 * (n + j)) theta) := by
        rw [e]
        exact btsr_cosSum_even_down (n + j) theta (by omega) hth
      exact bt2_qLe_trans hstep ih

/-- cosSum (2(n+1)) is bounded by cosSum (2n+1) plus twice E(n+1). -/
theorem btsr_cosSum_even_upper (n : Nat) (theta : RatV3) :
    qLe (cosSum (2 * (n + 1)) theta)
      (qAdd (cosSum (2 * n + 1) theta) (qAdd (btsr_E (n + 1) theta) (btsr_E (n + 1) theta))) := by
  have e : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
  have hstep : qEq (cosSum (2 * (n + 1)) theta)
      (qAdd (cosSum (2 * n + 1) theta) (bt3CosTerm (2 * n + 1 + 1) theta)) := by
    rw [e]
    exact btsr_cosSum_step1 (2 * n + 1) theta
  have e2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  have hcongr : qEq (qAdd (cosSum (2 * n + 1) theta) (bt3CosTerm (2 * n + 1 + 1) theta))
      (qAdd (cosSum (2 * n + 1) theta) (btsr_E (n + 1) theta)) := by
    refine bt2_qAdd_congr_right ?_
    rw [e2]
    exact bt2_qEq_symm (btsr_cosTerm_even_abs (n + 1) theta)
  have hle : qLe (qAdd (cosSum (2 * n + 1) theta) (btsr_E (n + 1) theta))
      (qAdd (cosSum (2 * n + 1) theta) (qAdd (btsr_E (n + 1) theta) (btsr_E (n + 1) theta))) :=
    bt2m_qLe_add_left (bt2m_qLe_self_add (btsr_E_nonneg (n + 1) theta))
  exact bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2_qLe_trans (bt2m_qLe_of_qEq hcongr) hle)

/-- The cosine tail bound for n >= 1. -/
theorem btsr_cos_tail_nz (n k : Nat) (theta : RatV3) (hn : 1 <= n)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * (n + k) + 1) theta)
      (qAdd (cosSum (2 * n + 1) theta) (btsr_Tc n theta)) := by
  have h1 : qLe (cosSum (2 * (n + k) + 1) theta) (cosSum (2 * (n + k) + 2) theta) :=
    btsr_cosSum_odd_le_next (n + k) theta
  have e : 2 * (n + 1 + k) = 2 * (n + k) + 2 := by omega
  have h2 : qLe (cosSum (2 * (n + k) + 2) theta) (cosSum (2 * (n + 1)) theta) := by
    rw [← e]
    exact btsr_cosSum_even_down_shift (n + 1) k theta (by omega) hth
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hm
  exact bt2_qLe_trans h1 (bt2_qLe_trans h2 (btsr_cosSum_even_upper (m + 1) theta))

/-- Brick 3, cosine: the tail bound consumed by bt3a_series_isReal. -/
theorem btsr_cos_tail (n k : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * (n + k) + 1) theta) (qAdd (cosSum (2 * n + 1) theta) (btsr_Tc n theta)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hle : qLe (cosSum (2 * (0 + k) + 1) theta) (qOfInt (32 : Int)) :=
      btsr_cosSum_le_32 _ theta hth
    have hbase : qLe (qOfInt (32 : Int))
        (qAdd (cosSum (2 * 0 + 1) theta) (qOfInt (64 : Int))) := by
      have hneg := btsr_cosSum_one_low theta hth
      have hadd : qLe (qAdd (qNeg (qOfInt (32 : Int))) (qOfInt (64 : Int)))
          (qAdd (cosSum (2 * 0 + 1) theta) (qOfInt (64 : Int))) :=
        bt2m_qLe_add_right hneg
      have h32 : qEq (qAdd (qNeg (qOfInt (32 : Int))) (qOfInt (64 : Int))) (qOfInt (32 : Int)) :=
        bt2_qEq_refl _
      exact bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qEq_symm h32)) hadd
    exact bt2_qLe_trans hle hbase
  · exact btsr_cos_tail_nz n k theta (by omega) hth

/-! ### The sine tails, one on each branch -/

theorem btsr_sinSum_pos_even_down_shift (n j : Nat) (theta : RatV3)
    (hθ : qLe qZero theta) (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * (n + j)) theta) (sinSum (2 * n) theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih =>
      have e : 2 * (n + (j + 1)) = 2 * (n + j) + 2 := by omega
      have hstep : qLe (sinSum (2 * (n + (j + 1))) theta) (sinSum (2 * (n + j)) theta) := by
        rw [e]
        exact btsr_sinSum_pos_even_down (n + j) theta hθ hth
      exact bt2_qLe_trans hstep ih

theorem btsr_sinSum_neg_odd_down_mono (n k : Nat) (theta : RatV3)
    (hθ : qLe theta qZero) (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * (n + k) + 1) theta) (sinSum (2 * n + 1) theta) := by
  induction k with
  | zero => exact bt3a_qLe_refl _
  | succ k ih =>
      have e : 2 * (n + (k + 1)) + 1 = 2 * (n + k) + 3 := by omega
      have hstep : qLe (sinSum (2 * (n + (k + 1)) + 1) theta) (sinSum (2 * (n + k) + 1) theta) := by
        rw [e]
        exact btsr_sinSum_neg_odd_down (n + k) theta hθ hth
      exact bt2_qLe_trans hstep ih

/-- The sine tail bound on the branch theta >= 0. -/
theorem btsr_sin_tail_pos (n k : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * (n + k) + 1) theta)
      (qAdd (sinSum (2 * n + 1) theta) (btsr_To n theta)) := by
  have h1 : qLe (sinSum (2 * (n + k) + 1) theta) (sinSum (2 * (n + k) + 2) theta) :=
    btsr_sinSum_pos_odd_le_next (n + k) theta hθ
  have e : 2 * (n + 1 + k) = 2 * (n + k) + 2 := by omega
  have h2 : qLe (sinSum (2 * (n + k) + 2) theta) (sinSum (2 * (n + 1)) theta) := by
    rw [← e]
    exact btsr_sinSum_pos_even_down_shift (n + 1) k theta hθ hth
  have e3 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
  have hstep : qEq (sinSum (2 * (n + 1)) theta)
      (qAdd (sinSum (2 * n + 1) theta) (bt3SinTerm (2 * n + 1 + 1) theta)) := by
    rw [e3]
    exact btsr_sinSum_step1 (2 * n + 1) theta
  have e2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  have hcongr : qEq (qAdd (sinSum (2 * n + 1) theta) (bt3SinTerm (2 * n + 1 + 1) theta))
      (qAdd (sinSum (2 * n + 1) theta) (btsr_O (n + 1) theta)) := by
    refine bt2_qAdd_congr_right ?_
    rw [e2]
    exact bt2_qEq_symm (btsr_sinTerm_even_abs_pos (n + 1) theta hθ)
  have hle : qLe (qAdd (sinSum (2 * n + 1) theta) (btsr_O (n + 1) theta))
      (qAdd (sinSum (2 * n + 1) theta) (qAdd (btsr_O (n + 1) theta) (btsr_O (n + 1) theta))) :=
    bt2m_qLe_add_left (bt2m_qLe_self_add (btsr_O_nonneg (n + 1) theta))
  exact bt2_qLe_trans h1 (bt2_qLe_trans h2
    (bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2_qLe_trans (bt2m_qLe_of_qEq hcongr) hle)))

/-- The sine tail bound on the branch theta <= 0. -/
theorem btsr_sin_tail_neg (n k : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * (n + k)) theta)
      (qAdd (sinSum (2 * n) theta) (btsr_Tn n theta)) := by
  have h1 : qLe (sinSum (2 * (n + k)) theta) (sinSum (2 * (n + k) + 1) theta) :=
    btsr_sinSum_neg_even_le_next (n + k) theta hθ
  have h2 : qLe (sinSum (2 * (n + k) + 1) theta) (sinSum (2 * n + 1) theta) :=
    btsr_sinSum_neg_odd_down_mono n k theta hθ hth
  have hstep : qEq (sinSum (2 * n + 1) theta)
      (qAdd (sinSum (2 * n) theta) (bt3SinTerm (2 * n + 1) theta)) :=
    btsr_sinSum_step1 (2 * n) theta
  have hcongr : qEq (qAdd (sinSum (2 * n) theta) (bt3SinTerm (2 * n + 1) theta))
      (qAdd (sinSum (2 * n) theta) (btsr_Sodd n theta)) :=
    bt2_qAdd_congr_right (bt2_qEq_symm (btsr_sinTerm_odd_abs_neg n theta hθ))
  have hle : qLe (qAdd (sinSum (2 * n) theta) (btsr_Sodd n theta))
      (qAdd (sinSum (2 * n) theta) (qAdd (btsr_Sodd n theta) (btsr_Sodd n theta))) :=
    bt2m_qLe_add_left (bt2m_qLe_self_add (btsr_Sodd_nonneg n theta))
  exact bt2_qLe_trans h1 (bt2_qLe_trans h2
    (bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2_qLe_trans (bt2m_qLe_of_qEq hcongr) hle)))


/-! ## Brick 6: the two-sided rational brackets -/

/-- Iterated odd-up monotonicity of the sine truncations (theta >= 0). -/
theorem btsr_sinSum_pos_odd_up_mono (n k : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * n + 1) theta) (sinSum (2 * (n + k) + 1) theta) :=
  bt3a_mono_le (fun j => sinSum (2 * j + 1) theta)
    (fun j => bt3t_sinSum_odd_up j theta hθ hth) n k

/-- Iterated even-up monotonicity of the sine truncations (theta <= 0). -/
theorem btsr_sinSum_neg_even_up_mono (n k : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * n) theta) (sinSum (2 * (n + k)) theta) :=
  bt3a_mono_le (fun j => sinSum (2 * j) theta)
    (fun j => bt3t_sinSum_even_up j theta hθ hth) n k

theorem btsr_cosSum_odd_le_even (m n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * m + 1) theta) (cosSum (2 * n + 2) theta) := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · have hmn : m <= n := Nat.le_of_lt hlt
    obtain ⟨k, hk⟩ := Nat.le.dest hmn
    have h1 : qLe (cosSum (2 * m + 1) theta) (cosSum (2 * n + 1) theta) := by
      rw [← hk]
      exact btsr_cosSum_odd_up_mono m k theta hth
    refine bt2_qLe_trans h1 ?_
    rw [← hk]
    exact btsr_cosSum_odd_le_next (m + k) theta
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have h1 : qLe (cosSum (2 * m + 1) theta) (cosSum (2 * m + 2) theta) :=
      btsr_cosSum_odd_le_next m theta
    have h2 : qLe (cosSum (2 * m + 2) theta) (cosSum (2 * n + 2) theta) := by
      rw [← hk]
      have hdown := btsr_cosSum_even_down_mono (n + 1) k theta (by omega) hth
      have e : 2 * (n + 1 + k) = 2 * (n + k) + 2 := by omega
      rw [e] at hdown
      exact hdown
    exact bt2_qLe_trans h1 h2

/-- Every odd cosine truncation is below the cosine cut. -/
theorem btsr_cos_low (n : Nat) (theta : RatV3) :
    cLe (ofRat (cosSum (2 * n + 1) theta)) (cosRatCut theta) := by
  intro q hq
  exact ⟨ofRat (cosSum (2 * n + 1) theta), ⟨⟨n, rfl⟩, hq⟩⟩

/-- The cosine cut is below the next even truncation. -/
theorem btsr_cos_high (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (cosRatCut theta) (ofRat (cosSum (2 * n + 2) theta)) := by
  rintro q ⟨c, ⟨⟨m, rfl⟩, hq⟩⟩
  exact bt2_qLt_of_lt_le hq (btsr_cosSum_odd_le_even m n theta hth)

theorem btsr_sinSum_odd_le_even_pos (m n : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * m + 1) theta) (sinSum (2 * n + 2) theta) := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · have hmn : m <= n := Nat.le_of_lt hlt
    obtain ⟨k, hk⟩ := Nat.le.dest hmn
    have h1 : qLe (sinSum (2 * m + 1) theta) (sinSum (2 * n + 1) theta) := by
      rw [← hk]
      exact btsr_sinSum_pos_odd_up_mono m k theta hθ hth
    refine bt2_qLe_trans h1 ?_
    rw [← hk]
    exact btsr_sinSum_pos_odd_le_next (m + k) theta hθ
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have h1 : qLe (sinSum (2 * m + 1) theta) (sinSum (2 * m + 2) theta) := by
      rw [← hk]
      exact btsr_sinSum_pos_odd_le_next (n + k) theta hθ
    have h2 : qLe (sinSum (2 * m + 2) theta) (sinSum (2 * n + 2) theta) := by
      rw [← hk]
      have hdown := btsr_sinSum_pos_even_down_shift (n + 1) k theta hθ hth
      have e : 2 * (n + 1 + k) = 2 * (n + k) + 2 := by omega
      rw [e] at hdown
      exact hdown
    exact bt2_qLe_trans h1 h2

theorem btsr_sinSum_even_le_odd_neg (m n : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * m) theta) (sinSum (2 * n + 1) theta) := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · have hmn : m <= n := Nat.le_of_lt hlt
    obtain ⟨k, hk⟩ := Nat.le.dest hmn
    have h1 : qLe (sinSum (2 * m) theta) (sinSum (2 * n) theta) := by
      rw [← hk]
      exact btsr_sinSum_neg_even_up_mono m k theta hθ hth
    refine bt2_qLe_trans h1 ?_
    rw [← hk]
    exact btsr_sinSum_neg_even_le_next (m + k) theta hθ
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have h1 : qLe (sinSum (2 * m) theta) (sinSum (2 * m + 1) theta) := by
      rw [← hk]
      exact btsr_sinSum_neg_even_le_next (n + k) theta hθ
    have h2 : qLe (sinSum (2 * m + 1) theta) (sinSum (2 * n + 1) theta) := by
      rw [← hk]
      exact btsr_sinSum_neg_odd_down_mono n k theta hθ hth
    exact bt2_qLe_trans h1 h2

/-- The sine cut on the branch theta >= 0, unfolded. -/
theorem btsr_sinRatCut_pos (theta : RatV3) (hθ : qLe qZero theta) :
    sinRatCut theta = cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n + 1) theta)) := by
  show (if qLe qZero theta then
      cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
    else cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n) theta)))
    = cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
  split
  · rfl
  · next h => exact absurd hθ h

/-- The sine cut on the branch theta <= 0, unfolded. -/
theorem btsr_sinRatCut_neg (theta : RatV3) (hθ : ¬ qLe qZero theta) :
    sinRatCut theta = cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n) theta)) := by
  show (if qLe qZero theta then
      cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
    else cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n) theta)))
    = cSup (fun c => exists n : Nat, c = ofRat (sinSum (2 * n) theta))
  split
  · next h => exact absurd h hθ
  · rfl

theorem btsr_sin_low_pos (n : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    cLe (ofRat (sinSum (2 * n + 1) theta)) (sinRatCut theta) := by
  rw [btsr_sinRatCut_pos theta hθ]
  intro q hq
  exact ⟨ofRat (sinSum (2 * n + 1) theta), ⟨⟨n, rfl⟩, hq⟩⟩

theorem btsr_sin_high_pos (n : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (sinRatCut theta) (ofRat (sinSum (2 * n + 2) theta)) := by
  rw [btsr_sinRatCut_pos theta hθ]
  rintro q ⟨c, ⟨⟨m, rfl⟩, hq⟩⟩
  exact bt2_qLt_of_lt_le hq (btsr_sinSum_odd_le_even_pos m n theta hθ hth)

theorem btsr_sin_low_neg (n : Nat) (theta : RatV3) (hθ : ¬ qLe qZero theta) :
    cLe (ofRat (sinSum (2 * n) theta)) (sinRatCut theta) := by
  rw [btsr_sinRatCut_neg theta hθ]
  intro q hq
  exact ⟨ofRat (sinSum (2 * n) theta), ⟨⟨n, rfl⟩, hq⟩⟩

theorem btsr_sin_high_neg (n : Nat) (theta : RatV3) (hθ : ¬ qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (sinRatCut theta) (ofRat (sinSum (2 * n + 1) theta)) := by
  rw [btsr_sinRatCut_neg theta hθ]
  rintro q ⟨c, ⟨⟨m, rfl⟩, hq⟩⟩
  have hθ' : qLe theta qZero := bt2_qLe_of_not_lt (by
    intro hlt
    exact hθ (bt2_qLe_of_lt hlt))
  exact bt2_qLt_of_lt_le hq (btsr_sinSum_even_le_odd_neg m n theta hθ' hth)


/-!
T.BT.3.2 — the Archimedean count for the majorant sequence s_N = 256^(N+1)/(4N)!.

The direct elaboration of the scaled comparison blows the whnf budget, so every intermediate
term is kept behind the opaque def `btsr_r` (already in the series module, with `btsr_r_le`)
and the final cross-multiplication is done once, at the end.

Route.  btsr_r_le gives  s(2+j) * 2^j <= s_2 = 256^3/8! which is below 417 for every j, so
s(2+j) < 417 / 2^j.  With j := 2*eps.den + 11 we have 2^j = 2048 * 4^d >= 2048 * 4d > 417 d,
so 417 / 2^j < eps.  No linear-growth trick and no bounded search are needed.
-/


/-- s_2 is strictly below 417: 256^3/8! = 16777216/40320. -/
theorem btza_s_two_lt : qLt (btsr_s 2) (qOfInt (417 : Int)) := by decide

/-- 2^(2d+11) = 2048 * 4^d. -/
theorem btza_two_pow_eq (d : Nat) : 2 ^ (2 * d + 11) = 2048 * 4 ^ d := by
  have e1 : 2 * d + 11 = 11 + 2 * d := by omega
  rw [e1, Nat.pow_add]
  have h2 : (2 : Nat) ^ 11 = 2048 := by decide
  have e2 : 2 * d = 2 * d := rfl
  rw [h2]
  congr 1
  rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.pow_mul]

/-- 2^(2d+11) dominates 417 d + 1. -/
theorem btza_two_pow_ge (d : Nat) : 417 * d + 1 < 2 ^ (2 * d + 11) := by
  rw [btza_two_pow_eq d]
  have hg : 4 * d <= 4 ^ d := btsr_four_pow_ge d
  cases d with
  | zero => decide
  | succ d => omega

/-- The scaled majorant is below 417. -/
theorem btza_r_lt (j : Nat) : qLt (btsr_r j) (qOfInt (417 : Int)) :=
  bt2m_qLt_of_le_lt (btsr_r_le j) btza_s_two_lt

/-- Cross-multiplied form: s(2+j) * 2^j < 417. -/
theorem btza_scaled_lt (j : Nat) :
    qLt (qMul (btsr_s (2 + j)) (qOfInt (((2 ^ j : Nat)) : Int))) (qOfInt (417 : Int)) :=
  btza_r_lt j

/-- Conversely: s(2+j) is below the share 417 / 2^j. -/
theorem btza_s_lt_share (j : Nat) :
    qLt (btsr_s (2 + j)) (⟨417, 2 ^ j, Nat.pow_pos (by decide : 0 < 2)⟩ : RatV3) := by
  have h := btza_scaled_lt j
  simp only [qLt, qMul, qOfInt] at h ⊢
  omega

/-- 417 / 2^j is below eps once 417 * eps.den < 2^j. -/
theorem btza_share_lt_eps (eps : RatV3) (hp : qLt qZero eps) (j : Nat)
    (hj : 417 * eps.den + 1 <= 2 ^ j) :
    qLt (⟨417, 2 ^ j, Nat.pow_pos (by decide : 0 < 2)⟩ : RatV3) eps := by
  have hnum : (0 : Int) < eps.num := (bt2_qLt_zero_iff eps).mp hp
  show (417 : Int) * ((eps.den : Nat) : Int) < eps.num * (((2 ^ j : Nat)) : Int)
  have hjI : ((417 * eps.den + 1 : Nat) : Int) <= (((2 ^ j : Nat)) : Int) :=
    Int.ofNat_le.mpr hj
  have hA : ((417 * eps.den + 1 : Nat) : Int) = (417 : Int) * ((eps.den : Nat) : Int) + 1 := by
    rw [Int.natCast_add, Int.natCast_mul]
    rfl
  rw [hA] at hjI
  have h1 : (417 : Int) * ((eps.den : Nat) : Int) < (((2 ^ j : Nat)) : Int) := by omega
  have hnum1 : (1 : Int) <= eps.num := hnum
  have hmul : (((2 ^ j : Nat)) : Int) <= eps.num * (((2 ^ j : Nat)) : Int) := by
    have h2 : (1 : Int) * (((2 ^ j : Nat)) : Int) <= eps.num * (((2 ^ j : Nat)) : Int) :=
      Int.mul_le_mul_of_nonneg_right hnum1 (Int.natCast_nonneg (2 ^ j))
    simpa using h2
  exact Int.lt_of_lt_of_le h1 hmul

/-- The Archimedean count: the majorant sequence vanishes. -/
theorem btsr_s_arch (eps : RatV3) (hp : qLt qZero eps) :
    ∃ N, 2 <= N ∧ qLt (btsr_s N) eps := by
  refine ⟨2 + (2 * eps.den + 11), by omega, ?_⟩
  refine bt2_qLt_trans (btza_s_lt_share (2 * eps.den + 11)) (btza_share_lt_eps eps hp _ ?_)
  have h := btza_two_pow_ge eps.den
  omega


/-! ---------------------------------------------------------------------------
The Archimedean counts for the three tail bounds, and the three IsReal calls.
--------------------------------------------------------------------------- -/

/-- The cosine tail bound vanishes. -/
theorem btsr_cos_arch (theta : RatV3) (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    ∀ eps, qLt qZero eps → ∃ N, qLt (btsr_Tc N theta) eps := by
  intro eps hp
  obtain ⟨N, hN2, hN⟩ := btsr_s_arch eps hp
  refine ⟨N, ?_⟩
  have hne : ¬ (N = 0) := by omega
  have hTc : qEq (btsr_Tc N theta) (qAdd (btsr_E (N + 1) theta) (btsr_E (N + 1) theta)) := by
    unfold btsr_Tc
    split
    · rename_i h
      exact absurd h hne
    · exact bt2_qEq_refl _
  refine bt2m_qLt_of_le_lt ?_ hN
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hTc) ?_
  exact bt2_qLe_trans (btsr_two_E_le_s (N + 1) theta hth) (btsr_s_step_le N hN2)

/-- The positive-branch sine tail bound vanishes. -/
theorem btsr_sin_arch_pos (theta : RatV3) (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    ∀ eps, qLt qZero eps → ∃ N, qLt (btsr_To N theta) eps := by
  intro eps hp
  obtain ⟨N, hN2, hN⟩ := btsr_s_arch eps hp
  refine ⟨N, ?_⟩
  exact bt2m_qLt_of_le_lt (bt2_qLe_trans (btsr_two_O_le_s N theta hth)
    (btsr_s_step_le N hN2)) hN

/-- The negative-branch sine tail bound vanishes. -/
theorem btsr_sin_arch_neg (theta : RatV3) (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    ∀ eps, qLt qZero eps → ∃ N, qLt (btsr_Tn N theta) eps := by
  intro eps hp
  obtain ⟨N, hN2, hN⟩ := btsr_s_arch eps hp
  refine ⟨N, ?_⟩
  exact bt2m_qLt_of_le_lt (btsr_two_Sodd_le_s N theta (by omega) hth) hN

/-- The rational cosine cut is a located real on the window. -/
theorem btsr_cos_isReal (theta : RatV3) (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    IsReal (cosRatCut theta) :=
  bt3a_series_isReal (fun n => cosSum (2 * n + 1) theta) (fun n => btsr_Tc n theta)
    (fun n => bt3t_cosSum_odd_up n theta hth)
    (fun n k => btsr_cos_tail n k theta hth)
    (fun eps hp => btsr_cos_arch theta hth eps hp)

/-- The rational sine cut is a located real on the positive branch. -/
theorem btsr_sin_isReal_pos (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    IsReal (sinRatCut theta) := by
  rw [btsr_sinRatCut_pos theta hθ]
  exact bt3a_series_isReal (fun n => sinSum (2 * n + 1) theta) (fun n => btsr_To n theta)
    (fun n => bt3t_sinSum_odd_up n theta hθ hth)
    (fun n k => btsr_sin_tail_pos n k theta hθ hth)
    (fun eps hp => btsr_sin_arch_pos theta hth eps hp)

/-- The rational sine cut is a located real on the negative branch. -/
theorem btsr_sin_isReal_neg (theta : RatV3) (hθ : qLt theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    IsReal (sinRatCut theta) := by
  have hθle : qLe theta qZero := bt2m_qLe_of_lt hθ
  have hθnle : ¬ qLe qZero theta := fun hc => bt2m_not_qLt_of_qLe hc hθ
  rw [btsr_sinRatCut_neg theta hθnle]
  exact bt3a_series_isReal (fun n => sinSum (2 * n) theta) (fun n => btsr_Tn n theta)
    (fun n => bt3t_sinSum_even_up n theta hθle hth)
    (fun n k => btsr_sin_tail_neg n k theta hθle hth)
    (fun eps hp => btsr_sin_arch_neg theta hth eps hp)

end Qubiticks
