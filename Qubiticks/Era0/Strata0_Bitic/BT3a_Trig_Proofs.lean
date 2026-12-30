import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS, module 1 of 2: trigonometry.

Helpers of this module carry the prefix bt3t_ so that they never collide with the
parallel BT3a_Constants_Proofs module.  The statements of T.BT.3.2 live in
BT3a_Transcendental_Spec.

NOTE ON ELABORATION.  qEq / qLt / qLe are @[reducible], so an implicit binder of a
share has to be *unified* against an unfolded cross-product equation.  Whenever an
argument is a closed share (a literal index, an InvFact) that inversion forces a
whnf of the whole term and overruns the heartbeat budget, so every call below
passes the implicit share arguments by name.
-/

namespace Qubiticks

/-! ## The trig series at the rational origin -/

theorem bt3t_qMul_zero_zero : qEq (qMul qZero qZero) qZero := by decide

theorem bt3t_qAdd_zero_zero : qEq (qAdd qZero qZero) qZero := by decide

theorem bt3t_thetaSqPow_zero_zero : qEq (bt3ThetaSqPow 0 qZero) qOne := by decide

theorem bt3t_thetaSqPow_zero_succ (j : Nat) : qEq (bt3ThetaSqPow (j + 1) qZero) qZero := by
  induction j with
  | zero =>
      show qEq (qMul (bt3ThetaSqPow 0 qZero) (qMul qZero qZero)) qZero
      exact bt2_qEq_trans (a := qMul (bt3ThetaSqPow 0 qZero) (qMul qZero qZero))
        (b := qMul qZero qZero) (c := qZero)
        (bt2m_v_one_mul (qMul qZero qZero)) bt3t_qMul_zero_zero
  | succ j ih =>
      show qEq (qMul (bt3ThetaSqPow (j + 1) qZero) (qMul qZero qZero)) qZero
      exact bt2_qEq_trans (a := qMul (bt3ThetaSqPow (j + 1) qZero) (qMul qZero qZero))
        (b := qMul qZero qZero) (c := qZero)
        (bt3_qMul_congr2 (a := bt3ThetaSqPow (j + 1) qZero) (a' := qZero)
          (b := qMul qZero qZero) (b' := qMul qZero qZero) ih rfl)
        bt3t_qMul_zero_zero

theorem bt3t_cosTerm_zero : qEq (bt3CosTerm 0 qZero) qOne := by decide

theorem bt3t_cosTerm_succ (j : Nat) : qEq (bt3CosTerm (j + 1) qZero) qZero := by
  show qEq (qMul (qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) qZero))
    (bt3InvFact (2 * (j + 1)))) qZero
  have h1 : qEq (qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) qZero)) qZero :=
    bt2_qEq_trans (a := qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) qZero))
      (b := qMul (bt3AltSign (j + 1)) qZero) (c := qZero)
      (bt2_qMul_congr_right (a := bt3AltSign (j + 1))
        (b := bt3ThetaSqPow (j + 1) qZero) (b' := qZero)
        (bt3t_thetaSqPow_zero_succ j))
      (bt2m_qMul_zero_right (bt3AltSign (j + 1)))
  exact bt2_qEq_trans (a := qMul (qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) qZero))
      (bt3InvFact (2 * (j + 1))))
    (b := qMul qZero (bt3InvFact (2 * (j + 1)))) (c := qZero)
    (bt2_qMul_congr_left (a := qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) qZero))
      (a' := qZero) (b := bt3InvFact (2 * (j + 1))) h1)
    (bt2m_qMul_zero_left (bt3InvFact (2 * (j + 1))))

theorem bt3t_sinTerm_zero (j : Nat) : qEq (bt3SinTerm j qZero) qZero := by
  show qEq (qMul (qMul (bt3AltSign j) (qMul qZero (bt3ThetaSqPow j qZero)))
    (bt3InvFact (2 * j + 1))) qZero
  have h1 : qEq (qMul (bt3AltSign j) (qMul qZero (bt3ThetaSqPow j qZero))) qZero :=
    bt2_qEq_trans (a := qMul (bt3AltSign j) (qMul qZero (bt3ThetaSqPow j qZero)))
      (b := qMul (bt3AltSign j) qZero) (c := qZero)
      (bt2_qMul_congr_right (a := bt3AltSign j) (b := qMul qZero (bt3ThetaSqPow j qZero))
        (b' := qZero) (bt2m_qMul_zero_left (bt3ThetaSqPow j qZero)))
      (bt2m_qMul_zero_right (bt3AltSign j))
  exact bt2_qEq_trans (a := qMul (qMul (bt3AltSign j) (qMul qZero (bt3ThetaSqPow j qZero)))
      (bt3InvFact (2 * j + 1)))
    (b := qMul qZero (bt3InvFact (2 * j + 1))) (c := qZero)
    (bt2_qMul_congr_left (a := qMul (bt3AltSign j) (qMul qZero (bt3ThetaSqPow j qZero)))
      (a' := qZero) (b := bt3InvFact (2 * j + 1)) h1)
    (bt2m_qMul_zero_left (bt3InvFact (2 * j + 1)))

theorem bt3t_cosSum_zero (n : Nat) : qEq (cosSum n qZero) qOne := by
  induction n with
  | zero => exact bt3t_cosTerm_zero
  | succ j ih =>
      show qEq (qAdd (cosSum j qZero) (bt3CosTerm (j + 1) qZero)) qOne
      exact bt2_qEq_trans (a := qAdd (cosSum j qZero) (bt3CosTerm (j + 1) qZero))
        (b := qAdd qOne qZero) (c := qOne)
        (bt3_qAdd_congr2 (a := cosSum j qZero) (a' := qOne)
          (b := bt3CosTerm (j + 1) qZero) (b' := qZero) ih (bt3t_cosTerm_succ j))
        (bt2_qAdd_zero qOne)

theorem bt3t_sinSum_zero (n : Nat) : qEq (sinSum n qZero) qZero := by
  induction n with
  | zero => exact bt3t_sinTerm_zero 0
  | succ j ih =>
      show qEq (qAdd (sinSum j qZero) (bt3SinTerm (j + 1) qZero)) qZero
      exact bt2_qEq_trans (a := qAdd (sinSum j qZero) (bt3SinTerm (j + 1) qZero))
        (b := qAdd qZero qZero) (c := qZero)
        (bt3_qAdd_congr2 (a := sinSum j qZero) (a' := qZero)
          (b := bt3SinTerm (j + 1) qZero) (b' := qZero) ih (bt3t_sinTerm_zero (j + 1)))
        bt3t_qAdd_zero_zero

theorem bt3t_cosRatCut_zero : cEq (cosRatCut qZero) (ofRat qOne) := by
  intro q
  constructor
  · rintro ⟨c, ⟨n, rfl⟩, hq⟩
    exact (bt2_qLt_congr_right (a := q) (b := cosSum (2 * n + 1) qZero) (c := qOne)
      (bt3t_cosSum_zero (2 * n + 1))).mp hq
  · intro hq
    refine ⟨ofRat (cosSum (2 * 0 + 1) qZero), ⟨0, rfl⟩, ?_⟩
    exact (bt2_qLt_congr_right (a := q) (b := cosSum (2 * 0 + 1) qZero) (c := qOne)
      (bt2_qEq_symm (a := cosSum (2 * 0 + 1) qZero) (b := qOne)
        (bt3t_cosSum_zero (2 * 0 + 1)))).mpr hq

theorem bt3t_ite_zero_branch (X Y : Cut) : (if qLe qZero qZero then X else Y) = X := by
  split
  · rfl
  · next h => exact absurd (by decide : qLe qZero qZero) h

theorem bt3t_sinRatCut_zero : cEq (sinRatCut qZero) zero := by
  have hcut : sinRatCut qZero
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) qZero)) := by
    show (if qLe qZero qZero then
        cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) qZero))
      else cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) qZero)))
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) qZero))
    exact bt3t_ite_zero_branch _ _
  rw [hcut]
  intro q
  constructor
  · rintro ⟨c, ⟨n, rfl⟩, hq⟩
    exact (bt2_qLt_congr_right (a := q) (b := sinSum (2 * n + 1) qZero) (c := qZero)
      (bt3t_sinSum_zero (2 * n + 1))).mp hq
  · intro hq
    refine ⟨ofRat (sinSum (2 * 0 + 1) qZero), ⟨0, rfl⟩, ?_⟩
    exact (bt2_qLt_congr_right (a := q) (b := sinSum (2 * 0 + 1) qZero) (c := qZero)
      (bt2_qEq_symm (a := sinSum (2 * 0 + 1) qZero) (b := qZero)
        (bt3t_sinSum_zero (2 * 0 + 1)))).mpr hq

theorem T_BT_3_2_origin_rat : T_BT_3_2_origin_rat_stmt := by
  show cpxEq (expRat qZero) cpxOne
  exact ⟨bt3t_cosRatCut_zero, bt3t_sinRatCut_zero⟩


/-! ## Alternating-sign, power and factorial toolkit

These are the first ingredients of the alternating tail bounds of the two Taylor
series.  Everything is stated as a share (qEq / qLe) fact so that it can be chained
by bt2_qEq_trans / bt2_qLt_trans: nothing below is closed by simp or omega, because
products of three symbolic factors overrun the heartbeat budget there.
-/

theorem bt3t_altSign_zero : bt3AltSign 0 = qOne := rfl

theorem bt3t_altSign_succ (j : Nat) : bt3AltSign (j + 1) = qNeg (bt3AltSign j) := rfl

theorem bt3t_altSign_sq (j : Nat) : qEq (qMul (bt3AltSign j) (bt3AltSign j)) qOne := by
  induction j with
  | zero => exact bt2m_v_one_mul qOne
  | succ j ih =>
      show qEq (qMul (qNeg (bt3AltSign j)) (qNeg (bt3AltSign j))) qOne
      exact bt2_qEq_trans
        (a := qMul (qNeg (bt3AltSign j)) (qNeg (bt3AltSign j)))
        (b := qMul (bt3AltSign j) (bt3AltSign j)) (c := qOne)
        (bt2m_qMul_neg_neg (bt3AltSign j) (bt3AltSign j)) ih

/-! ### The square theta * theta is never negative -/

theorem bt3t_int_mul_self_nonneg (n : Int) : (0 : Int) ≤ n * n := by
  rcases Int.le_total 0 n with h | h
  · exact Int.mul_nonneg h h
  · have h1 : (0 : Int) ≤ -n := by omega
    have h2 : (0 : Int) ≤ -n * -n := Int.mul_nonneg h1 h1
    have h3 : -n * -n = n * n := Int.neg_mul_neg n n
    rw [h3] at h2
    exact h2

theorem bt3t_self_mul_nonneg (t : RatV3) : qLe qZero (qMul t t) := by
  show (0 : Int) * ((t.den * t.den : Nat) : Int) ≤ t.num * t.num * ((1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul]
  exact bt3t_int_mul_self_nonneg t.num

theorem bt3t_thetaSqPow_nonneg (j : Nat) (theta : RatV3) :
    qLe qZero (bt3ThetaSqPow j theta) := by
  induction j with
  | zero => exact (by decide : qLe qZero qOne)
  | succ j ih =>
      show qLe qZero (qMul (bt3ThetaSqPow j theta) (qMul theta theta))
      exact bt2m_qLe_mul_nonneg ih (bt3t_self_mul_nonneg theta)

theorem bt3t_thetaSqPow_one (theta : RatV3) :
    qEq (bt3ThetaSqPow 1 theta) (qMul theta theta) :=
  bt2m_v_one_mul (qMul theta theta)

theorem bt3t_thetaSqPow_step (j : Nat) (theta : RatV3) :
    qEq (bt3ThetaSqPow (j + 1) theta) (qMul (bt3ThetaSqPow j theta) (qMul theta theta)) :=
  rfl

/-! ### Factorials and the reciprocal-factorial ratio

1 / (j+2)! = (1 / j!) * (1 / ((j+2)(j+1))).  This one identity is what turns a
Taylor term step into a multiplication by theta^2/((2j+2)(2j+1)), the whole content
of the alternating decrease.
-/

theorem bt3t_fact_succ (j : Nat) : bt3Fact (j + 1) = (j + 1) * bt3Fact j := rfl

theorem bt3t_fact_two (j : Nat) :
    bt3Fact (j + 2) = (j + 2) * ((j + 1) * bt3Fact j) := rfl

theorem bt3t_invFact_two (j : Nat) :
    qEq (bt3InvFact (j + 2))
      (qMul (bt3InvFact j)
        (bt3Ratio 1 ((j + 2) * (j + 1))
          (Nat.mul_pos (Nat.succ_pos (j + 1)) (Nat.succ_pos j)))) := by
  show (1 : Int) * (((bt3Fact j * ((j + 2) * (j + 1))) : Nat) : Int)
      = (1 : Int) * ((bt3Fact (j + 2) : Nat) : Int)
  rw [Int.one_mul, Int.one_mul, bt3t_fact_two j]
  simp only [Int.natCast_mul]
  ac_rfl

theorem bt3t_invFact_pos (j : Nat) : qLt qZero (bt3InvFact j) := by
  show (0 : Int) * ((bt3Fact j : Nat) : Int) < (1 : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.one_pos


/-! ## The Taylor term step

The alternating bounds all rest on one identity: a term of the cosine series is the
previous term multiplied by -theta^2 / ((2j+2)(2j+1)).  The share identity has to be
assembled by hand -- qEq is @[reducible] and is not a rewrite rule, and a product of
five or six symbolic factors is out of reach for simp and omega in this toolchain --
so the rearrangement is isolated in bt3t_prod_neg_swap below and the term step is a
three-link chain on top of it.
-/

theorem bt3t_qMul_mid4 (c d e : RatV3) : qEq (qMul c (qMul d e)) (qMul d (qMul c e)) := by
  refine bt2_qEq_trans (a := qMul c (qMul d e)) (b := qMul (qMul c d) e)
    (c := qMul d (qMul c e)) (bt2_qEq_symm (bt2_qMul_assoc c d e)) ?_
  refine bt2_qEq_trans (a := qMul (qMul c d) e) (b := qMul (qMul d c) e)
    (c := qMul d (qMul c e)) (bt2_qMul_congr_left (bt2_qMul_comm c d)) ?_
  exact bt2_qMul_assoc d c e

theorem bt3t_prod_neg_swap (a b c d e : RatV3) :
    qEq (qMul (qMul (qNeg a) (qMul b c)) (qMul d e))
      (qNeg (qMul (qMul c e) (qMul (qMul a b) d))) := by
  have key : qEq (qMul (qMul a (qMul b c)) (qMul d e))
      (qMul (qMul c e) (qMul (qMul a b) d)) := by
    have e1 : qEq (qMul (qMul a (qMul b c)) (qMul d e))
        (qMul (qMul (qMul a b) c) (qMul d e)) :=
      bt2_qMul_congr_left (bt2_qEq_symm (bt2_qMul_assoc a b c))
    have e2 : qEq (qMul (qMul (qMul a b) c) (qMul d e))
        (qMul (qMul a b) (qMul c (qMul d e))) := bt2_qMul_assoc (qMul a b) c (qMul d e)
    have e3 : qEq (qMul (qMul a b) (qMul c (qMul d e)))
        (qMul (qMul a b) (qMul d (qMul c e))) :=
      bt2_qMul_congr_right (bt3t_qMul_mid4 c d e)
    have e4 : qEq (qMul (qMul a b) (qMul d (qMul c e)))
        (qMul (qMul (qMul a b) d) (qMul c e)) :=
      bt2_qEq_symm (bt2_qMul_assoc (qMul a b) d (qMul c e))
    have e5 : qEq (qMul (qMul (qMul a b) d) (qMul c e))
        (qMul (qMul c e) (qMul (qMul a b) d)) :=
      bt2_qMul_comm (qMul (qMul a b) d) (qMul c e)
    exact bt2_qEq_trans e1 (bt2_qEq_trans e2 (bt2_qEq_trans e3 (bt2_qEq_trans e4 e5)))
  refine bt2_qEq_trans
    (a := qMul (qMul (qNeg a) (qMul b c)) (qMul d e))
    (b := qNeg (qMul (qMul a (qMul b c)) (qMul d e)))
    (c := qNeg (qMul (qMul c e) (qMul (qMul a b) d)))
    (bt2_qEq_trans
      (bt2_qMul_congr_left (a := qMul (qNeg a) (qMul b c))
        (a' := qNeg (qMul a (qMul b c))) (b := qMul d e)
        (bt2m_qMul_neg_left a (qMul b c)))
      (bt2m_qMul_neg_left (qMul a (qMul b c)) (qMul d e))) ?_
  exact bt2m_qNeg_congr (a := qMul (qMul a (qMul b c)) (qMul d e))
    (b := qMul (qMul c e) (qMul (qMul a b) d)) key

theorem bt3t_cosTerm_step (j : Nat) (theta : RatV3)
    (hR : 0 < (2 * j + 2) * (2 * j + 1)) :
    qEq (bt3CosTerm (j + 1) theta)
      (qNeg (qMul
        (qMul (qMul theta theta) (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR))
        (bt3CosTerm j theta))) := by
  show qEq (qMul (qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) theta))
      (bt3InvFact (2 * (j + 1))))
    (qNeg (qMul
      (qMul (qMul theta theta) (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR))
      (qMul (qMul (bt3AltSign j) (bt3ThetaSqPow j theta)) (bt3InvFact (2 * j)))))
  have hIF : qEq (bt3InvFact (2 * (j + 1)))
      (qMul (bt3InvFact (2 * j))
        (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR)) :=
    bt3t_invFact_two (2 * j)
  refine bt2_qEq_trans
    (a := qMul (qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) theta))
      (bt3InvFact (2 * (j + 1))))
    (b := qMul
      (qMul (qNeg (bt3AltSign j)) (qMul (bt3ThetaSqPow j theta) (qMul theta theta)))
      (qMul (bt3InvFact (2 * j)) (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR)))
    (c := qNeg (qMul
      (qMul (qMul theta theta) (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR))
      (qMul (qMul (bt3AltSign j) (bt3ThetaSqPow j theta)) (bt3InvFact (2 * j)))))
    (bt2_qMul_congr_right (a := qMul (bt3AltSign (j + 1)) (bt3ThetaSqPow (j + 1) theta))
      (b := bt3InvFact (2 * (j + 1)))
      (b' := qMul (bt3InvFact (2 * j))
        (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR)) hIF) ?_
  exact bt3t_prod_neg_swap (bt3AltSign j) (bt3ThetaSqPow j theta)
    (qMul theta theta) (bt3InvFact (2 * j))
    (bt3Ratio 1 ((2 * j + 2) * (2 * j + 1)) hR)


/-! ## Brick 1 (corrected): sign of the terms and the coefficient bound

NOTE ON THE THRESHOLD.  The magnitude ratio of two consecutive cosine terms is
theta^2 / ((2j+2)(2j+1)); with |theta| <= 4 the numerator is at most 16, and
  j = 0 -> 2,  j = 1 -> 12,  j = 2 -> 30,
so the cosine magnitudes decrease only from j >= 2.  They do NOT decrease at j = 1:
theta = 4 gives |cosTerm 1| = 8 and |cosTerm 2| = 32/3.  (The three constants of the
task note, 20/30/42, are the sine denominators at j = 1, the cosine denominator at
j = 2, and the sine denominator at j = 2.)  The sine series is
theta^2 / ((2j+3)(2j+2)), i.e. 6, 20, 42 at j = 0, 1, 2, so it decreases from j >= 1.
Every brick below therefore carries the denominator bound as an explicit natural
number hypothesis instead of a fixed range of j.
-/

theorem bt3t_altSign_even (k : Nat) : qEq (bt3AltSign (2 * k)) qOne := by
  induction k with
  | zero => exact bt2_qEq_refl qOne
  | succ k ih =>
      exact bt2_qEq_trans
        (a := bt3AltSign (2 * (k + 1))) (b := bt3AltSign (2 * k)) (c := qOne)
        (bt2_qNeg_neg (bt3AltSign (2 * k))) ih

theorem bt3t_altSign_odd (k : Nat) : qEq (bt3AltSign (2 * k + 1)) (qNeg qOne) :=
  bt2m_qNeg_congr (bt3t_altSign_even k)

theorem bt3t_ratio_pos (M : Nat) (hM : 0 < M) : qLt qZero (bt3Ratio 1 M hM) := by
  show (0 : Int) * ((M : Nat) : Int) < (1 : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.one_pos

theorem bt3t_ratio_nonneg (M : Nat) (hM : 0 < M) : qLe qZero (bt3Ratio 1 M hM) :=
  bt2_qLe_of_lt (bt3t_ratio_pos M hM)

/-- 16 * (1 / M) <= 1 as soon as 16 <= M: the coefficient bound of brick 1. -/
theorem bt3t_ratio16_le_one (M : Nat) (hM : 0 < M) (h16 : 16 ≤ M) :
    qLe (qMul (qOfInt (16 : Int)) (bt3Ratio 1 M hM)) qOne := by
  show (16 * 1 : Int) * ((1 : Nat) : Int) ≤ (1 : Int) * ((1 * M : Nat) : Int)
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
  omega

/-- The coefficient theta^2 / ((2j+2)(2j+1)) is at most one once the denominator is
at least 16. -/
theorem bt3t_coeff_le_one (M : Nat) (hM : 0 < M) (h16 : 16 ≤ M) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qMul (qMul theta theta) (bt3Ratio 1 M hM)) qOne :=
  bt2_qLe_trans
    (a := qMul (qMul theta theta) (bt3Ratio 1 M hM))
    (b := qMul (qOfInt (16 : Int)) (bt3Ratio 1 M hM)) (c := qOne)
    (bt2m_qLe_mul_right (a := qMul theta theta) (b := qOfInt (16 : Int))
      (c := bt3Ratio 1 M hM) hth (bt3t_ratio_nonneg M hM))
    (bt3t_ratio16_le_one M hM h16)

/-- The even cosine terms are non-negative: sign +1, an even power and a reciprocal
factorial are all non-negative. -/
theorem bt3t_cosTerm_even_nonneg (k : Nat) (theta : RatV3) :
    qLe qZero (bt3CosTerm (2 * k) theta) := by
  show qLe qZero (qMul (qMul (bt3AltSign (2 * k)) (bt3ThetaSqPow (2 * k) theta))
    (bt3InvFact (2 * (2 * k))))
  have hAS : qEq (qMul (bt3AltSign (2 * k)) (bt3ThetaSqPow (2 * k) theta))
      (bt3ThetaSqPow (2 * k) theta) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_even k)) (bt2m_v_one_mul _)
  have hbase : qLe qZero (qMul (bt3ThetaSqPow (2 * k) theta) (bt3InvFact (2 * (2 * k)))) :=
    bt2m_qLe_mul_nonneg (bt3t_thetaSqPow_nonneg (2 * k) theta)
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k))))
  exact bt2m_qLe_congr (bt2_qEq_refl qZero)
    (bt2_qEq_symm (bt2_qMul_congr_left hAS)) hbase

/-- The odd cosine terms are non-positive. -/
theorem bt3t_cosTerm_odd_nonpos (k : Nat) (theta : RatV3) :
    qLe (bt3CosTerm (2 * k + 1) theta) qZero := by
  show qLe (qMul (qMul (bt3AltSign (2 * k + 1)) (bt3ThetaSqPow (2 * k + 1) theta))
    (bt3InvFact (2 * (2 * k + 1)))) qZero
  have hAS : qEq (qMul (bt3AltSign (2 * k + 1)) (bt3ThetaSqPow (2 * k + 1) theta))
      (qNeg (bt3ThetaSqPow (2 * k + 1) theta)) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_odd k))
      (bt2_qEq_trans (bt2m_qMul_neg_left qOne (bt3ThetaSqPow (2 * k + 1) theta))
        (bt2m_qNeg_congr (bt2m_v_one_mul (bt3ThetaSqPow (2 * k + 1) theta))))
  have hP : qLe qZero (qMul (bt3ThetaSqPow (2 * k + 1) theta)
      (bt3InvFact (2 * (2 * k + 1)))) :=
    bt2m_qLe_mul_nonneg (bt3t_thetaSqPow_nonneg (2 * k + 1) theta)
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k + 1))))
  have hbase : qLe (qMul (qNeg (bt3ThetaSqPow (2 * k + 1) theta))
      (bt3InvFact (2 * (2 * k + 1)))) qZero :=
    bt2_qLe_trans
      (a := qMul (qNeg (bt3ThetaSqPow (2 * k + 1) theta)) (bt3InvFact (2 * (2 * k + 1))))
      (b := qNeg (qMul (bt3ThetaSqPow (2 * k + 1) theta) (bt3InvFact (2 * (2 * k + 1)))))
      (c := qZero)
      (bt2m_qLe_of_qEq (bt2m_qMul_neg_left (bt3ThetaSqPow (2 * k + 1) theta)
        (bt3InvFact (2 * (2 * k + 1)))))
      (bt2_qLe_trans
        (a := qNeg (qMul (bt3ThetaSqPow (2 * k + 1) theta) (bt3InvFact (2 * (2 * k + 1)))))
        (b := qNeg qZero) (c := qZero)
        (bt2_qLe_neg hP) (bt2m_qLe_of_qEq (bt2_qNeg_zero)))
  exact bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_congr_left hAS)) (bt2_qEq_refl qZero) hbase


/-! ## Brick 3: an adjacent pair of cosine terms is non-negative

cosTerm (2k+1) = -X * cosTerm (2k) with 0 <= X <= 1, so the pair is (1 - X) * cosTerm (2k),
and both factors are non-negative.  The pairing (2k, 2k+1) is exactly what a step of the
odd truncations cosSum (2n+1) -> cosSum (2n+3) adds, with k = n+1: the coefficient
denominator there is (4n+6)(4n+5) >= 30 > 16.
-/

theorem bt3t_sub_mul_self (X A : RatV3) :
    qEq (qAdd A (qNeg (qMul X A))) (qMul (qSub qOne X) A) := by
  have l1 : qEq (qAdd A (qNeg (qMul X A))) (qAdd A (qMul (qNeg X) A)) :=
    bt2_qAdd_congr_right (bt2_qEq_symm (bt2m_qMul_neg_left X A))
  have l2 : qEq (qAdd A (qMul (qNeg X) A)) (qAdd (qMul qOne A) (qMul (qNeg X) A)) :=
    bt2_qAdd_congr_left (bt2_qEq_symm (bt2m_v_one_mul A))
  have l3 : qEq (qAdd (qMul qOne A) (qMul (qNeg X) A)) (qMul (qSub qOne X) A) :=
    bt2_qEq_symm (bt2m_qAdd_mul qOne (qNeg X) A)
  exact bt2_qEq_trans l1 (bt2_qEq_trans l2 l3)

theorem bt3t_cos_pair_nonneg (k : Nat) (theta : RatV3)
    (hM : 0 < (2 * (2 * k) + 2) * (2 * (2 * k) + 1))
    (h16 : 16 ≤ (2 * (2 * k) + 2) * (2 * (2 * k) + 1))
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe qZero (qAdd (bt3CosTerm (2 * k) theta) (bt3CosTerm (2 * k + 1) theta)) := by
  have hstep : qEq (bt3CosTerm (2 * k + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k) + 2) * (2 * (2 * k) + 1)) hM))
        (bt3CosTerm (2 * k) theta))) := bt3t_cosTerm_step (2 * k) theta hM
  have h1 : qEq (qAdd (bt3CosTerm (2 * k) theta) (bt3CosTerm (2 * k + 1) theta))
      (qAdd (bt3CosTerm (2 * k) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k) + 2) * (2 * (2 * k) + 1)) hM))
          (bt3CosTerm (2 * k) theta)))) := bt2_qAdd_congr_right hstep
  have h2 : qEq (qAdd (bt3CosTerm (2 * k) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k) + 2) * (2 * (2 * k) + 1)) hM))
          (bt3CosTerm (2 * k) theta))))
      (qMul (qSub qOne (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k) + 2) * (2 * (2 * k) + 1)) hM)))
        (bt3CosTerm (2 * k) theta)) := bt3t_sub_mul_self _ _
  have hbase : qLe qZero (qMul (qSub qOne (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k) + 2) * (2 * (2 * k) + 1)) hM)))
        (bt3CosTerm (2 * k) theta)) :=
    bt2m_qLe_mul_nonneg
      (bt2m_qLe_zero_sub (bt3t_coeff_le_one _ hM h16 theta hth))
      (bt3t_cosTerm_even_nonneg k theta)
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm (bt2_qEq_trans h1 h2)) hbase

/-- The step denominators that occur below are all at least 16: the cosine pair step
uses (4n+6)(4n+5) >= 30. -/
theorem bt3t_den30 (n : Nat) : 16 ≤ (2 * (2 * (n + 1)) + 2) * (2 * (2 * (n + 1)) + 1) := by
  have h1 : 6 ≤ 2 * (2 * (n + 1)) + 2 := by omega
  have h2 : 5 ≤ 2 * (2 * (n + 1)) + 1 := by omega
  have h3 : 6 * 5 ≤ (2 * (2 * (n + 1)) + 2) * (2 * (2 * (n + 1)) + 1) :=
    Nat.mul_le_mul h1 h2
  exact Nat.le_trans (by decide : 16 ≤ 6 * 5) h3

theorem bt3t_den30pos (n : Nat) : 0 < (2 * (2 * (n + 1)) + 2) * (2 * (2 * (n + 1)) + 1) :=
  Nat.lt_of_lt_of_le (by decide : 0 < 16) (bt3t_den30 n)

/-! ## Brick 4 (cosine): the odd truncations cosSum (2n+1) increase on [-4,4] -/

theorem bt3t_cosSum_odd_up (n : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * n + 1) theta) (cosSum (2 * n + 3) theta) := by
  have hpair : qLe qZero (qAdd (bt3CosTerm (2 * (n + 1)) theta)
      (bt3CosTerm (2 * (n + 1) + 1) theta)) :=
    bt3t_cos_pair_nonneg (n + 1) theta (bt3t_den30pos n) (bt3t_den30 n) hth
  have hassoc : qEq (cosSum (2 * n + 3) theta)
      (qAdd (cosSum (2 * n + 1) theta)
        (qAdd (bt3CosTerm (2 * (n + 1)) theta) (bt3CosTerm (2 * (n + 1) + 1) theta))) :=
    bt2_qAdd_assoc (cosSum (2 * n + 1) theta) (bt3CosTerm (2 * (n + 1)) theta)
      (bt3CosTerm (2 * (n + 1) + 1) theta)
  exact bt2m_qLe_congr (bt2_qEq_refl (cosSum (2 * n + 1) theta)) (bt2_qEq_symm hassoc)
    (bt2m_qLe_self_add hpair)


/-! ## Bricks 1-4 for the sine series

The sine term is theta^(2j+1)/(2j+1)!, so its step denominator is (2j+3)(2j+2): 6, 20, 42
at j = 0, 1, 2.  The three partial-sum sequences are monotone for different reasons:
sinSum (2n+1) increases where theta >= 0 (its added pair starts at the even index 2n+2,
denominator (4n+7)(4n+6) >= 42), and sinSum (2n) increases where theta <= 0 (its added
pair starts at the odd index 2n+1, denominator (4n+5)(4n+4) >= 20).
-/

theorem bt3t_sin_prod_swap (a th b d e : RatV3) :
    qEq (qMul (qMul (qNeg a) (qMul th (qMul b (qMul th th)))) (qMul d e))
      (qNeg (qMul (qMul (qMul th th) e) (qMul (qMul a (qMul th b)) d))) := by
  have key : qEq (qMul (qMul a (qMul th (qMul b (qMul th th)))) (qMul d e))
      (qMul (qMul (qMul th th) e) (qMul (qMul a (qMul th b)) d)) := by
    have e1 : qEq (qMul (qMul a (qMul th (qMul b (qMul th th)))) (qMul d e))
        (qMul (qMul a (qMul (qMul th b) (qMul th th))) (qMul d e)) :=
      bt2_qMul_congr_left (bt2_qMul_congr_right
        (bt2_qEq_symm (bt2_qMul_assoc th b (qMul th th))))
    have e2 : qEq (qMul (qMul a (qMul (qMul th b) (qMul th th))) (qMul d e))
        (qMul (qMul (qMul a (qMul th b)) (qMul th th)) (qMul d e)) :=
      bt2_qMul_congr_left (bt2_qEq_symm (bt2_qMul_assoc a (qMul th b) (qMul th th)))
    have e3 : qEq (qMul (qMul (qMul a (qMul th b)) (qMul th th)) (qMul d e))
        (qMul (qMul a (qMul th b)) (qMul (qMul th th) (qMul d e))) :=
      bt2_qMul_assoc (qMul a (qMul th b)) (qMul th th) (qMul d e)
    have e4 : qEq (qMul (qMul a (qMul th b)) (qMul (qMul th th) (qMul d e)))
        (qMul (qMul a (qMul th b)) (qMul d (qMul (qMul th th) e))) :=
      bt2_qMul_congr_right (bt3t_qMul_mid4 (qMul th th) d e)
    have e5 : qEq (qMul (qMul a (qMul th b)) (qMul d (qMul (qMul th th) e)))
        (qMul (qMul (qMul a (qMul th b)) d) (qMul (qMul th th) e)) :=
      bt2_qEq_symm (bt2_qMul_assoc (qMul a (qMul th b)) d (qMul (qMul th th) e))
    have e6 : qEq (qMul (qMul (qMul a (qMul th b)) d) (qMul (qMul th th) e))
        (qMul (qMul (qMul th th) e) (qMul (qMul a (qMul th b)) d)) :=
      bt2_qMul_comm (qMul (qMul a (qMul th b)) d) (qMul (qMul th th) e)
    exact bt2_qEq_trans e1 (bt2_qEq_trans e2 (bt2_qEq_trans e3
      (bt2_qEq_trans e4 (bt2_qEq_trans e5 e6))))
  refine bt2_qEq_trans
    (a := qMul (qMul (qNeg a) (qMul th (qMul b (qMul th th)))) (qMul d e))
    (b := qNeg (qMul (qMul a (qMul th (qMul b (qMul th th)))) (qMul d e)))
    (c := qNeg (qMul (qMul (qMul th th) e) (qMul (qMul a (qMul th b)) d))) ?_ ?_
  · exact bt2_qEq_trans
      (bt2_qMul_congr_left (bt2m_qMul_neg_left a (qMul th (qMul b (qMul th th)))))
      (bt2m_qMul_neg_left (qMul a (qMul th (qMul b (qMul th th)))) (qMul d e))
  · exact bt2m_qNeg_congr key

theorem bt3t_sinTerm_step (j : Nat) (theta : RatV3)
    (hR : 0 < (2 * j + 3) * (2 * j + 2)) :
    qEq (bt3SinTerm (j + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta) (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR))
        (bt3SinTerm j theta))) := by
  show qEq (qMul (qMul (bt3AltSign (j + 1)) (qMul theta (bt3ThetaSqPow (j + 1) theta)))
      (bt3InvFact (2 * (j + 1) + 1)))
    (qNeg (qMul
      (qMul (qMul theta theta) (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR))
      (qMul (qMul (bt3AltSign j) (qMul theta (bt3ThetaSqPow j theta)))
        (bt3InvFact (2 * j + 1)))))
  have hIF : qEq (bt3InvFact (2 * (j + 1) + 1))
      (qMul (bt3InvFact (2 * j + 1))
        (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR)) :=
    bt3t_invFact_two (2 * j + 1)
  refine bt2_qEq_trans
    (a := qMul (qMul (bt3AltSign (j + 1)) (qMul theta (bt3ThetaSqPow (j + 1) theta)))
      (bt3InvFact (2 * (j + 1) + 1)))
    (b := qMul
      (qMul (qNeg (bt3AltSign j)) (qMul theta (qMul (bt3ThetaSqPow j theta) (qMul theta theta))))
      (qMul (bt3InvFact (2 * j + 1))
        (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR)))
    (c := qNeg (qMul
      (qMul (qMul theta theta) (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR))
      (qMul (qMul (bt3AltSign j) (qMul theta (bt3ThetaSqPow j theta)))
        (bt3InvFact (2 * j + 1)))))
    (bt2_qMul_congr_right (a := qMul (bt3AltSign (j + 1))
        (qMul theta (bt3ThetaSqPow (j + 1) theta)))
      (b := bt3InvFact (2 * (j + 1) + 1))
      (b' := qMul (bt3InvFact (2 * j + 1))
        (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR)) hIF) ?_
  exact bt3t_sin_prod_swap (bt3AltSign j) theta (bt3ThetaSqPow j theta)
    (bt3InvFact (2 * j + 1)) (bt3Ratio 1 ((2 * j + 3) * (2 * j + 2)) hR)


/-- A product of two factors that are each at least 5 resp. 4 is at least 16. -/
theorem bt3t_den_ge (X Y : Nat) (h1 : 5 ≤ X) (h2 : 4 ≤ Y) : 16 ≤ X * Y :=
  Nat.le_trans (by decide : 16 ≤ 5 * 4) (Nat.mul_le_mul h1 h2)

theorem bt3t_den42 (n : Nat) : 16 ≤ (2 * (2 * (n + 1)) + 3) * (2 * (2 * (n + 1)) + 2) :=
  bt3t_den_ge _ _ (by omega) (by omega)

theorem bt3t_den42pos (n : Nat) : 0 < (2 * (2 * (n + 1)) + 3) * (2 * (2 * (n + 1)) + 2) :=
  Nat.lt_of_lt_of_le (by decide : 0 < 16) (bt3t_den42 n)

theorem bt3t_den20 (n : Nat) : 16 ≤ (2 * (2 * n + 1) + 3) * (2 * (2 * n + 1) + 2) :=
  bt3t_den_ge _ _ (by omega) (by omega)

theorem bt3t_den20pos (n : Nat) : 0 < (2 * (2 * n + 1) + 3) * (2 * (2 * n + 1) + 2) :=
  Nat.lt_of_lt_of_le (by decide : 0 < 16) (bt3t_den20 n)

/-- theta >= 0 makes the sine even terms non-negative. -/
theorem bt3t_sinTerm_even_nonneg (k : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    qLe qZero (bt3SinTerm (2 * k) theta) := by
  show qLe qZero (qMul (qMul (bt3AltSign (2 * k)) (qMul theta (bt3ThetaSqPow (2 * k) theta)))
    (bt3InvFact (2 * (2 * k) + 1)))
  have hAS : qEq (qMul (bt3AltSign (2 * k)) (qMul theta (bt3ThetaSqPow (2 * k) theta)))
      (qMul theta (bt3ThetaSqPow (2 * k) theta)) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_even k)) (bt2m_v_one_mul _)
  have hbase : qLe qZero (qMul (qMul theta (bt3ThetaSqPow (2 * k) theta))
      (bt3InvFact (2 * (2 * k) + 1))) :=
    bt2m_qLe_mul_nonneg (bt2m_qLe_mul_nonneg hθ (bt3t_thetaSqPow_nonneg (2 * k) theta))
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k) + 1)))
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm (bt2_qMul_congr_left hAS)) hbase

/-- qZero-negation transport helpers: a non-positive share has a non-negative negation
and conversely.  bt2_qLe_neg flips the order, so one cut-Eq transport is needed each way. -/
theorem bt3t_qLe_neg_of_nonpos (P : RatV3) (h : qLe P qZero) : qLe qZero (qNeg P) :=
  bt2m_qLe_congr (a := qNeg qZero) (a' := qZero) (b := qNeg P) (b' := qNeg P)
    bt2_qNeg_zero (bt2_qEq_refl (qNeg P)) (bt2_qLe_neg h)

theorem bt3t_qLe_neg_of_nonneg (P : RatV3) (h : qLe qZero P) : qLe (qNeg P) qZero :=
  bt2m_qLe_congr (a := qNeg P) (a' := qNeg P) (b := qNeg qZero) (b' := qZero)
    (bt2_qEq_refl (qNeg P)) bt2_qNeg_zero (bt2_qLe_neg h)

/-- theta >= 0 makes the sine odd terms non-positive. -/
theorem bt3t_sinTerm_odd_nonpos (k : Nat) (theta : RatV3) (hθ : qLe qZero theta) :
    qLe (bt3SinTerm (2 * k + 1) theta) qZero := by
  show qLe (qMul (qMul (bt3AltSign (2 * k + 1)) (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
    (bt3InvFact (2 * (2 * k + 1) + 1))) qZero
  have hAS : qEq (qMul (bt3AltSign (2 * k + 1)) (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
      (qNeg (qMul theta (bt3ThetaSqPow (2 * k + 1) theta))) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_odd k))
      (bt2_qEq_trans (bt2m_qMul_neg_left qOne _)
        (bt2m_qNeg_congr (bt2m_v_one_mul _)))
  have hP : qLe qZero (qMul (qMul theta (bt3ThetaSqPow (2 * k + 1) theta))
      (bt3InvFact (2 * (2 * k + 1) + 1))) :=
    bt2m_qLe_mul_nonneg (bt2m_qLe_mul_nonneg hθ (bt3t_thetaSqPow_nonneg (2 * k + 1) theta))
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k + 1) + 1)))
  have hbase : qLe (qMul (qNeg (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
      (bt3InvFact (2 * (2 * k + 1) + 1))) qZero :=
    bt2_qLe_trans
      (a := qMul (qNeg (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
        (bt3InvFact (2 * (2 * k + 1) + 1)))
      (b := qNeg (qMul (qMul theta (bt3ThetaSqPow (2 * k + 1) theta))
        (bt3InvFact (2 * (2 * k + 1) + 1)))) (c := qZero)
      (bt2m_qLe_of_qEq (bt2m_qMul_neg_left _ _))
      (bt3t_qLe_neg_of_nonneg _ hP)
  exact bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_congr_left hAS)) (bt2_qEq_refl qZero) hbase

/-- theta <= 0 makes the sine odd terms non-negative. -/
theorem bt3t_sinTerm_odd_nonneg (k : Nat) (theta : RatV3) (hθ : qLe theta qZero) :
    qLe qZero (bt3SinTerm (2 * k + 1) theta) := by
  show qLe qZero (qMul (qMul (bt3AltSign (2 * k + 1)) (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
    (bt3InvFact (2 * (2 * k + 1) + 1)))
  have hAS : qEq (qMul (bt3AltSign (2 * k + 1)) (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
      (qNeg (qMul theta (bt3ThetaSqPow (2 * k + 1) theta))) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_odd k))
      (bt2_qEq_trans (bt2m_qMul_neg_left qOne _)
        (bt2m_qNeg_congr (bt2m_v_one_mul _)))
  have hP : qLe (qMul (qMul theta (bt3ThetaSqPow (2 * k + 1) theta))
      (bt3InvFact (2 * (2 * k + 1) + 1))) qZero :=
    bt2m_qMul_nonpos_of_le
      (bt2m_qMul_nonpos_of_le hθ (bt3t_thetaSqPow_nonneg (2 * k + 1) theta))
      (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k + 1) + 1)))
  have hbase : qLe qZero (qMul (qNeg (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
      (bt3InvFact (2 * (2 * k + 1) + 1))) :=
    bt2_qLe_trans
      (a := qZero)
      (b := qNeg (qMul (qMul theta (bt3ThetaSqPow (2 * k + 1) theta))
        (bt3InvFact (2 * (2 * k + 1) + 1))))
      (c := qMul (qNeg (qMul theta (bt3ThetaSqPow (2 * k + 1) theta)))
        (bt3InvFact (2 * (2 * k + 1) + 1)))
      (bt3t_qLe_neg_of_nonpos _ hP)
      (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2m_qMul_neg_left _ _)))
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm (bt2_qMul_congr_left hAS)) hbase


/-- The sine pair (2k, 2k+1) is non-negative where theta >= 0. -/
theorem bt3t_sin_pairA_nonneg (k : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hM : 0 < (2 * (2 * k) + 3) * (2 * (2 * k) + 2))
    (h16 : 16 ≤ (2 * (2 * k) + 3) * (2 * (2 * k) + 2))
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe qZero (qAdd (bt3SinTerm (2 * k) theta) (bt3SinTerm (2 * k + 1) theta)) := by
  have hstep : qEq (bt3SinTerm (2 * k + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k) + 3) * (2 * (2 * k) + 2)) hM))
        (bt3SinTerm (2 * k) theta))) := bt3t_sinTerm_step (2 * k) theta hM
  have h1 : qEq (qAdd (bt3SinTerm (2 * k) theta) (bt3SinTerm (2 * k + 1) theta))
      (qAdd (bt3SinTerm (2 * k) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k) + 3) * (2 * (2 * k) + 2)) hM))
          (bt3SinTerm (2 * k) theta)))) := bt2_qAdd_congr_right hstep
  have h2 : qEq (qAdd (bt3SinTerm (2 * k) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k) + 3) * (2 * (2 * k) + 2)) hM))
          (bt3SinTerm (2 * k) theta))))
      (qMul (qSub qOne (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k) + 3) * (2 * (2 * k) + 2)) hM)))
        (bt3SinTerm (2 * k) theta)) := bt3t_sub_mul_self _ _
  have hbase : qLe qZero (qMul (qSub qOne (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k) + 3) * (2 * (2 * k) + 2)) hM)))
        (bt3SinTerm (2 * k) theta)) :=
    bt2m_qLe_mul_nonneg
      (bt2m_qLe_zero_sub (bt3t_coeff_le_one _ hM h16 theta hth))
      (bt3t_sinTerm_even_nonneg k theta hθ)
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm (bt2_qEq_trans h1 h2)) hbase

/-- The sine pair (2k+1, 2k+2) is non-negative where theta <= 0. -/
theorem bt3t_sin_pairB_nonneg (k : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hM : 0 < (2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2))
    (h16 : 16 ≤ (2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2))
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe qZero (qAdd (bt3SinTerm (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta)) := by
  have hstep : qEq (bt3SinTerm ((2 * k + 1) + 1) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2)) hM))
        (bt3SinTerm (2 * k + 1) theta))) := bt3t_sinTerm_step (2 * k + 1) theta hM
  have h1 : qEq (qAdd (bt3SinTerm (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta))
      (qAdd (bt3SinTerm (2 * k + 1) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2)) hM))
          (bt3SinTerm (2 * k + 1) theta)))) := bt2_qAdd_congr_right hstep
  have h2 : qEq (qAdd (bt3SinTerm (2 * k + 1) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2)) hM))
          (bt3SinTerm (2 * k + 1) theta))))
      (qMul (qSub qOne (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2)) hM)))
        (bt3SinTerm (2 * k + 1) theta)) := bt3t_sub_mul_self _ _
  have hbase : qLe qZero (qMul (qSub qOne (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 2)) hM)))
        (bt3SinTerm (2 * k + 1) theta)) :=
    bt2m_qLe_mul_nonneg
      (bt2m_qLe_zero_sub (bt3t_coeff_le_one _ hM h16 theta hth))
      (bt3t_sinTerm_odd_nonneg k theta hθ)
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm (bt2_qEq_trans h1 h2)) hbase

/-- Brick 4 (sine): sinSum (2n+1) increases on [0, 4]. -/
theorem bt3t_sinSum_odd_up (n : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * n + 1) theta) (sinSum (2 * n + 3) theta) := by
  have hpair : qLe qZero (qAdd (bt3SinTerm (2 * (n + 1)) theta)
      (bt3SinTerm (2 * (n + 1) + 1) theta)) :=
    bt3t_sin_pairA_nonneg (n + 1) theta hθ (bt3t_den42pos n) (bt3t_den42 n) hth
  have hassoc : qEq (sinSum (2 * n + 3) theta)
      (qAdd (sinSum (2 * n + 1) theta)
        (qAdd (bt3SinTerm (2 * (n + 1)) theta) (bt3SinTerm (2 * (n + 1) + 1) theta))) :=
    bt2_qAdd_assoc (sinSum (2 * n + 1) theta) (bt3SinTerm (2 * (n + 1)) theta)
      (bt3SinTerm (2 * (n + 1) + 1) theta)
  exact bt2m_qLe_congr (bt2_qEq_refl (sinSum (2 * n + 1) theta)) (bt2_qEq_symm hassoc)
    (bt2m_qLe_self_add hpair)

/-- Brick 4 (sine): sinSum (2n) increases on [-4, 0). -/
theorem bt3t_sinSum_even_up (n : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * n) theta) (sinSum (2 * n + 2) theta) := by
  have hpair : qLe qZero (qAdd (bt3SinTerm (2 * n + 1) theta)
      (bt3SinTerm (2 * n + 2) theta)) :=
    bt3t_sin_pairB_nonneg n theta hθ (bt3t_den20pos n) (bt3t_den20 n) hth
  have hassoc : qEq (sinSum (2 * n + 2) theta)
      (qAdd (sinSum (2 * n) theta)
        (qAdd (bt3SinTerm (2 * n + 1) theta) (bt3SinTerm (2 * n + 2) theta))) :=
    bt2_qAdd_assoc (sinSum (2 * n) theta) (bt3SinTerm (2 * n + 1) theta)
      (bt3SinTerm (2 * n + 2) theta)
  exact bt2m_qLe_congr (bt2_qEq_refl (sinSum (2 * n) theta)) (bt2_qEq_symm hassoc)
    (bt2m_qLe_self_add hpair)

end Qubiticks