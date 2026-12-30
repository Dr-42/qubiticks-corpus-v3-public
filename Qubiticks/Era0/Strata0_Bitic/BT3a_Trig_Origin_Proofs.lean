import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib


/-!
scratch/t_bounds.lean — quantitative bounds for the share-level sine and cosine, and the
product-free route to T_BT_3_2_origin.  Scratch file: not part of the build.

PART 1  the cubic G(u) = 1 - u/6 + u^2/120 - u^3/5040 on the window u in [0,16].
PART 2  the sine/cosine cut bounds derived from the rational brackets.
-/

namespace Qubiticks

/-! ## 1. Concrete coefficient shares and the cubic G -/

/-- 1/6 -/
def btsqC6 : RatV3 := bt3Ratio 1 6 (by decide)

/-- 1/120 -/
def btsqC120 : RatV3 := bt3Ratio 1 120 (by decide)

/-- 1/5040 -/
def btsqC5040 : RatV3 := bt3Ratio 1 5040 (by decide)

/-- 1/2 -/
def btsqCHalf : RatV3 := bt3Ratio 1 2 (by decide)

/-- 1/24 -/
def btsqC24 : RatV3 := bt3Ratio 1 24 (by decide)

/-- 1/720 -/
def btsqC720 : RatV3 := bt3Ratio 1 720 (by decide)

/-- 13/2520 -/
def btsqC13_2520 : RatV3 := bt3Ratio 13 2520 (by decide)

/-- 13/210 -/
def btsqC13_210 : RatV3 := bt3Ratio 13 210 (by decide)

/-- 11/105 -/
def btsqC11_105 : RatV3 := bt3Ratio 11 105 (by decide)

/-- 2/5, used as the negative bound -2/5 for G. -/
def btsqC2_5 : RatV3 := bt3Ratio 2 5 (by decide)

/-- The window bound 16 and 12 as shares. -/
def btsqSixteen : RatV3 := qOfInt (16 : Int)
def btsqTwelve : RatV3 := qOfInt (12 : Int)

/-- G(u) = 1 - u/6 + u^2/120 - u^3/5040, the cubic of the sine series:
sinSum 3 theta = theta * G(theta * theta). -/
def btsqG (u : RatV3) : RatV3 :=
  qSub (qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC120 (qMul u u)))
    (qMul btsqC5040 (qMul u (qMul u u)))

/-- H(u) = 1 - u/6 + 13u^2/2520, the quadratic lower surrogate of G. -/
def btsqH (u : RatV3) : RatV3 :=
  qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC13_2520 (qMul u u))

/-! ## 2. Small toolkit: dropping a non-negative subtrahend, AC moves -/

/-- Subtracting a non-negative share does not increase the share: a - b <= a. -/
theorem btsq_le_qSub_self {a b : RatV3} (hb : qLe qZero b) : qLe (qSub a b) a :=
  bt2m_qLe_sub_of_add
    (bt2m_qLe_congr (bt2_qEq_refl a) (bt2_qEq_symm (bt2_qAdd_comm b a))
      (bt2m_qLe_self_add hb))

/-- a <= b - c implies a + c <= b. -/
theorem btsq_add_le_of_le_sub {a b c : RatV3} (h : qLe a (qSub b c)) : qLe (qAdd a c) b :=
  bt2m_qLe_congr (bt2_qEq_refl (qAdd a c)) (bt2n_qAdd_qSub_cancel b c)
    (bt2m_qLe_add_right h)

/-- Moving the second factor: a * (b * c) = (a * b) * c. -/
theorem btsq_mul_assoc_r (a b c : RatV3) : qEq (qMul a (qMul b c)) (qMul (qMul a b) c) :=
  bt2_qEq_symm (bt2_qMul_assoc a b c)

/-- Rotating the first two factors: a * (b * c) = b * (a * c). -/
theorem btsq_mul_rot (a b c : RatV3) : qEq (qMul a (qMul b c)) (qMul b (qMul a c)) :=
  bt2_qEq_trans
    (bt2_qEq_symm (a := qMul (qMul a b) c) (b := qMul a (qMul b c)) (bt2_qMul_assoc a b c))
    (bt2_qEq_trans (bt2_qMul_congr_left (a := qMul a b) (a' := qMul b a) (b := c)
        (bt2_qMul_comm a b))
      (bt2_qMul_assoc b a c))

/-- Swapping the two factors of a product. -/
theorem btsq_mul_comm (a b : RatV3) : qEq (qMul a b) (qMul b a) := bt2_qMul_comm a b

/-- A concrete coefficient beats another one, and stays so after multiplying by u >= 0. -/
theorem btsq_coeff_mul {a b u : RatV3} (h : qLe a b) (hu : qLe qZero u) :
    qLe (qMul a u) (qMul b u) := bt2m_qLe_mul_right h hu


/-! ## 2b. Order-and-subtraction toolkit -/

/-- (a + b) - b = a. -/
theorem btsq_sub_add_cancel (a b : RatV3) : qEq (qSub (qAdd a b) b) a :=
  bt2_qEq_trans (bt2_qAdd_assoc a b (qNeg b))
    (bt2_qEq_trans (bt2_qAdd_congr_right (a := a) (b := qAdd b (qNeg b)) (b' := qZero)
      (bt2_qAdd_neg b)) (bt2_qAdd_zero a))

/-- Subtraction is monotone in its first argument. -/
theorem btsq_qLe_sub_left {a b c : RatV3} (h : qLe a b) : qLe (qSub a c) (qSub b c) :=
  bt2m_qLe_add_right (a := a) (b := b) (c := qNeg c) h

/-- a + c <= b implies a <= b - c. -/
theorem btsq_le_sub_of_add_le {a b c : RatV3} (h : qLe (qAdd a c) b) :
    qLe a (qSub b c) :=
  bt2m_qLe_congr (btsq_sub_add_cancel a c) (bt2_qEq_refl (qSub b c))
    (btsq_qLe_sub_left h)

/-- A reorganization: a * (b * c) = (a * c) * b. -/
theorem btsq_mul3 (a b c : RatV3) : qEq (qMul a (qMul b c)) (qMul (qMul a c) b) :=
  bt2_qEq_trans (btsq_mul_rot a b c) (bt2_qMul_comm b (qMul a c))

/-- A monotone bound for a difference: from x <= M and y >= 0, x - y <= M. -/
theorem btsq_qLe_sub_of_qLe_of_nonneg {x M y : RatV3} (hx : qLe x M) (hy : qLe qZero y) :
    qLe (qSub x y) M :=
  bt2_qLe_trans (btsq_le_qSub_self hy) hx

/-! ## 3. Non-negativity of the concrete coefficients -/

theorem btsqC6_nonneg : qLe qZero btsqC6 := by decide
theorem btsqC120_nonneg : qLe qZero btsqC120 := by decide
theorem btsqC5040_nonneg : qLe qZero btsqC5040 := by decide
theorem btsqC13_2520_nonneg : qLe qZero btsqC13_2520 := by decide
theorem btsqCHalf_nonneg : qLe qZero btsqCHalf := by decide

/-! ## 4. The value of G at the two ends of the window -/

theorem btsqG_zero : qEq (btsqG qZero) qOne := by decide

/-- G(16) = 1 - 16/6 + 256/120 - 4096/5040 = -1744/5040, well above -2/5 and above -1. -/
theorem btsqG_sixteen_gt_neg_two_fifths :
    qLt (qNeg btsqC2_5) (btsqG btsqSixteen) := by decide

theorem btsqG_zero_le_one : qLe (btsqG qZero) qOne := bt2m_qLe_of_qEq btsqG_zero

/-- G(4) = 1 - 2/3 + 1/7.5 - ... is positive here; only the sign is checked. -/
theorem btsqG_four_gt_neg_two_fifths : qLt (qNeg btsqC2_5) (btsqG (qOfInt (4 : Int))) := by decide

/-! ## 5. PART 1 — the cubic bounds on the window [0,16] -/

/-- 1/315 = 16/5040 -/
def btsqC315 : RatV3 := bt3Ratio 1 315 (by decide)

theorem btsqC315_nonneg : qLe qZero btsqC315 := by decide

/-- If Z <= 2 then -1 <= 1 - Z. -/
theorem btsq_neg_one_le_one_sub {Z : RatV3} (h : qLe Z qTwo) :
    qLe (qNeg qOne) (qSub qOne Z) :=
  btsq_le_sub_of_add_le
    (bt2_qLe_trans (bt2m_qLe_add_left (c := qNeg qOne) h)
      (bt2m_qLe_of_qEq (by decide : qEq (qAdd (qNeg qOne) qTwo) qOne)))

/-- G u <= 1 on the window: the u^2 term never overtakes u/6 because u <= 16 < 20. -/
theorem btsq_G_le_one (u : RatV3) (h0 : qLe qZero u) (h16 : qLe u btsqSixteen) :
    qLe (btsqG u) qOne := by
  have hu2 : qLe qZero (qMul u u) := bt2m_qLe_mul_nonneg h0 h0
  have hZ : qLe qZero (qMul btsqC5040 (qMul u (qMul u u))) :=
    bt2m_qLe_mul_nonneg btsqC5040_nonneg (bt2m_qLe_mul_nonneg h0 hu2)
  have step1 : qLe (btsqG u)
      (qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC120 (qMul u u))) :=
    btsq_le_qSub_self hZ
  have hu16 : qLe (qMul u u) (qMul u btsqSixteen) := bt2m_qLe_mul_left h16 h0
  have hA : qLe (qMul btsqC120 (qMul u u)) (qMul btsqC120 (qMul u btsqSixteen)) :=
    bt2m_qLe_mul_left hu16 btsqC120_nonneg
  have hac : qEq (qMul btsqC120 (qMul u btsqSixteen)) (qMul (qMul btsqC120 btsqSixteen) u) :=
    btsq_mul3 btsqC120 u btsqSixteen
  have hcoef : qLe (qMul btsqC120 btsqSixteen) btsqC6 := by decide
  have hB : qLe (qMul (qMul btsqC120 btsqSixteen) u) (qMul btsqC6 u) :=
    bt2m_qLe_mul_right hcoef h0
  have hC : qLe (qMul btsqC120 (qMul u u)) (qMul btsqC6 u) :=
    bt2_qLe_trans hA (bt2_qLe_trans (bt2m_qLe_of_qEq hac) hB)
  have step2 : qLe (qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC120 (qMul u u)))
      (qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC6 u)) :=
    bt2m_qLe_add_left hC
  have hz : qEq (qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC6 u)) qOne :=
    bt2n_qAdd_qSub_cancel qOne (qMul btsqC6 u)
  exact bt2_qLe_trans step1 (bt2_qLe_trans step2 (bt2m_qLe_of_qEq hz))

/-- The quadratic surrogate H is below the cubic G: u^3 <= 16 u^2 and
13/2520 + 16/5040 = 1/120 exactly. -/
theorem btsq_H_le_G (u : RatV3) (h0 : qLe qZero u) (h16 : qLe u btsqSixteen) :
    qLe (btsqH u) (btsqG u) := by
  have hu2 : qLe qZero (qMul u u) := bt2m_qLe_mul_nonneg h0 h0
  -- u^3 <= 16 u^2
  have hu3 : qLe (qMul u (qMul u u)) (qMul btsqSixteen (qMul u u)) :=
    bt2m_qLe_mul_right h16 hu2
  have hZ1 : qLe (qMul btsqC5040 (qMul u (qMul u u)))
      (qMul btsqC5040 (qMul btsqSixteen (qMul u u))) :=
    bt2m_qLe_mul_left hu3 btsqC5040_nonneg
  have hac1 : qEq (qMul btsqC5040 (qMul btsqSixteen (qMul u u)))
      (qMul (qMul btsqC5040 btsqSixteen) (qMul u u)) :=
    btsq_mul_assoc_r btsqC5040 btsqSixteen (qMul u u)
  have hcoef1 : qEq (qMul btsqC5040 btsqSixteen) btsqC315 := by decide
  have hac2 : qEq (qMul (qMul btsqC5040 btsqSixteen) (qMul u u))
      (qMul btsqC315 (qMul u u)) :=
    bt2_qMul_congr_left (a := qMul btsqC5040 btsqSixteen) (a' := btsqC315)
      (b := qMul u u) hcoef1
  have hZ2 : qLe (qMul btsqC5040 (qMul u (qMul u u))) (qMul btsqC315 (qMul u u)) :=
    bt2_qLe_trans hZ1 (bt2_qLe_trans (bt2m_qLe_of_qEq hac1) (bt2m_qLe_of_qEq hac2))
  -- 13/2520 + 1/315 = 1/120
  have hsum : qEq (qAdd (qMul btsqC13_2520 (qMul u u)) (qMul btsqC315 (qMul u u)))
      (qMul btsqC120 (qMul u u)) :=
    bt2_qEq_trans
      (bt2_qEq_symm (a := qMul (qAdd btsqC13_2520 btsqC315) (qMul u u))
        (b := qAdd (qMul btsqC13_2520 (qMul u u)) (qMul btsqC315 (qMul u u)))
        (bt2m_qAdd_mul btsqC13_2520 btsqC315 (qMul u u)))
      (bt2_qMul_congr_left (a := qAdd btsqC13_2520 btsqC315) (a' := btsqC120)
        (b := qMul u u) (by decide))
  have hcore : qLe (qAdd (qMul btsqC13_2520 (qMul u u))
      (qMul btsqC5040 (qMul u (qMul u u)))) (qMul btsqC120 (qMul u u)) :=
    bt2_qLe_trans (bt2m_qLe_add_left hZ2)
      (bt2m_qLe_of_qEq hsum)
  have hX : qLe (qMul btsqC13_2520 (qMul u u))
      (qSub (qMul btsqC120 (qMul u u)) (qMul btsqC5040 (qMul u (qMul u u)))) :=
    btsq_le_sub_of_add_le hcore
  have hstep : qLe (qAdd (qSub qOne (qMul btsqC6 u)) (qMul btsqC13_2520 (qMul u u)))
      (qAdd (qSub qOne (qMul btsqC6 u))
        (qSub (qMul btsqC120 (qMul u u)) (qMul btsqC5040 (qMul u (qMul u u))))) :=
    bt2m_qLe_add_left hX
  have hreg : qEq (qAdd (qSub qOne (qMul btsqC6 u))
      (qSub (qMul btsqC120 (qMul u u)) (qMul btsqC5040 (qMul u (qMul u u)))))
      (btsqG u) :=
    bt2n_qAdd_sub_assoc (qSub qOne (qMul btsqC6 u)) (qMul btsqC120 (qMul u u))
      (qMul btsqC5040 (qMul u (qMul u u)))
  exact bt2m_qLe_congr (bt2_qEq_refl (btsqH u)) hreg hstep

theorem btsqC11_105_nonneg : qLe qZero btsqC11_105 := by decide

/-- The dual of qLe, read off the integer comparison. -/
theorem btsq_qLt_of_not_qLe {a b : RatV3} (h : ¬ qLe a b) : qLt b a := Int.not_le.mp h

/-- 1 - (X - Y) = (1 - X) + Y. -/
theorem btsq_one_sub_sub (X Y : RatV3) :
    qEq (qSub qOne (qSub X Y)) (qAdd (qSub qOne X) Y) :=
  bt2_qEq_trans
    (bt2_qAdd_congr_right (a := qOne) (b := qNeg (qSub X Y)) (b' := qAdd (qNeg X) Y)
      (bt2n_qNeg_sub X Y))
    (bt2_qEq_symm (a := qAdd (qAdd qOne (qNeg X)) Y) (b := qAdd qOne (qAdd (qNeg X) Y))
      (bt2_qAdd_assoc qOne (qNeg X) Y))

/-- H u >= -1 on the window.  Case u <= 12: H >= 1 - u/6 >= -1.
Case u >= 12: 13u^2/2520 >= 13*12u/2520 = 13u/210, and 1 - u/6 + 13u/210 = 1 - 11u/105 >= 1 - 176/105 > -1. -/
theorem btsq_H_ge_neg_one (u : RatV3) (h0 : qLe qZero u) (h16 : qLe u btsqSixteen) :
    qLe (qNeg qOne) (btsqH u) := by
  have hu2 : qLe qZero (qMul u u) := bt2m_qLe_mul_nonneg h0 h0
  have hX : qLe qZero (qMul btsqC13_2520 (qMul u u)) :=
    bt2m_qLe_mul_nonneg btsqC13_2520_nonneg hu2
  by_cases h12 : qLe u btsqTwelve
  · have h6 : qLe (qMul btsqC6 u) qTwo :=
      bt2_qLe_trans (bt2m_qLe_mul_left h12 btsqC6_nonneg)
        (bt2m_qLe_of_qEq (by decide : qEq (qMul btsqC6 btsqTwelve) qTwo))
    exact bt2_qLe_trans (btsq_neg_one_le_one_sub h6) (bt2m_qLe_self_add hX)
  · have hge12 : qLe btsqTwelve u := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe h12)
    have hEu : qLe (qMul btsqTwelve u) (qMul u u) := bt2m_qLe_mul_right hge12 h0
    have hX13 : qLe (qMul btsqC13_2520 (qMul btsqTwelve u))
        (qMul btsqC13_2520 (qMul u u)) :=
      bt2m_qLe_mul_left hEu btsqC13_2520_nonneg
    have hac13 : qEq (qMul btsqC13_2520 (qMul btsqTwelve u))
        (qMul (qMul btsqC13_2520 btsqTwelve) u) :=
      btsq_mul_assoc_r btsqC13_2520 btsqTwelve u
    have hcoef13 : qEq (qMul btsqC13_2520 btsqTwelve) btsqC13_210 := by decide
    have h210 : qEq (qMul (qMul btsqC13_2520 btsqTwelve) u) (qMul btsqC13_210 u) :=
      bt2_qMul_congr_left (a := qMul btsqC13_2520 btsqTwelve) (a' := btsqC13_210)
        (b := u) hcoef13
    have hX210 : qLe (qMul btsqC13_210 u) (qMul btsqC13_2520 (qMul u u)) :=
      bt2_qLe_trans
        (bt2m_qLe_of_qEq (a := qMul btsqC13_210 u)
          (b := qMul (qMul btsqC13_2520 btsqTwelve) u)
          (bt2_qEq_symm (a := qMul (qMul btsqC13_2520 btsqTwelve) u)
            (b := qMul btsqC13_210 u) h210))
        (bt2_qLe_trans
          (bt2m_qLe_of_qEq (a := qMul (qMul btsqC13_2520 btsqTwelve) u)
            (b := qMul btsqC13_2520 (qMul btsqTwelve u))
            (bt2_qEq_symm (a := qMul btsqC13_2520 (qMul btsqTwelve u))
              (b := qMul (qMul btsqC13_2520 btsqTwelve) u) hac13))
          hX13)
    have h11 : qLe (qMul btsqC11_105 u) qTwo :=
      bt2_qLe_trans (bt2m_qLe_mul_left h16 btsqC11_105_nonneg)
        (by decide : qLe (qMul btsqC11_105 btsqSixteen) qTwo)
    have hkey : qEq (qSub (qMul btsqC6 u) (qMul btsqC13_210 u)) (qMul btsqC11_105 u) :=
      bt2_qEq_trans (bt2m_v_mul_sub_right btsqC6 btsqC13_210 u)
        (bt2_qMul_congr_left (a := qSub btsqC6 btsqC13_210) (a' := btsqC11_105) (b := u)
          (by decide))
    have hZ : qLe (qSub (qMul btsqC6 u) (qMul btsqC13_210 u)) qTwo :=
      bt2_qLe_trans (bt2m_qLe_of_qEq hkey) h11
    exact bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qEq_refl (qNeg qOne))
        (btsq_one_sub_sub (qMul btsqC6 u) (qMul btsqC13_210 u))
        (btsq_neg_one_le_one_sub hZ))
      (bt2m_qLe_add_left hX210)

/-- G u >= -1 on the window [0,16]. -/
theorem btsq_G_ge_neg_one (u : RatV3) (h0 : qLe qZero u) (h16 : qLe u btsqSixteen) :
    qLe (qNeg qOne) (btsqG u) :=
  bt2_qLe_trans (btsq_H_ge_neg_one u h0 h16) (btsq_H_le_G u h0 h16)

/-! ## 6. PART 2 — from rational brackets to cut-level bounds

The cuts cosRatCut / sinRatCut are the cSup of the lower sets of their truncations, so a
bound on every truncation gives a bound on the cut (and the n = 0 member gives the
converse inclusion).  These bridges are what the tail-bound work (brick 5) feeds into. -/

theorem btsq_cosRatCut_le_of (theta L : RatV3)
    (h : ∀ n, qLe (cosSum (2 * n + 1) theta) L) : cLe (cosRatCut theta) (ofRat L) := by
  intro q hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
  exact bt2_qLt_of_lt_le (a := q) (b := cosSum (2 * n + 1) theta) (c := L) hqc (h n)

theorem btsq_sinRatCut_le_of_pos (theta L : RatV3) (hth : qLe qZero theta)
    (h : ∀ n, qLe (sinSum (2 * n + 1) theta) L) : cLe (sinRatCut theta) (ofRat L) := by
  have hcut : sinRatCut theta
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta)) := by
    show (if qLe qZero theta then
        cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
      else cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta)))
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
    split
    · rfl
    · next hc => exact absurd hth hc
  rw [hcut]
  intro q hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
  exact bt2_qLt_of_lt_le (a := q) (b := sinSum (2 * n + 1) theta) (c := L) hqc (h n)

theorem btsq_sinRatCut_le_of_neg (theta L : RatV3) (hth : ¬ qLe qZero theta)
    (h : ∀ n, qLe (sinSum (2 * n) theta) L) : cLe (sinRatCut theta) (ofRat L) := by
  have hcut : sinRatCut theta
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta)) := by
    show (if qLe qZero theta then
        cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
      else cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta)))
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta))
    split
    · next hc => exact absurd hc hth
    · rfl
  rw [hcut]
  intro q hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
  exact bt2_qLt_of_lt_le (a := q) (b := sinSum (2 * n) theta) (c := L) hqc (h n)

theorem btsq_cosRatCut_ge_of (theta L : RatV3) (h : qLe L (cosSum 1 theta)) :
    cLe (ofRat L) (cosRatCut theta) := by
  intro q hq
  exact ⟨ofRat (cosSum (2 * 0 + 1) theta), ⟨0, rfl⟩, bt2_qLt_of_lt_le hq h⟩

theorem btsq_sinRatCut_ge_of_pos (theta L : RatV3) (hth : qLe qZero theta)
    (h : qLe L (sinSum 1 theta)) : cLe (ofRat L) (sinRatCut theta) := by
  have hcut : sinRatCut theta
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta)) := by
    show (if qLe qZero theta then
        cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
      else cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta)))
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
    split
    · rfl
    · next hc => exact absurd hth hc
  rw [hcut]
  intro q hq
  exact ⟨ofRat (sinSum (2 * 0 + 1) theta), ⟨0, rfl⟩, bt2_qLt_of_lt_le hq h⟩

theorem btsq_sinRatCut_ge_of_neg (theta L : RatV3) (hth : ¬ qLe qZero theta)
    (h : qLe L (sinSum 0 theta)) : cLe (ofRat L) (sinRatCut theta) := by
  have hcut : sinRatCut theta
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta)) := by
    show (if qLe qZero theta then
        cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
      else cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta)))
      = cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta))
    split
    · next hc => exact absurd hc hth
    · rfl
  rw [hcut]
  intro q hq
  exact ⟨ofRat (sinSum (2 * 0) theta), ⟨0, rfl⟩, bt2_qLt_of_lt_le hq h⟩

/-! ### Exact evaluations of the low truncations -/

/-- sinSum 0 theta = theta. -/
theorem btsq_sinSum_zero (theta : RatV3) : qEq (sinSum 0 theta) theta :=
  bt2_qEq_trans
    (bt2_qMul_congr_left (a := qMul qOne (qMul theta qOne)) (a' := qMul theta qOne)
      (b := qOne) (bt2m_v_one_mul (qMul theta qOne)))
    (bt2_qEq_trans (bt2_qMul_one (qMul theta qOne)) (bt2_qMul_one theta))

/-- cosSum 0 theta = 1. -/
theorem btsq_cosSum_zero (theta : RatV3) : qEq (cosSum 0 theta) qOne := by
  show (cosSum 0 theta).num * (qOne.den : Int) = qOne.num * ((cosSum 0 theta).den : Int)
  rfl

/-- cosSum 1 theta = 1 - theta^2/2. -/
theorem btsq_cosSum_one (theta : RatV3) :
    qEq (cosSum 1 theta) (qSub qOne (qMul (qMul theta theta) btsqCHalf)) := by
  have hth : qEq (bt3ThetaSqPow 1 theta) (qMul theta theta) := bt2m_v_one_mul (qMul theta theta)
  have hterm : qEq (bt3CosTerm 1 theta) (qNeg (qMul (qMul theta theta) btsqCHalf)) :=
    bt2_qEq_trans
      (bt2_qMul_congr_left (a := qMul (bt3AltSign 1) (bt3ThetaSqPow 1 theta))
        (a' := qMul (qNeg qOne) (qMul theta theta)) (b := bt3InvFact 2)
        (bt2_qMul_congr_right (a := bt3AltSign 1) (b := bt3ThetaSqPow 1 theta)
          (b' := qMul theta theta) hth))
      (bt2_qEq_trans
        (bt2_qMul_congr_left (a := qMul (qNeg qOne) (qMul theta theta))
          (a' := qNeg (qMul theta theta)) (b := btsqCHalf)
          (bt2_qEq_trans (bt2m_qMul_neg_left qOne (qMul theta theta))
            (bt2m_qNeg_congr (bt2m_v_one_mul (qMul theta theta)))))
        (bt2m_qMul_neg_left (qMul theta theta) btsqCHalf))
  exact bt2_qEq_trans
    (bt2_qAdd_congr_left (a := cosSum 0 theta) (a' := qOne) (b := bt3CosTerm 1 theta)
      (btsq_cosSum_zero theta))
    (bt2_qAdd_congr_right (a := qOne) hterm)

/-- The low cosine bracket, unconditional: cosSum 1 theta <= 1 on the window. -/
theorem btsq_cosSum_one_le_one (theta : RatV3) (_h16 : qLe (qMul theta theta) btsqSixteen) :
    qLe (cosSum 1 theta) qOne := by
  have h2 : qLe qZero (qMul theta theta) := bt3t_self_mul_nonneg theta
  have hpos : qLe qZero (qMul (qMul theta theta) btsqCHalf) :=
    bt2m_qLe_mul_nonneg h2 btsqCHalf_nonneg
  exact bt2m_qLe_congr (a := qSub qOne (qMul (qMul theta theta) btsqCHalf))
    (a' := cosSum 1 theta) (b := qOne) (b' := qOne)
    (bt2_qEq_symm (a := cosSum 1 theta) (b := qSub qOne (qMul (qMul theta theta) btsqCHalf))
      (btsq_cosSum_one theta))
    (bt2_qEq_refl qOne) (btsq_le_qSub_self hpos)

/-! ## 7. PART 3 — the two `⊆` inclusions of T_BT_3_2_origin, modulo the rational brackets

`zero = ofRat qZero`, so a witness `a` of the extension window satisfies `a < 0` and an upper
witness `b` satisfies `0 <= b`.  That is all the sign information the two inclusions need; the
remaining input is the cut-level rational bracket, taken here as an explicit hypothesis. -/

/-- cosCut zero is contained in ofRat 1, given that the rational cosine of a negative argument
is at most 1. -/
theorem btsq_origin_cos_le
    (hcos : ∀ a : RatV3, qLt a qZero → cLe (cosRatCut a) (ofRat qOne)) :
    ∀ q, (cosCut zero).L q → qLt q qOne := by
  intro q hq
  obtain ⟨a, b, _ha4, _hb4, ha, hb, hcq⟩ := hq
  have hb0 : qLe qZero b := bt2_qLe_of_upper qZero b hb
  have h1 : qLt (qAdd q (qSub b a)) qOne := hcos a ha _ hcq
  have h2 : qLt q (qSub qOne (qSub b a)) :=
    (bt2_qLt_sub_right_iff (a := q) (b := qOne) (c := qSub b a)).mpr h1
  have hinner : qLe (qNeg a) (qSub b a) :=
    bt2n_qLe_add_nonneg_left b (qNeg a) hb0
  have h3 : qLe (qSub qOne (qSub b a)) (qSub qOne (qNeg a)) :=
    bt2n_qLe_sub_of_le qOne (qNeg a) (qSub b a) hinner
  have h4 : qLt (qSub qOne (qNeg a)) qOne := z_sub_lt_self (bt2_qNeg_lt_zero ha)
  exact bt2n_qLt_of_qLt_of_qLe q (qSub qOne (qSub b a)) qOne h2
    (bt2_qLe_trans h3 (bt2m_qLe_of_lt h4))

/-- sinCut zero is contained in zero = ofRat 0, given that the rational sine of a negative
argument is at most the absolute value of that argument. -/
theorem btsq_origin_sin_le
    (hsin : ∀ a : RatV3, qLt a qZero → cLe (sinRatCut a) (ofRat (qNeg a))) :
    ∀ q, (sinCut zero).L q → qLt q qZero := by
  intro q hq
  obtain ⟨a, b, _ha4, _hb4, ha, hb, hcq⟩ := hq
  have hb0 : qLe qZero b := bt2_qLe_of_upper qZero b hb
  have h1 : qLt (qAdd q (qSub b a)) (qNeg a) := hsin a ha _ hcq
  have h2 : qLt q (qSub (qNeg a) (qSub b a)) :=
    (bt2_qLt_sub_right_iff (a := q) (b := qNeg a) (c := qSub b a)).mpr h1
  -- -a - (b - a) = -b
  have e1 : qEq (qSub (qNeg a) (qSub b a)) (qNeg (qSub (qSub b a) (qNeg a))) :=
    bt2_qSub_neg (qSub b a) (qNeg a)
  have e2 : qEq (qSub (qSub b a) (qNeg a)) (qAdd (qSub b a) a) :=
    bt2_qAdd_congr_right (a := qSub b a) (b := qNeg (qNeg a)) (b' := a) (bt2_qNeg_neg a)
  have e3 : qEq (qAdd (qSub b a) a) b := bt2n_qAdd_qSub_cancel b a
  have hkey : qEq (qSub (qNeg a) (qSub b a)) (qNeg b) :=
    bt2_qEq_trans e1 (bt2_qEq_trans (bt2m_qNeg_congr e2) (bt2m_qNeg_congr e3))
  have h3 : qLe (qSub (qNeg a) (qSub b a)) qZero :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hkey) (bt2m_qLe_neg hb0)
  exact bt2n_qLt_of_qLt_of_qLe q (qSub (qNeg a) (qSub b a)) qZero h2 h3
/-! ### sinCut zero contains everything below zero -/

/-- The core inequality: `2s < -q` implies `q + s < -s`. -/
theorem btsq_core_of (q s : RatV3) (h2s : qLt (qAdd s s) (qNeg q)) :
    qLt (qAdd q s) (qNeg s) := by
  have hA : qLt (qAdd q (qAdd s s)) (qAdd q (qNeg q)) := bt2_qLt_add_left h2s
  have hB : qLt (qAdd q (qAdd s s)) qZero :=
    (bt2_qLt_congr_right (a := qAdd q (qAdd s s)) (b := qAdd q (qNeg q)) (c := qZero)
      (bt2_qAdd_neg q)).mp hA
  have hC : qLt (qAdd (qAdd q s) s) qZero :=
    (bt2_qLt_congr_left (a := qAdd q (qAdd s s)) (b := qAdd (qAdd q s) s) (c := qZero)
      (bt2_qEq_symm (a := qAdd (qAdd q s) s) (b := qAdd q (qAdd s s))
        (bt2_qAdd_assoc q s s))).mp hB
  have hz' : qEq qZero (qAdd (qNeg s) s) :=
    bt2_qEq_symm (a := qAdd (qNeg s) s) (b := qZero)
      (bt2_qEq_trans (bt2_qAdd_comm (qNeg s) s) (bt2_qAdd_neg s))
  have hD : qLt (qAdd (qAdd q s) s) (qAdd (qNeg s) s) :=
    (bt2_qLt_congr_right (a := qAdd (qAdd q s) s) (b := qZero)
      (c := qAdd (qNeg s) s) hz').mp hC
  exact y_qLt_of_add_lt_add hD

/-- The sine window membership: a positive `s <= 4` with `q + s < -s` puts `q` into sinCut zero. -/
theorem btsq_sinCut_zero_mem (q s : RatV3) (hs : qLt qZero s)
    (hs4 : qLe s (qOfInt (4 : Int))) (hcore : qLt (qAdd q s) (qNeg s)) :
    (sinCut zero).L q := by
  have hmin4 : qLe (bt3Ratio (-4) 1 (by decide)) (qNeg s) :=
    bt2m_qLe_congr (a := qNeg (qOfInt (4 : Int)))
      (b := qNeg s) (a' := bt3Ratio (-4) 1 (by decide)) (b' := qNeg s)
      (bt2_qEq_symm (a := bt3Ratio (-4) 1 (by decide)) (b := qNeg (qOfInt (4 : Int)))
        (by decide))
      (bt2_qEq_refl (qNeg s)) (bt2m_qLe_neg hs4)
  have hb4 : qLe qZero (bt3Ratio 4 1 (by decide)) := by decide
  have hconv : qEq (qSub qZero (qNeg s)) s :=
    bt2_qEq_trans
      (bt2_qAdd_congr_right (a := qZero) (b := qNeg (qNeg s)) (b' := s) (bt2_qNeg_neg s))
      (bt2_qEq_symm (a := s) (b := qAdd qZero s) (bt2n_zero_add s))
  have hR : qEq (qAdd q s) (qAdd q (qSub qZero (qNeg s))) :=
    bt2_qEq_symm (a := qAdd q (qSub qZero (qNeg s))) (b := qAdd q s)
      (bt2_qAdd_congr_right (a := q) (b := qSub qZero (qNeg s)) (b' := s) hconv)
  have hnegs : qLt (qNeg s) qZero :=
    (bt2_qLt_congr_right (a := qNeg s) (b := qNeg qZero) (c := qZero)
      (bt2_qNeg_zero)).mp (bt2_qNeg_lt_neg hs)
  have hneg : ¬ qLe qZero (qNeg s) := fun hle => bt2m_not_qLt_of_qLe hle hnegs
  have heval : qEq (sinSum 0 (qNeg s)) (qNeg s) := btsq_sinSum_zero (qNeg s)
  have hbound : qLe (qNeg s) (sinSum 0 (qNeg s)) :=
    bt2m_qLe_of_qEq (bt2_qEq_symm (a := sinSum 0 (qNeg s)) (b := qNeg s) heval)
  have hP : qLt (qAdd q (qSub qZero (qNeg s))) (qNeg s) :=
    (bt2_qLt_congr_left (a := qAdd q s) (b := qAdd q (qSub qZero (qNeg s)))
      (c := qNeg s) hR).mp hcore
  exact ⟨qNeg s, qZero, hmin4, hb4, hnegs, (fun _ h => h),
    btsq_sinRatCut_ge_of_neg (qNeg s) (qNeg s) hneg hbound
      (qAdd q (qSub qZero (qNeg s))) hP⟩

/-- A quarter of a share bounded by 16 is at most 4. -/
theorem btsq_quart_le_four (d : RatV3) (h : qLe d btsqSixteen) :
    qLe (bt2n_qQuart d) (qOfInt (4 : Int)) := by
  have h' : d.num * ((1 : Nat) : Int) ≤ (16 : Int) * ((d.den : Nat) : Int) := h
  show d.num * ((1 : Nat) : Int) ≤ (4 : Int) * (((4 * d.den : Nat)) : Int)
  rw [Int.natCast_mul]
  omega

/-- sinCut zero contains everything below zero. -/
theorem btsq_origin_sin_ge : ∀ q, qLt q qZero → (sinCut zero).L q := by
  intro q hq
  have hd : qLt qZero (qNeg q) := bt2_qNeg_lt_zero hq
  by_cases hcase : qLe (qNeg q) btsqSixteen
  · have hs : qLt qZero (bt2n_qQuart (qNeg q)) := bt2n_qQuart_pos (qNeg q) hd
    have hs4 : qLe (bt2n_qQuart (qNeg q)) (qOfInt (4 : Int)) :=
      btsq_quart_le_four (qNeg q) hcase
    exact btsq_sinCut_zero_mem q (bt2n_qQuart (qNeg q)) hs hs4
      (btsq_core_of q (bt2n_qQuart (qNeg q)) (bt2n_qQuart_double_lt (qNeg q) hd))
  · have hgt : qLt btsqSixteen (qNeg q) := btsq_qLt_of_not_qLe hcase
    have h2 : qLt qTwo (qNeg q) :=
      bt2_qLt_trans (by decide : qLt qTwo btsqSixteen) hgt
    have h2s : qLt (qAdd qOne qOne) (qNeg q) :=
      (bt2_qLt_congr_left (a := qAdd qOne qOne) (b := qTwo) (c := qNeg q)
        (by decide : qEq (qAdd qOne qOne) qTwo)).mpr h2
    exact btsq_sinCut_zero_mem q qOne (by decide) (by decide) (btsq_core_of q qOne h2s)

/-! ### cosCut zero contains ofRat 1 -/

/-- 3/4, 3/8, 11/8, 11/16, 3/2 — the coefficients of the cosine superset estimate. -/
def btsqC3_4 : RatV3 := bt3Ratio 3 4 (by decide)
def btsqC3_8 : RatV3 := bt3Ratio 3 8 (by decide)
def btsqC11_8 : RatV3 := bt3Ratio 11 8 (by decide)
def btsqC11_16 : RatV3 := bt3Ratio 11 16 (by decide)
def btsqC3_2 : RatV3 := bt3Ratio 3 2 (by decide)

theorem btsqC3_4_nonneg : qLe qZero btsqC3_4 := by decide
theorem btsqC11_16_lt_one : qLt btsqC11_16 qOne := by decide

/-! ### The cos core estimate -/

/-- `s + s^2/2 < d` when `s = d/2` and `s <= 3/4`:  s + s^2/2 <= (7/8) d < d. -/
theorem btsq_cos_core (d s : RatV3) (hd : qLt qZero d) (hs : qLe qZero s)
    (hds : qEq s (qMul qHalf d)) (h34 : qLe s btsqC3_4) :
    qLt (qAdd s (qMul (qMul s s) btsqCHalf)) d := by
  have hsq : qLe (qMul s s) (qMul s btsqC3_4) := bt2m_qLe_mul_left h34 hs
  have hs2 : qLe (qMul (qMul s s) btsqCHalf) (qMul (qMul s btsqC3_4) btsqCHalf) :=
    bt2m_qLe_mul_right hsq btsqCHalf_nonneg
  have hcoef : qEq (qMul (qMul s btsqC3_4) btsqCHalf) (qMul s btsqC3_8) :=
    bt2_qEq_trans (bt2_qMul_assoc s btsqC3_4 btsqCHalf)
      (bt2_qMul_congr_right (a := s) (b := qMul btsqC3_4 btsqCHalf) (b' := btsqC3_8)
        (by decide))
  have hsum : qLe (qAdd s (qMul (qMul s s) btsqCHalf)) (qAdd s (qMul s btsqC3_8)) :=
    bt2m_qLe_add_left (bt2_qLe_trans hs2 (bt2m_qLe_of_qEq hcoef))
  have hfac : qEq (qAdd s (qMul s btsqC3_8)) (qMul s btsqC11_8) :=
    bt2_qEq_trans
      (bt2_qAdd_congr_left (a := s) (a' := qMul s qOne) (b := qMul s btsqC3_8)
        (bt2_qEq_symm (a := qMul s qOne) (b := s) (bt2_qMul_one s)))
      (bt2_qEq_trans
        (bt2_qEq_symm (a := qMul s (qAdd qOne btsqC3_8))
          (b := qAdd (qMul s qOne) (qMul s btsqC3_8)) (bt2_qMul_distrib s qOne btsqC3_8))
        (bt2_qMul_congr_right (a := s) (b := qAdd qOne btsqC3_8) (b' := btsqC11_8)
          (by decide)))
  have e1 : qEq (qMul s btsqC11_8) (qMul (qMul qHalf d) btsqC11_8) :=
    bt2_qMul_congr_left (a := s) (a' := qMul qHalf d) (b := btsqC11_8) hds
  have e2 : qEq (qMul (qMul qHalf d) btsqC11_8) (qMul qHalf (qMul d btsqC11_8)) :=
    bt2_qMul_assoc qHalf d btsqC11_8
  have e3 : qEq (qMul qHalf (qMul d btsqC11_8)) (qMul qHalf (qMul btsqC11_8 d)) :=
    bt2_qMul_congr_right (a := qHalf) (b := qMul d btsqC11_8) (b' := qMul btsqC11_8 d)
      (bt2_qMul_comm d btsqC11_8)
  have e4 : qEq (qMul qHalf (qMul btsqC11_8 d)) (qMul (qMul qHalf btsqC11_8) d) :=
    bt2_qEq_symm (a := qMul (qMul qHalf btsqC11_8) d) (b := qMul qHalf (qMul btsqC11_8 d))
      (bt2_qMul_assoc qHalf btsqC11_8 d)
  have e5 : qEq (qMul (qMul qHalf btsqC11_8) d) (qMul btsqC11_16 d) :=
    bt2_qMul_congr_left (a := qMul qHalf btsqC11_8) (a' := btsqC11_16) (b := d)
      (by decide)
  have e6 : qEq (qMul btsqC11_16 d) (qMul d btsqC11_16) := bt2_qMul_comm btsqC11_16 d
  have hsd : qEq (qMul s btsqC11_8) (qMul d btsqC11_16) :=
    bt2_qEq_trans e1 (bt2_qEq_trans e2 (bt2_qEq_trans e3
      (bt2_qEq_trans e4 (bt2_qEq_trans e5 e6))))
  have hsmall : qLt (qMul btsqC11_16 d) d :=
    bt2n_qMul_lt_self_right btsqC11_16 d btsqC11_16_lt_one hd
  have hlt : qLt (qMul d btsqC11_16) d :=
    (bt2_qLt_congr_left (a := qMul btsqC11_16 d) (b := qMul d btsqC11_16) (c := d)
      (bt2_qMul_comm btsqC11_16 d)).mp hsmall
  exact bt2m_qLt_of_le_lt (bt2_qLe_trans hsum (bt2m_qLe_of_qEq hfac))
    (bt2m_qLt_of_le_lt (bt2m_qLe_of_qEq hsd) hlt)

/-- The cosine window membership: a positive `s <= 4` with `q + s < cos_s(-s)` puts `q` into
cosCut zero. -/
theorem btsq_cosCut_zero_mem (q s : RatV3) (hs : qLt qZero s)
    (hs4 : qLe s (qOfInt (4 : Int)))
    (hcore : qLt (qAdd q s) (cosSum 1 (qNeg s))) : (cosCut zero).L q := by
  have hmin4 : qLe (bt3Ratio (-4) 1 (by decide)) (qNeg s) :=
    bt2m_qLe_congr (a := qNeg (qOfInt (4 : Int)))
      (b := qNeg s) (a' := bt3Ratio (-4) 1 (by decide)) (b' := qNeg s)
      (bt2_qEq_symm (a := bt3Ratio (-4) 1 (by decide)) (b := qNeg (qOfInt (4 : Int)))
        (by decide))
      (bt2_qEq_refl (qNeg s)) (bt2m_qLe_neg hs4)
  have hb4 : qLe qZero (bt3Ratio 4 1 (by decide)) := by decide
  have hconv : qEq (qSub qZero (qNeg s)) s :=
    bt2_qEq_trans
      (bt2_qAdd_congr_right (a := qZero) (b := qNeg (qNeg s)) (b' := s) (bt2_qNeg_neg s))
      (bt2_qEq_symm (a := s) (b := qAdd qZero s) (bt2n_zero_add s))
  have hR : qEq (qAdd q s) (qAdd q (qSub qZero (qNeg s))) :=
    bt2_qEq_symm (a := qAdd q (qSub qZero (qNeg s))) (b := qAdd q s)
      (bt2_qAdd_congr_right (a := q) (b := qSub qZero (qNeg s)) (b' := s) hconv)
  have hnegs : qLt (qNeg s) qZero :=
    (bt2_qLt_congr_right (a := qNeg s) (b := qNeg qZero) (c := qZero)
      (bt2_qNeg_zero)).mp (bt2_qNeg_lt_neg hs)
  have hP : qLt (qAdd q (qSub qZero (qNeg s))) (cosSum 1 (qNeg s)) :=
    (bt2_qLt_congr_left (a := qAdd q s) (b := qAdd q (qSub qZero (qNeg s)))
      (c := cosSum 1 (qNeg s)) hR).mp hcore
  exact ⟨qNeg s, qZero, hmin4, hb4, hnegs, (fun _ h => h),
    btsq_cosRatCut_ge_of (qNeg s) (cosSum 1 (qNeg s)) (bt2m_qLe_of_qEq (bt2_qEq_refl _))
      (qAdd q (qSub qZero (qNeg s))) hP⟩

/-- Rewrites the shape `1 - s^2/2` into the low cosine truncation at `-s`. -/
theorem btsq_cos_core_conv (q s : RatV3)
    (h : qLt (qAdd q s) (qSub qOne (qMul (qMul s s) btsqCHalf))) :
    qLt (qAdd q s) (cosSum 1 (qNeg s)) := by
  have hsq : qEq (qMul (qMul s s) btsqCHalf) (qMul (qMul (qNeg s) (qNeg s)) btsqCHalf) :=
    bt2_qMul_congr_left (a := qMul s s) (a' := qMul (qNeg s) (qNeg s)) (b := btsqCHalf)
      (bt2_qEq_symm (a := qMul (qNeg s) (qNeg s)) (b := qMul s s) (bt2m_qMul_neg_neg s s))
  have r1 : qEq (qSub qOne (qMul (qMul s s) btsqCHalf))
      (qSub qOne (qMul (qMul (qNeg s) (qNeg s)) btsqCHalf)) :=
    bt2_qAdd_congr_right (a := qOne) (b := qNeg (qMul (qMul s s) btsqCHalf))
      (b' := qNeg (qMul (qMul (qNeg s) (qNeg s)) btsqCHalf)) (bt2m_qNeg_congr hsq)
  have r2 : qEq (qSub qOne (qMul (qMul (qNeg s) (qNeg s)) btsqCHalf)) (cosSum 1 (qNeg s)) :=
    bt2_qEq_symm (a := cosSum 1 (qNeg s))
      (b := qSub qOne (qMul (qMul (qNeg s) (qNeg s)) btsqCHalf)) (btsq_cosSum_one (qNeg s))
  exact (bt2_qLt_congr_right (a := qAdd q s) (b := qSub qOne (qMul (qMul s s) btsqCHalf))
    (c := cosSum 1 (qNeg s)) (bt2_qEq_trans r1 r2)).mp h

/-- The low truncation `1 - s^2/2` dominates `q + s` when `2s < 1 - q` and `s = (1-q)/2`. -/
theorem btsq_cos_core_d (q s d : RatV3) (hd : qLt qZero d) (hs : qLe qZero s)
    (hds : qEq s (qMul qHalf d)) (h34 : qLe s btsqC3_4) (hqd : qEq (qAdd q d) qOne) :
    qLt (qAdd q s) (qSub qOne (qMul (qMul s s) btsqCHalf)) := by
  have hcore0 : qLt (qAdd s (qMul (qMul s s) btsqCHalf)) d :=
    btsq_cos_core d s hd hs hds h34
  have step1 : qLt (qAdd q (qAdd s (qMul (qMul s s) btsqCHalf))) (qAdd q d) :=
    bt2_qLt_add_left hcore0
  have step2 : qLt (qAdd (qAdd q s) (qMul (qMul s s) btsqCHalf)) (qAdd q d) :=
    (bt2_qLt_congr_left (a := qAdd q (qAdd s (qMul (qMul s s) btsqCHalf)))
      (b := qAdd (qAdd q s) (qMul (qMul s s) btsqCHalf)) (c := qAdd q d)
      (bt2_qEq_symm (a := qAdd (qAdd q s) (qMul (qMul s s) btsqCHalf))
        (b := qAdd q (qAdd s (qMul (qMul s s) btsqCHalf)))
        (bt2_qAdd_assoc q s (qMul (qMul s s) btsqCHalf)))).mp step1
  have step3 : qLt (qAdd (qAdd q s) (qMul (qMul s s) btsqCHalf)) qOne :=
    (bt2_qLt_congr_right (a := qAdd (qAdd q s) (qMul (qMul s s) btsqCHalf))
      (b := qAdd q d) (c := qOne) hqd).mp step2
  exact (bt2_qLt_sub_right_iff (a := qAdd q s) (b := qOne)
    (c := qMul (qMul s s) btsqCHalf)).mpr step3

/-- cosCut zero contains ofRat 1. -/
theorem btsq_origin_cos_ge : ∀ q, qLt q qOne → (cosCut zero).L q := by
  intro q hq
  by_cases hcase : qLt q (qNeg qHalf)
  · -- q < -1/2: the witness is s = 1
    have h1 : qLt (qAdd q qOne) btsqCHalf :=
      (bt2_qLt_congr_right (a := qAdd q qOne) (b := qAdd (qNeg qHalf) qOne) (c := btsqCHalf)
        (by decide : qEq (qAdd (qNeg qHalf) qOne) btsqCHalf)).mp (bt2_qLt_add_right hcase)
    have h2 : qEq btsqCHalf (qSub qOne (qMul (qMul qOne qOne) btsqCHalf)) := by decide
    have h3 : qLt (qAdd q qOne) (qSub qOne (qMul (qMul qOne qOne) btsqCHalf)) :=
      (bt2_qLt_congr_right (a := qAdd q qOne) (b := btsqCHalf)
        (c := qSub qOne (qMul (qMul qOne qOne) btsqCHalf)) h2).mp h1
    exact btsq_cosCut_zero_mem q qOne (by decide) (by decide) (btsq_cos_core_conv q qOne h3)
  · -- q >= -1/2: the witness is s = (1-q)/2
    have hd : qLt qZero (qSub qOne q) := bt2_qSub_pos hq
    have hs : qLt qZero (qMul qHalf (qSub qOne q)) :=
      (bt2_qLt_zero_half (qSub qOne q)).mpr hd
    have hge : qLe (qNeg qHalf) q := bt2n_qLe_of_not_qLt q (qNeg qHalf) hcase
    have h1 : qLe (qSub qOne q) (qSub qOne (qNeg qHalf)) :=
      bt2n_qLe_sub_of_le qOne (qNeg qHalf) q hge
    have hdle : qLe (qSub qOne q) btsqC3_2 :=
      bt2_qLe_trans h1 (bt2m_qLe_of_qEq (by decide : qEq (qSub qOne (qNeg qHalf)) btsqC3_2))
    have h34 : qLe (qMul qHalf (qSub qOne q)) btsqC3_4 :=
      bt2_qLe_trans (bt2m_qLe_mul_left hdle btsqCHalf_nonneg)
        (bt2m_qLe_of_qEq (by decide : qEq (qMul qHalf btsqC3_2) btsqC3_4))
    have hs4 : qLe (qMul qHalf (qSub qOne q)) (qOfInt (4 : Int)) :=
      bt2_qLe_trans h34 (by decide : qLe btsqC3_4 (qOfInt (4 : Int)))
    exact btsq_cosCut_zero_mem q (qMul qHalf (qSub qOne q)) hs hs4
      (btsq_cos_core_conv q (qMul qHalf (qSub qOne q))
        (btsq_cos_core_d q (qMul qHalf (qSub qOne q)) (qSub qOne q) hd
          (bt2m_qLe_of_lt hs) (bt2_qEq_refl (qMul qHalf (qSub qOne q))) h34
          (bt2_qAdd_sub_self q qOne)))

/-! ### The assembly: T_BT_3_2_origin modulo the two rational brackets -/

/-- `T_BT_3_2_origin` from the two cut-level brackets. -/
theorem btsq_origin_cEq
    (hcos : ∀ a : RatV3, qLt a qZero → cLe (cosRatCut a) (ofRat qOne))
    (hsin : ∀ a : RatV3, qLt a qZero → cLe (sinRatCut a) (ofRat (qNeg a))) :
    cpxEq (expI zero) cpxOne := by
  have hre : cEq (cosCut zero) (ofRat qOne) :=
    fun q => ⟨btsq_origin_cos_le hcos q, btsq_origin_cos_ge q⟩
  have him : cEq (sinCut zero) zero :=
    fun q => ⟨btsq_origin_sin_le hsin q, btsq_origin_sin_ge q⟩
  show cEq (cosCut zero) (ofRat qOne) ∧ cEq (sinCut zero) zero
  exact ⟨hre, him⟩

/-- `T_BT_3_2_origin` from the two truncation-level brackets, i.e. from exactly what the
brick-5 tail estimate delivers. -/
theorem btsq_origin_of_brackets
    (hcos : ∀ a : RatV3, qLt a qZero → ∀ n, qLe (cosSum (2 * n + 1) a) qOne)
    (hsin : ∀ a : RatV3, qLt a qZero → ∀ n, qLe (sinSum (2 * n) a) (qNeg a)) :
    cpxEq (expI zero) cpxOne :=
  btsq_origin_cEq
    (fun a ha => btsq_cosRatCut_le_of a qOne (hcos a ha))
    (fun a ha =>
      btsq_sinRatCut_le_of_neg a (qNeg a)
        (fun hle => bt2m_not_qLt_of_qLe hle ha) (hsin a ha))

/-- The statement of the spec, obtained from the two brackets. -/
example (hcos : ∀ a : RatV3, qLt a qZero → cLe (cosRatCut a) (ofRat qOne))
    (hsin : ∀ a : RatV3, qLt a qZero → cLe (sinRatCut a) (ofRat (qNeg a))) :
    T_BT_3_2_origin_stmt :=
  btsq_origin_cEq hcos hsin







/-! ---------------------------------------------------------------------------
## MY PART: the two origin brackets, with the window bound carried explicitly
--------------------------------------------------------------------------- -/

/-- From -4 <= a < 0 the window bound a * a <= 16 follows: with u = -a we get
0 <= u <= 4, hence u * u <= u * 4 <= 4 * 4 = 16. -/
theorem btsq_window_of_bracket (a : RatV3)
    (h4 : qLe (bt3Ratio (-4) 1 (by decide)) a) (ha : qLt a qZero) :
    qLe (qMul a a) (qOfInt (16 : Int)) := by
  have hu0 : qLe qZero (qNeg a) := bt2_qLe_of_lt (bt2_qNeg_lt_zero ha)
  have h4' : qLe (qNeg a) (qNeg (bt3Ratio (-4) 1 (by decide))) := bt2m_qLe_neg h4
  have e4 : qEq (qNeg (bt3Ratio (-4) 1 (by decide))) (qOfInt (4 : Int)) := by decide
  have hu4 : qLe (qNeg a) (qOfInt (4 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_refl (qNeg a)) e4 h4'
  have h1 : qLe (qMul (qNeg a) (qNeg a)) (qMul (qNeg a) (qOfInt (4 : Int))) :=
    bt2m_qLe_mul_left hu4 hu0
  have h2 : qLe (qMul (qNeg a) (qOfInt (4 : Int)))
      (qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) :=
    bt2m_qLe_mul_right hu4 (by decide : qLe qZero (qOfInt (4 : Int)))
  have h3 : qEq (qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) (qOfInt (16 : Int)) :=
    bt2_qEq_symm (bt2n_ofInt_mul 4 4)
  have hsq : qEq (qMul (qNeg a) (qNeg a)) (qMul a a) := bt2m_qMul_neg_neg a a
  exact bt2m_qLe_congr hsq (bt2_qEq_refl (qOfInt (16 : Int)))
    (bt2_qLe_trans h1 (bt2_qLe_trans h2 (bt2m_qLe_of_qEq h3)))

/-! ### Sine: the odd symmetry of the series -/

theorem btsq_thetaSqPow_neg (j : Nat) (t : RatV3) :
    qEq (bt3ThetaSqPow j (qNeg t)) (bt3ThetaSqPow j t) := by
  induction j with
  | zero => exact bt2_qEq_refl (bt3ThetaSqPow 0 t)
  | succ k ih =>
    exact bt2_qEq_trans
      (bt2_qMul_congr_left (a := bt3ThetaSqPow k (qNeg t)) (a' := bt3ThetaSqPow k t)
        (b := qMul (qNeg t) (qNeg t)) ih)
      (bt2_qMul_congr_right (a := bt3ThetaSqPow k t) (b := qMul (qNeg t) (qNeg t))
        (b' := qMul t t) (bt2m_qMul_neg_neg t t))

theorem btsq_sinTerm_neg (j : Nat) (t : RatV3) :
    qEq (bt3SinTerm j (qNeg t)) (qNeg (bt3SinTerm j t)) := by
  have hpow : qEq (qMul (qNeg t) (bt3ThetaSqPow j (qNeg t)))
      (qNeg (qMul t (bt3ThetaSqPow j t))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (a := qNeg t) (b := bt3ThetaSqPow j (qNeg t))
        (b' := bt3ThetaSqPow j t) (btsq_thetaSqPow_neg j t))
      (bt2m_qMul_neg_left t (bt3ThetaSqPow j t))
  have hneg : qEq (qMul (bt3AltSign j) (qNeg (qMul t (bt3ThetaSqPow j t))))
      (qNeg (qMul (bt3AltSign j) (qMul t (bt3ThetaSqPow j t)))) :=
    bt2m_qMul_neg_right (bt3AltSign j) (qMul t (bt3ThetaSqPow j t))
  have hcore : qEq (qMul (bt3AltSign j) (qMul (qNeg t) (bt3ThetaSqPow j (qNeg t))))
      (qNeg (qMul (bt3AltSign j) (qMul t (bt3ThetaSqPow j t)))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (a := bt3AltSign j)
        (b := qMul (qNeg t) (bt3ThetaSqPow j (qNeg t)))
        (b' := qNeg (qMul t (bt3ThetaSqPow j t))) hpow)
      hneg
  exact bt2_qEq_trans
    (bt2_qMul_congr_left
      (a := qMul (bt3AltSign j) (qMul (qNeg t) (bt3ThetaSqPow j (qNeg t))))
      (a' := qNeg (qMul (bt3AltSign j) (qMul t (bt3ThetaSqPow j t))))
      (b := bt3InvFact (2 * j + 1)) hcore)
    (bt2m_qMul_neg_left (qMul (bt3AltSign j) (qMul t (bt3ThetaSqPow j t)))
      (bt3InvFact (2 * j + 1)))

theorem btsq_sinSum_neg (n : Nat) (t : RatV3) :
    qEq (sinSum n (qNeg t)) (qNeg (sinSum n t)) := by
  induction n with
  | zero => exact btsq_sinTerm_neg 0 t
  | succ k ih =>
    exact bt2_qEq_trans
      (bt2_qAdd_congr_left (a := sinSum k (qNeg t)) (a' := qNeg (sinSum k t))
        (b := bt3SinTerm (k + 1) (qNeg t)) ih)
      (bt2_qEq_trans
        (bt2_qAdd_congr_right (a := qNeg (sinSum k t))
          (b := bt3SinTerm (k + 1) (qNeg t)) (b' := qNeg (bt3SinTerm (k + 1) t))
          (btsq_sinTerm_neg (k + 1) t))
        (bt2_qEq_symm (a := qNeg (qAdd (sinSum k t) (bt3SinTerm (k + 1) t)))
          (b := qAdd (qNeg (sinSum k t)) (qNeg (bt3SinTerm (k + 1) t)))
          (bt2m_qNeg_add (sinSum k t) (bt3SinTerm (k + 1) t))))

/-- At a non-negative argument every even truncation sits above the next odd one,
because the added odd term carries a negative sign. -/
theorem btsq_sinSum_odd_le_even (u : RatV3) (hu : qLe qZero u) (n : Nat) :
    qLe (sinSum (2 * n + 1) u) (sinSum (2 * n) u) := by
  have hz : qLe (bt3SinTerm (2 * n + 1) u) qZero := bt3t_sinTerm_odd_nonpos n u hu
  exact bt2m_qLe_congr (bt2_qEq_refl (sinSum (2 * n + 1) u))
    (bt2_qAdd_zero (sinSum (2 * n) u)) (bt2m_qLe_add_left hz)

/-- The odd truncations increase, so they all sit above the third one. -/
theorem btsq_sinSum_three_le_odd (u : RatV3) (hu : qLe qZero u)
    (h16 : qLe (qMul u u) (qOfInt (16 : Int))) :
    forall m, qLe (sinSum 3 u) (sinSum (2 * m + 3) u) := by
  intro m
  induction m with
  | zero => exact bt2m_qLe_of_qEq (bt2_qEq_refl (sinSum 3 u))
  | succ k ih => exact bt2_qLe_trans ih (bt3t_sinSum_odd_up (k + 1) u hu h16)



/-! ### The degree-seven identity sinSum 3 theta = theta * G(theta * theta) -/

/-- Moving a constant out of the right factor of a product: a * (c * x) = (a * x) * c. -/
theorem btsq_mul_coeff (a c x : RatV3) : qEq (qMul a (qMul c x)) (qMul (qMul a x) c) :=
  bt2_qEq_trans (btsq_mul_rot a c x) (bt2_qMul_comm c (qMul a x))

/-- Multiplication distributes over a difference on the right. -/
theorem btsq_mul_sub (a x y : RatV3) : qEq (qMul a (qSub x y)) (qSub (qMul a x) (qMul a y)) :=
  bt2_qEq_trans (bt2_qMul_distrib a x (qNeg y))
    (bt2_qAdd_congr_right (bt2m_qMul_neg_right a y))

/-- The fully expanded shape of the seven-term sine truncation, cubic in theta * theta. -/
def btsqSin3Poly (t : RatV3) : RatV3 :=
  qSub (qAdd (qSub t (qMul (qMul t (qMul t t)) btsqC6))
      (qMul (qMul t (qMul (qMul t t) (qMul t t))) btsqC120))
    (qMul (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))) btsqC5040)

/-- The first sine term: -theta^3 / 6. -/
theorem btsq_sinTerm_one_eq (t : RatV3) :
    qEq (bt3SinTerm 1 t) (qNeg (qMul (qMul t (qMul t t)) btsqC6)) := by
  have hT : qEq (bt3ThetaSqPow 1 t) (qMul t t) := bt3t_thetaSqPow_one t
  have hF : qEq (bt3InvFact 3) btsqC6 := by decide
  have hinner : qEq (qMul (bt3AltSign 1) (qMul t (bt3ThetaSqPow 1 t)))
      (qNeg (qMul t (qMul t t))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (bt2_qMul_congr_right (a := t) hT))
      (bt2_qEq_trans (bt2m_qMul_neg_left qOne (qMul t (qMul t t)))
        (bt2m_qNeg_congr (bt2m_v_one_mul (qMul t (qMul t t)))))
  exact bt2_qEq_trans
    (bt2_qMul_congr_right (b := bt3InvFact 3) (b' := btsqC6) hF)
    (bt2_qEq_trans (bt2_qMul_congr_left hinner)
      (bt2m_qMul_neg_left (qMul t (qMul t t)) btsqC6))

/-- The second sine term: +theta^5 / 120. -/
theorem btsq_sinTerm_two_eq (t : RatV3) :
    qEq (bt3SinTerm 2 t) (qMul (qMul t (qMul (qMul t t) (qMul t t))) btsqC120) := by
  have hT : qEq (bt3ThetaSqPow 2 t) (qMul (qMul t t) (qMul t t)) :=
    bt2_qMul_congr_left (bt3t_thetaSqPow_one t)
  have hA : qEq (bt3AltSign 2) qOne := bt3t_altSign_even 1
  have hF : qEq (bt3InvFact 5) btsqC120 := by decide
  have hinner : qEq (qMul (bt3AltSign 2) (qMul t (bt3ThetaSqPow 2 t)))
      (qMul t (qMul (qMul t t) (qMul t t))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (bt2_qMul_congr_right (a := t) hT))
      (bt2_qEq_trans (bt2_qMul_congr_left hA) (bt2m_v_one_mul (qMul t (qMul (qMul t t) (qMul t t)))))
  exact bt2_qEq_trans
    (bt2_qMul_congr_right (b := bt3InvFact 5) (b' := btsqC120) hF)
    (bt2_qMul_congr_left hinner)

/-- The third sine term: -theta^7 / 5040. -/
theorem btsq_sinTerm_three_eq (t : RatV3) :
    qEq (bt3SinTerm 3 t)
      (qNeg (qMul (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))) btsqC5040)) := by
  have hT : qEq (bt3ThetaSqPow 3 t)
      (qMul (qMul t t) (qMul (qMul t t) (qMul t t))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_left (bt2_qMul_congr_left (bt3t_thetaSqPow_one t)))
      (bt2_qMul_assoc (qMul t t) (qMul t t) (qMul t t))
  have hA : qEq (bt3AltSign 3) (qNeg qOne) := bt3t_altSign_odd 1
  have hF : qEq (bt3InvFact 7) btsqC5040 := by decide
  have hinner : qEq (qMul (bt3AltSign 3) (qMul t (bt3ThetaSqPow 3 t)))
      (qNeg (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t))))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (bt2_qMul_congr_right (a := t) hT))
      (bt2_qEq_trans (bt2_qMul_congr_left hA)
        (bt2_qEq_trans (bt2m_qMul_neg_left qOne (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))))
          (bt2m_qNeg_congr (bt2m_v_one_mul (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t))))))))
  exact bt2_qEq_trans
    (bt2_qMul_congr_right (b := bt3InvFact 7) (b' := btsqC5040) hF)
    (bt2_qEq_trans (bt2_qMul_congr_left hinner)
      (bt2m_qMul_neg_left (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))) btsqC5040))



/-- The sine truncation, expanded into its four terms. -/
theorem btsq_sinSum_three_lhs (t : RatV3) : qEq (sinSum 3 t) (btsqSin3Poly t) := by
  have h0 : qEq (bt3SinTerm 0 t) t := btsq_sinSum_zero t
  have h1 : qEq (bt3SinTerm 1 t) (qNeg (qMul (qMul t (qMul t t)) btsqC6)) :=
    btsq_sinTerm_one_eq t
  have h2 : qEq (bt3SinTerm 2 t) (qMul (qMul t (qMul (qMul t t) (qMul t t))) btsqC120) :=
    btsq_sinTerm_two_eq t
  have h3 : qEq (bt3SinTerm 3 t)
      (qNeg (qMul (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))) btsqC5040)) :=
    btsq_sinTerm_three_eq t
  have i1 : qEq (qAdd (bt3SinTerm 0 t) (bt3SinTerm 1 t))
      (qAdd t (qNeg (qMul (qMul t (qMul t t)) btsqC6))) :=
    bt2_qEq_trans (bt2_qAdd_congr_left h0) (bt2_qAdd_congr_right h1)
  have i2 : qEq (qAdd (qAdd (bt3SinTerm 0 t) (bt3SinTerm 1 t)) (bt3SinTerm 2 t))
      (qAdd (qAdd t (qNeg (qMul (qMul t (qMul t t)) btsqC6)))
        (qMul (qMul t (qMul (qMul t t) (qMul t t))) btsqC120)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left i1) (bt2_qAdd_congr_right h2)
  exact bt2_qEq_trans (bt2_qAdd_congr_left i2) (bt2_qAdd_congr_right h3)

/-- The same, from the factored cubic: theta * G(theta * theta) expands to the four terms. -/
theorem btsq_sinSum_three_rhs (t : RatV3) :
    qEq (qMul t (btsqG (qMul t t))) (btsqSin3Poly t) := by
  have hA : qEq (qMul t (qSub qOne (qMul btsqC6 (qMul t t))))
      (qSub t (qMul (qMul t (qMul t t)) btsqC6)) :=
    bt2_qEq_trans (btsq_mul_sub t qOne (qMul btsqC6 (qMul t t)))
      (bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qMul_one t))
        (bt2_qAdd_congr_right (bt2m_qNeg_congr (btsq_mul_coeff t btsqC6 (qMul t t)))))
  have hB : qEq (qMul t (qMul btsqC120 (qMul (qMul t t) (qMul t t))))
      (qMul (qMul t (qMul (qMul t t) (qMul t t))) btsqC120) :=
    btsq_mul_coeff t btsqC120 (qMul (qMul t t) (qMul t t))
  have hC : qEq (qMul t (qMul btsqC5040 (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))))
      (qMul (qMul t (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))) btsqC5040) :=
    btsq_mul_coeff t btsqC5040 (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))
  have hInner : qEq
      (qMul t (qAdd (qSub qOne (qMul btsqC6 (qMul t t)))
        (qMul btsqC120 (qMul (qMul t t) (qMul t t)))))
      (qAdd (qSub t (qMul (qMul t (qMul t t)) btsqC6))
        (qMul (qMul t (qMul (qMul t t) (qMul t t))) btsqC120)) :=
    bt2_qEq_trans
      (bt2_qMul_distrib t (qSub qOne (qMul btsqC6 (qMul t t)))
        (qMul btsqC120 (qMul (qMul t t) (qMul t t))))
      (bt2_qEq_trans (bt2_qAdd_congr_left hA) (bt2_qAdd_congr_right hB))
  exact bt2_qEq_trans
    (btsq_mul_sub t (qAdd (qSub qOne (qMul btsqC6 (qMul t t)))
      (qMul btsqC120 (qMul (qMul t t) (qMul t t))))
      (qMul btsqC5040 (qMul (qMul t t) (qMul (qMul t t) (qMul t t)))))
    (bt2_qEq_trans (bt2_qAdd_congr_left hInner) (bt2_qAdd_congr_right (bt2m_qNeg_congr hC)))

/-- The degree-seven identity: the third sine truncation factors as theta times the cubic G. -/
theorem btsq_sinSum_three_eq (t : RatV3) :
    qEq (sinSum 3 t) (qMul t (btsqG (qMul t t))) :=
  bt2_qEq_trans (btsq_sinSum_three_lhs t) (bt2_qEq_symm (btsq_sinSum_three_rhs t))

/-- The third sine truncation is at least minus the argument, on the window. -/
theorem btsq_sinSum_three_ge_neg (u : RatV3) (hu : qLe qZero u)
    (h16 : qLe (qMul u u) (qOfInt (16 : Int))) :
    qLe (qNeg u) (sinSum 3 u) := by
  have hG : qLe (qNeg qOne) (btsqG (qMul u u)) :=
    btsq_G_ge_neg_one (qMul u u) (bt3t_self_mul_nonneg u) h16
  have h1 : qLe (qMul u (qNeg qOne)) (qMul u (btsqG (qMul u u))) :=
    bt2m_qLe_mul_left hG hu
  have e1 : qEq (qMul u (qNeg qOne)) (qNeg (qMul u qOne)) := bt2m_qMul_neg_right u qOne
  have e2 : qEq (qNeg (qMul u qOne)) (qNeg u) := bt2m_qNeg_congr (bt2_qMul_one u)
  have h2 : qLe (qNeg u) (qMul u (btsqG (qMul u u))) :=
    bt2m_qLe_congr (bt2_qEq_trans e1 e2) (bt2_qEq_refl (qMul u (btsqG (qMul u u)))) h1
  exact bt2m_qLe_congr (bt2_qEq_refl (qNeg u))
    (bt2_qEq_symm (btsq_sinSum_three_eq u)) h2


/-- At a non-negative argument every even sine truncation is at least minus the argument. -/
theorem btsq_sinSum_even_ge_neg (u : RatV3) (hu : qLe qZero u)
    (h16 : qLe (qMul u u) (qOfInt (16 : Int))) :
    forall n, qLe (qNeg u) (sinSum (2 * n) u) := by
  intro n
  cases n with
  | zero =>
    have h2u : qLe qZero (qAdd u u) := bt2_qLe_trans hu (bt2m_qLe_self_add hu)
    have hz : qEq (qAdd (qNeg u) u) qZero :=
      bt2_qEq_trans (bt2_qAdd_comm (qNeg u) u) (bt2_qAdd_neg u)
    have hsub : qLe (qNeg u) (qSub (qAdd u u) u) :=
      btsq_le_sub_of_add_le (bt2m_qLe_congr (bt2_qEq_symm hz) (bt2_qEq_refl (qAdd u u)) h2u)
    exact bt2m_qLe_congr (bt2_qEq_refl (qNeg u))
      (bt2_qEq_trans (btsq_sub_add_cancel u u) (bt2_qEq_symm (btsq_sinSum_zero u))) hsub
  | succ m =>
    exact bt2_qLe_trans (btsq_sinSum_three_ge_neg u hu h16)
      (bt2_qLe_trans (btsq_sinSum_three_le_odd u hu h16 m)
        (btsq_sinSum_odd_le_even u hu (m + 1)))

/-- The sine bracket: at a negative argument every even truncation is at most minus the
argument. -/
theorem btsq_sinSum_even_le_neg (a : RatV3) (ha : qLt a qZero)
    (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    forall n, qLe (sinSum (2 * n) a) (qNeg a) := by
  intro n
  have hu0 : qLe qZero (qNeg a) := bt2_qLe_of_lt (bt2_qNeg_lt_zero ha)
  have h16u : qLe (qMul (qNeg a) (qNeg a)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_symm (bt2m_qMul_neg_neg a a)) (bt2_qEq_refl (qOfInt (16 : Int))) h16
  have hB : qLe (qNeg (qNeg a)) (sinSum (2 * n) (qNeg a)) :=
    btsq_sinSum_even_ge_neg (qNeg a) hu0 h16u n
  have hneg : qLe (qNeg (sinSum (2 * n) (qNeg a))) (qNeg (qNeg (qNeg a))) := bt2m_qLe_neg hB
  have hs : qEq (qNeg (sinSum (2 * n) (qNeg a))) (sinSum (2 * n) a) :=
    bt2_qEq_trans (bt2m_qNeg_congr (btsq_sinSum_neg (2 * n) a))
      (bt2_qNeg_neg (sinSum (2 * n) a))
  have ht : qEq (qNeg (qNeg (qNeg a))) (qNeg a) := bt2m_qNeg_congr (bt2_qNeg_neg a)
  exact bt2m_qLe_congr hs ht hneg

/-! ### Cut-level inclusions, with the window of the extension made explicit -/

/-- The subset direction of cEq (cosCut zero) (ofRat 1), for witnesses inside the window. -/
theorem btsq_origin_cos_le_w
    (hcos : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (cosRatCut a) (ofRat qOne)) :
    forall q, (cosCut zero).L q -> qLt q qOne := by
  intro q hq
  obtain ⟨a, b, ha4, _hb4, ha, hb, hcq⟩ := hq
  have hb0 : qLe qZero b := bt2_qLe_of_upper qZero b hb
  have h1 : qLt (qAdd q (qSub b a)) qOne := hcos a ha4 ha _ hcq
  have h2 : qLt q (qSub qOne (qSub b a)) :=
    (bt2_qLt_sub_right_iff (a := q) (b := qOne) (c := qSub b a)).mpr h1
  have hinner : qLe (qNeg a) (qSub b a) :=
    bt2n_qLe_add_nonneg_left b (qNeg a) hb0
  have h3 : qLe (qSub qOne (qSub b a)) (qSub qOne (qNeg a)) :=
    bt2n_qLe_sub_of_le qOne (qNeg a) (qSub b a) hinner
  have h4 : qLt (qSub qOne (qNeg a)) qOne := z_sub_lt_self (bt2_qNeg_lt_zero ha)
  exact bt2n_qLt_of_qLt_of_qLe q (qSub qOne (qSub b a)) qOne h2
    (bt2_qLe_trans h3 (bt2m_qLe_of_lt h4))

/-- The subset direction of cEq (sinCut zero) zero, for witnesses inside the window. -/
theorem btsq_origin_sin_le_w
    (hsin : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (sinRatCut a) (ofRat (qNeg a))) :
    forall q, (sinCut zero).L q -> qLt q qZero := by
  intro q hq
  obtain ⟨a, b, ha4, _hb4, ha, hb, hcq⟩ := hq
  have hb0 : qLe qZero b := bt2_qLe_of_upper qZero b hb
  have h1 : qLt (qAdd q (qSub b a)) (qNeg a) := hsin a ha4 ha _ hcq
  have h2 : qLt q (qSub (qNeg a) (qSub b a)) :=
    (bt2_qLt_sub_right_iff (a := q) (b := qNeg a) (c := qSub b a)).mpr h1
  have e1 : qEq (qSub (qNeg a) (qSub b a)) (qNeg (qSub (qSub b a) (qNeg a))) :=
    bt2_qSub_neg (qSub b a) (qNeg a)
  have e2 : qEq (qSub (qSub b a) (qNeg a)) (qAdd (qSub b a) a) :=
    bt2_qAdd_congr_right (a := qSub b a) (b := qNeg (qNeg a)) (b' := a) (bt2_qNeg_neg a)
  have e3 : qEq (qAdd (qSub b a) a) b := bt2n_qAdd_qSub_cancel b a
  have hkey : qEq (qSub (qNeg a) (qSub b a)) (qNeg b) :=
    bt2_qEq_trans e1 (bt2_qEq_trans (bt2m_qNeg_congr e2) (bt2m_qNeg_congr e3))
  have h3 : qLe (qSub (qNeg a) (qSub b a)) qZero :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hkey) (bt2m_qLe_neg hb0)
  exact bt2n_qLt_of_qLt_of_qLe q (qSub (qNeg a) (qSub b a)) qZero h2 h3

/-- T_BT_3_2_origin from the two window-restricted cut brackets. -/
theorem btsq_origin_cEq_w
    (hcos : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (cosRatCut a) (ofRat qOne))
    (hsin : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (sinRatCut a) (ofRat (qNeg a))) :
    cpxEq (expI zero) cpxOne := by
  have hre : cEq (cosCut zero) (ofRat qOne) :=
    fun q => ⟨btsq_origin_cos_le_w hcos q, btsq_origin_cos_ge q⟩
  have him : cEq (sinCut zero) zero :=
    fun q => ⟨btsq_origin_sin_le_w hsin q, btsq_origin_sin_ge q⟩
  show cEq (cosCut zero) (ofRat qOne) ∧ cEq (sinCut zero) zero
  exact ⟨hre, him⟩

/-- T_BT_3_2_origin from the two window-restricted truncation brackets. -/
theorem btsq_origin_of_brackets_w
    (hcos : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      forall n, qLe (cosSum (2 * n + 1) a) qOne)
    (hsin : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      forall n, qLe (sinSum (2 * n) a) (qNeg a)) :
    cpxEq (expI zero) cpxOne :=
  btsq_origin_cEq_w
    (fun a h4 ha => btsq_cosRatCut_le_of a qOne (hcos a h4 ha))
    (fun a h4 ha =>
      btsq_sinRatCut_le_of_neg a (qNeg a)
        (fun hle => bt2m_not_qLt_of_qLe hle ha) (hsin a h4 ha))

/-! ### The cosine bracket: the sign-flipped pair brick and the telescoping device -/

def btsqC2_3 : RatV3 := bt3Ratio 2 3 (by decide)

theorem btsqC2_3_nonneg : qLe qZero btsqC2_3 := by decide

/-- A non-negative share times a non-positive share is non-positive. -/
theorem btsq_qLe_mul_nonneg_of_nonpos {a b : RatV3} (ha : qLe qZero a) (hb : qLe b qZero) :
    qLe (qMul a b) qZero := by
  have hn : qLe qZero (qNeg b) := bt3t_qLe_neg_of_nonpos b hb
  have hp : qLe qZero (qMul a (qNeg b)) := bt2m_qLe_mul_nonneg ha hn
  have e : qEq (qMul a b) (qNeg (qMul a (qNeg b))) :=
    bt2_qEq_trans
      (bt2_qEq_symm (bt2_qMul_congr_right (a := a) (b := qNeg (qNeg b)) (b' := b)
        (bt2_qNeg_neg b)))
      (bt2m_qMul_neg_right a (qNeg b))
  exact bt2m_qLe_congr (bt2_qEq_symm e) (bt2_qEq_refl qZero)
    (bt3t_qLe_neg_of_nonneg (qMul a (qNeg b)) hp)

/-- The denominator of the (2k+1, 2k+2) cosine step is at least sixteen. -/
theorem btsq_den_cos_odd (k : Nat) (hk : 1 <= k) :
    16 <= (2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1) := by
  have h1 : 8 <= 2 * (2 * k + 1) + 2 := by omega
  have h2 : 7 <= 2 * (2 * k + 1) + 1 := by omega
  exact Nat.le_trans (by decide : 16 <= 8 * 7) (Nat.mul_le_mul h1 h2)

theorem btsq_den_cos_odd_pos (k : Nat) (hk : 1 <= k) :
    0 < (2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1) :=
  Nat.lt_of_lt_of_le (by decide : 0 < 16) (btsq_den_cos_odd k hk)

/-- The sign-flipped twin of the green cosine pair brick: the pair (2k+1, 2k+2) is
non-positive, because the odd term is non-positive and the step coefficient is at most one. -/
theorem btsq_cos_pair_nonpos (k : Nat) (theta : RatV3)
    (hM : 0 < (2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1))
    (h16 : 16 <= (2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1))
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAdd (bt3CosTerm (2 * k + 1) theta) (bt3CosTerm (2 * k + 2) theta)) qZero := by
  have hstep : qEq (bt3CosTerm (2 * k + 2) theta)
      (qNeg (qMul (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1)) hM))
        (bt3CosTerm (2 * k + 1) theta))) := bt3t_cosTerm_step (2 * k + 1) theta hM
  have h1 : qEq (qAdd (bt3CosTerm (2 * k + 1) theta) (bt3CosTerm (2 * k + 2) theta))
      (qAdd (bt3CosTerm (2 * k + 1) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1)) hM))
          (bt3CosTerm (2 * k + 1) theta)))) := bt2_qAdd_congr_right hstep
  have h2 : qEq (qAdd (bt3CosTerm (2 * k + 1) theta)
        (qNeg (qMul (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1)) hM))
          (bt3CosTerm (2 * k + 1) theta))))
      (qMul (qSub qOne (qMul (qMul theta theta)
          (bt3Ratio 1 ((2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1)) hM)))
        (bt3CosTerm (2 * k + 1) theta)) := bt3t_sub_mul_self _ _
  have hbase : qLe (qMul (qSub qOne (qMul (qMul theta theta)
        (bt3Ratio 1 ((2 * (2 * k + 1) + 2) * (2 * (2 * k + 1) + 1)) hM)))
        (bt3CosTerm (2 * k + 1) theta)) qZero :=
    btsq_qLe_mul_nonneg_of_nonpos
      (bt2m_qLe_zero_sub (bt3t_coeff_le_one _ hM h16 theta hth))
      (bt3t_cosTerm_odd_nonpos k theta)
  exact bt2m_qLe_congr (bt2_qEq_symm (bt2_qEq_trans h1 h2)) (bt2_qEq_refl qZero) hbase

/-- E k = |t_(2k)| = theta^(4k) / (4k)!, the absolute value of the k-th even cosine term. -/
def btsqE (k : Nat) (t : RatV3) : RatV3 :=
  qMul (bt3ThetaSqPow (2 * k) t) (bt3InvFact (2 * (2 * k)))

theorem btsqE_nonneg (k : Nat) (t : RatV3) : qLe qZero (btsqE k t) :=
  bt2m_qLe_mul_nonneg (bt3t_thetaSqPow_nonneg (2 * k) t)
    (bt2_qLe_of_lt (bt3t_invFact_pos (2 * (2 * k))))

/-- The even cosine term is non-negative, so it is its own absolute value share. -/
theorem btsq_cosTerm_even_eq (k : Nat) (t : RatV3) :
    qEq (bt3CosTerm (2 * k) t) (btsqE k t) :=
  bt2_qMul_congr_left
    (bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_even k))
      (bt2m_v_one_mul (bt3ThetaSqPow (2 * k) t)))

/-- Minus the odd cosine term is its absolute value share. -/
theorem btsq_cosTerm_odd_neg_eq (k : Nat) (t : RatV3) :
    qEq (qNeg (bt3CosTerm (2 * k + 1) t))
      (qMul (bt3ThetaSqPow (2 * k + 1) t) (bt3InvFact (2 * (2 * k + 1)))) := by
  have hA : qEq (qMul (bt3AltSign (2 * k + 1)) (bt3ThetaSqPow (2 * k + 1) t))
      (qNeg (bt3ThetaSqPow (2 * k + 1) t)) :=
    bt2_qEq_trans (bt2_qMul_congr_left (bt3t_altSign_odd k))
      (bt2_qEq_trans (bt2m_qMul_neg_left qOne (bt3ThetaSqPow (2 * k + 1) t))
        (bt2m_qNeg_congr (bt2m_v_one_mul (bt3ThetaSqPow (2 * k + 1) t))))
  exact bt2_qEq_trans
    (bt2m_qNeg_congr
      (bt2_qEq_trans (bt2_qMul_congr_left hA)
        (bt2m_qMul_neg_left (bt3ThetaSqPow (2 * k + 1) t) (bt3InvFact (2 * (2 * k + 1))))))
    (bt2_qNeg_neg (qMul (bt3ThetaSqPow (2 * k + 1) t) (bt3InvFact (2 * (2 * k + 1)))))

/-- The next even term is dominated by minus the odd one. -/
theorem btsqE_succ_le_neg_odd (k : Nat) (hk : 1 <= k) (t : RatV3)
    (hth : qLe (qMul t t) (qOfInt (16 : Int))) :
    qLe (btsqE (k + 1) t) (qNeg (bt3CosTerm (2 * k + 1) t)) := by
  have hpair : qLe (qAdd (bt3CosTerm (2 * k + 1) t) (bt3CosTerm (2 * k + 2) t)) qZero :=
    btsq_cos_pair_nonpos k t (btsq_den_cos_odd_pos k hk) (btsq_den_cos_odd k hk) hth
  have hcomm : qLe (qAdd (bt3CosTerm (2 * k + 2) t) (bt3CosTerm (2 * k + 1) t)) qZero :=
    bt2m_qLe_congr (bt2_qAdd_comm (bt3CosTerm (2 * k + 1) t) (bt3CosTerm (2 * k + 2) t))
      (bt2_qEq_refl qZero) hpair
  have hle : qLe (bt3CosTerm (2 * k + 2) t) (qNeg (bt3CosTerm (2 * k + 1) t)) :=
    bt2m_qLe_congr (bt2_qEq_refl (bt3CosTerm (2 * k + 2) t))
      (bt2_qEq_symm (bt2n_zero_add (qNeg (bt3CosTerm (2 * k + 1) t))))
      (btsq_le_sub_of_add_le hcomm)
  exact bt2m_qLe_congr (btsq_cosTerm_even_eq (k + 1) t)
    (bt2_qEq_refl (qNeg (bt3CosTerm (2 * k + 1) t))) hle

/-- x + y = x - (-y). -/
theorem btsq_add_eq_sub_neg (x y : RatV3) : qEq (qAdd x y) (qSub x (qNeg y)) :=
  bt2_qEq_symm
    (bt2_qAdd_congr_right (a := x) (b := qNeg (qNeg y)) (b' := y) (bt2_qNeg_neg y))

/-- The k-th non-negative cosine pair is at most the drop of the even terms. -/
theorem btsq_cos_pair_le_E (k : Nat) (hk : 1 <= k) (t : RatV3)
    (hth : qLe (qMul t t) (qOfInt (16 : Int))) :
    qLe (qAdd (bt3CosTerm (2 * k) t) (bt3CosTerm (2 * k + 1) t))
      (qSub (btsqE k t) (btsqE (k + 1) t)) :=
  bt2_qLe_trans
    (bt2m_qLe_of_qEq (bt2_qAdd_congr_left (btsq_cosTerm_even_eq k t)))
    (bt2m_qLe_congr (bt2_qEq_symm (btsq_add_eq_sub_neg (btsqE k t) (bt3CosTerm (2 * k + 1) t)))
      (bt2_qEq_refl (qSub (btsqE k t) (btsqE (k + 1) t)))
      (bt2n_qLe_sub_of_le (btsqE k t) (btsqE (k + 1) t)
        (qNeg (bt3CosTerm (2 * k + 1) t)) (btsqE_succ_le_neg_odd k hk t hth)))



set_option maxHeartbeats 4000000

/-- Multiplication by a non-positive share reverses the order. -/
theorem btsq_qLe_mul_right_nonpos {A B C : RatV3} (h : qLe A B) (hc : qLe C qZero) :
    qLe (qMul B C) (qMul A C) := by
  have hD : qLe qZero (qNeg C) := bt3t_qLe_neg_of_nonpos C hc
  have h1 : qLe (qMul A (qNeg C)) (qMul B (qNeg C)) := bt2m_qLe_mul_right h hD
  have e1 : qEq (qMul A (qNeg C)) (qNeg (qMul A C)) := bt2m_qMul_neg_right A C
  have e2 : qEq (qMul B (qNeg C)) (qNeg (qMul B C)) := bt2m_qMul_neg_right B C
  have g1 : qEq (qNeg (qMul B (qNeg C))) (qMul B C) :=
    bt2_qEq_trans (bt2m_qNeg_congr e2) (bt2_qNeg_neg (qMul B C))
  have g2 : qEq (qNeg (qMul A (qNeg C))) (qMul A C) :=
    bt2_qEq_trans (bt2m_qNeg_congr e1) (bt2_qNeg_neg (qMul A C))
  exact bt2m_qLe_congr g1 g2 (bt2m_qLe_neg h1)

/-- 6a <= -a^2 for a in [-4, 0]. -/
theorem btsq_six_le (a : RatV3) (ha : qLt a qZero)
    (h4 : qLe (bt3Ratio (-4) 1 (by decide)) a) :
    qLe (qMul (qOfInt (6 : Int)) a) (qNeg (qMul a a)) := by
  have hna : qLe a qZero := bt2m_qLe_of_lt ha
  have h4' : qLe (qNeg (qOfInt (4 : Int))) a :=
    bt2m_qLe_congr
      (bt2_qEq_symm (by decide : qEq (qNeg (qOfInt (4 : Int))) (bt3Ratio (-4) 1 (by decide))))
      (bt2_qEq_refl a) h4
  have s1 : qLe (qMul a a) (qMul (qNeg (qOfInt (4 : Int))) a) :=
    btsq_qLe_mul_right_nonpos h4' hna
  have e1 : qEq (qMul (qNeg (qOfInt (4 : Int))) a) (qNeg (qMul (qOfInt (4 : Int)) a)) :=
    bt2m_qMul_neg_left (qOfInt (4 : Int)) a
  have s1a : qLe (qMul a a) (qNeg (qMul (qOfInt (4 : Int)) a)) :=
    bt2m_qLe_congr (bt2_qEq_refl (qMul a a)) e1 s1
  have s1b : qLe (qMul (qOfInt (4 : Int)) a) (qNeg (qMul a a)) :=
    bt2m_qLe_congr (bt2_qNeg_neg (qMul (qOfInt (4 : Int)) a)) (bt2_qEq_refl (qNeg (qMul a a)))
      (bt2m_qLe_neg s1a)
  have s3 : qLe (qMul (qOfInt (6 : Int)) a) (qMul (qOfInt (4 : Int)) a) :=
    btsq_qLe_mul_right_nonpos (by decide : qLe (qOfInt (4 : Int)) (qOfInt (6 : Int))) hna
  exact bt2_qLe_trans s3 s1b

/-- a <= -a^2/6 for a in [-4, 0]. -/
theorem btsq_neg_le_self (a : RatV3) (ha : qLt a qZero)
    (h4 : qLe (bt3Ratio (-4) 1 (by decide)) a) :
    qLe a (qNeg (qMul (qMul a a) btsqC6)) := by
  have h6 := btsq_six_le a ha h4
  have hm : qLe (qMul (qMul (qOfInt (6 : Int)) a) btsqC6) (qMul (qNeg (qMul a a)) btsqC6) :=
    bt2m_qLe_mul_right h6 (bt2_qLe_of_lt (by decide : qLt qZero btsqC6))
  have e1 : qEq (qMul (qMul (qOfInt (6 : Int)) a) btsqC6) a :=
    bt2_qEq_trans (bt2_qMul_assoc (qOfInt (6 : Int)) a btsqC6)
      (bt2_qEq_trans
        (bt2_qMul_congr_right (a := qOfInt (6 : Int)) (b := qMul a btsqC6)
          (b' := qMul btsqC6 a) (bt2_qMul_comm a btsqC6))
        (bt2_qEq_trans
          (bt2_qEq_symm (bt2_qMul_assoc (qOfInt (6 : Int)) btsqC6 a))
          (bt2_qEq_trans
            (bt2_qMul_congr_left (a := qMul (qOfInt (6 : Int)) btsqC6) (a' := qOne)
              (b := a) (by decide : qEq (qMul (qOfInt (6 : Int)) btsqC6) qOne))
            (bt2m_v_one_mul a))))
  have e2 : qEq (qMul (qNeg (qMul a a)) btsqC6) (qNeg (qMul (qMul a a) btsqC6)) :=
    bt2m_qMul_neg_left (qMul a a) btsqC6
  exact bt2m_qLe_congr e1 e2 hm

/-- The first even absolute value is at most two thirds of a * a on the window. -/
theorem btsqE_one_le (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    qLe (btsqE 1 a) (qMul (qMul a a) btsqC2_3) := by
  have ht : qEq (bt3ThetaSqPow (2 * 1) a) (qMul (qMul a a) (qMul a a)) :=
    bt2_qMul_congr_left (bt3t_thetaSqPow_one a)
  have hf : qEq (bt3InvFact (2 * (2 * 1))) btsqC24 := by decide
  have hE : qEq (btsqE 1 a) (qMul (qMul (qMul a a) (qMul a a)) btsqC24) :=
    bt2_qEq_trans (bt2_qMul_congr_left ht) (bt2_qMul_congr_right hf)
  have ht0 : qLe qZero (qMul a a) := bt3t_self_mul_nonneg a
  have hmul : qLe (qMul (qMul a a) (qMul a a)) (qMul (qMul a a) (qOfInt (16 : Int))) :=
    bt2m_qLe_mul_left h16 ht0
  have hstep : qLe (qMul (qMul (qMul a a) (qMul a a)) btsqC24)
      (qMul (qMul (qMul a a) (qOfInt (16 : Int))) btsqC24) :=
    bt2m_qLe_mul_right hmul (bt2_qLe_of_lt (by decide : qLt qZero btsqC24))
  have hcoef : qEq (qMul (qMul (qMul a a) (qOfInt (16 : Int))) btsqC24)
      (qMul (qMul a a) btsqC2_3) :=
    bt2_qEq_trans
      (bt2_qMul_assoc (qMul a a) (qOfInt (16 : Int)) btsqC24)
      (bt2_qMul_congr_right (a := qMul a a)
        (by decide : qEq (qMul (qOfInt (16 : Int)) btsqC24) btsqC2_3))
  exact bt2m_qLe_congr (bt2_qEq_symm hE) (bt2_qEq_refl (qMul (qMul a a) btsqC2_3))
    (bt2_qLe_trans hstep (bt2m_qLe_of_qEq hcoef))

/-- The invariant: odd truncations are bounded by the first one plus the drop of the
absolute values of the even terms. -/
theorem btsq_cosSum_inv (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    forall n, qLe (qAdd (cosSum (2 * n + 3) a) (btsqE (n + 2) a))
      (qAdd (cosSum 1 a) (btsqE 1 a)) := by
  intro n
  induction n with
  | zero =>
    have hpair := btsq_cos_pair_le_E 1 (by omega) a h16
    have h2 : qLe (qAdd (qAdd (bt3CosTerm 2 a) (bt3CosTerm 3 a)) (btsqE 2 a)) (btsqE 1 a) :=
      btsq_add_le_of_le_sub hpair
    have h3 : qLe (qAdd (cosSum 1 a) (qAdd (qAdd (bt3CosTerm 2 a) (bt3CosTerm 3 a)) (btsqE 2 a)))
        (qAdd (cosSum 1 a) (btsqE 1 a)) := bt2m_qLe_add_left h2
    have hassoc : qEq (cosSum 3 a) (qAdd (cosSum 1 a) (qAdd (bt3CosTerm 2 a) (bt3CosTerm 3 a))) :=
      bt2_qAdd_assoc (cosSum 1 a) (bt3CosTerm 2 a) (bt3CosTerm 3 a)
    have h4 : qEq (qAdd (cosSum 3 a) (btsqE 2 a))
        (qAdd (cosSum 1 a) (qAdd (qAdd (bt3CosTerm 2 a) (bt3CosTerm 3 a)) (btsqE 2 a))) :=
      bt2_qEq_trans (bt2_qAdd_congr_left hassoc)
        (bt2_qAdd_assoc (cosSum 1 a) (qAdd (bt3CosTerm 2 a) (bt3CosTerm 3 a)) (btsqE 2 a))
    exact bt2m_qLe_congr (bt2_qEq_symm h4) (bt2_qEq_refl (qAdd (cosSum 1 a) (btsqE 1 a))) h3
  | succ k ih =>
    have hpair := btsq_cos_pair_le_E (k + 2) (by omega) a h16
    have h2 : qLe (qAdd (qAdd (bt3CosTerm (2 * (k + 2)) a) (bt3CosTerm (2 * (k + 2) + 1) a))
        (btsqE (k + 3) a)) (btsqE (k + 2) a) := btsq_add_le_of_le_sub hpair
    have hassoc : qEq (cosSum (2 * k + 5) a)
        (qAdd (cosSum (2 * k + 3) a)
          (qAdd (bt3CosTerm (2 * (k + 2)) a) (bt3CosTerm (2 * (k + 2) + 1) a))) :=
      bt2_qAdd_assoc (cosSum (2 * k + 3) a) (bt3CosTerm (2 * (k + 2)) a)
        (bt3CosTerm (2 * (k + 2) + 1) a)
    have h4 : qEq (qAdd (cosSum (2 * k + 5) a) (btsqE (k + 3) a))
        (qAdd (cosSum (2 * k + 3) a)
          (qAdd (qAdd (bt3CosTerm (2 * (k + 2)) a) (bt3CosTerm (2 * (k + 2) + 1) a))
            (btsqE (k + 3) a))) :=
      bt2_qEq_trans (bt2_qAdd_congr_left hassoc)
        (bt2_qAdd_assoc (cosSum (2 * k + 3) a)
          (qAdd (bt3CosTerm (2 * (k + 2)) a) (bt3CosTerm (2 * (k + 2) + 1) a))
          (btsqE (k + 3) a))
    have h5 : qLe (qAdd (cosSum (2 * k + 3) a)
        (qAdd (qAdd (bt3CosTerm (2 * (k + 2)) a) (bt3CosTerm (2 * (k + 2) + 1) a))
          (btsqE (k + 3) a))) (qAdd (cosSum (2 * k + 3) a) (btsqE (k + 2) a)) :=
      bt2m_qLe_add_left h2
    exact bt2m_qLe_congr (bt2_qEq_symm h4) (bt2_qEq_refl (qAdd (cosSum 1 a) (btsqE 1 a)))
      (bt2_qLe_trans h5 ih)

/-- The inner rearrangement: 1 - t/2 + (2/3) t = 1 + t/6. -/
theorem btsq_cos_sum_shift (a : RatV3) :
    qEq (qAdd (qSub qOne (qMul (qMul a a) btsqCHalf)) (qMul (qMul a a) btsqC2_3))
      (qAdd qOne (qMul (qMul a a) btsqC6)) := by
  have hc : qEq (qMul (qMul a a) btsqC2_3) (qMul btsqC2_3 (qMul a a)) :=
    bt2_qMul_comm (qMul a a) btsqC2_3
  have hd : qEq (qMul (qMul a a) btsqCHalf) (qMul btsqCHalf (qMul a a)) :=
    bt2_qMul_comm (qMul a a) btsqCHalf
  have s1 : qEq (qAdd (qNeg (qMul (qMul a a) btsqCHalf)) (qMul (qMul a a) btsqC2_3))
      (qAdd (qNeg (qMul btsqCHalf (qMul a a))) (qMul btsqC2_3 (qMul a a))) :=
    bt2_qEq_trans
      (bt2_qAdd_congr_left (bt2m_qNeg_congr hd))
      (bt2_qAdd_congr_right hc)
  have s2 : qEq (qAdd (qNeg (qMul btsqCHalf (qMul a a))) (qMul btsqC2_3 (qMul a a)))
      (qSub (qMul btsqC2_3 (qMul a a)) (qMul btsqCHalf (qMul a a))) :=
    bt2_qAdd_comm (qNeg (qMul btsqCHalf (qMul a a))) (qMul btsqC2_3 (qMul a a))
  have s3 : qEq (qSub (qMul btsqC2_3 (qMul a a)) (qMul btsqCHalf (qMul a a)))
      (qMul (qSub btsqC2_3 btsqCHalf) (qMul a a)) :=
    bt2m_v_mul_sub_right btsqC2_3 btsqCHalf (qMul a a)
  have s4 : qEq (qMul (qSub btsqC2_3 btsqCHalf) (qMul a a)) (qMul btsqC6 (qMul a a)) :=
    bt2_qMul_congr_left
      (by decide : qEq (qSub btsqC2_3 btsqCHalf) btsqC6)
  have s5 : qEq (qMul btsqC6 (qMul a a)) (qMul (qMul a a) btsqC6) :=
    bt2_qMul_comm btsqC6 (qMul a a)
  have inner : qEq (qAdd (qNeg (qMul (qMul a a) btsqCHalf)) (qMul (qMul a a) btsqC2_3))
      (qMul (qMul a a) btsqC6) :=
    bt2_qEq_trans s1 (bt2_qEq_trans s2 (bt2_qEq_trans s3 (bt2_qEq_trans s4 s5)))
  exact bt2_qEq_trans
    (bt2_qAdd_assoc qOne (qNeg (qMul (qMul a a) btsqCHalf)) (qMul (qMul a a) btsqC2_3))
    (bt2_qAdd_congr_right (a := qOne) inner)

/-- The relaxed cosine bracket: at a negative argument of the window every odd truncation
is at most 1 - a. -/
theorem btsq_cosSum_odd_le_one_sub (a : RatV3) (ha : qLt a qZero)
    (h4 : qLe (bt3Ratio (-4) 1 (by decide)) a)
    (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    forall n, qLe (cosSum (2 * n + 1) a) (qSub qOne a) := by
  intro n
  have hE1 := btsqE_one_le a h16
  have hneg : qLe (qMul (qMul a a) btsqC6) (qNeg a) :=
    bt2m_qLe_congr (bt2_qNeg_neg (qMul (qMul a a) btsqC6)) (bt2_qEq_refl (qNeg a))
      (bt2m_qLe_neg (btsq_neg_le_self a ha h4))
  have hle1 : qLe (qAdd (cosSum 1 a) (btsqE 1 a)) (qSub qOne a) :=
    bt2_qLe_trans
      (bt2m_qLe_congr
        (bt2_qAdd_congr_left (a := qSub qOne (qMul (qMul a a) btsqCHalf))
          (a' := cosSum 1 a) (b := btsqE 1 a) (bt2_qEq_symm (btsq_cosSum_one a)))
        (bt2_qEq_refl (qAdd (qSub qOne (qMul (qMul a a) btsqCHalf))
          (qMul (qMul a a) btsqC2_3)))
        (bt2m_qLe_add_left hE1))
      (bt2m_qLe_congr (bt2_qEq_symm (btsq_cos_sum_shift a)) (bt2_qEq_refl (qSub qOne a))
        (bt2m_qLe_add_left hneg))
  cases n with
  | zero => exact bt2_qLe_trans (bt2m_qLe_self_add (btsqE_nonneg 1 a)) hle1
  | succ m =>
    exact bt2_qLe_trans
      (bt2_qLe_trans (bt2m_qLe_self_add (btsqE_nonneg (m + 2) a)) (btsq_cosSum_inv a h16 m))
      hle1

/-- 1 - a - (b - a) = 1 - b. -/
theorem btsq_origin_sub_shift (a b : RatV3) :
    qEq (qSub (qSub qOne a) (qSub b a)) (qSub qOne b) := by
  have hc : qEq (qAdd (qNeg a) a) qZero :=
    bt2_qEq_trans (bt2_qAdd_comm (qNeg a) a) (bt2_qAdd_neg a)
  have inner : qEq (qAdd (qNeg a) (qAdd (qNeg b) a)) (qNeg b) :=
    bt2_qEq_trans
      (bt2_qEq_symm (bt2_qAdd_assoc (qNeg a) (qNeg b) a))
      (bt2_qEq_trans
        (bt2_qAdd_congr_left (bt2_qAdd_comm (qNeg a) (qNeg b)))
        (bt2_qEq_trans (bt2_qAdd_assoc (qNeg b) (qNeg a) a)
          (bt2_qEq_trans (bt2_qAdd_congr_right (a := qNeg b) hc) (bt2_qAdd_zero (qNeg b)))))
  have hneg : qEq (qNeg (qSub b a)) (qAdd (qNeg b) a) :=
    bt2_qEq_trans (bt2m_qNeg_add b (qNeg a))
      (bt2_qAdd_congr_right (a := qNeg b) (b := qNeg (qNeg a)) (b' := a) (bt2_qNeg_neg a))
  exact bt2_qEq_trans
    (bt2_qAdd_congr_right (a := qAdd qOne (qNeg a)) hneg)
    (bt2_qEq_trans (bt2_qAdd_assoc qOne (qNeg a) (qAdd (qNeg b) a))
      (bt2_qAdd_congr_right (a := qOne) inner))

/-- The subset direction of cEq (cosCut zero) (ofRat 1) from the relaxed bracket. -/
theorem btsq_origin_cos_le_w2
    (hcos : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (cosRatCut a) (ofRat (qSub qOne a))) :
    forall q, (cosCut zero).L q -> qLt q qOne := by
  intro q hq
  obtain ⟨a, b, ha4, _hb4, ha, hb, hcq⟩ := hq
  have hb0 : qLe qZero b := bt2_qLe_of_upper qZero b hb
  have h1 : qLt (qAdd q (qSub b a)) (qSub qOne a) := hcos a ha4 ha _ hcq
  have h2 : qLt q (qSub (qSub qOne a) (qSub b a)) :=
    (bt2_qLt_sub_right_iff (a := q) (b := qSub qOne a) (c := qSub b a)).mpr h1
  exact bt2n_qLt_of_qLt_of_qLe q (qSub (qSub qOne a) (qSub b a)) qOne h2
    (bt2_qLe_trans (bt2m_qLe_of_qEq (btsq_origin_sub_shift a b)) (btsq_le_qSub_self hb0))

/-- The relaxed bracket, cut level. -/
theorem btsq_origin_cEq_w2
    (hcos : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (cosRatCut a) (ofRat (qSub qOne a)))
    (hsin : forall a : RatV3, qLe (bt3Ratio (-4) 1 (by decide)) a -> qLt a qZero ->
      cLe (sinRatCut a) (ofRat (qNeg a))) :
    cpxEq (expI zero) cpxOne := by
  have hre : cEq (cosCut zero) (ofRat qOne) :=
    fun q => ⟨btsq_origin_cos_le_w2 hcos q, btsq_origin_cos_ge q⟩
  have him : cEq (sinCut zero) zero :=
    fun q => ⟨btsq_origin_sin_le_w hsin q, btsq_origin_sin_ge q⟩
  show cEq (cosCut zero) (ofRat qOne) ∧ cEq (sinCut zero) zero
  exact ⟨hre, him⟩

/-- T.BT.3.2 at the origin. -/
theorem T_BT_3_2_origin : T_BT_3_2_origin_stmt :=
  btsq_origin_cEq_w2
    (fun a h4 ha => btsq_cosRatCut_le_of a (qSub qOne a) (btsq_cosSum_odd_le_one_sub a ha h4
      (btsq_window_of_bracket a h4 ha)))
    (fun a h4 ha => btsq_sinRatCut_le_of_neg a (qNeg a)
      (fun hle => bt2m_not_qLt_of_qLe hle ha)
      (btsq_sinSum_even_le_neg a ha (btsq_window_of_bracket a h4 ha)))


end Qubiticks
