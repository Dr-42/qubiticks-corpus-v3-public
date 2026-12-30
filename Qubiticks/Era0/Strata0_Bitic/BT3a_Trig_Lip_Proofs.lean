import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Proofs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
T.BT.3.2 — the exact (constant one) Lipschitz bound for the rational cosine and sine cuts,
from the cut-level addition identity taken as a hypothesis.

The argument is the midpoint one.  For x <= y put m := (x + y) / 2 and d := (y - x) / 2, so
that m + d = y and m - d = x.  The addition identity at the pairs (m, d) and (m, -d), together
with the parity of both cuts, expresses

  cos y = cos m cos d - sin m sin d        cos x = cos m cos d + sin m sin d
  sin y = sin m cos d + cos m sin d        sin x = sin m cos d - cos m sin d

as cut equalities.  Both cuts are bracketed to a one-sided width delta, the products of two cut
brackets are bracketed by the quantitative product lemma, and the two spreads are estimated by
|sin m| <= 1, |cos m| <= 1 and |sin d| <= d.  Nothing here selects a truncation index: the whole
content is the rational inequality |cos y - cos x| <= y - x and |sin y - sin x| <= y - x.
-/

namespace Qubiticks

/-! ### 1. Rational bookkeeping -/

/-- Four times four is sixteen. -/
theorem btl6_four_sq : qEq (qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) (qOfInt (16 : Int)) := by
  decide

/-- The double negation of four. -/
theorem btl6_neg_neg_four :
    qEq (qNeg (qNeg (qOfInt (4 : Int)))) (qOfInt (4 : Int)) := by decide

/-- Four is positive. -/
theorem btl6_zero_lt_four : qLt qZero (qOfInt (4 : Int)) := by decide

/-- Two is below the product-bound constant. -/
theorem btl6_two_lt_M : qLt qTwo (qOfInt (128 : Int)) := by decide

/-- One is below the product-bound constant. -/
theorem btl6_one_lt_M0 : qLt qOne (qOfInt (128 : Int)) := by decide

/-- The step is below the product-bound constant. -/
theorem btl6_one_lt_M (δ : RatV3) (h : qLt δ qOne) : qLt δ (qOfInt (128 : Int)) :=
  bt2_qLt_trans h btl6_one_lt_M0

/-- **The square bound gives the window.**  A share whose square is at most sixteen lies between
minus four and four. -/
theorem btl6_sq16_bounds (z : RatV3) (h : qLe (qMul z z) (qOfInt (16 : Int))) :
    qLe (qNeg (qOfInt (4 : Int))) z ∧ qLe z (qOfInt (4 : Int)) := by
  have h40 : qLt qZero (qOfInt (4 : Int)) := btl6_zero_lt_four
  have hnn : qEq (qMul (qNeg z) (qNeg z)) (qMul z z) := bt2n_qMul_neg_neg z
  constructor
  · have hcf : ¬ qLt z (qNeg (qOfInt (4 : Int))) := by
      intro hlt
      have h4 : qLt (qOfInt (4 : Int)) (qNeg z) := by
        have h' : qLt (qNeg (qNeg (qOfInt (4 : Int)))) (qNeg z) := bt2_qNeg_lt_neg hlt
        exact (bt2_qLt_congr_left btl6_neg_neg_four).mp h'
      have hs : qLt (qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) (qMul (qNeg z) (qNeg z)) :=
        bt2_qMul_lt_mul_pos h40 h4 h40 h4
      have hs1 : qLt (qOfInt (16 : Int)) (qMul (qNeg z) (qNeg z)) :=
        (bt2_qLt_congr_left btl6_four_sq).mp hs
      have hs2 : qLt (qOfInt (16 : Int)) (qMul z z) := (bt2_qLt_congr_right hnn).mp hs1
      exact bt2m_not_qLt_of_qLe h hs2
    exact bt2_qLe_of_not_lt hcf
  · have hcf : ¬ qLt (qOfInt (4 : Int)) z := by
      intro hlt
      have hs : qLt (qMul (qOfInt (4 : Int)) (qOfInt (4 : Int))) (qMul z z) :=
        bt2_qMul_lt_mul_pos h40 hlt h40 hlt
      have hs1 : qLt (qOfInt (16 : Int)) (qMul z z) := (bt2_qLt_congr_left btl6_four_sq).mp hs
      exact bt2m_not_qLt_of_qLe h hs1
    exact bt2_qLe_of_not_lt hcf

/-- The half of a non-negative share is non-negative. -/
theorem btl6_half_nonneg (e : RatV3) (h : qLe qZero e) : qLe qZero (qMul qHalf e) :=
  bt2m_qLe_mul_nonneg bt2n_half_nonneg h

/-- Halving is monotone. -/
theorem btl6_half_mono {a b : RatV3} (h : qLe a b) : qLe (qMul qHalf a) (qMul qHalf b) :=
  bt2m_qLe_mul_left h bt2n_half_nonneg

/-- The half of a gap of two window points is at most four. -/
theorem btl6_half_gap_le_four (x y : RatV3) (hxlo : qLe (qNeg (qOfInt (4 : Int))) x)
    (hyhi : qLe y (qOfInt (4 : Int))) : qLe (qMul qHalf (qSub y x)) (qOfInt (4 : Int)) := by
  have hnx : qLe (qNeg x) (qOfInt (4 : Int)) := by
    have h' : qLe (qNeg x) (qNeg (qNeg (qOfInt (4 : Int)))) := bt2_qLe_neg hxlo
    exact bt2m_qLe_congr (bt2n_qEq_refl _) btl6_neg_neg_four h'
  have h2 : qLe (qSub y x) (qAdd (qOfInt (4 : Int)) (qOfInt (4 : Int))) :=
    bt2m_v_qLe_add2 hyhi hnx
  have h3 : qLe (qAdd (qOfInt (4 : Int)) (qOfInt (4 : Int))) (qOfInt (8 : Int)) := by decide
  have h4 : qLe (qSub y x) (qOfInt (8 : Int)) := bt2_qLe_trans h2 h3
  have h5 : qLe (qMul qHalf (qSub y x)) (qMul qHalf (qOfInt (8 : Int))) := btl6_half_mono h4
  have h6 : qLe (qMul qHalf (qOfInt (8 : Int))) (qOfInt (4 : Int)) := by decide
  exact bt2_qLe_trans h5 h6

/-- **m + d = y** for the midpoint. -/
theorem btl6_mid_add (x y : RatV3) :
    qEq (qAdd (qMul qHalf (qAdd x y)) (qMul qHalf (qSub y x))) y := by
  have h1 : qEq (qAdd (qMul qHalf (qAdd x y)) (qMul qHalf (qSub y x)))
      (qAdd (qAdd x (qMul qHalf (qSub y x))) (qMul qHalf (qSub y x))) :=
    bt2_qAdd_congr_left (bt2n_qEq_symm _ _ (bt2m_add_half_gap x y))
  have h2 : qEq (qAdd (qAdd x (qMul qHalf (qSub y x))) (qMul qHalf (qSub y x)))
      (qAdd x (qSub y x)) := bt2_qAdd_half_half x (qSub y x)
  have h3 : qEq (qAdd x (qSub y x)) y := bt2_qAdd_sub_self x y
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 h3)

/-- **m - d = x** for the midpoint. -/
theorem btl6_mid_sub (x y : RatV3) :
    qEq (qAdd (qMul qHalf (qAdd x y)) (qNeg (qMul qHalf (qSub y x)))) x := by
  have h1 : qEq (qAdd (qMul qHalf (qAdd x y)) (qNeg (qMul qHalf (qSub y x))))
      (qAdd (qAdd x (qMul qHalf (qSub y x))) (qNeg (qMul qHalf (qSub y x)))) :=
    bt2_qAdd_congr_left (bt2n_qEq_symm _ _ (bt2m_add_half_gap x y))
  have h2 : qEq (qAdd (qAdd x (qMul qHalf (qSub y x))) (qNeg (qMul qHalf (qSub y x))))
      (qAdd x (qAdd (qMul qHalf (qSub y x)) (qNeg (qMul qHalf (qSub y x))))) :=
    bt2_qAdd_assoc x (qMul qHalf (qSub y x)) (qNeg (qMul qHalf (qSub y x)))
  have h3 : qEq (qAdd x (qAdd (qMul qHalf (qSub y x)) (qNeg (qMul qHalf (qSub y x)))))
      (qAdd x qZero) :=
    bt2_qAdd_congr_right (bt2_qAdd_neg (qMul qHalf (qSub y x)))
  have h4 : qEq (qAdd x qZero) x := bt2_qAdd_zero x
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 (bt2_qEq_trans h3 h4))

/-- The midpoint is at least the lower point. -/
theorem btl6_x_le_mid (x y : RatV3) (hxy : qLe x y) : qLe x (qMul qHalf (qAdd x y)) := by
  have hd0 : qLe qZero (qMul qHalf (qSub y x)) :=
    btl6_half_nonneg (qSub y x) (bt2m_qLe_zero_sub hxy)
  have ha : qLe x (qAdd (qMul qHalf (qSub y x)) x) :=
    bt2n_qLe_add_nonneg_left (qMul qHalf (qSub y x)) x hd0
  have hb : qLe (qAdd (qMul qHalf (qSub y x)) x) (qMul qHalf (qAdd x y)) :=
    bt2m_qLe_of_qEq (bt2_qEq_trans (bt2_qAdd_comm (qMul qHalf (qSub y x)) x)
      (bt2m_add_half_gap x y))
  exact bt2_qLe_trans ha hb

/-- The midpoint is at most the upper point. -/
theorem btl6_mid_le_y (x y : RatV3) (hxy : qLe x y) : qLe (qMul qHalf (qAdd x y)) y := by
  have hd0 : qLe qZero (qMul qHalf (qSub y x)) :=
    btl6_half_nonneg (qSub y x) (bt2m_qLe_zero_sub hxy)
  have ha : qLe (qMul qHalf (qAdd x y)) (qAdd (qMul qHalf (qSub y x)) (qMul qHalf (qAdd x y))) :=
    bt2n_qLe_add_nonneg_left (qMul qHalf (qSub y x)) (qMul qHalf (qAdd x y)) hd0
  have hb : qEq (qAdd (qMul qHalf (qSub y x)) (qMul qHalf (qAdd x y)))
      (qAdd (qMul qHalf (qAdd x y)) (qMul qHalf (qSub y x))) :=
    bt2_qAdd_comm (qMul qHalf (qSub y x)) (qMul qHalf (qAdd x y))
  exact bt2_qLe_trans ha (bt2_qLe_trans (bt2m_qLe_of_qEq hb) (bt2m_qLe_of_qEq (btl6_mid_add x y)))

/-! ### 2. Multiples of the step delta -/

/-- a * delta + b * delta = (a + b) * delta. -/
theorem btl6_mul_add (a b : Int) (δ : RatV3) :
    qEq (qAdd (qMul (qOfInt a) δ) (qMul (qOfInt b) δ)) (qMul (qOfInt (a + b)) δ) := by
  have hkey : qEq (qAdd (qOfInt a) (qOfInt b)) (qOfInt (a + b)) := by
    simp only [qEq, qAdd, qOfInt, Int.mul_one, Int.one_mul]
    omega
  have h1 : qEq (qAdd (qMul (qOfInt a) δ) (qMul (qOfInt b) δ))
      (qAdd (qMul δ (qOfInt a)) (qMul δ (qOfInt b))) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qMul_comm (qOfInt a) δ))
      (bt2_qAdd_congr_right (bt2_qMul_comm (qOfInt b) δ))
  have h2 : qEq (qAdd (qMul δ (qOfInt a)) (qMul δ (qOfInt b)))
      (qMul δ (qAdd (qOfInt a) (qOfInt b))) :=
    bt2n_qEq_symm _ _ (bt2_qMul_distrib δ (qOfInt a) (qOfInt b))
  have h3 : qEq (qMul δ (qAdd (qOfInt a) (qOfInt b))) (qMul δ (qOfInt (a + b))) :=
    bt2_qMul_congr_right hkey
  have h4 : qEq (qMul δ (qOfInt (a + b))) (qMul (qOfInt (a + b)) δ) :=
    bt2_qMul_comm δ (qOfInt (a + b))
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 (bt2_qEq_trans h3 h4))

/-- a * delta is monotone in the integer coefficient. -/
theorem btl6_mul_mono (a b : Int) (δ : RatV3) (h0 : qLe qZero δ) (hab : a ≤ b) :
    qLe (qMul (qOfInt a) δ) (qMul (qOfInt b) δ) := by
  have hab' : qLe (qOfInt a) (qOfInt b) := by
    simp only [qLe, qOfInt, Int.mul_one]
    omega
  exact bt2m_qLe_mul_right hab' h0

/-- The product-bracket error of one cut product, at the fixed bound sixty-four. -/
def bt6Eta (δ : RatV3) : RatV3 := qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) δ)

/-- The product-bracket error is 512 * delta. -/
theorem btl6_eta_eq (δ : RatV3) : qEq (bt6Eta δ) (qMul (qOfInt (1024 : Int)) δ) :=
  bt2n_of_mul3 8 128 δ

/-- Twice the product-bracket error is 1024 * delta. -/
theorem btl6_eta_two (δ : RatV3) :
    qEq (qAdd (bt6Eta δ) (bt6Eta δ)) (qMul (qOfInt (2048 : Int)) δ) := by
  have h1 : qEq (qAdd (bt6Eta δ) (bt6Eta δ))
      (qAdd (qMul (qOfInt (1024 : Int)) δ) (qMul (qOfInt (1024 : Int)) δ)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (btl6_eta_eq δ)) (bt2_qAdd_congr_right (btl6_eta_eq δ))
  exact bt2_qEq_trans h1 (btl6_mul_add 1024 1024 δ)

/-- Four times the product-bracket error is 2048 * delta. -/
theorem btl6_eta_four (δ : RatV3) :
    qEq (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))
      (qMul (qOfInt (4096 : Int)) δ) := by
  have h1 : qEq (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))
      (qAdd (qMul (qOfInt (2048 : Int)) δ) (qMul (qOfInt (2048 : Int)) δ)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (btl6_eta_two δ)) (bt2_qAdd_congr_right (btl6_eta_two δ))
  exact bt2_qEq_trans h1 (btl6_mul_add 2048 2048 δ)

/-! ### 3. Centres and spreads -/

/-- One plus one is two. -/
theorem btl6_one_add_one : qEq (qAdd qOne qOne) qTwo := by decide

/-- The negation of a non-positive share is non-negative. -/
theorem btl6_neg_nonneg {a : RatV3} (h : qLe a qZero) : qLe qZero (qNeg a) :=
  bt2m_qLe_congr (bt2n_qEq_symm _ _ bt2_qNeg_zero) (bt2n_qEq_refl _) (bt2_qLe_neg h)

/-- **A bracket centre is inside the window.**  A cut bracketed within one delta and lying
inside the unit cut is centred within the product bound. -/
theorem btl6_center_lt (A : Cut) (x δ : RatV3)
    (hlo : cLe (ofRat x) A) (hup : cLe A (ofRat (qAdd x δ)))
    (h1 : cLe A (ofRat qOne)) (h2 : cLe (ofRat (qNeg qOne)) A)
    (hδ0 : qLt qZero δ) (hδ1 : qLt δ qOne) :
    qLt x (qOfInt (128 : Int)) ∧ qLt (qNeg (qOfInt (128 : Int))) x := by
  have hsub : qLt (qSub x qOne) x := bt2_qSub_one x
  have hmemA : A.L (qSub x qOne) := hlo (qSub x qOne) hsub
  constructor
  · have hq : qLt (qSub x qOne) qOne := h1 (qSub x qOne) hmemA
    have hx : qLt x (qAdd qOne qOne) := (bt2_qLt_sub_iff (q := x) (u := qOne) (y := qOne)).mp hq
    have hx2 : qLt x qTwo := (bt2_qLt_congr_right btl6_one_add_one).mp hx
    exact bt2_qLt_trans hx2 btl6_two_lt_M
  · have htwo : qLt (qNeg qTwo) (qNeg qOne) := by decide
    have hmemA2 : A.L (qNeg qTwo) := h2 (qNeg qTwo) htwo
    have hq : qLt (qNeg qTwo) (qAdd x δ) := hup (qNeg qTwo) hmemA2
    have hq' : qLt (qSub (qNeg qTwo) δ) x := by
      refine (bt2_qLt_sub_iff (q := qNeg qTwo) (u := δ) (y := x)).mpr ?_
      exact (bt2_qLt_congr_right (bt2_qAdd_comm x δ)).mp hq
    have hstep : qLt (qNeg (qOfInt (128 : Int))) (qSub (qNeg qTwo) δ) := by
      have hlt : qLt (qNeg (qOfInt (128 : Int))) (qAdd (qNeg qTwo) (qNeg qOne)) := by decide
      have hmid : qLt (qAdd (qNeg qTwo) (qNeg qOne)) (qAdd (qNeg qTwo) (qNeg δ)) :=
        bt2_qLt_add_left (bt2_qNeg_lt_neg hδ1)
      exact bt2_qLt_trans hlt hmid
    exact bt2_qLt_trans hstep hq'

/-- **The two-bound product estimate.**  If |x| <= M1 and |y| <= M2 then |x y| <= M1 M2. -/
theorem btl6_mul_abs_two {x y M1 M2 : RatV3} (hM1 : qLe qZero M1) (hM2 : qLe qZero M2)
    (hx : qLe (qNeg M1) x) (hx' : qLe x M1) (hy : qLe (qNeg M2) y) (hy' : qLe y M2) :
    qLe (qMul x y) (qMul M1 M2) ∧ qLe (qNeg (qMul M1 M2)) (qMul x y) := by
  have hpos : qLe qZero (qMul M1 M2) := bt2m_qLe_mul_nonneg hM1 hM2
  have hnegpos : qLe (qNeg (qMul M1 M2)) qZero :=
    bt2m_qLe_congr (bt2n_qEq_refl _) bt2_qNeg_zero (bt2_qLe_neg hpos)
  have hnxle : qLe (qNeg x) M1 :=
    bt2_qLe_trans (bt2_qLe_neg hx) (bt2m_qLe_of_qEq (bt2_qNeg_neg M1))
  have hnylo : qLe (qNeg M2) (qNeg y) := bt2_qLe_neg hy'
  have hnyle : qLe (qNeg y) M2 :=
    bt2_qLe_trans (bt2_qLe_neg hy) (bt2m_qLe_of_qEq (bt2_qNeg_neg M2))
  have hnn : qEq (qMul (qNeg x) (qNeg y)) (qMul x y) := bt2m_qMul_neg_neg x y
  have key : ∀ a b : RatV3, qLe qZero a → qLe a M1 → qLe qZero b → qLe b M2 →
      qLe (qMul a b) (qMul M1 M2) :=
    fun a b ha0 ha hb0 hb => bt2m_prod_bound hM1 ha hb0 hb
  have hzeroR : qEq (qMul qZero y) qZero :=
    bt2_qEq_trans (bt2_qMul_comm qZero y) (bt2m_qMul_zero_right y)
  have hzeroL : qEq (qMul x qZero) qZero := bt2m_qMul_zero_right x
  constructor
  · by_cases hx0 : qLe qZero x
    · by_cases hy0 : qLe qZero y
      · exact key x y hx0 hx' hy0 hy'
      · have hyneg : qLe y qZero := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe hy0)
        have h1 : qLe (qMul x y) qZero :=
          bt2m_qLe_congr (bt2n_qEq_refl _) hzeroL (bt2m_qLe_mul_left hyneg hx0)
        exact bt2_qLe_trans h1 hpos
    · have hxneg : qLe x qZero := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe hx0)
      by_cases hy0 : qLe qZero y
      · have h1 : qLe (qMul x y) qZero :=
          bt2m_qLe_congr (bt2n_qEq_refl _) hzeroR (bt2m_qLe_mul_right hxneg hy0)
        exact bt2_qLe_trans h1 hpos
      · have hyneg : qLe y qZero := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe hy0)
        have h1 : qLe (qMul (qNeg x) (qNeg y)) (qMul M1 M2) :=
          key (qNeg x) (qNeg y) (btl6_neg_nonneg hxneg) hnxle (btl6_neg_nonneg hyneg) hnyle
        exact bt2m_qLe_congr hnn (bt2n_qEq_refl _) h1
  · by_cases hx0 : qLe qZero x
    · by_cases hy0 : qLe qZero y
      · exact bt2_qLe_trans hnegpos (bt2m_qLe_mul_nonneg hx0 hy0)
      · have hyneg : qLe y qZero := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe hy0)
        have h1 : qLe (qMul x (qNeg y)) (qMul M1 M2) :=
          key x (qNeg y) hx0 hx' (btl6_neg_nonneg hyneg) hnyle
        have h2 : qLe (qNeg (qMul M1 M2)) (qNeg (qMul x (qNeg y))) := bt2_qLe_neg h1
        exact bt2m_qLe_congr (bt2n_qEq_refl _) (bt2m_qNeg_mul_neg x y) h2
    · have hxneg : qLe x qZero := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe hx0)
      by_cases hy0 : qLe qZero y
      · have h1 : qLe (qMul (qNeg x) y) (qMul M1 M2) :=
          key (qNeg x) y (btl6_neg_nonneg hxneg) hnxle hy0 hy'
        have h2 : qLe (qNeg (qMul M1 M2)) (qNeg (qMul (qNeg x) y)) := bt2_qLe_neg h1
        have h3 : qEq (qNeg (qMul (qNeg x) y)) (qMul x y) :=
          bt2_qEq_trans (bt2m_qNeg_congr (bt2m_qMul_neg_left x y)) (bt2_qNeg_neg (qMul x y))
        exact bt2m_qLe_congr (bt2n_qEq_refl _) h3 h2
      · have hyneg : qLe y qZero := bt2m_qLe_of_lt (btsq_qLt_of_not_qLe hy0)
        have h0 : qLe qZero (qMul x y) :=
          bt2m_qLe_congr (bt2n_qEq_refl _) hnn
            (bt2m_qLe_mul_nonneg (btl6_neg_nonneg hxneg) (btl6_neg_nonneg hyneg))
        exact bt2_qLe_trans hnegpos h0

/-! ### 4. The membership shift, the spread estimates and the step budget -/

/-- Three multiples of the step combine. -/
theorem btl6_three_add (a b c : Int) (δ : RatV3) :
    qEq (qAdd (qAdd (qMul (qOfInt a) δ) (qMul (qOfInt b) δ)) (qMul (qOfInt c) δ))
      (qMul (qOfInt (a + b + c)) δ) :=
  bt2_qEq_trans (bt2_qAdd_congr_left (btl6_mul_add a b δ)) (btl6_mul_add (a + b) c δ)

/-- A non-positive difference gives an inequality. -/
theorem btl6_qLe_of_sub_nonpos {a b : RatV3} (h : qLe (qSub a b) qZero) : qLe a b := by
  have h1 : qLe (qAdd (qSub a b) b) (qAdd qZero b) := bt2m_qLe_add_right h
  have h2 : qEq (qAdd (qSub a b) b) a := bt2n_qAdd_qSub_cancel a b
  have h3 : qEq (qAdd qZero b) b :=
    bt2_qEq_trans (bt2_qAdd_comm qZero b) (bt2_qAdd_zero b)
  exact bt2m_qLe_congr h2 h3 h1

/-- **The membership shift.**  If the starting cut is bracketed below Uy, the target cut holds
every share below Lx, and Uy - Lx is at most the gap r' - r plus the shift yx, then the shift
of r by yx still lies in the target cut. -/
theorem btl6_shift {Cx Cy : Cut} {r r' Uy Lx yx : RatV3}
    (hmem : Cy.L r') (hUy : cLe Cy (ofRat Uy)) (hLx : cLe (ofRat Lx) Cx)
    (hkey : qLe (qAdd (qSub (qSub Uy (qSub r' r)) yx) (qNeg Lx)) qZero) :
    Cx.L (qSub r yx) := by
  have hr'U : qLt r' Uy := hUy r' hmem
  have h1 : qLt (qSub (qSub r' (qSub r' r)) yx) (qSub (qSub Uy (qSub r' r)) yx) :=
    bt2_qSub_lt_sub (x := yx) (bt2_qSub_lt_sub (x := qSub r' r) hr'U)
  have he : qEq (qSub r yx) (qSub (qSub r' (qSub r' r)) yx) :=
    btl2_qSub_congr_left (bt2n_qEq_symm _ _ (bt2n_qSub_sub_self r' r))
  have h2 : qLt (qSub r yx) (qSub (qSub Uy (qSub r' r)) yx) := (bt2_qLt_congr_left he).mpr h1
  exact hLx (qSub r yx) (bt2_qLt_of_lt_le h2 (btl6_qLe_of_sub_nonpos hkey))

/-- The bracket difference of the shift is the centre difference less the gap and the shift. -/
theorem btl6_key_bridge (Ay Ax W eps yx : RatV3) :
    qEq (qAdd (qSub (qSub (qAdd Ay W) eps) yx) (qNeg (qSub Ax W)))
      (qAdd (qAdd (qSub Ay Ax) (qAdd W W)) (qNeg (qAdd eps yx))) := by
  simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- **The step budget.**  A centre difference bounded by gap plus w plus twice the width, and a
budget w plus twice the width within eps, put the shifted bracket difference below zero. -/
theorem btl6_final {e w W eps yx : RatV3}
    (he : qLe e (qAdd yx (qAdd w (qAdd W W))))
    (hsmall : qLe (qAdd w (qAdd W W)) eps) :
    qLe (qAdd e (qNeg (qAdd eps yx))) qZero := by
  have h1 : qLe (qAdd e (qNeg (qAdd eps yx)))
      (qAdd (qAdd yx (qAdd w (qAdd W W))) (qNeg (qAdd eps yx))) := bt2m_qLe_add_right he
  have h2a : qLe (qAdd yx (qAdd w (qAdd W W))) (qAdd yx eps) := bt2m_qLe_add_left hsmall
  have h2 : qLe (qAdd (qAdd yx (qAdd w (qAdd W W))) (qNeg (qAdd eps yx)))
      (qAdd (qAdd yx eps) (qNeg (qAdd eps yx))) := bt2m_qLe_add_right h2a
  have e1 : qEq (qAdd (qAdd yx eps) (qNeg (qAdd eps yx)))
      (qAdd (qAdd yx eps) (qNeg (qAdd yx eps))) :=
    bt2_qAdd_congr_right (bt2m_qNeg_congr (bt2_qAdd_comm eps yx))
  have h3 : qEq (qAdd (qAdd yx eps) (qNeg (qAdd eps yx))) qZero :=
    bt2_qEq_trans e1 (bt2_qAdd_neg (qAdd yx eps))
  exact bt2m_qLe_congr (bt2n_qEq_refl _) h3 (bt2_qLe_trans h1 h2)

/-- One times a share. -/
theorem btl6_lip_one_mul (a : RatV3) : qEq (qMul qOne a) a :=
  bt2_qEq_trans (bt2_qMul_comm qOne a) (bt2_qMul_one a)

/-- Congruence of sums in both arguments. -/
theorem btl6_add_congr {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') :=
  bt2_qEq_trans (bt2_qAdd_congr_left h1) (bt2_qAdd_congr_right h2)

/-- Twice the product of the two bracket bounds is at most the gap plus twelve steps. -/
theorem btl6_spread_two (d δ : RatV3) (hd0 : qLe qZero d) (hd4 : qLe d (qOfInt (4 : Int)))
    (hδ0 : qLe qZero δ) (hδ1 : qLe δ qOne) :
    qLe (qAdd (qMul (qAdd qOne δ) (qAdd d δ)) (qMul (qAdd qOne δ) (qAdd d δ)))
      (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ)) := by
  have hsq : qEq (qMul (qAdd qOne δ) (qAdd d δ))
      (qAdd (qAdd (qAdd d δ) (qMul δ d)) (qMul δ δ)) := by
    have s1 : qEq (qMul (qAdd qOne δ) (qAdd d δ))
        (qAdd (qMul (qAdd qOne δ) d) (qMul (qAdd qOne δ) δ)) :=
      bt2_qMul_distrib (qAdd qOne δ) d δ
    have s2 : qEq (qMul (qAdd qOne δ) d) (qAdd (qMul qOne d) (qMul δ d)) :=
      bt2m_qAdd_mul qOne δ d
    have s3 : qEq (qMul (qAdd qOne δ) δ) (qAdd (qMul qOne δ) (qMul δ δ)) :=
      bt2m_qAdd_mul qOne δ δ
    have s4 : qEq (qMul qOne d) d := btl6_lip_one_mul d
    have s5 : qEq (qMul qOne δ) δ := btl6_lip_one_mul δ
    have t1 : qEq (qAdd (qMul (qAdd qOne δ) d) (qMul (qAdd qOne δ) δ))
        (qAdd (qAdd (qMul qOne d) (qMul δ d)) (qAdd (qMul qOne δ) (qMul δ δ))) :=
      btl6_add_congr s2 s3
    have t2 : qEq (qAdd (qAdd (qMul qOne d) (qMul δ d)) (qAdd (qMul qOne δ) (qMul δ δ)))
        (qAdd (qAdd d (qMul δ d)) (qAdd δ (qMul δ δ))) :=
      btl6_add_congr (bt2_qAdd_congr_left s4) (bt2_qAdd_congr_left s5)
    have t3 : qEq (qAdd (qAdd d (qMul δ d)) (qAdd δ (qMul δ δ)))
        (qAdd (qAdd (qAdd d δ) (qMul δ d)) (qMul δ δ)) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact bt2_qEq_trans s1 (bt2_qEq_trans t1 (bt2_qEq_trans t2 t3))
  have h1 : qLe (qMul δ d) (qMul (qOfInt (4 : Int)) δ) :=
    bt2_qLe_trans (bt2m_qLe_mul_left hd4 hδ0)
      (bt2m_qLe_of_qEq (bt2_qMul_comm δ (qOfInt (4 : Int))))
  have h2 : qLe (qMul δ δ) (qMul qOne δ) :=
    bt2_qLe_trans (bt2m_qLe_mul_left hδ1 hδ0) (bt2m_qLe_of_qEq (bt2_qMul_comm δ qOne))
  have hA : qLe (qAdd (qAdd (qAdd d δ) (qMul δ d)) (qMul δ δ))
      (qAdd (qAdd (qAdd d δ) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2m_qLe_of_qEq (bt2n_qEq_refl _)) h1) h2
  have hB : qLe (qAdd (qAdd (qAdd d δ) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ))
      (qAdd d (qMul (qOfInt (6 : Int)) δ)) := by
    have e1 : qEq (qAdd (qAdd (qAdd d δ) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ))
        (qAdd (qAdd (qAdd d (qMul qOne δ)) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ)) :=
      bt2_qAdd_congr_left (bt2_qAdd_congr_left (bt2_qAdd_congr_right (bt2n_qEq_symm _ _ (btl6_lip_one_mul δ))))
    have e2 : qEq (qAdd (qAdd (qAdd d (qMul qOne δ)) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ))
        (qAdd d (qAdd (qAdd (qMul qOne δ) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ))) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    have e3 : qEq (qAdd d (qAdd (qAdd (qMul qOne δ) (qMul (qOfInt (4 : Int)) δ)) (qMul qOne δ)))
        (qAdd d (qMul (qOfInt (6 : Int)) δ)) :=
      bt2_qAdd_congr_right (btl6_three_add 1 4 1 δ)
    exact bt2m_qLe_of_qEq (bt2_qEq_trans e1 (bt2_qEq_trans e2 e3))
  have h3 : qLe (qMul (qAdd qOne δ) (qAdd d δ)) (qAdd d (qMul (qOfInt (6 : Int)) δ)) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hsq) (bt2_qLe_trans hA hB)
  have h4 : qLe (qAdd (qMul (qAdd qOne δ) (qAdd d δ)) (qMul (qAdd qOne δ) (qAdd d δ)))
      (qAdd (qAdd d (qMul (qOfInt (6 : Int)) δ)) (qAdd d (qMul (qOfInt (6 : Int)) δ))) :=
    bt2m_v_qLe_add2 h3 h3
  have h5 : qLe (qAdd (qAdd d (qMul (qOfInt (6 : Int)) δ)) (qAdd d (qMul (qOfInt (6 : Int)) δ)))
      (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ)) := by
    have c1 : qEq (qAdd (qAdd d (qMul (qOfInt (6 : Int)) δ)) (qAdd d (qMul (qOfInt (6 : Int)) δ)))
        (qAdd (qAdd (qMul (qOfInt (6 : Int)) δ) (qMul (qOfInt (6 : Int)) δ)) (qAdd d d)) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    have c2 : qEq (qAdd (qAdd (qMul (qOfInt (6 : Int)) δ) (qMul (qOfInt (6 : Int)) δ)) (qAdd d d))
        (qAdd (qMul (qOfInt (12 : Int)) δ) (qAdd d d)) :=
      bt2_qAdd_congr_left (btl6_mul_add 6 6 δ)
    have c3 : qEq (qAdd (qMul (qOfInt (12 : Int)) δ) (qAdd d d))
        (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ)) := bt2_qAdd_comm _ _
    exact bt2m_qLe_of_qEq (bt2_qEq_trans c1 (bt2_qEq_trans c2 c3))
  exact bt2_qLe_trans h4 h5

/-- The lower spread estimate: minus the gap less fourteen steps is below twice the spread. -/
theorem btl6_spread_minus (x y d δ t : RatV3) (hd0 : qLe qZero d)
    (hd4 : qLe d (qOfInt (4 : Int))) (hδ0 : qLe qZero δ) (hδ1 : qLe δ qOne)
    (hmid : qEq (qAdd d d) (qSub y x))
    (hB : qLe (qNeg (qMul (qAdd qOne δ) (qAdd d δ))) t) :
    qLe (qNeg (qAdd (qSub y x) (qMul (qOfInt (14 : Int)) δ))) (qAdd t t) := by
  have hsp := btl6_spread_two d δ hd0 hd4 hδ0 hδ1
  have h1 : qLe (qAdd (qNeg (qMul (qAdd qOne δ) (qAdd d δ))) (qNeg (qMul (qAdd qOne δ) (qAdd d δ))))
      (qAdd t t) := bt2m_v_qLe_add2 hB hB
  have h2 : qEq (qAdd (qNeg (qMul (qAdd qOne δ) (qAdd d δ))) (qNeg (qMul (qAdd qOne δ) (qAdd d δ))))
      (qNeg (qAdd (qMul (qAdd qOne δ) (qAdd d δ)) (qMul (qAdd qOne δ) (qAdd d δ)))) :=
    bt2n_qEq_symm _ _ (bt2m_qNeg_add _ _)
  have h3 : qLe (qNeg (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ))) (qAdd t t) :=
    bt2_qLe_trans (bt2_qLe_neg hsp) (bt2m_qLe_congr h2 (bt2n_qEq_refl _) h1)
  have h4a : qLe (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ))
      (qAdd (qSub y x) (qMul (qOfInt (12 : Int)) δ)) :=
    bt2m_qLe_of_qEq (bt2_qAdd_congr_left hmid)
  have h4b : qLe (qAdd (qSub y x) (qMul (qOfInt (12 : Int)) δ))
      (qAdd (qSub y x) (qMul (qOfInt (14 : Int)) δ)) :=
    bt2m_qLe_add_left (btl6_mul_mono 12 14 δ hδ0 (by decide))
  exact bt2_qLe_trans (bt2_qLe_neg (bt2_qLe_trans h4a h4b)) h3

/-- The upper spread estimate: twice the spread is at most the gap plus fourteen steps. -/
theorem btl6_spread_plus (x y d δ t : RatV3)
    (hd0 : qLe qZero d) (hd4 : qLe d (qOfInt (4 : Int))) (hδ0 : qLe qZero δ) (hδ1 : qLe δ qOne)
    (hmid : qEq (qAdd d d) (qSub y x)) (hB : qLe t (qMul (qAdd qOne δ) (qAdd d δ))) :
    qLe (qAdd t t) (qAdd (qSub y x) (qMul (qOfInt (14 : Int)) δ)) := by
  have hsp := btl6_spread_two d δ hd0 hd4 hδ0 hδ1
  have h1 : qLe (qAdd t t) (qAdd (qMul (qAdd qOne δ) (qAdd d δ)) (qMul (qAdd qOne δ) (qAdd d δ))) :=
    bt2m_v_qLe_add2 hB hB
  have h3 : qLe (qAdd t t) (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ)) :=
    bt2_qLe_trans h1 hsp
  have h4a : qLe (qAdd (qAdd d d) (qMul (qOfInt (12 : Int)) δ))
      (qAdd (qSub y x) (qMul (qOfInt (12 : Int)) δ)) :=
    bt2m_qLe_of_qEq (bt2_qAdd_congr_left hmid)
  have h4b : qLe (qAdd (qSub y x) (qMul (qOfInt (12 : Int)) δ))
      (qAdd (qSub y x) (qMul (qOfInt (14 : Int)) δ)) :=
    bt2m_qLe_add_left (btl6_mul_mono 12 14 δ hδ0 (by decide))
  exact bt2_qLe_trans h3 (bt2_qLe_trans h4a h4b)

/-- **The product bracket.**  Two cut brackets of width delta bracket the product cut within the
error bt6Eta delta. -/
theorem btl6_prod_bracket (A B : Cut) (hA : IsCut A) (hB : IsCut B) (x y δ : RatV3)
    (hx : cLe (ofRat x) A) (hax : cLe A (ofRat (qAdd x δ)))
    (hy : cLe (ofRat y) B) (hby : cLe B (ofRat (qAdd y δ)))
    (hδ : qLt qZero δ) (hδ1 : qLt δ qOne)
    (hxM : qLt x (qOfInt (128 : Int))) (hxM' : qLt (qNeg (qOfInt (128 : Int))) x)
    (hyM : qLt y (qOfInt (128 : Int))) (hyM' : qLt (qNeg (qOfInt (128 : Int))) y) :
    cLe (ofRat (qSub (qMul x y) (bt6Eta δ))) (cMul A B) ∧
      cLe (cMul A B) (ofRat (qAdd (qMul x y) (bt6Eta δ))) :=
  cMul_near_ofRat A B hA hB x y δ (qOfInt (128 : Int)) hx hax hy hby hδ
    (btl6_one_lt_M δ hδ1) (by decide) hxM hxM' hyM hyM'

/-- The shifted centre: neg x - delta + delta = neg x. -/
theorem btl6_neg_shift (x δ : RatV3) : qEq (qNeg x) (qAdd (qNeg (qAdd x δ)) δ) := by
  simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The negated bracket, shifted to a bracket of width delta. -/
theorem btl6_neg_bracket (A : Cut) (x δ : RatV3) (hx : cLe (ofRat x) A)
    (hax : cLe A (ofRat (qAdd x δ))) :
    cLe (ofRat (qNeg (qAdd x δ))) (cNeg A) ∧
      cLe (cNeg A) (ofRat (qAdd (qNeg (qAdd x δ)) δ)) := by
  obtain ⟨h1, h2⟩ := cNeg_bracket hx hax
  refine ⟨h1, ?_⟩
  exact bt2_cLe_of_cEq_right (bt2n_cEq_ofRat_of_qEq _ _ (btl6_neg_shift x δ)) h2

/-- The step budget: fourteen steps plus four product errors are within a tolerance above
8192 steps. -/
theorem btl6_small (δ eps : RatV3) (hδ0 : qLe qZero δ)
    (hδeps : qLt (qMul (qOfInt (8192 : Int)) δ) eps) :
    qLe (qAdd (qMul (qOfInt (20 : Int)) δ)
      (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))) eps := by
  have e1 : qEq (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))
      (qMul (qOfInt (4096 : Int)) δ) := btl6_eta_four δ
  have e2 : qEq (qAdd (qMul (qOfInt (20 : Int)) δ)
        (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))
      (qAdd (qMul (qOfInt (20 : Int)) δ) (qMul (qOfInt (4096 : Int)) δ)) :=
    bt2_qAdd_congr_right e1
  have e3 : qEq (qAdd (qMul (qOfInt (20 : Int)) δ) (qMul (qOfInt (4096 : Int)) δ))
      (qMul (qOfInt (4116 : Int)) δ) := btl6_mul_add 20 4096 δ
  have h1 : qLe (qMul (qOfInt (4116 : Int)) δ) (qMul (qOfInt (8192 : Int)) δ) :=
    btl6_mul_mono 4116 8192 δ hδ0 (by decide)
  exact bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2_qEq_trans e2 e3)) (bt2n_qEq_refl _)
    (bt2_qLe_trans h1 (bt2_qLe_of_lt hδeps))


/-! ### 5. The exact one-Lipschitz bounds -/

/-- The shift lemma in the shape the midpoint argument needs: the two bracket centres differ by
at most the gap plus the budget. -/
theorem btl6_shift_of (Ay Ax W eps yx w : RatV3) (he : qLe (qAdd (qSub Ay Ax) (qAdd W W))
    (qAdd yx (qAdd w (qAdd W W)))) (hsmall : qLe (qAdd w (qAdd W W)) eps) :
    qLe (qAdd (qSub (qSub (qAdd Ay W) eps) yx) (qNeg (qSub Ax W))) qZero :=
  bt2m_qLe_congr (bt2n_qEq_symm _ _ (btl6_key_bridge Ay Ax W eps yx)) (bt2n_qEq_refl _)
    (btl6_final he hsmall)

/-- The lower end of a bracket whose value is at least minus one is above minus three. -/
theorem btl6_center_lo (A : Cut) (x δ : RatV3) (hb : cLe (ofRat (qNeg qOne)) A)
    (hup : cLe A (ofRat (qAdd x δ))) (hδ1 : qLt δ qOne) :
    qLt (qNeg (qOfInt (3 : Int))) x := by
  have htwo : qLt (qNeg qTwo) (qNeg qOne) := by decide
  have hmem : A.L (qNeg qTwo) := hb (qNeg qTwo) htwo
  have hq : qLt (qNeg qTwo) (qAdd x δ) := hup (qNeg qTwo) hmem
  have hq' : qLt (qSub (qNeg qTwo) δ) x := by
    refine (bt2_qLt_sub_iff (q := qNeg qTwo) (u := δ) (y := x)).mpr ?_
    exact (bt2_qLt_congr_right (bt2_qAdd_comm x δ)).mp hq
  have hstep : qLt (qNeg (qOfInt (3 : Int))) (qSub (qNeg qTwo) δ) := by
    refine (bt2_qLt_sub_right_iff (a := qNeg (qOfInt (3 : Int))) (b := qNeg qTwo) (c := δ)).mpr ?_
    have h1 : qLt (qAdd (qNeg (qOfInt (3 : Int))) δ) (qAdd (qNeg (qOfInt (3 : Int))) qOne) :=
      bt2_qLt_add_left hδ1
    have h2 : qEq (qAdd (qNeg (qOfInt (3 : Int))) qOne) (qNeg qTwo) := by decide
    exact bt2_qLt_of_lt_le h1 (bt2m_qLe_of_qEq h2)
  exact bt2_qLt_trans hstep hq'


/-- **A product bound helper: eta and the step.** -/
theorem btl6_neg_one_le (δ : RatV3) (hδ0 : qLt qZero δ) : qLt (qNeg δ) qZero :=
  bt2m_qLt_of_le_lt (bt2m_qLe_of_qEq (bt2n_qEq_refl _)) (bt2_qNeg_lt_neg hδ0)

/-- **The exact one-Lipschitz bound for the rational cosine, from the addition identity.** -/
theorem btl6_cos_lip
    (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
      qLe (qMul y y) (qOfInt (16 : Int)) →
        qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
          cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y))) : btl_lip_cos := by
  intro x y hxy hx16 hy16 r hmem
  obtain ⟨hxlo, hxhi⟩ := btl6_sq16_bounds x hx16
  obtain ⟨hylo, hyhi⟩ := btl6_sq16_bounds y hy16
  let yx := qSub y x
  let d := qMul qHalf yx
  let m := qMul qHalf (qAdd x y)
  have hmid : qEq (qAdd d d) yx := btl2_half_add_half yx
  have hd0le : qLe qZero d := btl6_half_nonneg yx (bt2m_qLe_zero_sub hxy)
  have hd4 : qLe d (qOfInt (4 : Int)) := btl6_half_gap_le_four x y hxlo hyhi
  have h4z : qLe (qNeg (qOfInt (4 : Int))) qZero := by decide
  have h16d : qLe (qMul d d) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen d (bt2_qLe_trans h4z hd0le) hd4
  have hxlem : qLe x m := btl6_x_le_mid x y hxy
  have hmley : qLe m y := btl6_mid_le_y x y hxy
  have h16m : qLe (qMul m m) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen m (bt2_qLe_trans hxlo hxlem) (bt2_qLe_trans hmley hyhi)
  have hmdy : qEq (qAdd m d) y := btl6_mid_add x y
  have hmx : qEq (qAdd m (qNeg d)) x := btl6_mid_sub x y
  have h16nd : qLe (qMul (qNeg d) (qNeg d)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2m_qMul_neg_neg d d)) (bt2n_qEq_refl _) h16d
  have h16md : qLe (qMul (qAdd m d) (qAdd m d)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _
      (bt2_qEq_trans (bt2_qMul_congr_left hmdy) (bt2_qMul_congr_right hmdy)))
      (bt2n_qEq_refl _) hy16
  have h16mnd : qLe (qMul (qAdd m (qNeg d)) (qAdd m (qNeg d))) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _
      (bt2_qEq_trans (bt2_qMul_congr_left hmx) (bt2_qMul_congr_right hmx)))
      (bt2n_qEq_refl _) hx16
  obtain ⟨r', hr', hrr'⟩ := bspx_no_max_cosRatCut y hy16 r hmem
  have heps0 : qLt qZero (qSub r' r) := bt2_qSub_pos hrr'
  obtain ⟨δ, hδ0, hδ1, hδeps⟩ :=
    bt2n_small_delta_lt_one (C := qOfInt (8192 : Int)) (eps := qSub r' r) (by decide) heps0
  have hδ0le : qLe qZero δ := bt2_qLe_of_lt hδ0
  have hδ1le : qLe δ qOne := bt2_qLe_of_lt hδ1
  have hnegδ : qLt (qNeg δ) qZero := btl6_neg_one_le δ hδ0
  have hCm : IsReal (cosRatCut m) := btsr_cos_isReal m h16m
  have hCd : IsReal (cosRatCut d) := btsr_cos_isReal d h16d
  have hSm : IsReal (sinRatCut m) := by
    by_cases h : qLe qZero m
    · exact btsr_sin_isReal_pos m h h16m
    · exact btsr_sin_isReal_neg m (btsq_qLt_of_not_qLe h) h16m
  have hSd : IsReal (sinRatCut d) := btsr_sin_isReal_pos d hd0le h16d
  have hbSd1 : cLe (sinRatCut d) (ofRat qOne) := btl4_sin_le_one hadd d h16d
  have hbSd2 : cLe (ofRat (qNeg qOne)) (sinRatCut d) := btl4_sin_ge_neg_one hadd d h16d
  have hbCm1 : cLe (cosRatCut m) (ofRat qOne) := btl2_cos_le_one hadd m h16m
  have hbCm2 : cLe (ofRat (qNeg qOne)) (cosRatCut m) := btl4_cos_ge_neg_one hadd m h16m
  have hbSm1 : cLe (sinRatCut m) (ofRat qOne) := btl4_sin_le_one hadd m h16m
  have hbSm2 : cLe (ofRat (qNeg qOne)) (sinRatCut m) := btl4_sin_ge_neg_one hadd m h16m
  have hbCd1 : cLe (cosRatCut d) (ofRat qOne) := btl2_cos_le_one hadd d h16d
  have hbCd2 : cLe (ofRat (qNeg qOne)) (cosRatCut d) := btl4_cos_ge_neg_one hadd d h16d
  obtain ⟨hSdL1, hSdU1⟩ := btl_sin_abs_le_self d hd0le h16d
  obtain ⟨x1, M1, hM1a, hM1b, hM1c, hM1d, hCmL, hCmU⟩ :=
    bt2n_bracket_data (cosRatCut m) hCm δ hδ0
  obtain ⟨x2, M2, hM2a, hM2b, hM2c, hM2d, hSmL, hSmU⟩ :=
    bt2n_bracket_data (sinRatCut m) hSm δ hδ0
  obtain ⟨x3, M3, hM3a, hM3b, hM3c, hM3d, hCdL, hCdU⟩ :=
    bt2n_bracket_data (cosRatCut d) hCd δ hδ0
  obtain ⟨x4, M4, hM4a, hM4b, hM4c, hM4d, hSdL, hSdU⟩ :=
    bt2n_bracket_data (sinRatCut d) hSd δ hδ0
  have hc1 := btl6_center_lt (cosRatCut m) x1 δ hCmL hCmU hbCm1 hbCm2 hδ0 hδ1
  have hc2 := btl6_center_lt (sinRatCut m) x2 δ hSmL hSmU hbSm1 hbSm2 hδ0 hδ1
  have hc3 := btl6_center_lt (cosRatCut d) x3 δ hCdL hCdU hbCd1 hbCd2 hδ0 hδ1
  have hc4 := btl6_center_lt (sinRatCut d) x4 δ hSdL hSdU hbSd1 hbSd2 hδ0 hδ1
  have hx2le : qLe x2 qOne := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSmL hbSm1)
  have hx2mid : qLe (qNeg qOne) (qAdd x2 δ) := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hbSm2 hSmU)
  have hx2lo : qLe (qNeg (qAdd qOne δ)) x2 := by
    have hA : qLe (qAdd (qNeg qOne) (qNeg δ)) x2 := by
      refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hx2mid)
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    refine bt2m_qLe_congr ?_ (bt2n_qEq_refl _) hA
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hx4le : qLe x4 d := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSdL hSdL1)
  have hx4mid : qLe (qNeg d) (qAdd x4 δ) := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSdU1 hSdU)
  have hx4lo : qLe (qNeg (qAdd d δ)) x4 := by
    have hA : qLe (qAdd (qNeg d) (qNeg δ)) x4 := by
      refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hx4mid)
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    refine bt2m_qLe_congr ?_ (bt2n_qEq_refl _) hA
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hM1 : qLe qZero (qAdd qOne δ) := bt2n_qLe_add_nonneg qOne δ bt2m_qOne_nonneg hδ0le
  have hM2 : qLe qZero (qAdd d δ) := bt2n_qLe_add_nonneg d δ hd0le hδ0le
  have hx2M : qLe x2 (qAdd qOne δ) := bt2m_qLe_of_le_of_add hx2le hδ0le
  have hx4M : qLe x4 (qAdd d δ) := bt2m_qLe_of_le_of_add hx4le hδ0le
  have hspread := btl6_mul_abs_two hM1 hM2 hx2lo hx2M hx4lo hx4M
  have hBminus : qLe (qNeg (qMul (qAdd qOne δ) (qAdd d δ))) (qMul x2 x4) := hspread.2
  -- the product brackets
  have hP1 := btl6_prod_bracket (cosRatCut m) (cosRatCut d) hCm.1 hCd.1 x1 x3 δ hCmL hCmU hCdL hCdU
    hδ0 hδ1 hc1.1 hc1.2 hc3.1 hc3.2
  have hP2 := btl6_prod_bracket (sinRatCut m) (sinRatCut d) hSm.1 hSd.1 x2 x4 δ hSmL hSmU hSdL hSdU
    hδ0 hδ1 hc2.1 hc2.2 hc4.1 hc4.2
  -- the y bracket
  have h1 := hadd m d h16m h16d h16md
  have hCy : cEq (cosRatCut y)
      (cSub (cMul (cosRatCut m) (cosRatCut d)) (cMul (sinRatCut m) (sinRatCut d))) :=
    bt2n_cEq_trans _ _ _ (btlr_cosRatCut_respects (bt2n_qEq_symm _ _ hmdy)) h1.1
  have hnegP2 := cNeg_bracket hP2.1 hP2.2
  have hsumY := cAdd_bracket hP1.1 hP1.2 hnegP2.1 hnegP2.2
  have hUyraw : cLe (cosRatCut y)
      (ofRat (qAdd (qAdd (qMul x1 x3) (bt6Eta δ)) (qNeg (qSub (qMul x2 x4) (bt6Eta δ))))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hCy) hsumY.2
  have hUyeq : qEq (qAdd (qAdd (qMul x1 x3) (bt6Eta δ)) (qNeg (qSub (qMul x2 x4) (bt6Eta δ))))
      (qAdd (qSub (qMul x1 x3) (qMul x2 x4)) (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hUy : cLe (cosRatCut y)
      (ofRat (qAdd (qSub (qMul x1 x3) (qMul x2 x4)) (qAdd (bt6Eta δ) (bt6Eta δ)))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_ofRat_of_qEq _ _ hUyeq) hUyraw
  -- the x bracket
  have h2 := hadd m (qNeg d) h16m h16nd h16mnd
  have hCmneg : cEq (cMul (cosRatCut m) (cosRatCut (qNeg d)))
      (cMul (cosRatCut m) (cosRatCut d)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_cosRatCut_neg d)
  have h2step : cEq
      (cSub (cMul (cosRatCut m) (cosRatCut (qNeg d))) (cMul (sinRatCut m) (sinRatCut (qNeg d))))
      (cSub (cMul (cosRatCut m) (cosRatCut d))
        (cMul (sinRatCut m) (sinRatCut (qNeg d)))) :=
    bt2n_cAdd_congr (cMul (cosRatCut m) (cosRatCut (qNeg d)))
      (cMul (cosRatCut m) (cosRatCut d))
      (cNeg (cMul (sinRatCut m) (sinRatCut (qNeg d))))
      (cNeg (cMul (sinRatCut m) (sinRatCut (qNeg d)))) hCmneg (bt2n_cEq_refl _)
  have h2expr : cEq (cosRatCut (qAdd m (qNeg d)))
      (cSub (cMul (cosRatCut m) (cosRatCut d))
        (cMul (sinRatCut m) (sinRatCut (qNeg d)))) :=
    bt2n_cEq_trans _ _ _ h2.1 h2step
  have hCx : cEq (cosRatCut x)
      (cSub (cMul (cosRatCut m) (cosRatCut d))
        (cMul (sinRatCut m) (sinRatCut (qNeg d)))) :=
    bt2n_cEq_trans _ _ _ (btlr_cosRatCut_respects (bt2n_qEq_symm _ _ hmx)) h2expr
  have hSdneg := btl6_neg_bracket (sinRatCut d) x4 δ hSdL hSdU
  have hSnde : cEq (sinRatCut (qNeg d)) (cNeg (sinRatCut d)) := btl_sinRatCut_neg d h16d
  have hQ2eq : cEq (cMul (sinRatCut m) (sinRatCut (qNeg d)))
      (cMul (sinRatCut m) (cNeg (sinRatCut d))) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) hSnde
  have hy4lt : qLt (qNeg (qAdd x4 δ)) (qOfInt (128 : Int)) := by
    have hsum : qEq (qNeg (qAdd x4 δ)) (qAdd (qNeg x4) (qNeg δ)) := bt2m_qNeg_add x4 δ
    have hnegx4 : qLt (qNeg x4) (qOfInt (128 : Int)) :=
      (bt2_qLt_congr_right (bt2_qNeg_neg (qOfInt (128 : Int)))).mp (bt2_qNeg_lt_neg hc4.2)
    have h1 : qLt (qAdd (qNeg x4) (qNeg δ)) (qAdd (qOfInt (128 : Int)) qZero) :=
      bt2_qAdd_lt_add hnegx4 hnegδ
    have h2 : qLt (qAdd (qNeg x4) (qNeg δ)) (qOfInt (128 : Int)) :=
      bt2m_qLt_of_le_lt (bt2m_qLe_of_qEq (bt2n_qEq_refl _))
        (bt2_qLt_of_lt_le h1 (bt2m_qLe_of_qEq (bt2_qAdd_zero (qOfInt (128 : Int)))))
    exact (bt2_qLt_congr_left hsum).mpr h2
  have hy4gt : qLt (qNeg (qOfInt (128 : Int))) (qNeg (qAdd x4 δ)) := by
    have hsum : qEq (qNeg (qAdd x4 δ)) (qAdd (qNeg x4) (qNeg δ)) := bt2m_qNeg_add x4 δ
    have hx4four : qLe x4 (qOfInt (4 : Int)) := bt2_qLe_trans hx4le hd4
    have hA : qLe (qNeg (qOfInt (4 : Int))) (qNeg x4) := bt2_qLe_neg hx4four
    have hB : qLe (qNeg qOne) (qNeg δ) := bt2_qLe_of_lt (bt2_qNeg_lt_neg hδ1)
    have hle : qLe (qAdd (qNeg (qOfInt (4 : Int))) (qNeg qOne)) (qAdd (qNeg x4) (qNeg δ)) :=
      bt2m_v_qLe_add2 hA hB
    have h3 : qLt (qNeg (qOfInt (128 : Int))) (qAdd (qNeg (qOfInt (4 : Int))) (qNeg qOne)) :=
      by decide
    have h1 : qLt (qNeg (qOfInt (128 : Int))) (qAdd (qNeg x4) (qNeg δ)) :=
      bt2_qLt_of_lt_le h3 hle
    exact (bt2_qLt_congr_right (bt2n_qEq_symm _ _ hsum)).mp h1
  have hQ2 := btl6_prod_bracket (sinRatCut m) (cNeg (sinRatCut d)) hSm.1
    (T_BT_2_2_cNeg_isCut (sinRatCut d) hSd.1) x2 (qNeg (qAdd x4 δ)) δ hSmL hSmU
    hSdneg.1 hSdneg.2 hδ0 hδ1 hc2.1 hc2.2 hy4lt hy4gt
  have hQ2' : cLe (ofRat (qSub (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ)))
      (cMul (sinRatCut m) (sinRatCut (qNeg d))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hQ2eq) hQ2.1
  have hQ2'' : cLe (cMul (sinRatCut m) (sinRatCut (qNeg d)))
      (ofRat (qAdd (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hQ2eq) hQ2.2
  have hnegQ2 := cNeg_bracket hQ2' hQ2''
  have hsumX := cAdd_bracket hP1.1 hP1.2 hnegQ2.1 hnegQ2.2
  have hLxraw : cLe (ofRat (qAdd (qSub (qMul x1 x3) (bt6Eta δ))
      (qNeg (qAdd (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ))))) (cosRatCut x) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hCx) hsumX.1
  have hLxeq : qEq (qAdd (qSub (qMul x1 x3) (bt6Eta δ))
        (qNeg (qAdd (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ))))
      (qSub (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hLx : cLe (ofRat (qSub (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
      (qAdd (bt6Eta δ) (bt6Eta δ)))) (cosRatCut x) :=
    bt2_cLe_of_cEq (bt2n_cEq_ofRat_of_qEq _ _ hLxeq) hLxraw
  -- the centre comparison
  have hspmin := btl6_spread_minus x y d δ (qMul x2 x4) hd0le hd4 hδ0le hδ1le hmid hBminus
  have hq2e : qEq (qMul x2 (qNeg (qAdd x4 δ))) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))) :=
    bt2_qEq_trans (bt2m_qMul_neg_right x2 (qAdd x4 δ))
      (bt2m_qNeg_congr (bt2_qMul_distrib x2 x4 δ))
  have hnegx2δ : qLe (qNeg (qMul x2 δ)) (qMul (qOfInt (2 : Int)) δ) := by
    have h2le : qLt (qAdd qOne δ) qTwo := by
      have h' : qLt (qAdd qOne δ) (qAdd qOne qOne) := bt2_qLt_add_left hδ1
      exact (bt2_qLt_congr_right btl6_one_add_one).mp h'
    have h' : qLt (qNeg qTwo) (qNeg (qAdd qOne δ)) := bt2_qNeg_lt_neg h2le
    have hx2gt : qLe (qNeg qTwo) x2 := bt2_qLe_trans (bt2_qLe_of_lt h') hx2lo
    have h'' : qLe (qNeg x2) qTwo :=
      bt2_qLe_trans (bt2_qLe_neg hx2gt) (bt2m_qLe_of_qEq (bt2_qNeg_neg qTwo))
    have h3 : qLe (qMul (qNeg x2) δ) (qMul (qOfInt (2 : Int)) δ) := bt2m_qLe_mul_right h'' hδ0le
    refine bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ (bt2m_qMul_neg_left x2 δ))) ?_
    exact h3
  have hspneg : qLe (qNeg (qAdd (qMul x2 x4) (qMul x2 x4))) (qAdd yx (qMul (qOfInt (14 : Int)) δ)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg (qAdd yx (qMul (qOfInt (14 : Int)) δ)))
      (bt2_qLe_neg hspmin)
  have hneg2 : qLe (qNeg (qAdd (qAdd (qMul x2 x4) (qMul x2 x4)) (qMul x2 δ)))
      (qAdd yx (qMul (qOfInt (20 : Int)) δ)) := by
    have h1 : qLe (qAdd (qNeg (qAdd (qMul x2 x4) (qMul x2 x4))) (qNeg (qMul x2 δ)))
        (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ)) :=
      bt2m_v_qLe_add2 hspneg hnegx2δ
    have hA : qEq (qAdd (qNeg (qAdd (qMul x2 x4) (qMul x2 x4))) (qNeg (qMul x2 δ)))
        (qNeg (qAdd (qAdd (qMul x2 x4) (qMul x2 x4)) (qMul x2 δ))) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hB : qEq (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ))
        (qAdd yx (qMul (qOfInt (16 : Int)) δ)) := by
      have e1 : qEq (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ))
          (qAdd yx (qAdd (qMul (qOfInt (14 : Int)) δ) (qMul (qOfInt (2 : Int)) δ))) := by
        simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
          Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
      exact bt2_qEq_trans e1 (bt2_qAdd_congr_right (btl6_mul_add 14 2 δ))
    have hC : qLe (qAdd yx (qMul (qOfInt (16 : Int)) δ)) (qAdd yx (qMul (qOfInt (20 : Int)) δ)) :=
      bt2m_qLe_add_left (btl6_mul_mono 16 20 δ hδ0le (by decide))
    exact bt2_qLe_trans (bt2m_qLe_congr hA hB h1) hC
  have he : qLe (qAdd (qSub (qSub (qMul x1 x3) (qMul x2 x4))
        (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))) (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))
      (qAdd yx (qAdd (qMul (qOfInt (20 : Int)) δ) (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))) := by
    have hAyAx : qEq (qSub (qSub (qMul x1 x3) (qMul x2 x4))
          (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ)))))
        (qNeg (qAdd (qAdd (qMul x2 x4) (qMul x2 x4)) (qMul x2 δ))) := by
      refine bt2_qEq_trans (bt2_qEq_trans ?_ (bt2n_qSub_congr_left
        (qMul x2 (qNeg (qAdd x4 δ))) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))) (qMul x2 x4) hq2e)) ?_
      · simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
          Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
      · simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
          Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
    refine bt2_qLe_trans (bt2m_qLe_add_right (bt2m_qLe_of_qEq hAyAx)) ?_
    refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hneg2)
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hsmall : qLe (qAdd (qMul (qOfInt (20 : Int)) δ) (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))) (qSub r' r) :=
    btl6_small δ (qSub r' r) hδ0le hδeps
  exact btl6_shift hr' hUy hLx (btl6_shift_of (qSub (qMul x1 x3) (qMul x2 x4))
    (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
    (qAdd (bt6Eta δ) (bt6Eta δ)) (qSub r' r) yx (qMul (qOfInt (20 : Int)) δ) he hsmall)

end Qubiticks
