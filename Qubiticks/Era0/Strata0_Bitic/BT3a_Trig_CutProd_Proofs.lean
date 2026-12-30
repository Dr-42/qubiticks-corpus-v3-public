/-
  CUT-LEVEL PRODUCT IDENTITY FOR THE RATIONAL PHASE EXPONENTIAL — ingredient module.

  Target (NOT proved here; see the trailer at the foot of the namespace):

    theorem bspx_expRat_add (a b : RatV3)
        (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
        (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
        (hnear : ∀ eps, qLt qZero eps → ∃ K,
          qLe (qAbs (qSub (bsp_cosprod K a b) (cosSum K (qAdd a b)))) eps ∧
          qLe (qAbs (qSub (bsp_sinprod K a b) (sinSum K (qAdd a b)))) eps) :
        cpxEq (expRat (qAdd a b)) (cpxMul (expRat a) (expRat b))

  Contents (everything below is compiled, Init-only, with an empty constructional footprint):

  1. no_max for the two series cuts;
  2. the tail bounds really vanish: bspx_Tc_null — the archimedean content of the
     squeeze, from the library majorant btsr_s N = 256^(N+1)/(4N)! and btsr_r_le;
  3. the cut brackets: each of the three cuts lies between its N-th truncation and
     that truncation plus the library tail bound, for every N;
  4. the magnitude bound for the sine truncations, |sinSum m theta| <= 64 on the
     window (the cosine side is btsr_cosSum_bound, <= 32);
  5. near forms bt2n_near of the three cuts at their truncations.

  Every statement is for one argument theta with theta^2 <= 16, because each
  truncation brick of BT3a_Trig_Series_Proofs is proved only on that window.
-/
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_ProdId_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace Qubiticks

/-! ---------------------------------------------------------------------------
1.  The series cuts have no greatest element.
--------------------------------------------------------------------------- -/

theorem bspx_no_max_cosRatCut (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    no_max (cosRatCut theta) := by
  intro q hq
  change ∃ c, (∃ n : Nat, c = ofRat (cosSum (2 * n + 1) theta)) ∧ c.L q at hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hq1⟩⟩ := hq
  have hmono : qLe (cosSum (2 * n + 1) theta) (cosSum (2 * (n + 1) + 1) theta) :=
    bt3t_cosSum_odd_up n theta h16
  have hlt : qLt q (cosSum (2 * (n + 1) + 1) theta) := bt2_qLt_of_lt_le hq1 hmono
  obtain ⟨y, hqy, hylt⟩ := bt2_qLt_mid hlt
  refine ⟨y, ?_, hqy⟩
  exact ⟨ofRat (cosSum (2 * (n + 1) + 1) theta), ⟨⟨n + 1, rfl⟩, hylt⟩⟩

theorem bspx_no_max_sinRatCut_pos (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    no_max (sinRatCut theta) := by
  rw [btsr_sinRatCut_pos theta hθ]
  intro q hq
  change ∃ c, (∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta)) ∧ c.L q at hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hq1⟩⟩ := hq
  have hmono : qLe (sinSum (2 * n + 1) theta) (sinSum (2 * (n + 1) + 1) theta) :=
    bt3t_sinSum_odd_up n theta hθ h16
  have hlt : qLt q (sinSum (2 * (n + 1) + 1) theta) := bt2_qLt_of_lt_le hq1 hmono
  obtain ⟨y, hqy, hylt⟩ := bt2_qLt_mid hlt
  refine ⟨y, ?_, hqy⟩
  exact ⟨ofRat (sinSum (2 * (n + 1) + 1) theta), ⟨⟨n + 1, rfl⟩, hylt⟩⟩

theorem bspx_no_max_sinRatCut_neg (theta : RatV3) (hθ : ¬ qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    no_max (sinRatCut theta) := by
  have hθ' : qLe theta qZero := bt2_qLe_of_not_lt (by
    intro hlt
    exact hθ (bt2_qLe_of_lt hlt))
  rw [btsr_sinRatCut_neg theta hθ]
  intro q hq
  change ∃ c, (∃ n : Nat, c = ofRat (sinSum (2 * n) theta)) ∧ c.L q at hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hq1⟩⟩ := hq
  have hmono : qLe (sinSum (2 * n) theta) (sinSum (2 * (n + 1)) theta) :=
    bt3t_sinSum_even_up n theta hθ' h16
  have hlt : qLt q (sinSum (2 * (n + 1)) theta) := bt2_qLt_of_lt_le hq1 hmono
  obtain ⟨y, hqy, hylt⟩ := bt2_qLt_mid hlt
  refine ⟨y, ?_, hqy⟩
  exact ⟨ofRat (sinSum (2 * (n + 1)) theta), ⟨⟨n + 1, rfl⟩, hylt⟩⟩

/-! ---------------------------------------------------------------------------
2.  The tail bounds vanish (the archimedean step).
    btsr_s N = 256^(N+1)/(4N)!, and btsr_r_le says btsr_s (2+j) * 2^j <= btsr_s 2,
    so the majorant is dominated by btsr_s 2 / 2^j, and doubling beats every share.
--------------------------------------------------------------------------- -/

theorem bspx_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (by decide)

theorem bspx_pow2_gt : ∀ (a b : Nat), 0 < b → ∃ N : Nat, a < b * 2 ^ N := by
  intro a
  induction a with
  | zero =>
      intro b hb
      exact ⟨0, by simpa using hb⟩
  | succ a ih =>
      intro b hb
      obtain ⟨N, hN⟩ := ih b hb
      refine ⟨N + 1, ?_⟩
      have hb1 : 1 <= b * 2 ^ N := by
        have hp : 0 < b * 2 ^ N := Nat.mul_pos hb (bspx_pow_pos N)
        omega
      rw [Nat.pow_succ]
      have h2 : b * (2 ^ N * 2) = b * 2 ^ N * 2 := (Nat.mul_assoc b (2 ^ N) 2).symm
      rw [h2]
      omega

theorem bspx_pow_inv_nonneg (k : Nat) : qLe qZero (⟨1, 2 ^ k, bspx_pow_pos k⟩ : RatV3) := by
  show (0 : Int) * ((2 ^ k : Nat) : Int) <= (1 : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.le_of_lt (by decide : (0 : Int) < 1)

theorem bspx_cancel_pow (sigma : RatV3) (k : Nat) :
    qEq (qMul (qMul sigma (qOfInt (((2 ^ k : Nat)) : Int)))
      ⟨1, 2 ^ k, bspx_pow_pos k⟩) sigma := by
  show ((sigma.num * (((2 ^ k : Nat)) : Int)) * 1) * ((sigma.den : Nat) : Int)
      = sigma.num * ((((sigma.den * 1) * 2 ^ k : Nat)) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_one, Int.mul_one]
  ac_rfl

theorem bspx_s_le_div (j : Nat) :
    qLe (btsr_s (2 + j)) (qMul (btsr_s 2) ⟨1, 2 ^ j, bspx_pow_pos j⟩) :=
  bt2m_qLe_congr (bspx_cancel_pow (btsr_s (2 + j)) j) (bt2_qEq_refl _)
    (bt2m_qLe_mul_right (btsr_r_le j) (bspx_pow_inv_nonneg j))

theorem bspx_s_le_div' (j : Nat) :
    qLe (btsr_s (j + 2)) (qMul (btsr_s 2) ⟨1, 2 ^ j, bspx_pow_pos j⟩) := by
  have h := bspx_s_le_div j
  have e : 2 + j = j + 2 := by omega
  rw [e] at h
  exact h

theorem bspx_s2_num_nonneg : (0 : Int) <= (btsr_s 2).num := by
  have h := btsr_s_nonneg 2
  have h' : (0 : Int) * (((btsr_s 2).den : Nat) : Int)
      <= (btsr_s 2).num * ((1 : Nat) : Int) := h
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
  exact h'

theorem bspx_pos_num_pos {eps : RatV3} (heps : qLt qZero eps) : (0 : Int) < eps.num := by
  have h' : (0 : Int) * ((eps.den : Nat) : Int) < eps.num * ((1 : Nat) : Int) := heps
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
  exact h'

theorem bspx_s2_inv_small (eps : RatV3) (heps : qLt qZero eps) :
    ∃ j : Nat, qLt (qMul (btsr_s 2) ⟨1, 2 ^ j, bspx_pow_pos j⟩) eps := by
  have hs2 := bspx_s2_num_nonneg
  have hpos := bspx_pos_num_pos heps
  have hb : 0 < eps.num.natAbs * (btsr_s 2).den :=
    Nat.mul_pos (Int.natAbs_pos.mpr (Int.ne_of_gt hpos)) (btsr_s 2).den_pos
  obtain ⟨j, hj⟩ := bspx_pow2_gt ((btsr_s 2).num.natAbs * eps.den)
    (eps.num.natAbs * (btsr_s 2).den) hb
  refine ⟨j, ?_⟩
  have hA : ((((btsr_s 2).num.natAbs * eps.den : Nat)) : Int)
      = (btsr_s 2).num * ((eps.den : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natAbs_of_nonneg hs2]
  have hB : (((eps.num.natAbs * (btsr_s 2).den : Nat)) : Int)
      = eps.num * (((btsr_s 2).den : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natAbs_of_nonneg (Int.le_of_lt hpos)]
  have hj' : ((((btsr_s 2).num.natAbs * eps.den : Nat)) : Int)
      < (((eps.num.natAbs * (btsr_s 2).den : Nat)) : Int) * (((2 ^ j : Nat)) : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hj
  rw [hA, hB, Int.mul_assoc] at hj'
  show (((btsr_s 2).num * 1) * ((eps.den : Nat) : Int))
      < eps.num * ((((btsr_s 2).den * 2 ^ j : Nat)) : Int)
  rw [Int.mul_one, Int.natCast_mul]
  exact hj'

theorem bspx_s_null (eps : RatV3) (heps : qLt qZero eps) :
    ∃ N : Nat, qLt (btsr_s N) eps := by
  obtain ⟨j, hj⟩ := bspx_s2_inv_small eps heps
  exact ⟨2 + j, bt2m_qLt_of_le_lt (bspx_s_le_div j) hj⟩

theorem bspx_Tc_null (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    ∀ eps, qLt qZero eps → ∃ N : Nat, qLt (btsr_Tc N theta) eps := by
  intro eps heps
  obtain ⟨j, hj⟩ := bspx_s2_inv_small eps heps
  refine ⟨j + 1, ?_⟩
  refine bt2m_qLt_of_le_lt (h1 := btsr_two_E_le_s (j + 1 + 1) theta h16) ?_
  exact bt2m_qLt_of_le_lt (bspx_s_le_div' j) hj


/-! ---------------------------------------------------------------------------
3.  The cut brackets: truncation <= cut <= truncation + tail bound.
--------------------------------------------------------------------------- -/

theorem bspx_ofRat_le {u v : RatV3} (h : qLe u v) : cLe (ofRat u) (ofRat v) := by
  intro q hq
  exact bt2_qLt_of_lt_le hq h

theorem bspx_two_mul_nonneg (e : RatV3) (he : qLe qZero e) :
    qLe qZero (qAdd e e) := by
  have hm : qLe qZero (qMul (qOfInt (2 : Int)) e) :=
    bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt (by decide : qLt qZero (qOfInt (2 : Int)))) he
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm (btsr_qAdd_self_two e)) hm

theorem bspx_Tc_nonneg (N : Nat) (theta : RatV3) : qLe qZero (btsr_Tc N theta) := by
  rcases N with _ | k
  · show qLe qZero (qOfInt (64 : Int))
    decide
  · show qLe qZero (qAdd (btsr_E (k + 1 + 1) theta) (btsr_E (k + 1 + 1) theta))
    exact bspx_two_mul_nonneg _ (btsr_E_nonneg (k + 1 + 1) theta)

theorem bspx_To_nonneg (N : Nat) (theta : RatV3) : qLe qZero (btsr_To N theta) :=
  bspx_two_mul_nonneg _ (btsr_O_nonneg (N + 1) theta)

theorem bspx_Tn_nonneg (N : Nat) (theta : RatV3) : qLe qZero (btsr_Tn N theta) :=
  bspx_two_mul_nonneg _ (btsr_Sodd_nonneg N theta)

/-- The cosine cut sits between the N-th odd truncation and that truncation plus
the tail bound. -/
theorem bspx_cos_cut_bracket (N : Nat) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (cosSum (2 * N + 1) theta)) (cosRatCut theta) ∧
      cLe (cosRatCut theta)
        (ofRat (qAdd (cosSum (2 * N + 1) theta) (btsr_Tc N theta))) := by
  refine ⟨btsr_cos_low N theta, ?_⟩
  rintro q ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩
  have hTc := bspx_Tc_nonneg N theta
  rcases Nat.lt_or_ge n N with hlt | hge
  · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
    have hmono : qLe (cosSum (2 * n + 1) theta) (cosSum (2 * N + 1) theta) := by
      have h := btsr_cosSum_odd_up_mono n k theta h16
      rw [hk] at h
      exact h
    exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le hq hmono) (bt2m_qLe_self_add hTc)
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have htail : qLe (cosSum (2 * n + 1) theta)
        (qAdd (cosSum (2 * N + 1) theta) (btsr_Tc N theta)) := by
      have h := btsr_cos_tail N k theta h16
      rw [hk] at h
      exact h
    exact bt2_qLt_of_lt_le hq htail

/-- The sine cut on the positive branch sits between the N-th odd truncation and
that truncation plus the tail bound. -/
theorem bspx_sin_cut_bracket_pos (N : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (sinSum (2 * N + 1) theta)) (sinRatCut theta) ∧
      cLe (sinRatCut theta)
        (ofRat (qAdd (sinSum (2 * N + 1) theta) (btsr_To N theta))) := by
  refine ⟨btsr_sin_low_pos N theta hθ, ?_⟩
  rw [btsr_sinRatCut_pos theta hθ]
  rintro q ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩
  have hT := bspx_To_nonneg N theta
  rcases Nat.lt_or_ge n N with hlt | hge
  · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
    have hmono : qLe (sinSum (2 * n + 1) theta) (sinSum (2 * N + 1) theta) := by
      have h := btsr_sinSum_pos_odd_up_mono n k theta hθ h16
      rw [hk] at h
      exact h
    exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le hq hmono) (bt2m_qLe_self_add hT)
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have htail : qLe (sinSum (2 * n + 1) theta)
        (qAdd (sinSum (2 * N + 1) theta) (btsr_To N theta)) := by
      have h := btsr_sin_tail_pos N k theta hθ h16
      rw [hk] at h
      exact h
    exact bt2_qLt_of_lt_le hq htail

/-- The sine cut on the negative branch sits between the N-th even truncation and
that truncation plus the tail bound. -/
theorem bspx_sin_cut_bracket_neg (N : Nat) (theta : RatV3) (hθ : ¬ qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (sinSum (2 * N) theta)) (sinRatCut theta) ∧
      cLe (sinRatCut theta)
        (ofRat (qAdd (sinSum (2 * N) theta) (btsr_Tn N theta))) := by
  have hθ' : qLe theta qZero := bt2_qLe_of_not_lt (by
    intro hlt
    exact hθ (bt2_qLe_of_lt hlt))
  refine ⟨btsr_sin_low_neg N theta hθ, ?_⟩
  rw [btsr_sinRatCut_neg theta hθ]
  rintro q ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩
  have hT := bspx_Tn_nonneg N theta
  rcases Nat.lt_or_ge n N with hlt | hge
  · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
    have hmono : qLe (sinSum (2 * n) theta) (sinSum (2 * N) theta) := by
      have h := btsr_sinSum_neg_even_up_mono n k theta hθ' h16
      rw [hk] at h
      exact h
    exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le hq hmono) (bt2m_qLe_self_add hT)
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have htail : qLe (sinSum (2 * n) theta)
        (qAdd (sinSum (2 * N) theta) (btsr_Tn N theta)) := by
      have h := btsr_sin_tail_neg N k theta hθ' h16
      rw [hk] at h
      exact h
    exact bt2_qLt_of_lt_le hq htail


/-! ---------------------------------------------------------------------------
4.  The magnitude of the sine truncations on the window.
    The cosine side is btsr_cosSum_bound (|cosSum m theta| <= 32); the sine side is
    proved here: every truncation is trapped between sinSum 0 and sinSum 1 by the
    interlacing, and those two are bounded explicitly by 4 + 16.
--------------------------------------------------------------------------- -/

/-- The lower side of an absolute-value bound. -/
theorem bspx_neg_le_of_abs_le {x b : RatV3} (hbn0 : qLe qZero b)
    (h : qLe (qAbs x) b) : qLe (qNeg b) x := by
  have hbn : (0 : Int) <= b.num := by
    have h' : (0 : Int) * ((b.den : Nat) : Int) <= b.num * ((1 : Nat) : Int) := hbn0
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
    exact h'
  have hd : (0 : Int) <= ((x.den : Nat) : Int) := Int.natCast_nonneg _
  have hb : (0 : Int) <= ((b.den : Nat) : Int) := Int.natCast_nonneg _
  have h' : ((x.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int)
      <= b.num * ((x.den : Nat) : Int) := h
  show (-b.num) * ((x.den : Nat) : Int) <= x.num * ((b.den : Nat) : Int)
  by_cases hx : (0 : Int) <= x.num
  · have hp : (0 : Int) <= b.num * ((x.den : Nat) : Int) := Int.mul_nonneg hbn hd
    have hq : (0 : Int) <= x.num * ((b.den : Nat) : Int) := Int.mul_nonneg hx hb
    rw [Int.neg_mul]
    omega
  · have hneg : x.num < 0 := by omega
    have hna : (((x.num.natAbs : Nat)) : Int) = -x.num := Int.ofNat_natAbs_of_nonpos (by omega)
    have h2 : (-x.num) * ((b.den : Nat) : Int) <= b.num * ((x.den : Nat) : Int) := by
      rw [← hna]
      exact h'
    have h3 : -(b.num * ((x.den : Nat) : Int)) <= -((-x.num) * ((b.den : Nat) : Int)) :=
      Int.neg_le_neg h2
    rw [Int.neg_mul] at h3
    rw [Int.neg_neg] at h3
    rw [Int.neg_mul]
    exact h3

/-- The absolute value of the first sine term, on the window. -/
theorem bspx_sinTerm_one_abs (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAbs (bt3SinTerm 1 theta)) (qOfInt (16 : Int)) := by
  have h := bsp_qAbs_sinTerm 1 theta
  have hpow : qLe (bsp_pow (qAbs theta) 3) (qOfInt (64 : Int)) := by
    have hm := bsp_pow_mono (bt3a_qLe_qZero_qAbs theta) (btsr_abs_theta_le theta h16) 3
    have h4 : qLe (bsp_pow (qOfInt (4 : Int)) 3) (qOfInt (64 : Int)) := by decide
    exact bt2_qLe_trans hm h4
  have hIF : qLe qZero (bt3InvFact 3) := bt2m_qLe_of_lt (bt3t_invFact_pos 3)
  have h2 : qLe (qMul (bsp_pow (qAbs theta) 3) (bt3InvFact 3))
      (qMul (qOfInt (64 : Int)) (bt3InvFact 3)) := bt2m_qLe_mul_right hpow hIF
  have h3 : qLe (qMul (qOfInt (64 : Int)) (bt3InvFact 3)) (qOfInt (16 : Int)) := by decide
  exact bt2_qLe_trans (bt2m_qLe_of_qEq h) (bt2_qLe_trans h2 h3)

/-- The magnitude of the zeroth sine truncation. -/
theorem bspx_sinSum_zero_abs (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAbs (sinSum 0 theta)) (qOfInt (4 : Int)) :=
  bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_congr (bsp_sinTerm_zero theta)))
    (btsr_abs_theta_le theta h16)

/-- The magnitude of the first sine truncation. -/
theorem bspx_sinSum_one_abs (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAbs (sinSum 1 theta)) (qOfInt (64 : Int)) := by
  have hstep : qEq (sinSum 1 theta) (qAdd (sinSum 0 theta) (bt3SinTerm 1 theta)) :=
    btsr_sinSum_step1 0 theta
  have h0 := bspx_sinSum_zero_abs theta h16
  have h1 := bspx_sinTerm_one_abs theta h16
  have hsum : qLe (qAdd (qAbs (sinSum 0 theta)) (qAbs (bt3SinTerm 1 theta)))
      (qAdd (qOfInt (4 : Int)) (qOfInt (16 : Int))) := bt2m_v_qLe_add2 h0 h1
  have h4 : qLe (qAdd (qOfInt (4 : Int)) (qOfInt (16 : Int))) (qOfInt (64 : Int)) := by decide
  exact bt2_qLe_trans
    (bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_congr hstep)) (bt3a_qAbs_add _ _))
    (bt2_qLe_trans hsum h4)

/-! ### The interlacing traps -/

theorem bspx_pos_even_le_zero (j : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * j) theta) (sinSum 0 theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih => exact bt2_qLe_trans (btsr_sinSum_pos_even_down j theta hθ h16) ih

theorem bspx_pos_odd_le_zero (j : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * j + 1) theta) (sinSum 0 theta) :=
  bt2_qLe_trans (btsr_sinSum_pos_even_ge_odd j theta hθ)
    (bspx_pos_even_le_zero j theta hθ h16)

theorem bspx_pos_one_le_odd (j : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum 1 theta) (sinSum (2 * j + 1) theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih => exact bt2_qLe_trans ih (bt3t_sinSum_odd_up j theta hθ h16)

theorem bspx_pos_one_le_even (j : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum 1 theta) (sinSum (2 * j) theta) := by
  rcases j with _ | j'
  · exact btsr_sinSum_pos_even_ge_odd 0 theta hθ
  · exact bt2_qLe_trans (bspx_pos_one_le_odd j' theta hθ h16)
      (btsr_sinSum_pos_odd_le_next j' theta hθ)

theorem bspx_neg_ge_zero_even (j : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum 0 theta) (sinSum (2 * j) theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih => exact bt2_qLe_trans ih (bt3t_sinSum_even_up j theta hθ h16)

theorem bspx_neg_ge_zero_odd (j : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum 0 theta) (sinSum (2 * j + 1) theta) :=
  bt2_qLe_trans (bspx_neg_ge_zero_even j theta hθ h16)
    (btsr_sinSum_neg_even_le_next j theta hθ)

theorem bspx_neg_le_one_odd (j : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * j + 1) theta) (sinSum 1 theta) := by
  induction j with
  | zero => exact bt3a_qLe_refl _
  | succ j ih => exact bt2_qLe_trans (btsr_sinSum_neg_odd_down j theta hθ h16) ih

theorem bspx_neg_le_one_even (j : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * j) theta) (sinSum 1 theta) := by
  rcases j with _ | j'
  · exact btsr_sinSum_neg_even_le_next 0 theta hθ
  · refine bt2_qLe_trans (b := sinSum (2 * (j' + 1) + 1) theta) ?_ ?_
    · exact btsr_sinSum_neg_even_le_next (j' + 1) theta hθ
    · exact bt2_qLe_trans (btsr_sinSum_neg_odd_down j' theta hθ h16)
        (bspx_neg_le_one_odd j' theta hθ h16)

/-- Every sine truncation is at most 64 on the window. -/
theorem bspx_sinSum_le (m : Nat) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum m theta) (qOfInt (64 : Int)) := by
  by_cases hθ : qLe qZero theta
  · refine bt2_qLe_trans (b := sinSum 0 theta) ?_ ?_
    · rcases btsr_two_cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact bspx_pos_even_le_zero j theta hθ h16
      · exact bspx_pos_odd_le_zero j theta hθ h16
    · refine bt2_qLe_trans (bt3a_qLe_self_qAbs (sinSum 0 theta)) ?_
      exact bt2_qLe_trans (bspx_sinSum_zero_abs theta h16)
        (by decide : qLe (qOfInt (4 : Int)) (qOfInt (64 : Int)))
  · have hθ' : qLe theta qZero := bt2_qLe_of_not_lt (by
      intro hlt
      exact hθ (bt2_qLe_of_lt hlt))
    refine bt2_qLe_trans (b := sinSum 1 theta) ?_ ?_
    · rcases btsr_two_cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact bspx_neg_le_one_even j theta hθ' h16
      · exact bspx_neg_le_one_odd j theta hθ' h16
    · refine bt2_qLe_trans (bt3a_qLe_self_qAbs (sinSum 1 theta)) ?_
      exact bspx_sinSum_one_abs theta h16

/-- Every sine truncation is at least -64 on the window. -/
theorem bspx_sinSum_ge (m : Nat) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qNeg (qOfInt (64 : Int))) (sinSum m theta) := by
  have hb0 : qLe qZero (qOfInt (64 : Int)) := by decide
  by_cases hθ : qLe qZero theta
  · refine bt2_qLe_trans (b := sinSum 1 theta) ?_ ?_
    · exact bspx_neg_le_of_abs_le hb0 (bspx_sinSum_one_abs theta h16)
    · rcases btsr_two_cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact bspx_pos_one_le_even j theta hθ h16
      · exact bspx_pos_one_le_odd j theta hθ h16
  · have hθ' : qLe theta qZero := bt2_qLe_of_not_lt (by
      intro hlt
      exact hθ (bt2_qLe_of_lt hlt))
    have h64 : qLe (qAbs (sinSum 0 theta)) (qOfInt (64 : Int)) :=
      bt2_qLe_trans (bspx_sinSum_zero_abs theta h16)
        (by decide : qLe (qOfInt (4 : Int)) (qOfInt (64 : Int)))
    refine bt2_qLe_trans (b := sinSum 0 theta) ?_ ?_
    · exact bspx_neg_le_of_abs_le hb0 h64
    · rcases btsr_two_cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact bspx_neg_ge_zero_even j theta hθ' h16
      · exact bspx_neg_ge_zero_odd j theta hθ' h16

/-- The magnitude of every sine truncation is at most 64 on the window. -/
theorem bspx_sinSum_abs (m : Nat) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (qAbs (sinSum m theta)) (qOfInt (64 : Int)) :=
  btsr_qAbs_le_of_bounds _ _ (bspx_sinSum_ge m theta h16) (bspx_sinSum_le m theta h16)


/-! ---------------------------------------------------------------------------
5.  Near forms of the three cuts at a truncation, in the shape bt2n_near_cAdd /
    bt2n_near_cNeg and cMul_near_ofRat consume.
--------------------------------------------------------------------------- -/

theorem bspx_one_le_add (d : RatV3) (hd : qLe qZero d) : qLe qOne (qAdd d qOne) :=
  bt2m_qLe_congr (a := qAdd qZero qOne) (b := qAdd d qOne)
    (bt2n_zero_add qOne) (bt2_qEq_refl _) (bt2m_qLe_add_right hd)

theorem bspx_add_succ_lt (d : RatV3) (hd : qLe qZero d) : qLt qZero (qAdd d qOne) :=
  bt2_qLt_of_lt_le (by decide : qLt qZero qOne) (bspx_one_le_add d hd)

theorem bspx_cos_near (N : Nat) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    bt2n_near (cosRatCut theta) (cosSum (2 * N + 1) theta) (qAdd (btsr_Tc N theta) qOne) := by
  obtain ⟨hlow, hup⟩ := bspx_cos_cut_bracket N theta h16
  have hd := bspx_add_succ_lt (btsr_Tc N theta) (bspx_Tc_nonneg N theta)
  refine ⟨hlow _ (bt2_qSub_lt_self hd), ?_⟩
  intro s hs
  exact bt2_qLt_of_lt_le (hup s hs)
    (bt2m_qLe_add_left (a := btsr_Tc N theta) (c := cosSum (2 * N + 1) theta)
      (bt2m_qLe_self_add (bt2m_qLe_of_lt (by decide : qLt qZero qOne))))

theorem bspx_sin_near_pos (N : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    bt2n_near (sinRatCut theta) (sinSum (2 * N + 1) theta) (qAdd (btsr_To N theta) qOne) := by
  obtain ⟨hlow, hup⟩ := bspx_sin_cut_bracket_pos N theta hθ h16
  have hd := bspx_add_succ_lt (btsr_To N theta) (bspx_To_nonneg N theta)
  refine ⟨hlow _ (bt2_qSub_lt_self hd), ?_⟩
  intro s hs
  exact bt2_qLt_of_lt_le (hup s hs)
    (bt2m_qLe_add_left (a := btsr_To N theta) (c := sinSum (2 * N + 1) theta)
      (bt2m_qLe_self_add (bt2m_qLe_of_lt (by decide : qLt qZero qOne))))

theorem bspx_sin_near_neg (N : Nat) (theta : RatV3) (hθ : ¬ qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    bt2n_near (sinRatCut theta) (sinSum (2 * N) theta) (qAdd (btsr_Tn N theta) qOne) := by
  obtain ⟨hlow, hup⟩ := bspx_sin_cut_bracket_neg N theta hθ h16
  have hd := bspx_add_succ_lt (btsr_Tn N theta) (bspx_Tn_nonneg N theta)
  refine ⟨hlow _ (bt2_qSub_lt_self hd), ?_⟩
  intro s hs
  exact bt2_qLt_of_lt_le (hup s hs)
    (bt2m_qLe_add_left (a := btsr_Tn N theta) (c := sinSum (2 * N) theta)
      (bt2m_qLe_self_add (bt2m_qLe_of_lt (by decide : qLt qZero qOne))))

/-! ---------------------------------------------------------------------------
TRAILER — what is still missing for the target bspx_expRat_add.

The squeeze is cEq_of_near (BT2_CutMul_Proofs, line 862).  Unfolding
expRat / cpxMul / cpxEq (BT2_Continuum_Spec) splits the conclusion into

  real part:      cEq (cosRatCut (qAdd a b))
                        (cSub (cMul (cosRatCut a) (cosRatCut b))
                              (cMul (sinRatCut a) (sinRatCut b)))
  imaginary part: cEq (sinRatCut (qAdd a b))
                        (cAdd (cMul (cosRatCut a) (sinRatCut b))
                              (cMul (sinRatCut a) (cosRatCut b)))

and cpxEq is the conjunction of the two.

BLOCKING GAP: the hypotheses do not put qAdd a b in the window.
h16a and h16b give |a|, |b| <= 4, hence only |a+b| <= 8, while the half of the
squeeze that says "cosRatCut (qAdd a b) is within eps of z" needs the truncation
bricks at the argument qAdd a b, and every one of them (btsr_cos_high,
btsr_cos_tail, btsr_sin_tail_pos, btsr_sin_tail_neg, bt3t_cosSum_odd_up,
btsr_cosSum_odd_up_mono, ...) carries theta^2 <= 16.  With a third hypothesis

    h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int))

every ingredient is present in this file, and the remaining work is bookkeeping:

  * given eps, take N from bspx_Tc_null (on a, b and a+b) at eps/4096, using the
    monotonicity of the tail bounds, so that Tc N a, To/Tn N a, Tc N b,
    To/Tn N b and Tc N (a+b) are all below eps/1024;
  * take z_re := bsp_cosprod K a b, z_im := bsp_sinprod K a b for the K that
    hnear returns at eps/1024;
  * on each factor use bspx_cos_near / bspx_sin_near_pos / bspx_sin_near_neg (or
    the three *_cut_bracket lemmas), and feed them to cMul_near_ofRat with
    M := 128 (bspx_sinSum_abs gives |sinSum| <= 64, btsr_cosSum_bound gives
    |cosSum| <= 32), whose width is 8 * M * delta = 1024 * delta;
  * for the |x| < M side conditions of cMul_near_ofRat use btsr_cosSum_bound /
    bspx_sinSum_abs together with bspx_neg_le_of_abs_le (the qLt (qNeg M) x
    half) and bt3a_qLe_self_qAbs (the qLt x M half);
  * compose the four cMul brackets with bt2n_near / bt2n_near_cAdd /
    bt2n_near_cNeg, and close each component with cEq_of_near, whose no_max
    hypotheses are bspx_no_max_* (note the two sine ones are split by the sign of
    the argument, and bt2n_no_max_cNeg / bt2n_no_max_cAdd propagate them).

The only further item the plan needs from BT3a_Trig_Series_Proofs is the
truncation comparison "|cosSum m theta - cosSum K theta| <= C(K) for m >= K"
(and the sine analogue), immediate from btsr_cos_tail / btsr_sin_tail_pos /
btsr_sin_tail_neg plus the truncation monotonicities, with bspx_Tc_nonneg
supplying the non-negativity of the tail bounds.
--------------------------------------------------------------------------- -/


/-! ---------------------------------------------------------------------------
6.  Share arithmetic toolkit (verified; the linear facts are closed by the same
    normalisation plus omega, which is the cheapest route for this structure).
--------------------------------------------------------------------------- -/

theorem bspx_cLe_trans {A B C : Cut} (h1 : cLe A B) (h2 : cLe B C) : cLe A C :=
  fun q hq => h2 q (h1 q hq)

theorem bspx_ofRat_le_of {u v : RatV3} {c : Cut} (h1 : qLe u v) (h2 : cLe (ofRat v) c) :
    cLe (ofRat u) c :=
  fun q hq => h2 q (bspx_ofRat_le h1 q hq)

theorem bspx_le_ofRat_of {u v : RatV3} {c : Cut} (h1 : cLe c (ofRat u)) (h2 : qLe u v) :
    cLe c (ofRat v) :=
  fun q hq => bt2_qLt_of_lt_le (h1 q hq) h2

theorem bspx_qNeg_le {a b : RatV3} (h : qLe a b) : qLe (qNeg b) (qNeg a) := by
  simp only [qLe, qNeg, Int.neg_mul] at h ⊢
  omega

theorem bspx_qLt_of_not_qLe {a b : RatV3} (h : ¬ qLe a b) : qLt b a := by
  by_cases hlt : qLt b a
  · exact hlt
  · exact absurd (bt2_qLe_of_not_lt hlt) h

theorem bspx_qSub_le_radius {x d d' : RatV3} (h : qLe d d') : qLe (qSub x d') (qSub x d) :=
  bt2m_qLe_add_left (a := qNeg d') (b := qNeg d) (c := x) (bspx_qNeg_le h)

theorem bspx_qAdd_le_radius {x d d' : RatV3} (h : qLe d d') : qLe (qAdd x d) (qAdd x d') :=
  bt2m_qLe_add_left h

theorem bspx_qSub_le_left {a b c : RatV3} (h : qLe a b) : qLe (qSub a c) (qSub b c) :=
  bt2m_qLe_add_right h

theorem bspx_abs_split {x c : RatV3} (h : qLe (qAbs x) c) : qLe x c ∧ qLe (qNeg x) c :=
  ⟨bt2_qLe_trans (bt3a_qLe_self_qAbs x) h, bt2_qLe_trans (bt3a_qLe_neg_self_qAbs x) h⟩

/-- x <= y + c gives x - c <= y. -/
theorem bspx_le_sub_of (x y c : RatV3) (h : qLe x (qAdd y c)) : qLe (qSub x c) y := by
  simp only [qLe, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg] at h ⊢
  omega

/-- x - y <= c gives x <= y + c. -/
theorem bspx_le_add_of_sub (x y c : RatV3) (h : qLe (qSub x y) c) : qLe x (qAdd y c) := by
  simp only [qLe, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg] at h ⊢
  omega

theorem bspx_sub_add_cancel (a b : RatV3) : qEq (qAdd (qSub a b) b) a := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

theorem bspx_sub_sub (a b c : RatV3) : qEq (qSub (qSub a b) c) (qSub a (qAdd b c)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

theorem bspx_neg_sub (a b : RatV3) : qEq (qNeg (qSub a b)) (qSub b a) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

theorem bspx_add_add_swap (a b c : RatV3) : qEq (qAdd (qAdd a b) c) (qAdd (qAdd a c) b) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

theorem bspx_qSub_add_cancel (x d : RatV3) : qEq (qSub (qAdd x d) d) x := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

theorem bspx_qNeg_add_shift (x d : RatV3) : qEq (qNeg x) (qAdd (qNeg (qAdd x d)) d) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The permutation identity behind the shift correction of a product. -/
theorem bspx_mul_shift_id (ya σa yb σb : RatV3) :
    qEq (qSub (qMul (qAdd ya σa) (qAdd yb σb)) (qMul ya yb))
      (qAdd (qMul ya σb) (qAdd (qMul σa yb) (qMul σa σb))) := by
  simp only [qEq, qSub, qAdd, qNeg, qMul, Int.natCast_mul, Int.neg_add, Int.neg_mul, Int.mul_neg,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega


/-! ---------------------------------------------------------------------------
NOTE (second worker) — what was measured here, and where the obstruction really is.

(0) The file is unchanged above this section: 17 lemmas, all green.  The toolbox
    appended below is verified; the target bspx_expRat_add is NOT proved.

(1) THE PLAN IN THE TRAILER ABOVE CANNOT BE CARRIED OUT AS WRITTEN.
    hnear (== bsp_prod_near) returns K together with |bsp_cosprod K a b -
    cosSum K (a+b)| <= eps, but nothing bounds that K from below, and the
    cut bracket of the target argument is tied to a truncation index of our own
    choosing.  Relating cosSum K to cosSum (2N+1) needs a tail bound at
    min(K, 2N+1)/2, which for a small K is the crude one (btsr_Tc 0 = 64), and
    no lower bound on K follows from hnear: for a = 0 the hypothesis holds with
    EVERY K (bsp_cosprod K 0 b = cosSum K b exactly), so K = 0 is admissible and
    z = 1 while the cut value is cos b.  Hence hnear is unusable as it stands.
    Two ways out:
    (a) USE THE QUANTITATIVE RESIDUE.  bsp_cos_err_bound / bsp_sin_err_bound
        (BT3a_Trig_ProdId_Proofs) give, for EVERY K,
          |bsp_cosprod K a b - cosSum K (a+b)|      <= 3 * bsp_err (2K+2),
          |bsp_sinprod K a b - sinSum K (a+b)|      <= 2 * bsp_err (2K+2),
        and bsp_err (2K+2) -> 0 (bsp_err_le: bsp_err L <= 2*8^16/(16! 2^(L-16))).
        So choose K = 2N+1 yourself; K is then the same index as the cut bracket.
        bspx_ratio_mono (below) + bsp_err_le + bsp_two_pow_gt give
        "bsp_err (2*(2N+1+1)) < eps as soon as N >= M0", which is the only
        archimedean work needed; hnear can then be dropped from the statement.
    (b) or strengthen the hypothesis to "forall K >= K0, ...".

(2) cMul_near_ofRat WANTS A ONE-SIDED BRACKET, not a symmetric one:
      hx  : cLe (ofRat x) a        (every share below x is IN a)
      hax : cLe a (ofRat (x + d))
    A symmetric bracket (x - e, x + e) can be fed to it as centre x - e with
    d := 2e: the two hypotheses become cLe (ofRat (x-e)) a (available) and
    cLe a (ofRat (x+e)) (available), at the price of the centre moving to x - e.
    That centre shift is a correction of the size of the widths (see (4)).

(3) THE PARITY OBSTRUCTION (the real reason the "one extra truncation lemma"
    in the trailer is not the whole story).  bsp_cosprod K uses cosSum K and
    sinSum K at the SAME K.  On the positive branch the cut sinRatCut theta is
    the sup of the ODD truncations, so an odd K is inside the cut; on the
    negative branch it is the sup of the EVEN truncations, so sinSum (2N+1) is
    NOT in the cut (it lies at or above the sup), and the inside centre is
    sinSum (2N).  No single index serves both branches with an inside centre.
    But the SYMMETRIC bracket at the odd index does hold on both branches:
      negative branch: sinSum (2N+1) - Tn N <= sinSum (2N) in the cut, and
      the cut is below sinSum (2N) + Tn N <= sinSum (2N+1) + Tn N
      (because sinSum (2N) <= sinSum (2N+1)).
    So use the symmetric brackets of bspx_sin_br_pos / bspx_sin_br_neg and pay
    the centre shift of (2).  Alternatively carry an explicit share sigma with
      qEq (sinSum (2N+1) theta) (qAdd c sigma), qLe (qAbs sigma) (btsr_Sodd N theta)
    from bspx_sin_data-style case split, which is what bspx_mul_shift_id bounds.

(4) The centre shift costs at most 64*(d+e) + d*e per product (|cosSum| <= 32,
    |sinSum| <= 64 by btsr_cosSum_bound / bspx_sinSum_abs), and the cMul width
    is 8*M*delta = 1024*delta with M = 128.  Taking every tail below
    t := eps * 2^-32 makes the whole residual below eps*8321*2^-32 << eps, so a
    single tiny scale (bspx_c below) suffices; no fine constant tracking.

(5) All nine tails are below t at ONE index and past any prescribed bound:
    btsr_s_arch gives an explicit N with btsr_s N < t, and
      btsr_Tc N theta <= btsr_s (N+1) <= btsr_s N   (btsr_two_E_le_s + btsr_s_step_le)
      btsr_To N theta <= btsr_s (N+1) <= btsr_s N   (btsr_two_O_le_s  + btsr_s_step_le)
      btsr_Tn N theta <= btsr_s N                   (btsr_two_Sodd_le_s)
    so bspx_setup-style bookkeeping is immediate (see the discarded draft: it
    compiled the setup lemma in this shape).

(6) Anything else needed is in place: bspx_no_max_cosRatCut / _sinRatCut_pos/_neg,
    btsr_cos_isReal / btsr_sin_isReal_pos/_neg (giving IsCut for cMul_near_ofRat),
    bspx_cos_cut_bracket / bspx_sin_cut_bracket_pos/_neg, bspx_Tc/To/Tn_nonneg,
    bspx_neg_le_of_abs_le, bt3a_qLe_self_qAbs, cAdd_bracket, cNeg_bracket,
    cMul_near_ofRat, cEq_of_near, bt2n_no_max_cAdd / bt2n_no_max_cNeg.
--------------------------------------------------------------------------- -/


end Qubiticks
