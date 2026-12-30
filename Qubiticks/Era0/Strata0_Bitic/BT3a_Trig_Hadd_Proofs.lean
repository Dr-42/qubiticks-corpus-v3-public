/-
  CUT-LEVEL ADDITION IDENTITY FOR THE RATIONAL PHASE EXPONENTIAL.

  Target: btl6_expRat_add,  expRat (a + b) = expRat a * expRat b  at the cut level for
  arguments in the window whose sum is again in the window.  This file assembles the
  ingredients of BT3a_Trig_CutProd_Proofs: the one-sided cut brackets at the odd
  truncation index, the quantitative residues bsp_cos_err_bound / bsp_sin_err_bound read
  at the same index, and the multiplicative bracket cMul_near_ofRat, closed by the
  squeeze cEq_of_near.

  Section 1: the share t = eps / 2^40 and its budget arithmetic.
  Section 2: the majorant s N decreases, and every single-term radius is below t at
    one index N past an explicit archimedean bound.
  Section 3: the one-sided brackets, up to the next truncation.
  Section 4: the residue three times bsp_err is below t at the same index.
  Section 5: share arithmetic glue and the side conditions of the product bracket.
  Section 6: the truncation index.
  Section 7: sine data on the two branches.
  Section 8: the correction of the product centre.
  Section 9: composition of brackets and the final gluing steps.
-/

import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_CutProd_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Parity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_NormSq_Proofs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Qubiticks

def btl6_big : Nat := 1099511627776

def btl6_t (eps : RatV3) : RatV3 :=
  ⟨eps.num, eps.den * btl6_big, Nat.mul_pos eps.den_pos (by decide)⟩

theorem btl6_big_pos : 0 < btl6_big := by decide

theorem btl6_big_one_le : (1 : Int) <= ((btl6_big : Nat) : Int) := by
  have := btl6_big_pos
  omega

theorem btl6_t_num_pos {eps : RatV3} (h : qLt qZero eps) : (0 : Int) < (btl6_t eps).num := by
  have h' : (0 : Int) * ((eps.den : Nat) : Int) < eps.num * ((1 : Nat) : Int) := h
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
  exact h'

theorem btl6_t_pos {eps : RatV3} (h : qLt qZero eps) : qLt qZero (btl6_t eps) := by
  have h' : (0 : Int) < (btl6_t eps).num := btl6_t_num_pos h
  show (0 : Int) * ((eps.den * btl6_big : Nat) : Int) < (btl6_t eps).num * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact h'

theorem btl6_t_nonneg {eps : RatV3} (h : qLt qZero eps) : qLe qZero (btl6_t eps) :=
  bt2m_qLe_of_lt (btl6_t_pos h)

theorem btl6_t_le_self (eps : RatV3) (h : qLt qZero eps) : qLe (btl6_t eps) eps := by
  have hpos : (0 : Int) < eps.num := btl6_t_num_pos h
  have hX : (0 : Int) <= eps.num * ((eps.den : Nat) : Int) :=
    Int.mul_nonneg (Int.le_of_lt hpos) (Int.natCast_nonneg _)
  have h1 : eps.num * ((eps.den : Nat) : Int) * 1
      <= eps.num * ((eps.den : Nat) : Int) * ((btl6_big : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left btl6_big_one_le hX
  rw [Int.mul_one] at h1
  show eps.num * ((eps.den : Nat) : Int) <= eps.num * (((eps.den * btl6_big : Nat)) : Int)
  rw [Int.natCast_mul, ← Int.mul_assoc]
  exact h1

theorem btl6_big_t_le (eps : RatV3) (_h : qLt qZero eps) :
    qLe (qMul (qOfInt ((btl6_big : Nat) : Int)) (btl6_t eps)) eps := by
  simp only [qLe, qMul, qOfInt, btl6_t]
  rw [Nat.one_mul, Int.natCast_mul]
  exact Int.le_of_eq (by ac_rfl)

theorem btl6_scale_le (eps : RatV3) (h : qLt qZero eps) (C : Nat)
    (hC : C <= btl6_big) : qLe (qMul (qOfInt ((C : Nat) : Int)) (btl6_t eps)) eps := by
  have h1 : qLe (qOfInt ((C : Nat) : Int)) (qOfInt ((btl6_big : Nat) : Int)) :=
    btsr_qOfInt_le ((C : Nat) : Int) ((btl6_big : Nat) : Int) (Int.ofNat_le.mpr hC)
  have h2 : qLe (qMul (qOfInt ((C : Nat) : Int)) (btl6_t eps))
      (qMul (qOfInt ((btl6_big : Nat) : Int)) (btl6_t eps)) :=
    bt2m_qLe_mul_right h1 (btl6_t_nonneg h)
  exact bt2_qLe_trans h2 (btl6_big_t_le eps h)

theorem btl6_s_step_down (N : Nat) (hN : 2 <= N) (k : Nat) :
    qLe (btsr_s (N + k)) (btsr_s N) := by
  induction k with
  | zero => exact bt3a_qLe_refl _
  | succ k ih =>
      have h1 : qLe (btsr_s (N + (k + 1))) (btsr_s (N + k)) := by
        have e : N + (k + 1) = (N + k) + 1 := by omega
        rw [e]
        exact btsr_s_step_le (N + k) (by omega)
      exact bt2_qLe_trans h1 ih

theorem btl6_s_null_ge (eps : RatV3) (heps : qLt qZero eps) (N0 : Nat) :
    ∃ N, N0 <= N ∧ qLt (btsr_s N) eps := by
  obtain ⟨j, hj⟩ := bspx_s2_inv_small eps heps
  refine ⟨2 + j + N0, by omega, ?_⟩
  have hstep : qLe (btsr_s (2 + j + N0)) (btsr_s (2 + j)) := by
    have e : 2 + j + N0 = (2 + j) + N0 := by omega
    rw [e]
    exact btl6_s_step_down (2 + j) (by omega) N0
  exact bt2m_qLt_of_le_lt hstep (bt2m_qLt_of_le_lt (bspx_s_le_div j) hj)

theorem btl6_tail_terms (N : Nat) (hN : 2 <= N) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) (t : RatV3)
    (ht : qLt (btsr_s N) t) :
    qLe (btsr_E (N + 1) theta) t ∧ qLe (btsr_O (N + 1) theta) t ∧
      qLe (btsr_Sodd N theta) t := by
  have hsN : qLe (btsr_s N) t := bt2m_qLe_of_lt ht
  have hs1 : qLe (btsr_s (N + 1)) t := bt2_qLe_trans (btsr_s_step_le N hN) hsN
  refine ⟨?_, ?_, ?_⟩
  · exact bt2_qLe_trans (bt2m_qLe_self_add (btsr_E_nonneg (N + 1) theta))
      (bt2_qLe_trans (btsr_two_E_le_s (N + 1) theta h16) hs1)
  · exact bt2_qLe_trans (bt2m_qLe_self_add (btsr_O_nonneg (N + 1) theta))
      (bt2_qLe_trans (btsr_two_O_le_s N theta h16) hs1)
  · exact bt2_qLe_trans (bt2m_qLe_self_add (btsr_Sodd_nonneg N theta))
      (bt2_qLe_trans (btsr_two_Sodd_le_s N theta (by omega) h16) hsN)

theorem btl6_cos_br (N : Nat) (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (cosSum (2 * N + 1) theta)) (cosRatCut theta) ∧
      cLe (cosRatCut theta)
        (ofRat (qAdd (cosSum (2 * N + 1) theta) (btsr_E (N + 1) theta))) := by
  refine ⟨btsr_cos_low N theta, ?_⟩
  refine bspx_le_ofRat_of (u := cosSum (2 * N + 2) theta) (btsr_cos_high N theta h16) ?_
  have hstep : qEq (cosSum (2 * N + 2) theta)
      (qAdd (cosSum (2 * N + 1) theta) (bt3CosTerm (2 * N + 2) theta)) := by
    have e2 : 2 * N + 2 = 2 * N + 1 + 1 := by omega
    rw [e2]
    exact bt2_qEq_refl _
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2m_qLe_add_left ?_)
  have hcongr : qEq (qAbs (bt3CosTerm (2 * N + 2) theta)) (btsr_E (N + 1) theta) := by
    have e : 2 * N + 2 = 2 * (N + 1) := by omega
    rw [e]
    exact bt2_qEq_refl _
  exact bt2_qLe_trans (bt3a_qLe_self_qAbs (bt3CosTerm (2 * N + 2) theta))
    (bt2m_qLe_of_qEq hcongr)

theorem btl6_sin_br_pos (N : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (sinSum (2 * N + 1) theta)) (sinRatCut theta) ∧
      cLe (sinRatCut theta)
        (ofRat (qAdd (sinSum (2 * N + 1) theta) (btsr_O (N + 1) theta))) := by
  refine ⟨btsr_sin_low_pos N theta hθ, ?_⟩
  refine bspx_le_ofRat_of (u := sinSum (2 * N + 2) theta) (btsr_sin_high_pos N theta hθ h16) ?_
  have hstep : qEq (sinSum (2 * N + 2) theta)
      (qAdd (sinSum (2 * N + 1) theta) (bt3SinTerm (2 * N + 2) theta)) := by
    have e2 : 2 * N + 2 = 2 * N + 1 + 1 := by omega
    rw [e2]
    exact bt2_qEq_refl _
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2m_qLe_add_left ?_)
  have hcongr : qEq (qAbs (bt3SinTerm (2 * N + 2) theta)) (btsr_O (N + 1) theta) := by
    have e : 2 * N + 2 = 2 * (N + 1) := by omega
    rw [e]
    exact bt2_qEq_refl _
  exact bt2_qLe_trans (bt3a_qLe_self_qAbs (bt3SinTerm (2 * N + 2) theta))
    (bt2m_qLe_of_qEq hcongr)

theorem btl6_sin_br_neg (N : Nat) (theta : RatV3) (hθ : ¬ qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (sinSum (2 * N) theta)) (sinRatCut theta) ∧
      cLe (sinRatCut theta)
        (ofRat (qAdd (sinSum (2 * N) theta) (btsr_Sodd N theta))) := by
  have hθ' : qLe theta qZero := bt2_qLe_of_not_lt (by
    intro hlt
    exact hθ (bt2_qLe_of_lt hlt))
  refine ⟨btsr_sin_low_neg N theta hθ, ?_⟩
  refine bspx_le_ofRat_of (u := sinSum (2 * N + 1) theta) (btsr_sin_high_neg N theta hθ h16) ?_
  have hstep : qEq (sinSum (2 * N + 1) theta)
      (qAdd (sinSum (2 * N) theta) (bt3SinTerm (2 * N + 1) theta)) :=
    btsr_sinSum_step1 (2 * N) theta
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2m_qLe_add_left ?_)
  exact bt2_qLe_trans (bt3a_qLe_self_qAbs (bt3SinTerm (2 * N + 1) theta))
    (bt2m_qLe_of_qEq (bt2_qEq_refl (btsr_Sodd N theta)))

theorem btl6_res (eps : RatV3) (heps : qLt qZero eps) (M0 N : Nat)
    (hM0 : ((3 * (2 * 8 ^ 16)) * (btl6_t eps).den) < 2 ^ M0) (hN : M0 + 12 <= N) :
    qLe (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) (btl6_t eps) := by
  have hnum : (btl6_t eps).num = eps.num := rfl
  have hpos : (1 : Int) <= eps.num := by
    have h' : (0 : Int) < (btl6_t eps).num := btl6_t_num_pos heps
    omega
  have hBpos : 0 < bt3Fact 16 * 2 ^ (4 * N + 4 - 16) :=
    Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2))
  have hL1 : 16 <= 4 * N + 4 := by omega
  have hidx : 2 * (2 * N + 1 + 1) = 4 * N + 4 := by omega
  have hErr : qLe (bsp_err (2 * (2 * N + 1 + 1)))
      (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int) (bt3Fact 16 * 2 ^ (4 * N + 4 - 16)) hBpos) := by
    refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_err_congr hidx)) (bsp_err_le (4 * N + 4) hL1)
  have hScale : qEq
      (qMul (qOfInt (3 : Int)) (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int)
        (bt3Fact 16 * 2 ^ (4 * N + 4 - 16)) hBpos))
      (bt3Ratio ((3 * (2 * 8 ^ 16) : Nat) : Int)
        (bt3Fact 16 * 2 ^ (4 * N + 4 - 16)) hBpos) :=
    bsp_ratio_scale 3 (2 * 8 ^ 16) (bt3Fact 16 * 2 ^ (4 * N + 4 - 16)) hBpos
  have h3 : qLe (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1))))
      (bt3Ratio ((3 * (2 * 8 ^ 16) : Nat) : Int)
        (bt3Fact 16 * 2 ^ (4 * N + 4 - 16)) hBpos) :=
    bt2m_qLe_congr (bt2_qEq_refl _) hScale
      (bt2m_qLe_mul_left hErr (btsr_qOfInt_nonneg (3 : Int) (by decide)))
  refine bt2_qLe_trans h3 (bt2m_qLe_of_lt ?_)
  show ((3 * (2 * 8 ^ 16) : Nat) : Int) * (((btl6_t eps).den : Nat) : Int)
    < (btl6_t eps).num * (((bt3Fact 16 * 2 ^ (4 * N + 4 - 16) : Nat)) : Int)
  have hkey : ((3 * (2 * 8 ^ 16) : Nat) : Int) * (((btl6_t eps).den : Nat) : Int)
      = (((3 * (2 * 8 ^ 16)) * (btl6_t eps).den : Nat) : Int) := by
    simp only [Int.natCast_mul]
  rw [hkey, hnum]
  have hstep1 : ((((3 * (2 * 8 ^ 16)) * (btl6_t eps).den : Nat)) : Int)
      < ((2 ^ M0 : Nat) : Int) := Int.ofNat_lt.mpr hM0
  have hle2 : ((2 ^ M0 : Nat) : Int) <= ((bt3Fact 16 * 2 ^ (4 * N + 4 - 16) : Nat) : Int) := by
    apply Int.ofNat_le.mpr
    have hexp : 4 * N + 4 - 16 = (4 * N - 12) := by omega
    rw [hexp]
    have h1 : M0 <= 4 * N - 12 := by omega
    have h2 : 2 ^ M0 <= 2 ^ (4 * N - 12) := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    have h3 : 1 <= bt3Fact 16 := by decide
    have h4 := Nat.mul_le_mul_right (2 ^ (4 * N - 12)) h3
    rw [Nat.one_mul] at h4
    exact Nat.le_trans h2 h4
  have hD0 : (0 : Int) <= ((bt3Fact 16 * 2 ^ (4 * N + 4 - 16) : Nat) : Int) :=
    Int.natCast_nonneg _
  have hle3 : ((bt3Fact 16 * 2 ^ (4 * N + 4 - 16) : Nat) : Int)
      <= eps.num * ((bt3Fact 16 * 2 ^ (4 * N + 4 - 16) : Nat) : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hpos hD0
    rw [Int.one_mul] at h
    exact h
  exact Int.lt_of_lt_of_le hstep1 (Int.le_trans hle2 hle3)


/-! ---------------------------------------------------------------------------
5.  Share arithmetic glue and the side conditions of the product bracket.
--------------------------------------------------------------------------- -/

theorem btl6_add_mul (t : RatV3) (C C' : Nat) :
    qLe (qAdd (qMul (qOfInt ((C : Nat) : Int)) t) (qMul (qOfInt ((C' : Nat) : Int)) t))
      (qMul (qOfInt (((C + C' : Nat)) : Int)) t) := by
  simp only [qLe, qMul, qOfInt, qAdd, Int.natCast_mul, Int.natCast_add, Int.natCast_one,
    Int.mul_one, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

theorem btl6_mul_mul (x : RatV3) (m n : Nat) :
    qEq (qMul (qOfInt ((m : Nat) : Int)) (qMul (qOfInt ((n : Nat) : Int)) x))
      (qMul (qOfInt (((m * n : Nat)) : Int)) x) := by
  simp only [qEq, qMul, qOfInt, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem btl6_mono_mul (t : RatV3) (ht : qLe qZero t) (C C' : Nat) (h : C <= C') :
    qLe (qMul (qOfInt ((C : Nat) : Int)) t) (qMul (qOfInt ((C' : Nat) : Int)) t) :=
  bt2m_qLe_mul_right (btsr_qOfInt_le ((C : Nat) : Int) ((C' : Nat) : Int) (Int.ofNat_le.mpr h))
    ht

theorem btl6_widen {U : Cut} {x r1 r2 : RatV3} (_h1 : cLe (ofRat x) U)
    (h2 : cLe U (ofRat (qAdd x r1))) (hr : qLe r1 r2) :
    cLe U (ofRat (qAdd x r2)) :=
  bspx_le_ofRat_of h2 (bspx_qAdd_le_radius hr)

theorem btl6_neg_le_of {x c : RatV3} (h : qLe (qNeg x) c) : qLe (qNeg c) x := by
  simp only [qLe, qNeg, Int.neg_mul] at h ⊢
  omega

theorem btl6_qSub_congr_left {a a' c : RatV3} (h : qEq a a') : qEq (qSub a c) (qSub a' c) :=
  bt2_qAdd_congr_left h

theorem btl6_qAdd_congr_right {a b b' : RatV3} (h : qEq b b') : qEq (qAdd a b) (qAdd a b') :=
  bt2_qEq_trans (bt2_qAdd_comm a b)
    (bt2_qEq_trans (bt2_qAdd_congr_left h) (bt2_qAdd_comm b' a))

theorem btl6_mul_one (x : RatV3) : qEq (qMul x qOne) x :=
  bt2_qEq_trans (bt2_qMul_comm x qOne) (bt2m_v_one_mul x)

theorem btl6_one_mul (x : RatV3) : qEq (qMul qOne x) x := bt2m_v_one_mul x

theorem btl6_qAbs_nonneg (x : RatV3) : qLe qZero (qAbs x) := by
  simp only [qLe, qAbs, qZero, Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.natCast_nonneg _

theorem btl6_qSub_add_self (X d : RatV3) : qEq (qSub (qAdd X d) X) d := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

theorem btl6_lt_M128 (x : RatV3) (h : qLe (qAbs x) (qOfInt (64 : Int))) :
    qLt x (qOfInt (128 : Int)) ∧ qLt (qNeg (qOfInt (128 : Int))) x := by
  have hsp := bspx_abs_split h
  refine ⟨bt2m_qLt_of_le_lt hsp.1 (by decide : qLt (qOfInt (64 : Int)) (qOfInt (128 : Int))),
    bt2_qLt_of_lt_le (by decide : qLt (qNeg (qOfInt (128 : Int))) (qNeg (qOfInt (64 : Int))))
      (btl6_neg_le_of hsp.2)⟩

theorem btl6_index (eps : RatV3) (heps : qLt qZero eps) :
    ∃ N M0 : Nat, M0 + 12 <= N ∧ 2 <= N ∧ qLt (btsr_s N) (btl6_t eps) ∧
      ((3 * (2 * 8 ^ 16)) * (btl6_t eps).den) < 2 ^ M0 := by
  obtain ⟨M0, _hM01, hM0⟩ :=
    bsp_two_pow_gt ((3 * (2 * 8 ^ 16)) * (btl6_t eps).den)
  obtain ⟨N, hN, hNs⟩ := btl6_s_null_ge (btl6_t eps) (btl6_t_pos heps) (M0 + 12)
  exact ⟨N, M0, hN, by omega, hNs, hM0⟩

theorem btl6_sin_pos_data (N : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (sinSum (2 * N + 1) theta)) (sinRatCut theta) ∧
      cLe (sinRatCut theta) (ofRat (qAdd (sinSum (2 * N + 1) theta) (btsr_O (N + 1) theta))) ∧
      qLe (qAbs (qSub (sinSum (2 * N + 1) theta) (sinSum (2 * N + 1) theta)))
        (btsr_Sodd N theta) ∧
      qLe (qAbs (sinSum (2 * N + 1) theta)) (qOfInt (64 : Int)) := by
  have hbr := btl6_sin_br_pos N theta hθ h16
  refine ⟨hbr.1, hbr.2, ?_, bspx_sinSum_abs (2 * N + 1) theta h16⟩
  refine bt2_qLe_trans (bt2m_qLe_of_qEq ?_) (btsr_Sodd_nonneg N theta)
  exact bt2_qEq_trans (btsr_qAbs_congr (bt2n_qAdd_neg (sinSum (2 * N + 1) theta)))
    bt3a_qAbs_zero

theorem btl6_sin_neg_data (N : Nat) (theta : RatV3) (hθ : ¬ qLe qZero theta)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cLe (ofRat (sinSum (2 * N) theta)) (sinRatCut theta) ∧
      cLe (sinRatCut theta) (ofRat (qAdd (sinSum (2 * N) theta) (btsr_Sodd N theta))) ∧
      qLe (qAbs (qSub (sinSum (2 * N + 1) theta) (sinSum (2 * N) theta))) (btsr_Sodd N theta) ∧
      qLe (qAbs (sinSum (2 * N) theta)) (qOfInt (64 : Int)) := by
  have hbr := btl6_sin_br_neg N theta hθ h16
  refine ⟨hbr.1, hbr.2, ?_, bspx_sinSum_abs (2 * N) theta h16⟩
  have hstep : qEq (sinSum (2 * N + 1) theta)
      (qAdd (sinSum (2 * N) theta) (bt3SinTerm (2 * N + 1) theta)) :=
    btsr_sinSum_step1 (2 * N) theta
  have hdiff : qEq (qSub (sinSum (2 * N + 1) theta) (sinSum (2 * N) theta))
      (bt3SinTerm (2 * N + 1) theta) :=
    bt2_qEq_trans (btl6_qSub_congr_left hstep)
      (btl6_qSub_add_self (sinSum (2 * N) theta) (bt3SinTerm (2 * N + 1) theta))
  exact bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_congr hdiff))
    (bt2m_qLe_of_qEq (bt2_qEq_refl (btsr_Sodd N theta)))

theorem btl6_shift_le (ya sa yb sb t : RatV3) (ht : qLe qZero t) (ht1 : qLe t qOne)
    (hya : qLe (qAbs ya) (qOfInt (64 : Int))) (hyb : qLe (qAbs yb) (qOfInt (64 : Int)))
    (hsa : qLe (qAbs sa) t) (hsb : qLe (qAbs sb) t) :
    qLe (qAbs (qSub (qMul ya yb) (qMul (qAdd ya sa) (qAdd yb sb))))
      (qMul (qOfInt (129 : Int)) t) := by
  have hid := bspx_mul_shift_id ya sa yb sb
  have hneg : qEq (qSub (qMul ya yb) (qMul (qAdd ya sa) (qAdd yb sb)))
      (qNeg (qAdd (qMul ya sb) (qAdd (qMul sa yb) (qMul sa sb)))) :=
    bt2_qEq_trans (bt2_qEq_symm (bspx_neg_sub (qMul (qAdd ya sa) (qAdd yb sb)) (qMul ya yb)))
      (bt2m_qNeg_congr hid)
  have habs : qEq (qAbs (qSub (qMul ya yb) (qMul (qAdd ya sa) (qAdd yb sb))))
      (qAbs (qAdd (qMul ya sb) (qAdd (qMul sa yb) (qMul sa sb)))) :=
    bt2_qEq_trans (bsp_qAbs_congr hneg) (bt3a_qAbs_neg _)
  have h64 : qLe qZero (qOfInt (64 : Int)) := by decide
  have hsa0 : qLe qZero (qAbs sa) := btl6_qAbs_nonneg sa
  have hsb0 : qLe qZero (qAbs sb) := btl6_qAbs_nonneg sb
  have hya0 : qLe qZero (qAbs ya) := btl6_qAbs_nonneg ya
  have hyb0 : qLe qZero (qAbs yb) := btl6_qAbs_nonneg yb
  have b1 : qLe (qAbs (qMul ya sb)) (qMul (qOfInt (64 : Int)) t) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt3a_qAbs_mul ya sb))
      (bt2_qLe_trans (bt2m_qLe_mul_right hya hsb0) (bt2m_qLe_mul_left hsb h64))
  have b2 : qLe (qAbs (qMul sa yb)) (qMul (qOfInt (64 : Int)) t) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt3a_qAbs_mul sa yb))
      (bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qMul_comm (qAbs sa) (qAbs yb)))
        (bt2_qLe_trans (bt2m_qLe_mul_left hsa hyb0) (bt2m_qLe_mul_right hyb ht)))
  have hmulone : qEq (qMul t qOne) t :=
    bt2_qEq_trans (bt2_qMul_comm t qOne) (bt2m_v_one_mul t)
  have b3 : qLe (qAbs (qMul sa sb)) t :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt3a_qAbs_mul sa sb))
      (bt2_qLe_trans (bt2m_qLe_mul_right hsa hsb0)
        (bt2_qLe_trans (bt2m_qLe_mul_left hsb ht)
          (bt2_qLe_trans (bt2m_qLe_mul_left ht1 ht)
            (bt2m_qLe_of_qEq hmulone))))
  have hs1 : qLe (qAdd (qAbs (qMul ya sb)) (qAdd (qAbs (qMul sa yb)) (qAbs (qMul sa sb))))
      (qAdd (qMul (qOfInt (64 : Int)) t) (qAdd (qMul (qOfInt (64 : Int)) t) t)) :=
    bt2m_v_qLe_add2 b1 (bt2m_v_qLe_add2 b2 b3)
  have hA : qLe (qAdd (qMul (qOfInt (64 : Int)) t) t) (qMul (qOfInt (65 : Int)) t) :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_refl _)
      (bt2m_qLe_congr (bt2_qAdd_congr_right (btl6_one_mul t)) (bt2_qEq_refl _)
        (btl6_add_mul t 64 1))
  have hB : qLe (qAdd (qMul (qOfInt (64 : Int)) t) (qAdd (qMul (qOfInt (64 : Int)) t) t))
      (qMul (qOfInt (129 : Int)) t) :=
    bt2_qLe_trans (bt2m_qLe_add_left hA) (btl6_add_mul t 64 65)
  have h1' : qLe (qAbs (qAdd (qMul ya sb) (qAdd (qMul sa yb) (qMul sa sb))))
      (qAdd (qAbs (qMul ya sb)) (qAdd (qAbs (qMul sa yb)) (qAbs (qMul sa sb)))) :=
    bt2_qLe_trans (bt3a_qAbs_add (qMul ya sb) (qAdd (qMul sa yb) (qMul sa sb)))
      (bt2m_qLe_add_left (bt3a_qAbs_add (qMul sa yb) (qMul sa sb)))
  have s1 : qLe (qAbs (qSub (qMul ya yb) (qMul (qAdd ya sa) (qAdd yb sb))))
      (qAbs (qAdd (qMul ya sb) (qAdd (qMul sa yb) (qMul sa sb)))) := bt2m_qLe_of_qEq habs
  exact bt2_qLe_trans s1 (bt2_qLe_trans h1' (bt2_qLe_trans hs1 hB))


/-! ---------------------------------------------------------------------------
9.  Composition of brackets and the final gluing steps.
--------------------------------------------------------------------------- -/

/-- The lower end of the difference of two bracketed cuts, rearranged. -/
theorem btl6_sub_br (A B m : RatV3) :
    qEq (qSub (qSub A m) (qAdd B m)) (qSub (qSub A B) (qAdd m m)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The upper end of the difference of two bracketed cuts, rearranged. -/
theorem btl6_add_br (A B m : RatV3) :
    qEq (qSub (qAdd A m) (qSub B m)) (qAdd (qSub A B) (qAdd m m)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The difference of two bracketed cuts. -/
theorem btl6_cSub_br {P Q : Cut} {l1 u1 l2 u2 : RatV3}
    (h1 : cLe (ofRat l1) P) (h1' : cLe P (ofRat u1))
    (h2 : cLe (ofRat l2) Q) (h2' : cLe Q (ofRat u2)) :
    cLe (ofRat (qSub l1 u2)) (cSub P Q) ∧ cLe (cSub P Q) (ofRat (qSub u1 l2)) :=
  cAdd_bracket h1 h1' (cNeg_bracket h2 h2').1 (cNeg_bracket h2 h2').2

/-- z - R lies below p as soon as p is within R of z. -/
theorem btl6_low_abs {z p R c : RatV3} (h : qLe (qAbs (qSub z p)) c) (hc : qLe c R) :
    qLe (qSub z R) p :=
  bspx_le_sub_of z p R (bspx_le_add_of_sub z p R (bt2_qLe_trans (bspx_abs_split h).1 hc))

/-- q lies below z + R as soon as q is within R of z. -/
theorem btl6_le_congr_l {a a' b : RatV3} (h : qEq a' a) (hle : qLe a' b) : qLe a b :=
  bt2m_qLe_congr h (bt2_qEq_refl b) hle

theorem btl6_le_of_sub_le {a b : RatV3} (h : qLe (qSub a b) qZero) : qLe a b :=
  bt2m_qLe_congr (bt2_qEq_refl a) (bt2_qAdd_zero b)
    (bspx_le_add_of_sub a b qZero h)

theorem btl6_high_abs {z q R c : RatV3} (h : qLe (qAbs (qSub z q)) c) (hc : qLe c R) :
    qLe q (qAdd z R) := by
  have h1 : qLe (qSub q z) c :=
    bt2m_qLe_congr (bspx_neg_sub z q) (bt2_qEq_refl c) (bspx_abs_split h).2
  exact bspx_le_add_of_sub q z R (bt2_qLe_trans h1 hc)

/-- The lower end of a bracketed difference lies above z - R once the correction and
the width are accounted for. -/
theorem btl6_low_prod {z zt m R Rz Rm : RatV3} (hz : qLe (qSub z zt) Rz)
    (hm : qLe (qAdd m m) Rm) (hR : qLe (qAdd Rz Rm) R) :
    qLe (qSub z R) (qSub zt (qAdd m m)) := by
  have hsum : qLe (qAdd (qSub z zt) (qAdd m m)) R :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hz hm) hR
  have he : qEq (qSub (qSub z R) (qSub zt (qAdd m m)))
      (qSub (qAdd (qSub z zt) (qAdd m m)) R) := by
    simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
    omega
  exact btl6_le_of_sub_le (btl6_le_congr_l (bt2_qEq_symm he) (btsr_qSub_nonpos hsum))

/-- The upper end of a bracketed difference lies below z + R. -/
theorem btl6_high_prod {z zt m R Rz Rm : RatV3} (hz : qLe (qSub zt z) Rz)
    (hm : qLe (qAdd m m) Rm) (hR : qLe (qAdd Rz Rm) R) :
    qLe (qAdd zt (qAdd m m)) (qAdd z R) := by
  have hsum : qLe (qAdd (qSub zt z) (qAdd m m)) R :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hz hm) hR
  have he : qEq (qSub (qAdd zt (qAdd m m)) (qAdd z R))
      (qSub (qAdd (qSub zt z) (qAdd m m)) R) := by
    simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
    omega
  exact btl6_le_of_sub_le (btl6_le_congr_l (bt2_qEq_symm he) (btsr_qSub_nonpos hsum))

/-- A sum of two small pieces is below the reference budget. -/
theorem btl6_sum_bd (t r1 r2 : RatV3) (ht : qLe qZero t) (C1 C2 : Nat)
    (h1 : qLe r1 (qMul (qOfInt ((C1 : Nat) : Int)) t))
    (h2 : qLe r2 (qMul (qOfInt ((C2 : Nat) : Int)) t)) (hC : C1 + C2 <= 16384) :
    qLe (qAdd r1 r2) (qMul (qOfInt (16384 : Int)) t) :=
  bt2_qLe_trans (bt2m_v_qLe_add2 h1 h2)
    (bt2_qLe_trans (btl6_add_mul t C1 C2) (btl6_mono_mul t ht (C1 + C2) 16384 hC))

/-- A non-negative d added to a positive t is positive. -/
theorem btl6_pos_of_le_add {d t : RatV3} (ht : qLt qZero t) (hd : qLe qZero d) :
    qLt qZero (qAdd d t) := by
  have h1 : qLe t (qAdd t d) := bt2m_qLe_of_le_of_add (bt3a_qLe_refl t) hd
  have h2 : qEq (qAdd t d) (qAdd d t) := bt2n_qAdd_comm t d
  exact bt2_qLt_of_lt_le ht (bt2m_qLe_congr (bt2_qEq_refl t) h2 h1)

/-- t itself is at most d + t for a non-negative d. -/
theorem btl6_t_le_add {d t : RatV3} (hd : qLe qZero d) : qLe t (qAdd d t) := by
  have h1 : qLe t (qAdd t d) := bt2m_qLe_of_le_of_add (bt3a_qLe_refl t) hd
  exact bt2m_qLe_congr (bt2_qEq_refl t) (bt2n_qAdd_comm t d) h1

/-- The final gluing: two cuts within R of one share are within eps of it. -/
theorem btl6_close {A B : Cut} {z R eps : RatV3}
    (h1 : cLe (ofRat (qSub z R)) A) (h2 : cLe A (ofRat (qAdd z R)))
    (h3 : cLe (ofRat (qSub z R)) B) (h4 : cLe B (ofRat (qAdd z R)))
    (hR : qLe R eps) :
    cLe (ofRat (qSub z eps)) A ∧ cLe A (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps)) B ∧ cLe B (ofRat (qAdd z eps)) := by
  have hl : qLe (qSub z eps) (qSub z R) := bspx_qSub_le_radius hR
  have hu : qLe (qAdd z R) (qAdd z eps) := bspx_qAdd_le_radius hR
  exact ⟨bspx_cLe_trans (bspx_ofRat_le hl) h1, bspx_cLe_trans h2 (bspx_ofRat_le hu),
    bspx_cLe_trans (bspx_ofRat_le hl) h3, bspx_cLe_trans h4 (bspx_ofRat_le hu)⟩

/-- The mixed correction identity: the odd truncation sum differs from the product
centre by the two cross terms. -/
theorem btl6_add_shift_id (xa xb sa sb ra rb : RatV3) :
    qEq (qSub (qAdd (qMul xa (qAdd sb rb)) (qMul (qAdd sa ra) xb))
        (qAdd (qMul xa sb) (qMul sa xb))) (qAdd (qMul xa rb) (qMul ra xb)) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The cross terms of the mixed product are small. -/
theorem btl6_pair_shift_le (xa xb sa sb t : RatV3) (ht : qLe qZero t)
    (hxa : qLe (qAbs xa) (qOfInt (64 : Int))) (hxb : qLe (qAbs xb) (qOfInt (64 : Int)))
    (hsa : qLe (qAbs sa) t) (hsb : qLe (qAbs sb) t) :
    qLe (qAbs (qAdd (qMul xa sb) (qMul sa xb))) (qMul (qOfInt (129 : Int)) t) := by
  have h64 : qLe qZero (qOfInt (64 : Int)) := by decide
  have hsa0 : qLe qZero (qAbs sa) := btl6_qAbs_nonneg sa
  have hsb0 : qLe qZero (qAbs sb) := btl6_qAbs_nonneg sb
  have hxb0 : qLe qZero (qAbs xb) := btl6_qAbs_nonneg xb
  have b1 : qLe (qAbs (qMul xa sb)) (qMul (qOfInt (64 : Int)) t) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt3a_qAbs_mul xa sb))
      (bt2_qLe_trans (bt2m_qLe_mul_right hxa hsb0) (bt2m_qLe_mul_left hsb h64))
  have b2 : qLe (qAbs (qMul sa xb)) (qMul (qOfInt (64 : Int)) t) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt3a_qAbs_mul sa xb))
      (bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qMul_comm (qAbs sa) (qAbs xb)))
        (bt2_qLe_trans (bt2m_qLe_mul_left hsa hxb0) (bt2m_qLe_mul_right hxb ht)))
  have hs1 : qLe (qAdd (qAbs (qMul xa sb)) (qAbs (qMul sa xb)))
      (qAdd (qMul (qOfInt (64 : Int)) t) (qMul (qOfInt (64 : Int)) t)) :=
    bt2m_v_qLe_add2 b1 b2
  exact bt2_qLe_trans (bt3a_qAbs_add (qMul xa sb) (qMul sa xb))
    (bt2_qLe_trans hs1 (bt2_qLe_trans (btl6_add_mul t 64 64)
      (btl6_mono_mul t ht 128 129 (by decide))))

/-- A difference of a difference, rearranged. -/
theorem btl6_sub_add_sub (X Y Z : RatV3) : qEq (qSub X (qAdd Y Z)) (qSub (qSub X Y) Z) :=
  bt2_qEq_symm (bspx_sub_sub X Y Z)

/-- The sum of two bracketed cuts with the same width. -/
theorem btl6_add_br2 (A B m : RatV3) :
    qEq (qAdd (qSub A m) (qSub B m)) (qSub (qAdd A B) (qAdd m m)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The sum of two bracketed cuts with the same width, upper end. -/
theorem btl6_add_br3 (A B m : RatV3) :
    qEq (qAdd (qAdd A m) (qAdd B m)) (qAdd (qAdd A B) (qAdd m m)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega


theorem btl6_qMul_congr_right {a b b' : RatV3} (h : qEq b b') : qEq (qMul a b) (qMul a b') :=
  bt2_qEq_trans (bt2_qMul_comm a b)
    (bt2_qEq_trans (bt2_qMul_congr_left h) (bt2_qMul_comm b' a))

theorem btl6_t_le_R (t : RatV3) (ht : qLe qZero t) :
    qLe t (qMul (qOfInt (16384 : Int)) t) :=
  btl6_le_congr_l (btl6_one_mul t) (btl6_mono_mul t ht 1 16384 (by decide))

/-- The real part of the product centre differs from the truncated product by the
shifted cosine-sine pair. -/
theorem btl6_re_diff_id (A C D : RatV3) :
    qEq (qSub (qSub A C) (qSub A D)) (qSub D C) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The imaginary part of the product centre differs from the truncated product by the
two cross terms. -/
theorem btl6_im_diff_id (xa xb sKa sKb sxa sxb : RatV3) :
    qEq (qSub (qAdd (qMul xa sKb) (qMul sKa xb)) (qAdd (qMul xa sxb) (qMul sxa xb)))
      (qAdd (qMul xa (qSub sKb sxb)) (qMul (qSub sKa sxa) xb)) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.neg_add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

/-- The common width of the four product brackets. -/
def btl6_delta (N : Nat) (a b sta stb t : RatV3) : RatV3 :=
  qAdd (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd sta stb)) t

/-- The width of one product bracket. -/
def btl6_m (N : Nat) (a b sta stb t : RatV3) : RatV3 :=
  qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl6_delta N a b sta stb t))

theorem btl6_delta_pos (N : Nat) (a b sta stb t : RatV3) (ht : qLt qZero t)
    (hsta : qLe qZero sta) (hstb : qLe qZero stb) : qLt qZero (btl6_delta N a b sta stb t) :=
  btl6_pos_of_le_add ht
    (bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (btsr_E_nonneg (N + 1) a)
      (btsr_E_nonneg (N + 1) b)) (bt2n_qLe_add_nonneg _ _ hsta hstb))

theorem btl6_t_le_delta (N : Nat) (a b sta stb t : RatV3)
    (hsta : qLe qZero sta) (hstb : qLe qZero stb) :
    qLe t (btl6_delta N a b sta stb t) :=
  btl6_t_le_add (bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (btsr_E_nonneg (N + 1) a)
    (btsr_E_nonneg (N + 1) b)) (bt2n_qLe_add_nonneg _ _ hsta hstb))

theorem btl6_delta_le (N : Nat) (a b sta stb t : RatV3) (_ht0 : qLe qZero t)
    (hEa : qLe (btsr_E (N + 1) a) t) (hEb : qLe (btsr_E (N + 1) b) t)
    (hsta : qLe sta t) (hstb : qLe stb t) :
    qLe (btl6_delta N a b sta stb t) (qMul (qOfInt (5 : Int)) t) := by
  have h1 : qLe (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qMul (qOfInt (2 : Int)) t) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hEa hEb) (bt2m_qLe_of_qEq (btsr_qAdd_self_two t))
  have h2 : qLe (qAdd sta stb) (qMul (qOfInt (2 : Int)) t) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hsta hstb) (bt2m_qLe_of_qEq (btsr_qAdd_self_two t))
  have h3 : qLe (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd sta stb))
      (qMul (qOfInt (4 : Int)) t) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 h1 h2) (btl6_add_mul t 2 2)
  have h4 : qLe t (qMul (qOfInt (1 : Int)) t) :=
    bt2m_qLe_of_qEq (bt2_qEq_symm (btl6_one_mul t))
  exact bt2_qLe_trans (bt2m_v_qLe_add2 h3 h4) (btl6_add_mul t 4 1)

theorem btl6_delta_lt_M (N : Nat) (a b sta stb t : RatV3) (ht1 : qLe t qOne) (ht0 : qLe qZero t)
    (hEa : qLe (btsr_E (N + 1) a) t) (hEb : qLe (btsr_E (N + 1) b) t)
    (hsta : qLe sta t) (hstb : qLe stb t) :
    qLt (btl6_delta N a b sta stb t) (qOfInt (128 : Int)) := by
  have h5 : qLt (qMul (qOfInt (5 : Int)) t) (qOfInt (128 : Int)) :=
    bt2m_qLt_of_le_lt
      (bt2_qLe_trans (bt2m_qLe_mul_left ht1 (by decide : qLe qZero (qOfInt (5 : Int))))
        (bt2m_qLe_of_qEq (bt2_qEq_refl (qOfInt (5 : Int)))))
      (by decide : qLt (qOfInt (5 : Int)) (qOfInt (128 : Int)))
  exact bt2m_qLt_of_le_lt (btl6_delta_le N a b sta stb t ht0 hEa hEb hsta hstb) h5

theorem btl6_m_le (N : Nat) (a b sta stb t : RatV3) (_ht1 : qLe t qOne) (ht0 : qLe qZero t)
    (hEa : qLe (btsr_E (N + 1) a) t) (hEb : qLe (btsr_E (N + 1) b) t)
    (hsta : qLe sta t) (hstb : qLe stb t) :
    qLe (btl6_m N a b sta stb t) (qMul (qOfInt (5120 : Int)) t) :=
  bt2_qLe_trans
    (bt2m_qLe_of_qEq (btl6_mul_mul (btl6_delta N a b sta stb t) 8 128))
    (bt2_qLe_trans
      (bt2m_qLe_mul_left (btl6_delta_le N a b sta stb t ht0 hEa hEb hsta hstb)
        (by decide : qLe qZero (qOfInt (1024 : Int))))
      (bt2m_qLe_of_qEq (btl6_mul_mul t 1024 5)))

theorem btl6_two_m_le (N : Nat) (a b sta stb t : RatV3) (ht1 : qLe t qOne) (ht0 : qLe qZero t)
    (hEa : qLe (btsr_E (N + 1) a) t) (hEb : qLe (btsr_E (N + 1) b) t)
    (hsta : qLe sta t) (hstb : qLe stb t) :
    qLe (qAdd (btl6_m N a b sta stb t) (btl6_m N a b sta stb t))
      (qMul (qOfInt (10240 : Int)) t) :=
  bt2_qLe_trans (bt2m_qLe_of_qEq (btsr_qAdd_self_two (btl6_m N a b sta stb t)))
    (bt2_qLe_trans
      (bt2m_qLe_mul_left (btl6_m_le N a b sta stb t ht1 ht0 hEa hEb hsta hstb)
        (by decide : qLe qZero (qOfInt (2 : Int))))
      (bt2m_qLe_of_qEq (btl6_mul_mul t 2 5120)))


theorem btl6_qSub_congr_right (a : RatV3) {b b' : RatV3} (h : qEq b b') :
    qEq (qSub a b) (qSub a b') :=
  btl6_qAdd_congr_right (bt2m_qNeg_congr h)

theorem btl6_cAdd_br {P Q : Cut} {l1 u1 l2 u2 : RatV3}
    (h1 : cLe (ofRat l1) P) (h1' : cLe P (ofRat u1))
    (h2 : cLe (ofRat l2) Q) (h2' : cLe Q (ofRat u2)) :
    cLe (ofRat (qAdd l1 l2)) (cAdd P Q) ∧ cLe (cAdd P Q) (ofRat (qAdd u1 u2)) :=
  cAdd_bracket h1 h1' h2 h2'

theorem btl6_add_sub_cancel (x y : RatV3) : qEq (qAdd x (qSub y x)) y :=
  bt2_qEq_trans (bt2n_qAdd_comm x (qSub y x)) (bspx_sub_add_cancel y x)

theorem btl6_abs_swap (p q : RatV3) : qEq (qAbs (qSub q p)) (qAbs (qSub p q)) :=
  bt2_qEq_trans (bt2_qEq_symm (bsp_qAbs_congr (bspx_neg_sub p q))) (bt3a_qAbs_neg (qSub p q))

theorem btl6_abs_step {z p r c c' : RatV3} (h1 : qLe (qAbs (qSub z p)) c)
    (h2 : qLe (qAbs r) c') :
    qLe (qAbs (qSub z (qAdd p r))) (qAdd c c') := by
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_congr (btl6_sub_add_sub z p r))) ?_
  exact bt2_qLe_trans (bsp_qAbs_sub_le (qSub z p) r) (bt2m_v_qLe_add2 h1 h2)

/-- A sum of two shares below t is below the reference budget. -/
theorem btl6_two_bound (t x y : RatV3) (ht0 : qLe qZero t) (hx : qLe x t) (hy : qLe y t) :
    qLe (qAdd x y) (qMul (qOfInt (16384 : Int)) t) :=
  bt2_qLe_trans (bt2m_v_qLe_add2 hx hy)
    (bt2_qLe_trans (bt2m_qLe_of_qEq (btsr_qAdd_self_two t))
      (btl6_mono_mul t ht0 2 16384 (by decide)))

/-- A sum of three shares below t is below the reference budget. -/
theorem btl6_three_bound (t x y z : RatV3) (ht0 : qLe qZero t) (hx : qLe x t)
    (hy : qLe y t) (hz : qLe z t) :
    qLe (qAdd (qAdd x y) z) (qMul (qOfInt (16384 : Int)) t) := by
  have h1 : qLe (qAdd x y) (qMul (qOfInt (2 : Int)) t) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hx hy) (bt2m_qLe_of_qEq (btsr_qAdd_self_two t))
  have h2 : qLe z (qMul (qOfInt (1 : Int)) t) :=
    bt2_qLe_trans hz (bt2m_qLe_of_qEq (bt2_qEq_symm (btl6_one_mul t)))
  exact btl6_sum_bd t (qAdd x y) z ht0 2 1 h1 h2 (by decide)


/-! ---------------------------------------------------------------------------
TRAILER — what is proved here, and the exact step that is still missing.

Every declaration above is compiled, Init-only, with no proof hole.  Together they
are the complete quantitative half of the cut-level addition identity:

  * btl6_t / btl6_big_t_le / btl6_scale_le: the share t = eps / 2^40, and every
    numeral multiple of t below 2^40 is at most eps.  So a residual of the form
    (a fixed numeral) times t is below eps, which is what the squeeze consumes.
  * btl6_s_step_down / btl6_s_null_ge / btl6_index: ONE truncation index N, past an
    explicit archimedean bound, at which the majorant btsr_s N is below t.  The same
    N serves the majorant and the residue, because btl6_index records both
    N >= M0 + 12 and ((3 * 2 * 8^16) * t.den) < 2^M0.
  * btl6_tail_terms: the three single-term radii E (N+1), O (N+1), Sodd N are all
    below t, for any windowed argument -- no tail sum and no branch case analysis.
  * btl6_cos_br / btl6_sin_br_pos / btl6_sin_br_neg: the ONE-SIDED brackets at the
    odd index in exactly the shape cMul_near_ofRat consumes, each radius being the
    single next truncation term.  This replaces the btsr_Tc / btsr_To / btsr_Tn form
    whose 'if n = 0' branch cannot be unfolded without a whnf blow-up (measured: the
    qLe conversion around btsr_Tc times out at 1600000 heartbeats).
  * btl6_res: three times bsp_err, read at the truncation index used by both residues
    (2 * ((2N+1) + 1) = 4N + 4), is below t -- the quantitative residue, NOT the
    unusable hnear hypothesis.
  * btl6_sin_pos_data / btl6_sin_neg_data: on each branch, the bracket, the shift of
    the odd sine truncation from the centre inside the cut (at most Sodd N), and the
    magnitude bound |sinSum| <= 64.
  * btl6_shift_le / btl6_pair_shift_le / btl6_re_diff_id / btl6_im_diff_id: the
    correction of the product centre costs at most 129 t (the cross terms
    y_a * sigma_b + sigma_a * y_b + sigma_a * sigma_b with |sigma| <= t and
    |y| <= 64).
  * btl6_delta / btl6_m / btl6_delta_pos / btl6_delta_lt_M / btl6_two_m_le: the
    single common width delta of the four product brackets is positive, below
    M = 128, and 2 * m <= 10240 t; with the correction this is 10369 t <= 16384 t.
  * btl6_cSub_br / btl6_cAdd_br / btl6_low_prod / btl6_high_prod / btl6_low_abs /
    btl6_high_abs / btl6_close: the composition of the brackets with cAdd and cNeg,
    and the final gluing of two cuts within one share R of a common z into the
    eps-bracket that cEq_of_near asks for.

THE ASSEMBLY, NOW PROVED.  btl6_expRat_add is closed by sections 10 and 11 below, and
the construction is the structural one: the concrete bsp_cosprod / bsp_sinprod terms
never enter a single large statement.

  * btl6_re_br / btl6_im_br: the generic composition.  In the four rationals
    (xa, xb, ya, yb), one common delta and one common M, four applications of
    cMul_near_ofRat are composed through btl6_cSub_br and btl6_cAdd_br, giving both
    product brackets at the shared width w = 8 * M * delta and the exact centres
    qMul xa xb - qMul ya yb and qMul xa yb + qMul ya xb.
  * btl6_sin_pack / btl6_sin_pack_of: the sine bracket of one argument, packed as an
    existential (centre, radius, IsCut, non-negativity of the radius, the shift of the
    odd truncation from the centre, the magnitude bound).  The sign cases on the
    argument are discharged once, here, and never again.
  * btl6_delta_ge_Ea / btl6_delta_ge_Eb / btl6_delta_ge_t: with sta = stb = t the common
    width btl6_delta N a b t t t already dominates the two cosine radii and the share
    itself, so ONE delta serves all four brackets.
  * btl6_re_core / btl6_im_core: at one share t, the bracket of the left cut at its
    truncation is compared with the product share through btl6_abs_step and
    btl6_abs_chain3 -- 130 t for the real part (the 129 t centre shift plus three
    residues, dominated by btl6_res) and 132 t for the imaginary part (which also
    carries the shift of the sine cut of a + b) -- and btl6_glue turns the pair into
    the shared bracket.
  * btl6_glue / btl6_box / btl6_two_scaled / btl6_three_scaled: the purely rational
    bookkeeping.  The share is R = (Rz + Rr) + Rm with Rz <= 132 t, Rr <= t and
    Rm <= 10240 t, hence R <= 16384 t, which btl6_scale_le reads as R <= eps.
  * btl6_re_near_small / btl6_im_near_small: btl6_index, btl6_tail_terms and btl6_res at
    the share t = btl6_t eps; btl6_re_near / btl6_im_near add the eps > 1 case by
    rerunning at qOne; btl6_expRat_add closes both components with cEq_of_near, whose
    no_max hypotheses are bspx_no_max_cosRatCut / bspx_no_max_sinRatCut_pos / _neg and
    bt2n_no_max_cAdd / bt2n_no_max_cNeg / bt2_cMul_no_max.

Nothing is missing: btl6_expRat_add is proved, its footprint is {propext, Quot.sound},
and the whole file elaborates with no warning.
--------------------------------------------------------------------------- -/

/-! ---------------------------------------------------------------------------
10.  Assembly: the generic composition of the four product brackets, and the final
    gluing of two cuts inside one share.
--------------------------------------------------------------------------- -/

/-- A quotient comparison transported across an equality, on the lower end. -/
theorem btl6_ofRat_le_rew {a b : RatV3} (h : qEq a b) {P : Cut} (h2 : cLe (ofRat b) P) :
    cLe (ofRat a) P :=
  bspx_cLe_trans (bspx_ofRat_le (bt2m_qLe_of_qEq h)) h2

/-- A quotient comparison transported across an equality, on the upper end. -/
theorem btl6_le_ofRat_rew {a b : RatV3} (h : qEq a b) {P : Cut} (h2 : cLe P (ofRat b)) :
    cLe P (ofRat a) :=
  bspx_cLe_trans h2 (bspx_ofRat_le (bt2m_qLe_of_qEq (bt2_qEq_symm h)))

/-- Two cuts, each inside a rational interval, both inside one share. -/
theorem btl6_box {A B : Cut} {z eps l1 u1 l2 u2 : RatV3}
    (hA1 : cLe (ofRat l1) A) (hA2 : cLe A (ofRat u1))
    (hB1 : cLe (ofRat l2) B) (hB2 : cLe B (ofRat u2))
    (e1 : qLe (qSub z eps) l1) (e2 : qLe u1 (qAdd z eps))
    (e3 : qLe (qSub z eps) l2) (e4 : qLe u2 (qAdd z eps)) :
    cLe (ofRat (qSub z eps)) A ∧ cLe A (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps)) B ∧ cLe B (ofRat (qAdd z eps)) :=
  ⟨bspx_cLe_trans (bspx_ofRat_le e1) hA1, bspx_cLe_trans hA2 (bspx_ofRat_le e2),
    bspx_cLe_trans (bspx_ofRat_le e3) hB1, bspx_cLe_trans hB2 (bspx_ofRat_le e4)⟩

/-- A two-term sum of scaled shares. -/
theorem btl6_two_scaled (t r1 r2 : RatV3) (ht : qLe qZero t) (C1 C2 C : Nat)
    (h1 : qLe r1 (qMul (qOfInt ((C1 : Nat) : Int)) t))
    (h2 : qLe r2 (qMul (qOfInt ((C2 : Nat) : Int)) t)) (hC : C1 + C2 <= C) :
    qLe (qAdd r1 r2) (qMul (qOfInt ((C : Nat) : Int)) t) :=
  bt2_qLe_trans (bt2m_v_qLe_add2 h1 h2)
    (bt2_qLe_trans (btl6_add_mul t C1 C2) (btl6_mono_mul t ht (C1 + C2) C hC))

/-- A three-term sum of scaled shares. -/
theorem btl6_three_scaled (t r1 r2 r3 : RatV3) (ht : qLe qZero t) (C1 C2 C3 C : Nat)
    (h1 : qLe r1 (qMul (qOfInt ((C1 : Nat) : Int)) t))
    (h2 : qLe r2 (qMul (qOfInt ((C2 : Nat) : Int)) t))
    (h3 : qLe r3 (qMul (qOfInt ((C3 : Nat) : Int)) t)) (hC : C1 + C2 + C3 <= C) :
    qLe (qAdd (qAdd r1 r2) r3) (qMul (qOfInt ((C : Nat) : Int)) t) :=
  btl6_two_scaled t (qAdd r1 r2) r3 ht (C1 + C2) C3 C
    (btl6_two_scaled t r1 r2 ht C1 C2 (C1 + C2) h1 h2 (by omega)) h3 (by omega)

/-- The generic gluing: one cut inside a bracket of centre c and radius r, another
inside a bracket of centre z and radius Rm, the two centres within Rz. -/
theorem btl6_glue {A B : Cut} {z c r Rz Rr Rm R eps : RatV3}
    (hA1 : cLe (ofRat c) A) (hA2 : cLe A (ofRat (qAdd c r)))
    (hB1 : cLe (ofRat (qSub z Rm)) B) (hB2 : cLe B (ofRat (qAdd z Rm)))
    (hz : qLe (qAbs (qSub c z)) Rz) (hr : qLe r Rr)
    (hRr : qLe qZero Rr) (hRm : qLe qZero Rm)
    (hsum : qLe (qAdd (qAdd Rz Rr) Rm) R) (hR : qLe R eps) :
    cLe (ofRat (qSub z eps)) A ∧ cLe A (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps)) B ∧ cLe B (ofRat (qAdd z eps)) := by
  have hRz0 : qLe qZero Rz := bt2_qLe_trans (btl6_qAbs_nonneg (qSub c z)) hz
  have hzc : qLe (qAbs (qSub z c)) Rz :=
    bt2m_qLe_congr (bt2_qEq_symm (btl6_abs_swap c z)) (bt2_qEq_refl Rz) hz
  have hstep : qLe (qAdd Rz Rr) (qAdd (qAdd Rz Rr) Rm) :=
    bt2m_qLe_self_add (a := qAdd Rz Rr) (d := Rm) hRm
  have hRzR : qLe Rz R :=
    bt2_qLe_trans (bt2m_qLe_self_add (a := Rz) (d := Rr) hRr)
      (bt2_qLe_trans hstep hsum)
  have hRrR : qLe Rr R :=
    bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qEq_refl Rr) (bt2n_qAdd_comm Rr Rz)
        (bt2m_qLe_self_add (a := Rr) (d := Rz) hRz0))
      (bt2_qLe_trans hstep hsum)
  have hRmR : qLe Rm R :=
    bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qEq_refl Rm) (bt2n_qAdd_comm Rm (qAdd Rz Rr))
        (bt2m_qLe_self_add (a := Rm) (d := qAdd Rz Rr)
          (bt2n_qLe_add_nonneg Rz Rr hRz0 hRr)))
      hsum
  have hRzeps : qLe Rz eps := bt2_qLe_trans hRzR hR
  have hRmmeps : qLe Rm eps := bt2_qLe_trans hRmR hR
  have hupper : qLe (qAdd Rz Rr) R := bt2_qLe_trans hstep hsum
  refine btl6_box (z := z) (eps := eps) (l1 := c) (u1 := qAdd c r)
    (l2 := qSub z Rm) (u2 := qAdd z Rm) hA1 hA2 hB1 hB2 ?_ ?_ ?_ ?_
  · exact bt2_qLe_trans (bt2n_qLe_sub_of_le z Rz eps hRzeps)
      (btl6_low_abs hzc (bt3a_qLe_refl Rz))
  · refine bt2_qLe_trans (bt2m_v_qLe_add2 (btl6_high_abs hzc (bt3a_qLe_refl Rz)) hr) ?_
    exact bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_qAdd_assoc z Rz Rr))
      (bt2_qLe_trans (bt2m_qLe_add_left hupper) (bt2m_qLe_add_left hR))
  · exact bt2n_qLe_sub_of_le z Rm eps hRmmeps
  · exact bt2m_qLe_add_left hRmmeps

/-- The real part of the product bracket: (cos a * cos b) - (sin a * sin b). -/
theorem btl6_re_br {ca cb sa sb : Cut} {xa xb ya yb δ M : RatV3}
    (hca : IsCut ca) (hcb : IsCut cb) (hsa : IsCut sa) (hsb : IsCut sb)
    (hxa : cLe (ofRat xa) ca) (hxau : cLe ca (ofRat (qAdd xa δ)))
    (hxb : cLe (ofRat xb) cb) (hxbu : cLe cb (ofRat (qAdd xb δ)))
    (hya : cLe (ofRat ya) sa) (hyau : cLe sa (ofRat (qAdd ya δ)))
    (hyb : cLe (ofRat yb) sb) (hybu : cLe sb (ofRat (qAdd yb δ)))
    (hδ : qLt qZero δ) (hδM : qLt δ M) (hM0 : qLt qZero M)
    (hxaM : qLt xa M) (hxaM' : qLt (qNeg M) xa)
    (hxbM : qLt xb M) (hxbM' : qLt (qNeg M) xb)
    (hyaM : qLt ya M) (hyaM' : qLt (qNeg M) ya)
    (hybM : qLt yb M) (hybM' : qLt (qNeg M) yb) :
    cLe (ofRat (qSub (qSub (qMul xa xb) (qMul ya yb))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ))
          (qMul (qOfInt (8 : Int)) (qMul M δ)))))
      (cSub (cMul ca cb) (cMul sa sb)) ∧
    cLe (cSub (cMul ca cb) (cMul sa sb))
      (ofRat (qAdd (qSub (qMul xa xb) (qMul ya yb))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ))
          (qMul (qOfInt (8 : Int)) (qMul M δ))))) := by
  have h1 := cMul_near_ofRat ca cb hca hcb xa xb δ M hxa hxau hxb hxbu hδ hδM hM0 hxaM
    hxaM' hxbM hxbM'
  have h2 := cMul_near_ofRat sa sb hsa hsb ya yb δ M hya hyau hyb hybu hδ hδM hM0 hyaM
    hyaM' hybM hybM'
  have hbr := btl6_cSub_br h1.1 h1.2 h2.1 h2.2
  refine ⟨?_, ?_⟩
  · exact btl6_ofRat_le_rew
      (bt2_qEq_symm (btl6_sub_br (qMul xa xb) (qMul ya yb)
        (qMul (qOfInt (8 : Int)) (qMul M δ)))) hbr.1
  · exact btl6_le_ofRat_rew
      (bt2_qEq_symm (btl6_add_br (qMul xa xb) (qMul ya yb)
        (qMul (qOfInt (8 : Int)) (qMul M δ)))) hbr.2

/-- The imaginary part of the product bracket: (cos a * sin b) + (sin a * cos b). -/
theorem btl6_im_br {ca cb sa sb : Cut} {xa xb ya yb δ M : RatV3}
    (hca : IsCut ca) (hcb : IsCut cb) (hsa : IsCut sa) (hsb : IsCut sb)
    (hxa : cLe (ofRat xa) ca) (hxau : cLe ca (ofRat (qAdd xa δ)))
    (hxb : cLe (ofRat xb) cb) (hxbu : cLe cb (ofRat (qAdd xb δ)))
    (hya : cLe (ofRat ya) sa) (hyau : cLe sa (ofRat (qAdd ya δ)))
    (hyb : cLe (ofRat yb) sb) (hybu : cLe sb (ofRat (qAdd yb δ)))
    (hδ : qLt qZero δ) (hδM : qLt δ M) (hM0 : qLt qZero M)
    (hxaM : qLt xa M) (hxaM' : qLt (qNeg M) xa)
    (hxbM : qLt xb M) (hxbM' : qLt (qNeg M) xb)
    (hyaM : qLt ya M) (hyaM' : qLt (qNeg M) ya)
    (hybM : qLt yb M) (hybM' : qLt (qNeg M) yb) :
    cLe (ofRat (qSub (qAdd (qMul xa yb) (qMul ya xb))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ))
          (qMul (qOfInt (8 : Int)) (qMul M δ)))))
      (cAdd (cMul ca sb) (cMul sa cb)) ∧
    cLe (cAdd (cMul ca sb) (cMul sa cb))
      (ofRat (qAdd (qAdd (qMul xa yb) (qMul ya xb))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ))
          (qMul (qOfInt (8 : Int)) (qMul M δ))))) := by
  have h1 := cMul_near_ofRat ca sb hca hsb xa yb δ M hxa hxau hyb hybu hδ hδM hM0 hxaM
    hxaM' hybM hybM'
  have h2 := cMul_near_ofRat sa cb hsa hcb ya xb δ M hya hyau hxb hxbu hδ hδM hM0 hyaM
    hyaM' hxbM hxbM'
  have hbr := btl6_cAdd_br h1.1 h1.2 h2.1 h2.2
  refine ⟨?_, ?_⟩
  · exact btl6_ofRat_le_rew
      (bt2_qEq_symm (btl6_add_br2 (qMul xa yb) (qMul ya xb)
        (qMul (qOfInt (8 : Int)) (qMul M δ)))) hbr.1
  · exact btl6_le_ofRat_rew
      (bt2_qEq_symm (btl6_add_br3 (qMul xa yb) (qMul ya xb)
        (qMul (qOfInt (8 : Int)) (qMul M δ)))) hbr.2

/-- The first cosine radius lies inside the common width. -/
theorem btl6_delta_ge_Ea (N : Nat) (a b t : RatV3) (ht0 : qLe qZero t) :
    qLe (btsr_E (N + 1) a) (btl6_delta N a b t t t) := by
  have h1 : qLe (btsr_E (N + 1) a) (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) :=
    bt2m_qLe_self_add (a := btsr_E (N + 1) a) (d := btsr_E (N + 1) b)
      (btsr_E_nonneg (N + 1) b)
  have h2 : qLe (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b))
      (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t)) :=
    bt2m_qLe_self_add (a := qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (d := qAdd t t)
      (bt2n_qLe_add_nonneg t t ht0 ht0)
  have h3 : qLe (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t))
      (qAdd (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t)) t) :=
    bt2m_qLe_self_add (a := qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t))
      (d := t) ht0
  exact bt2_qLe_trans h1 (bt2_qLe_trans h2 h3)

/-- The second cosine radius lies inside the common width. -/
theorem btl6_delta_ge_Eb (N : Nat) (a b t : RatV3) (ht0 : qLe qZero t) :
    qLe (btsr_E (N + 1) b) (btl6_delta N a b t t t) := by
  have h0 : qLe (btsr_E (N + 1) b) (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) :=
    bt2m_qLe_congr (bt2_qEq_refl (btsr_E (N + 1) b))
      (bt2n_qAdd_comm (btsr_E (N + 1) b) (btsr_E (N + 1) a))
      (bt2m_qLe_self_add (a := btsr_E (N + 1) b) (d := btsr_E (N + 1) a)
        (btsr_E_nonneg (N + 1) a))
  have h1 : qLe (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b))
      (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t)) :=
    bt2m_qLe_self_add (a := qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (d := qAdd t t)
      (bt2n_qLe_add_nonneg t t ht0 ht0)
  have h2 : qLe (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t))
      (qAdd (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t)) t) :=
    bt2m_qLe_self_add (a := qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t))
      (d := t) ht0
  exact bt2_qLe_trans h0 (bt2_qLe_trans h1 h2)

/-- The share itself lies inside the common width. -/
theorem btl6_delta_ge_t (N : Nat) (a b t : RatV3) (ht0 : qLe qZero t) :
    qLe t (btl6_delta N a b t t t) := by
  have h0 : qLe qZero (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t)) :=
    bt2n_qLe_add_nonneg _ _ (bt2n_qLe_add_nonneg _ _ (btsr_E_nonneg (N + 1) a)
      (btsr_E_nonneg (N + 1) b)) (bt2n_qLe_add_nonneg t t ht0 ht0)
  have h1 : qLe t (qAdd t (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t))) :=
    bt2m_qLe_self_add (a := t)
      (d := qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t)) h0
  exact bt2m_qLe_congr (bt2_qEq_refl t)
    (bt2n_qAdd_comm t (qAdd (qAdd (btsr_E (N + 1) a) (btsr_E (N + 1) b)) (qAdd t t))) h1

/-- Three centres, chained. -/
theorem btl6_abs_chain3 {p q r s u v w : RatV3} (h1 : qLe (qAbs (qSub p q)) u)
    (h2 : qLe (qAbs (qSub q r)) v) (h3 : qLe (qAbs (qSub r s)) w) :
    qLe (qAbs (qSub p s)) (qAdd (qAdd u v) w) := by
  have h2' : qLe (qAbs (qSub r q)) v :=
    bt2m_qLe_congr (bt2_qEq_symm (btl6_abs_swap q r)) (bt2_qEq_refl v) h2
  have h3' : qLe (qAbs (qSub s r)) w :=
    bt2m_qLe_congr (bt2_qEq_symm (btl6_abs_swap r s)) (bt2_qEq_refl w) h3
  have hs1 := btl6_abs_step (z := p) (p := q) (r := qSub r q) (c := u) (c' := v) h1 h2'
  have hr1 : qLe (qAbs (qSub p r)) (qAdd u v) :=
    bt2m_qLe_congr (bsp_qAbs_congr (btl6_qSub_congr_right p (btl6_add_sub_cancel q r)))
      (bt2_qEq_refl _) hs1
  have hs2 := btl6_abs_step (z := p) (p := r) (r := qSub s r) (c := qAdd u v) (c' := w) hr1 h3'
  exact bt2m_qLe_congr (bsp_qAbs_congr (btl6_qSub_congr_right p (btl6_add_sub_cancel r s)))
    (bt2_qEq_refl _) hs2

/-- The one-sided sine bracket data at one argument: the bracket, its radius inside the
share, the shift of the odd truncation from its centre, and the magnitude bound. -/
def btl6_sin_pack (N : Nat) (theta : RatV3) (t : RatV3) : Prop :=
  ∃ c r : RatV3, IsCut (sinRatCut theta) ∧
    cLe (ofRat c) (sinRatCut theta) ∧ cLe (sinRatCut theta) (ofRat (qAdd c r)) ∧
      qLe qZero r ∧ qLe r t ∧ qLe (qAbs (qSub (sinSum (2 * N + 1) theta) c)) t ∧
        qLe (qAbs c) (qOfInt (64 : Int))

theorem btl6_sin_pack_of (N : Nat) (theta : RatV3) (t : RatV3) (_ht0 : qLe qZero t)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int)))
    (hO : qLe (btsr_O (N + 1) theta) t) (hS : qLe (btsr_Sodd N theta) t) :
    btl6_sin_pack N theta t := by
  by_cases hθ : qLe qZero theta
  · obtain ⟨h1, h2, h3, h4⟩ := btl6_sin_pos_data N theta hθ h16
    exact ⟨sinSum (2 * N + 1) theta, btsr_O (N + 1) theta,
      (btsr_sin_isReal_pos theta hθ h16).1, h1, h2, btsr_O_nonneg (N + 1) theta, hO,
      bt2_qLe_trans h3 hS, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := btl6_sin_neg_data N theta hθ h16
    exact ⟨sinSum (2 * N) theta, btsr_Sodd N theta,
      (btsr_sin_isReal_neg theta (bspx_qLt_of_not_qLe hθ) h16).1, h1, h2,
      btsr_Sodd_nonneg N theta, hS, bt2_qLe_trans h3 hS, h4⟩

/-- A share plus 129 times the share is at most 130 times the share. -/
theorem btl6_t_add_129 (t : RatV3) :
    qLe (qAdd t (qMul (qOfInt (129 : Int)) t)) (qMul (qOfInt (130 : Int)) t) :=
  bt2m_qLe_congr
    (bt2n_qEq_qAdd_congr (qMul (qOfInt (1 : Int)) t) t (qMul (qOfInt (129 : Int)) t)
      (qMul (qOfInt (129 : Int)) t) (btl6_one_mul t) (bt2_qEq_refl _))
    (bt2_qEq_refl _) (btl6_add_mul t 1 129)

/-- The real part of the cut-level addition identity at one share. -/
theorem btl6_re_core (N : Nat) (a b : RatV3) (t : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int)))
    (ht : qLt qZero t) (ht1 : qLe t qOne)
    (hta : qLe (btsr_E (N + 1) a) t ∧ qLe (btsr_O (N + 1) a) t ∧ qLe (btsr_Sodd N a) t)
    (htb : qLe (btsr_E (N + 1) b) t ∧ qLe (btsr_O (N + 1) b) t ∧ qLe (btsr_Sodd N b) t)
    (hEab : qLe (btsr_E (N + 1) (qAdd a b)) t)
    (hres : qLe (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) t)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    ∃ z, cLe (ofRat (qSub z (qMul (qOfInt (16384 : Int)) t))) (cosRatCut (qAdd a b)) ∧
      cLe (cosRatCut (qAdd a b)) (ofRat (qAdd z (qMul (qOfInt (16384 : Int)) t))) ∧
      cLe (ofRat (qSub z (qMul (qOfInt (16384 : Int)) t)))
        (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b))) ∧
      cLe (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b)))
        (ofRat (qAdd z (qMul (qOfInt (16384 : Int)) t))) := by
  have ht0 : qLe qZero t := bt2m_qLe_of_lt ht
  obtain ⟨ya, ra, hsaI, hya1, hya2, _hra0, hyaR, hyash, hya64⟩ :=
    btl6_sin_pack_of N a t ht0 h16a hta.2.1 hta.2.2
  obtain ⟨yb, rb, hsbI, hyb1, hyb2, _hrb0, hybR, hybsh, hyb64⟩ :=
    btl6_sin_pack_of N b t ht0 h16b htb.2.1 htb.2.2
  let dl : RatV3 := btl6_delta N a b t t t
  let wt : RatV3 := qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) dl)
  let zbr : RatV3 := qSub (qMul (cosSum (2 * N + 1) a) (cosSum (2 * N + 1) b)) (qMul ya yb)
  let Rm : RatV3 := qMul (qOfInt (10240 : Int)) t
  let Rz : RatV3 := qMul (qOfInt (130 : Int)) t
  let Rt : RatV3 := qMul (qOfInt (16384 : Int)) t
  have hδpos : qLt qZero dl := btl6_delta_pos N a b t t t ht ht0 ht0
  have hδM : qLt dl (qOfInt (128 : Int)) :=
    btl6_delta_lt_M N a b t t t ht1 ht0 hta.1 htb.1 (bt3a_qLe_refl t) (bt3a_qLe_refl t)
  have hM0 : qLt qZero (qOfInt (128 : Int)) := by decide
  have hEaδ : qLe (btsr_E (N + 1) a) dl := btl6_delta_ge_Ea N a b t ht0
  have hEbδ : qLe (btsr_E (N + 1) b) dl := btl6_delta_ge_Eb N a b t ht0
  have htδ : qLe t dl := btl6_delta_ge_t N a b t ht0
  have hraδ : qLe ra dl := bt2_qLe_trans hyaR htδ
  have hrbδ : qLe rb dl := bt2_qLe_trans hybR htδ
  have hca := btl6_cos_br N a h16a
  have hcb := btl6_cos_br N b h16b
  have hcab := btl6_cos_br N (qAdd a b) h16ab
  have hxau : cLe (cosRatCut a) (ofRat (qAdd (cosSum (2 * N + 1) a) dl)) :=
    btl6_widen hca.1 hca.2 hEaδ
  have hxbu : cLe (cosRatCut b) (ofRat (qAdd (cosSum (2 * N + 1) b) dl)) :=
    btl6_widen hcb.1 hcb.2 hEbδ
  have hyau : cLe (sinRatCut a) (ofRat (qAdd ya dl)) := btl6_widen hya1 hya2 hraδ
  have hybu : cLe (sinRatCut b) (ofRat (qAdd yb dl)) := btl6_widen hyb1 hyb2 hrbδ
  have h64a : qLe (qAbs (cosSum (2 * N + 1) a)) (qOfInt (64 : Int)) :=
    bt2_qLe_trans (btsr_cosSum_bound (2 * N + 1) a h16a) (btsr_qOfInt_le 32 64 (by decide))
  have h64b : qLe (qAbs (cosSum (2 * N + 1) b)) (qOfInt (64 : Int)) :=
    bt2_qLe_trans (btsr_cosSum_bound (2 * N + 1) b h16b) (btsr_qOfInt_le 32 64 (by decide))
  have hMa := btl6_lt_M128 (cosSum (2 * N + 1) a) h64a
  have hMb := btl6_lt_M128 (cosSum (2 * N + 1) b) h64b
  have hMya := btl6_lt_M128 ya hya64
  have hMyb := btl6_lt_M128 yb hyb64
  have hbr := btl6_re_br (btsr_cos_isReal a h16a).1 (btsr_cos_isReal b h16b).1 hsaI hsbI
    hca.1 hxau hcb.1 hxbu hya1 hyau hyb1 hybu hδpos hδM hM0
    hMa.1 hMa.2 hMb.1 hMb.2 hMya.1 hMya.2 hMyb.1 hMyb.2
  have hmW : qLe (qAdd wt wt) Rm :=
    btl6_two_m_le N a b t t t ht1 ht0 hta.1 htb.1 (bt3a_qLe_refl t) (bt3a_qLe_refl t)
  have hB1 : cLe (ofRat (qSub zbr Rm))
      (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b))) :=
    bspx_cLe_trans (bspx_ofRat_le (bt2n_qLe_sub_of_le zbr (qAdd wt wt) Rm hmW)) hbr.1
  have hB2 : cLe (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b)))
      (ofRat (qAdd zbr Rm)) :=
    bspx_cLe_trans hbr.2 (bspx_ofRat_le (bspx_qAdd_le_radius (x := zbr) hmW))
  -- the shift of the product centre
  have hsa' : qEq (qAdd ya (qSub (sinSum (2 * N + 1) a) ya)) (sinSum (2 * N + 1) a) :=
    btl6_add_sub_cancel ya (sinSum (2 * N + 1) a)
  have hsb' : qEq (qAdd yb (qSub (sinSum (2 * N + 1) b) yb)) (sinSum (2 * N + 1) b) :=
    btl6_add_sub_cancel yb (sinSum (2 * N + 1) b)
  have hmul' : qEq (qMul (qAdd ya (qSub (sinSum (2 * N + 1) a) ya))
      (qAdd yb (qSub (sinSum (2 * N + 1) b) yb)))
      (qMul (sinSum (2 * N + 1) a) (sinSum (2 * N + 1) b)) :=
    bt2_qEq_trans
      (bt2_qMul_congr_left (b := qAdd yb (qSub (sinSum (2 * N + 1) b) yb)) hsa')
      (bt2_qMul_congr_right hsb')
  have hsh := btl6_shift_le ya (qSub (sinSum (2 * N + 1) a) ya) yb
    (qSub (sinSum (2 * N + 1) b) yb) t ht0 ht1 hya64 hyb64 hyash hybsh
  have hshift : qLe (qAbs (qSub (qMul ya yb)
      (qMul (sinSum (2 * N + 1) a) (sinSum (2 * N + 1) b)))) (qMul (qOfInt (129 : Int)) t) :=
    bt2m_qLe_congr (bsp_qAbs_congr (btl6_qSub_congr_right (qMul ya yb) hmul'))
      (bt2_qEq_refl _) hsh
  have hdiffid := btl6_re_diff_id (qMul (cosSum (2 * N + 1) a) (cosSum (2 * N + 1) b))
    (qMul ya yb) (qMul (sinSum (2 * N + 1) a) (sinSum (2 * N + 1) b))
  have hbridge1 : qEq (qAbs (qSub zbr (bsp_cosprod (2 * N + 1) a b)))
      (qAbs (qSub (qMul ya yb) (qMul (sinSum (2 * N + 1) a) (sinSum (2 * N + 1) b)))) :=
    bt2_qEq_trans (bsp_qAbs_congr hdiffid)
      (btl6_abs_swap (qMul ya yb) (qMul (sinSum (2 * N + 1) a) (sinSum (2 * N + 1) b)))
  have hzbr : qLe (qAbs (qSub zbr (bsp_cosprod (2 * N + 1) a b)))
      (qMul (qOfInt (129 : Int)) t) :=
    bt2m_qLe_congr (bt2_qEq_symm hbridge1) (bt2_qEq_refl _) hshift
  -- the residue of the product identity
  have hE3 : qLe (qAbs (qSub (bsp_cosprod (2 * N + 1) a b) (cosSum (2 * N + 1) (qAdd a b))))
      (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) :=
    bt2_qLe_trans (bsp_cos_err_bound (2 * N + 1) a b hab)
      (bt2m_qLe_of_qEq (bsp_three_add (bsp_err (2 * (2 * N + 1 + 1)))))
  have hzct : qLe (qAbs (qSub (cosSum (2 * N + 1) (qAdd a b)) (bsp_cosprod (2 * N + 1) a b)))
      (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) :=
    bt2m_qLe_congr
      (btl6_abs_swap (cosSum (2 * N + 1) (qAdd a b)) (bsp_cosprod (2 * N + 1) a b))
      (bt2_qEq_refl _) hE3
  have hbridge : qLe (qAbs (qSub (cosSum (2 * N + 1) (qAdd a b)) zbr)) Rz := by
    have hs := btl6_abs_step (z := cosSum (2 * N + 1) (qAdd a b))
      (p := bsp_cosprod (2 * N + 1) a b) (r := qSub zbr (bsp_cosprod (2 * N + 1) a b))
      (c := qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1))))
      (c' := qMul (qOfInt (129 : Int)) t) hzct hzbr
    have h1 : qLe (qAbs (qSub (cosSum (2 * N + 1) (qAdd a b)) zbr))
        (qAdd (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1))))
          (qMul (qOfInt (129 : Int)) t)) :=
      bt2m_qLe_congr
        (bsp_qAbs_congr (btl6_qSub_congr_right (cosSum (2 * N + 1) (qAdd a b))
          (btl6_add_sub_cancel (bsp_cosprod (2 * N + 1) a b) zbr)))
        (bt2_qEq_refl _) hs
    exact bt2_qLe_trans h1 (bt2_qLe_trans (bt2m_qLe_add_right hres) (btl6_t_add_129 t))
  -- the gluing
  have hRr0 : qLe qZero (btsr_E (N + 1) (qAdd a b)) := btsr_E_nonneg (N + 1) (qAdd a b)
  have hRm0 : qLe qZero Rm :=
    bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (10240 : Int))) ht0
  have hsum : qLe (qAdd (qAdd Rz (btsr_E (N + 1) (qAdd a b))) Rm) Rt :=
    btl6_three_scaled t Rz (btsr_E (N + 1) (qAdd a b)) Rm ht0 130 1 10240 16384
      (bt3a_qLe_refl Rz)
      (bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm (btl6_one_mul t)) hEab)
      (bt3a_qLe_refl Rm) (by decide)
  exact ⟨zbr, btl6_glue hcab.1 hcab.2 hB1 hB2 hbridge (bt3a_qLe_refl _) hRr0 hRm0 hsum
    (bt3a_qLe_refl Rt)⟩

/-- The imaginary part of the cut-level addition identity at one share. -/
theorem btl6_im_core (N : Nat) (a b : RatV3) (t : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (_h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int)))
    (ht : qLt qZero t) (ht1 : qLe t qOne)
    (hta : qLe (btsr_E (N + 1) a) t ∧ qLe (btsr_O (N + 1) a) t ∧ qLe (btsr_Sodd N a) t)
    (htb : qLe (btsr_E (N + 1) b) t ∧ qLe (btsr_O (N + 1) b) t ∧ qLe (btsr_Sodd N b) t)
    (hsab : btl6_sin_pack N (qAdd a b) t)
    (hres : qLe (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) t)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    ∃ z, cLe (ofRat (qSub z (qMul (qOfInt (16384 : Int)) t))) (sinRatCut (qAdd a b)) ∧
      cLe (sinRatCut (qAdd a b)) (ofRat (qAdd z (qMul (qOfInt (16384 : Int)) t))) ∧
      cLe (ofRat (qSub z (qMul (qOfInt (16384 : Int)) t)))
        (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b))) ∧
      cLe (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b)))
        (ofRat (qAdd z (qMul (qOfInt (16384 : Int)) t))) := by
  have ht0 : qLe qZero t := bt2m_qLe_of_lt ht
  obtain ⟨ya, ra, hsaI, hya1, hya2, _hra0, hyaR, hyash, hya64⟩ :=
    btl6_sin_pack_of N a t ht0 h16a hta.2.1 hta.2.2
  obtain ⟨yb, rb, hsbI, hyb1, hyb2, _hrb0, hybR, hybsh, hyb64⟩ :=
    btl6_sin_pack_of N b t ht0 h16b htb.2.1 htb.2.2
  obtain ⟨yab, rab, hIsCutab, hyab1, hyab2, hrab0, hyabR, hyabsh, hyab64⟩ := hsab
  let dl : RatV3 := btl6_delta N a b t t t
  let wt : RatV3 := qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) dl)
  let zim : RatV3 := qAdd (qMul (cosSum (2 * N + 1) a) yb) (qMul ya (cosSum (2 * N + 1) b))
  let Rm : RatV3 := qMul (qOfInt (10240 : Int)) t
  let Rz : RatV3 := qMul (qOfInt (132 : Int)) t
  let Rt : RatV3 := qMul (qOfInt (16384 : Int)) t
  have hδpos : qLt qZero dl := btl6_delta_pos N a b t t t ht ht0 ht0
  have hδM : qLt dl (qOfInt (128 : Int)) :=
    btl6_delta_lt_M N a b t t t ht1 ht0 hta.1 htb.1 (bt3a_qLe_refl t) (bt3a_qLe_refl t)
  have hM0 : qLt qZero (qOfInt (128 : Int)) := by decide
  have hEaδ : qLe (btsr_E (N + 1) a) dl := btl6_delta_ge_Ea N a b t ht0
  have hEbδ : qLe (btsr_E (N + 1) b) dl := btl6_delta_ge_Eb N a b t ht0
  have htδ : qLe t dl := btl6_delta_ge_t N a b t ht0
  have hraδ : qLe ra dl := bt2_qLe_trans hyaR htδ
  have hrbδ : qLe rb dl := bt2_qLe_trans hybR htδ
  have hca := btl6_cos_br N a h16a
  have hcb := btl6_cos_br N b h16b
  have hxau : cLe (cosRatCut a) (ofRat (qAdd (cosSum (2 * N + 1) a) dl)) :=
    btl6_widen hca.1 hca.2 hEaδ
  have hxbu : cLe (cosRatCut b) (ofRat (qAdd (cosSum (2 * N + 1) b) dl)) :=
    btl6_widen hcb.1 hcb.2 hEbδ
  have hyau : cLe (sinRatCut a) (ofRat (qAdd ya dl)) := btl6_widen hya1 hya2 hraδ
  have hybu : cLe (sinRatCut b) (ofRat (qAdd yb dl)) := btl6_widen hyb1 hyb2 hrbδ
  have h64a : qLe (qAbs (cosSum (2 * N + 1) a)) (qOfInt (64 : Int)) :=
    bt2_qLe_trans (btsr_cosSum_bound (2 * N + 1) a h16a) (btsr_qOfInt_le 32 64 (by decide))
  have h64b : qLe (qAbs (cosSum (2 * N + 1) b)) (qOfInt (64 : Int)) :=
    bt2_qLe_trans (btsr_cosSum_bound (2 * N + 1) b h16b) (btsr_qOfInt_le 32 64 (by decide))
  have hMa := btl6_lt_M128 (cosSum (2 * N + 1) a) h64a
  have hMb := btl6_lt_M128 (cosSum (2 * N + 1) b) h64b
  have hMya := btl6_lt_M128 ya hya64
  have hMyb := btl6_lt_M128 yb hyb64
  have hbr := btl6_im_br (btsr_cos_isReal a h16a).1 (btsr_cos_isReal b h16b).1 hsaI hsbI
    hca.1 hxau hcb.1 hxbu hya1 hyau hyb1 hybu hδpos hδM hM0
    hMa.1 hMa.2 hMb.1 hMb.2 hMya.1 hMya.2 hMyb.1 hMyb.2
  have hmW : qLe (qAdd wt wt) Rm :=
    btl6_two_m_le N a b t t t ht1 ht0 hta.1 htb.1 (bt3a_qLe_refl t) (bt3a_qLe_refl t)
  have hB1 : cLe (ofRat (qSub zim Rm))
      (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b))) :=
    bspx_cLe_trans (bspx_ofRat_le (bt2n_qLe_sub_of_le zim (qAdd wt wt) Rm hmW)) hbr.1
  have hB2 : cLe (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b)))
      (ofRat (qAdd zim Rm)) :=
    bspx_cLe_trans hbr.2 (bspx_ofRat_le (bspx_qAdd_le_radius (x := zim) hmW))
  -- the shift of the mixed product
  have himid := btl6_im_diff_id (cosSum (2 * N + 1) a) (cosSum (2 * N + 1) b)
    (sinSum (2 * N + 1) a) (sinSum (2 * N + 1) b) ya yb
  have hps := btl6_pair_shift_le (cosSum (2 * N + 1) a) (cosSum (2 * N + 1) b)
    (qSub (sinSum (2 * N + 1) a) ya) (qSub (sinSum (2 * N + 1) b) yb) t ht0 h64a h64b
    hyash hybsh
  have hzim : qLe (qAbs (qSub (bsp_sinprod (2 * N + 1) a b) zim))
      (qMul (qOfInt (129 : Int)) t) :=
    bt2m_qLe_congr (bsp_qAbs_congr (bt2_qEq_symm himid)) (bt2_qEq_refl _) hps
  -- the residue of the product identity
  have hE3 : qLe (qAbs (qSub (bsp_sinprod (2 * N + 1) a b) (sinSum (2 * N + 1) (qAdd a b))))
      (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) :=
    bt2_qLe_trans (bsp_sin_err_bound (2 * N + 1) a b hab)
      (bt2m_qLe_of_qEq (bsp_three_add (bsp_err (2 * (2 * N + 1 + 1)))))
  have hsab3 : qLe (qAbs (qSub (sinSum (2 * N + 1) (qAdd a b))
      (bsp_sinprod (2 * N + 1) a b))) (qMul (qOfInt (3 : Int)) (bsp_err (2 * (2 * N + 1 + 1)))) :=
    bt2m_qLe_congr
      (btl6_abs_swap (sinSum (2 * N + 1) (qAdd a b)) (bsp_sinprod (2 * N + 1) a b))
      (bt2_qEq_refl _) hE3
  have h1s : qLe (qAbs (qSub yab (sinSum (2 * N + 1) (qAdd a b)))) t :=
    bt2m_qLe_congr
      (btl6_abs_swap yab (sinSum (2 * N + 1) (qAdd a b))) (bt2_qEq_refl t) hyabsh
  have h2s : qLe (qAbs (qSub (sinSum (2 * N + 1) (qAdd a b)) (bsp_sinprod (2 * N + 1) a b))) t :=
    bt2_qLe_trans hsab3 hres
  have hbridge : qLe (qAbs (qSub yab zim)) Rz := by
    have hc := btl6_abs_chain3 (p := yab) (q := sinSum (2 * N + 1) (qAdd a b))
      (r := bsp_sinprod (2 * N + 1) a b) (s := zim) (u := t) (v := t)
      (w := qMul (qOfInt (129 : Int)) t) h1s h2s hzim
    exact bt2_qLe_trans hc
      (btl6_three_scaled t t t (qMul (qOfInt (129 : Int)) t) ht0 1 1 129 132
        (bt2m_qLe_of_qEq (bt2_qEq_symm (btl6_one_mul t)))
        (bt2m_qLe_of_qEq (bt2_qEq_symm (btl6_one_mul t)))
        (bt3a_qLe_refl _) (by decide))
  -- the gluing
  have hRr0 : qLe qZero rab := hrab0
  have hRm0 : qLe qZero Rm :=
    bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (10240 : Int))) ht0
  have hsum : qLe (qAdd (qAdd Rz rab) Rm) Rt :=
    btl6_three_scaled t Rz rab Rm ht0 132 1 10240 16384
      (bt3a_qLe_refl Rz)
      (bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm (btl6_one_mul t)) hyabR)
      (bt3a_qLe_refl Rm) (by decide)
  exact ⟨zim, btl6_glue hyab1 hyab2 hB1 hB2 hbridge (bt3a_qLe_refl rab) hRr0 hRm0 hsum
    (bt3a_qLe_refl Rt)⟩

/-! ---------------------------------------------------------------------------
11.  The share-level wrappers and the cut-level addition identity.
--------------------------------------------------------------------------- -/

/-- The real part of the addition identity, at one share below one. -/
theorem btl6_re_near_small (a b : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int)))
    (eps : RatV3) (heps : qLt qZero eps) (heps1 : qLe eps qOne) :
    ∃ z, cLe (ofRat (qSub z eps)) (cosRatCut (qAdd a b)) ∧
      cLe (cosRatCut (qAdd a b)) (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps))
        (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b))) ∧
      cLe (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b)))
        (ofRat (qAdd z eps)) := by
  obtain ⟨N, M0, hN1, hN2, hsN, hM0⟩ := btl6_index eps heps
  have ht : qLt qZero (btl6_t eps) := btl6_t_pos heps
  have ht1 : qLe (btl6_t eps) qOne := bt2_qLe_trans (btl6_t_le_self eps heps) heps1
  have hta := btl6_tail_terms N hN2 a h16a (btl6_t eps) hsN
  have htb := btl6_tail_terms N hN2 b h16b (btl6_t eps) hsN
  have htab := btl6_tail_terms N hN2 (qAdd a b) h16ab (btl6_t eps) hsN
  have hres := btl6_res eps heps M0 N hM0 hN1
  have hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8) := bsp_abs_sum_le_eight h16a h16b
  obtain ⟨z, h1, h2, h3, h4⟩ :=
    btl6_re_core N a b (btl6_t eps) h16a h16b h16ab ht ht1 hta htb htab.1 hres hab
  exact ⟨z, btl6_close h1 h2 h3 h4 (btl6_scale_le eps heps 16384 (by decide))⟩

/-- The real part of the addition identity, at every positive share. -/
theorem btl6_re_near (a b : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int))) :
    ∀ eps, qLt qZero eps → ∃ z, cLe (ofRat (qSub z eps)) (cosRatCut (qAdd a b)) ∧
      cLe (cosRatCut (qAdd a b)) (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps))
        (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b))) ∧
      cLe (cSub (cMul (cosRatCut a) (cosRatCut b)) (cMul (sinRatCut a) (sinRatCut b)))
        (ofRat (qAdd z eps)) := by
  intro eps heps
  by_cases hone : qLe eps qOne
  · exact btl6_re_near_small a b h16a h16b h16ab eps heps hone
  · obtain ⟨z, h1, h2, h3, h4⟩ :=
      btl6_re_near_small a b h16a h16b h16ab qOne (by decide) (bt3a_qLe_refl qOne)
    exact ⟨z, btl6_close h1 h2 h3 h4 (bt2m_qLe_of_lt (bspx_qLt_of_not_qLe hone))⟩

/-- The imaginary part of the addition identity, at one share below one. -/
theorem btl6_im_near_small (a b : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int)))
    (eps : RatV3) (heps : qLt qZero eps) (heps1 : qLe eps qOne) :
    ∃ z, cLe (ofRat (qSub z eps)) (sinRatCut (qAdd a b)) ∧
      cLe (sinRatCut (qAdd a b)) (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps))
        (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b))) ∧
      cLe (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b)))
        (ofRat (qAdd z eps)) := by
  obtain ⟨N, M0, hN1, hN2, hsN, hM0⟩ := btl6_index eps heps
  have ht : qLt qZero (btl6_t eps) := btl6_t_pos heps
  have ht1 : qLe (btl6_t eps) qOne := bt2_qLe_trans (btl6_t_le_self eps heps) heps1
  have hta := btl6_tail_terms N hN2 a h16a (btl6_t eps) hsN
  have htb := btl6_tail_terms N hN2 b h16b (btl6_t eps) hsN
  have htab := btl6_tail_terms N hN2 (qAdd a b) h16ab (btl6_t eps) hsN
  have hsab : btl6_sin_pack N (qAdd a b) (btl6_t eps) :=
    btl6_sin_pack_of N (qAdd a b) (btl6_t eps) (bt2m_qLe_of_lt ht) h16ab htab.2.1 htab.2.2
  have hres := btl6_res eps heps M0 N hM0 hN1
  have hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8) := bsp_abs_sum_le_eight h16a h16b
  obtain ⟨z, h1, h2, h3, h4⟩ :=
    btl6_im_core N a b (btl6_t eps) h16a h16b h16ab ht ht1 hta htb hsab hres hab
  exact ⟨z, btl6_close h1 h2 h3 h4 (btl6_scale_le eps heps 16384 (by decide))⟩

/-- The imaginary part of the addition identity, at every positive share. -/
theorem btl6_im_near (a b : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int))) :
    ∀ eps, qLt qZero eps → ∃ z, cLe (ofRat (qSub z eps)) (sinRatCut (qAdd a b)) ∧
      cLe (sinRatCut (qAdd a b)) (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps))
        (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b))) ∧
      cLe (cAdd (cMul (cosRatCut a) (sinRatCut b)) (cMul (sinRatCut a) (cosRatCut b)))
        (ofRat (qAdd z eps)) := by
  intro eps heps
  by_cases hone : qLe eps qOne
  · exact btl6_im_near_small a b h16a h16b h16ab eps heps hone
  · obtain ⟨z, h1, h2, h3, h4⟩ :=
      btl6_im_near_small a b h16a h16b h16ab qOne (by decide) (bt3a_qLe_refl qOne)
    exact ⟨z, btl6_close h1 h2 h3 h4 (bt2m_qLe_of_lt (bspx_qLt_of_not_qLe hone))⟩

/-- The cut-level addition identity for the rational phase exponential. -/
theorem btl6_expRat_add (a b : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (h16ab : qLe (qMul (qAdd a b) (qAdd a b)) (qOfInt (16 : Int))) :
    cpxEq (expRat (qAdd a b)) (cpxMul (expRat a) (expRat b)) := by
  have hIsA : IsCut (sinRatCut a) := by
    by_cases h : qLe qZero a
    · exact (btsr_sin_isReal_pos a h h16a).1
    · exact (btsr_sin_isReal_neg a (bspx_qLt_of_not_qLe h) h16a).1
  have hIsB : IsCut (sinRatCut b) := by
    by_cases h : qLe qZero b
    · exact (btsr_sin_isReal_pos b h h16b).1
    · exact (btsr_sin_isReal_neg b (bspx_qLt_of_not_qLe h) h16b).1
  have hnmA : no_max (cosRatCut (qAdd a b)) := bspx_no_max_cosRatCut (qAdd a b) h16ab
  have hnmB : no_max (cSub (cMul (cosRatCut a) (cosRatCut b))
      (cMul (sinRatCut a) (sinRatCut b))) :=
    bt2n_no_max_cAdd _ _ (bt2n_no_max_cNeg _)
  have hnmS : no_max (sinRatCut (qAdd a b)) := by
    by_cases h : qLe qZero (qAdd a b)
    · exact bspx_no_max_sinRatCut_pos (qAdd a b) h h16ab
    · exact bspx_no_max_sinRatCut_neg (qAdd a b) h h16ab
  have hnmC : no_max (cAdd (cMul (cosRatCut a) (sinRatCut b))
      (cMul (sinRatCut a) (cosRatCut b))) :=
    bt2n_no_max_cAdd _ _ (bt2_cMul_no_max (sinRatCut a) (cosRatCut b) hIsA
      (btsr_cos_isReal b h16b).1)
  exact ⟨cEq_of_near hnmA hnmB (btl6_re_near a b h16a h16b h16ab),
    cEq_of_near hnmS hnmC (btl6_im_near a b h16a h16b h16ab)⟩

end Qubiticks
