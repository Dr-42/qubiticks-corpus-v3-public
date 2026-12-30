import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Parity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_CutProd_Proofs

/-!
T.BT.3.2 - the five cut conditions for the cut-level cosine and sine.

The cut-level cuts are unions over the rational brackets (a, b) inside the window: a share q
belongs to cosCut theta when SOME bracket inside [-4, 4] brackets theta and q shifted by the
bracket width lies below the rational cosine cut at the lower end.

The four conditions that do not need the exact one-Lipschitz input are closed here:

* nonempty and bounded use the inclusion lemmas at a CHOSEN bracket, produced from the window
  hypothesis: the lower end a is a member of theta at or above -4, the upper end b is a share
  above theta at or below 4;
* bounded needs no Lipschitz input: every truncation is bounded by a fixed constant on the
  window (32 for the cosine, 64 for the sine), and the bracket width is non-negative, so the
  shift by (b - a) only lowers the bound;
* downward and respects keep the same witnesses, since the membership condition is a strict
  inequality against one truncation of the rational cut.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
The bracket inside the window, from the window hypothesis alone.
--------------------------------------------------------------------------- -/

/-- **A bracket of theta inside the window.**  The lower end is the member of theta exhibited
below -4, the upper end is the share outside theta exhibited below 4 (a share outside a cut is
an upper bound of it, by locatedness and the absence of a maximum). -/
theorem btl5_win_bracket (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    exists a b : RatV3, theta.L a /\ upper theta b /\
      qLe (bt3Ratio (-4) 1 (by decide)) a /\ qLe b (bt3Ratio 4 1 (by decide)) := by
  obtain ⟨hreal, hlo, hhi⟩ := hwin
  obtain ⟨hcut, hloc⟩ := hreal
  obtain ⟨a, ha, hna⟩ := hlo
  obtain ⟨b, hb4, hnb⟩ := hhi
  exact ⟨a, b, ha, bt2_upper_of_not_mem hloc hcut.2.2.2.2 hnb, bt2_qLe_of_not_lt hna,
    bt2_qLe_of_lt hb4⟩

/-! ---------------------------------------------------------------------------
Every member of a rational cut at a window point is below a fixed constant.
--------------------------------------------------------------------------- -/

/-- A member of the rational cosine cut at a window point is below 32. -/
theorem btl5_cos_mem_lt (a s : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int)))
    (hm : (cosRatCut a).L s) : qLt s (qOfInt (32 : Int)) := by
  obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hm
  subst hc
  exact bt2_qLt_of_lt_le hn (btsr_cosSum_le_32 (2 * n + 1) a h16)

/-- A member of the rational sine cut at a window point is below 64. -/
theorem btl5_sin_mem_lt (a s : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int)))
    (hm : (sinRatCut a).L s) : qLt s (qOfInt (64 : Int)) := by
  by_cases hth : qLe qZero a
  · rw [btsr_sinRatCut_pos a hth] at hm
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hm
    subst hc
    exact bt2_qLt_of_lt_le hn (bspx_sinSum_le (2 * n + 1) a h16)
  · rw [btsr_sinRatCut_neg a hth] at hm
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hm
    subst hc
    exact bt2_qLt_of_lt_le hn (bspx_sinSum_le (2 * n) a h16)

/-- The window bound on the square of the bracket point. -/
theorem btl5_bracket_sq (a b : RatV3) (hbab : qLt a b)
    (hwa : qLe (bt3Ratio (-4) 1 (by decide)) a)
    (hwb : qLe b (bt3Ratio 4 1 (by decide))) :
    qLe (qMul a a) (qOfInt (16 : Int)) :=
  btl_sq_le_sixteen a hwa (bt2_qLe_trans (bt2m_qLe_of_lt hbab) hwb)

/-! ---------------------------------------------------------------------------
The cosine cut: the conditions.
--------------------------------------------------------------------------- -/

theorem btl5_cosCut_respects (theta : Cut) : respects (cosCut theta) := by
  intro p q hpq
  constructor
  · intro hp
    obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hp
    exact ⟨a, b, hwa, hwb, ha, hb,
      (btl2_cosRatCut_mem_congr (bt2_qAdd_congr_left hpq)).mp hmem⟩
  · intro hq
    obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hq
    exact ⟨a, b, hwa, hwb, ha, hb,
      (btl2_cosRatCut_mem_congr (bt2_qAdd_congr_left (bt2_qEq_symm hpq))).mp hmem⟩

theorem btl5_cosCut_nonempty (theta : Cut)
    (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) : nonempty (cosCut theta) := by
  obtain ⟨a, b, ha, hb, hwa, hwb⟩ := btl5_win_bracket theta hwin
  refine ⟨qSub (qSub (cosSum (2 * 0 + 1) a) (qSub b a)) qOne, ?_⟩
  exact btl_cosCut_ge theta a b ha hb hwa hwb 0 _ (bt2_qSub_one _)

/-- **The cosine cut is bounded by 32.**  A member r sits below the truncation shifted by the
bracket width, so r < 32 - (b - a) <= 32 because the width b - a is positive. -/
theorem btl5_cosCut_bounded (theta : Cut) : bounded (cosCut theta) := by
  refine ⟨qOfInt (32 : Int), ?_⟩
  intro r hr
  obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hr
  have hbab : qLt a b := hb a ha
  have h16 : qLe (qMul a a) (qOfInt (16 : Int)) := btl5_bracket_sq a b hbab hwa hwb
  have hs : qLt (qAdd r (qSub b a)) (qOfInt (32 : Int)) := btl5_cos_mem_lt a _ h16 hmem
  have hsc : qLt (qAdd (qSub b a) r) (qOfInt (32 : Int)) :=
    (bt2_qLt_congr_left (bt2_qAdd_comm r (qSub b a))).mp hs
  have hr' : qLt r (qSub (qOfInt (32 : Int)) (qSub b a)) :=
    (bt2_qLt_add_sub_iff (a := qSub b a) (x := r) (b := qOfInt (32 : Int))).mp hsc
  have hpos : qLe qZero (qSub b a) := bt2m_qLe_of_lt (bt2_qSub_pos hbab)
  have hneg : qLe (qNeg (qSub b a)) qZero :=
    bt2_qLe_trans (bt2_qLe_neg hpos) (bt2m_qLe_of_qEq bt2_qNeg_zero)
  have h1 : qLe (qAdd (qOfInt (32 : Int)) (qNeg (qSub b a)))
      (qAdd (qOfInt (32 : Int)) qZero) := bt2m_qLe_add_left hneg
  have h2 : qEq (qAdd (qOfInt (32 : Int)) qZero) (qOfInt (32 : Int)) := bt2_qAdd_zero _
  have hle : qLe (qSub (qOfInt (32 : Int)) (qSub b a)) (qOfInt (32 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
  exact bt2_qLt_of_lt_le hr' hle

theorem btl5_cosCut_downward (theta : Cut) : downward (cosCut theta) := by
  intro q r hq hqr
  obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hq
  exact ⟨a, b, hwa, hwb, ha, hb, btl_cosRatCut_down hmem (bt2_qLt_add_right hqr)⟩

/-! ---------------------------------------------------------------------------
The sine cut: the conditions, with the branch of the chosen lower end.
--------------------------------------------------------------------------- -/

theorem btl5_sinCut_respects (theta : Cut) : respects (sinCut theta) := by
  intro p q hpq
  constructor
  · intro hp
    obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hp
    exact ⟨a, b, hwa, hwb, ha, hb,
      (btl2_sinRatCut_mem_congr (bt2_qAdd_congr_left hpq)).mp hmem⟩
  · intro hq
    obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hq
    exact ⟨a, b, hwa, hwb, ha, hb,
      (btl2_sinRatCut_mem_congr (bt2_qAdd_congr_left (bt2_qEq_symm hpq))).mp hmem⟩

theorem btl5_sinCut_nonempty (theta : Cut)
    (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) : nonempty (sinCut theta) := by
  obtain ⟨a, b, ha, hb, hwa, hwb⟩ := btl5_win_bracket theta hwin
  by_cases hth : qLe qZero a
  · refine ⟨qSub (qSub (sinSum (2 * 0 + 1) a) (qSub b a)) qOne, ?_⟩
    exact btl_sinCut_ge_pos theta a b ha hb hwa hwb hth 0 _ (bt2_qSub_one _)
  · refine ⟨qSub (qSub (sinSum (2 * 0) a) (qSub b a)) qOne, ?_⟩
    exact btl_sinCut_ge_neg theta a b ha hb hwa hwb hth 0 _ (bt2_qSub_one _)

theorem btl5_sinCut_bounded (theta : Cut) : bounded (sinCut theta) := by
  refine ⟨qOfInt (64 : Int), ?_⟩
  intro r hr
  obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hr
  have hbab : qLt a b := hb a ha
  have h16 : qLe (qMul a a) (qOfInt (16 : Int)) := btl5_bracket_sq a b hbab hwa hwb
  have hs : qLt (qAdd r (qSub b a)) (qOfInt (64 : Int)) := btl5_sin_mem_lt a _ h16 hmem
  have hsc : qLt (qAdd (qSub b a) r) (qOfInt (64 : Int)) :=
    (bt2_qLt_congr_left (bt2_qAdd_comm r (qSub b a))).mp hs
  have hr' : qLt r (qSub (qOfInt (64 : Int)) (qSub b a)) :=
    (bt2_qLt_add_sub_iff (a := qSub b a) (x := r) (b := qOfInt (64 : Int))).mp hsc
  have hpos : qLe qZero (qSub b a) := bt2m_qLe_of_lt (bt2_qSub_pos hbab)
  have hneg : qLe (qNeg (qSub b a)) qZero :=
    bt2_qLe_trans (bt2_qLe_neg hpos) (bt2m_qLe_of_qEq bt2_qNeg_zero)
  have h1 : qLe (qAdd (qOfInt (64 : Int)) (qNeg (qSub b a)))
      (qAdd (qOfInt (64 : Int)) qZero) := bt2m_qLe_add_left hneg
  have h2 : qEq (qAdd (qOfInt (64 : Int)) qZero) (qOfInt (64 : Int)) := bt2_qAdd_zero _
  have hle : qLe (qSub (qOfInt (64 : Int)) (qSub b a)) (qOfInt (64 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
  exact bt2_qLt_of_lt_le hr' hle

theorem btl5_sinCut_downward (theta : Cut) : downward (sinCut theta) := by
  intro q r hq hqr
  obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hq
  exact ⟨a, b, hwa, hwb, ha, hb, btl_sinRatCut_down hmem (bt2_qLt_add_right hqr)⟩

/-! ---------------------------------------------------------------------------
THE CUT CONDITIONS.
--------------------------------------------------------------------------- -/

/-- **The cut-level cosine of a window point is a cut.** -/
theorem btl5_cosCut_isCut (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    IsCut (cosCut theta) :=
  ⟨btl5_cosCut_respects theta, btl5_cosCut_nonempty theta hwin, btl5_cosCut_bounded theta,
    btl5_cosCut_downward theta, btl_no_max_cosCut theta⟩

/-- **The cut-level sine of a window point is a cut.** -/
theorem btl5_sinCut_isCut (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    IsCut (sinCut theta) :=
  ⟨btl5_sinCut_respects theta, btl5_sinCut_nonempty theta hwin, btl5_sinCut_bounded theta,
    btl5_sinCut_downward theta, btl_no_max_sinCut theta⟩

end Qubiticks
