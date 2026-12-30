import Qubiticks.Era0.Strata0_Bitic.BT3a_Pi_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Located_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Uncond2_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_UnitCircleUncond_Proofs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

/-!
T.BT.3.2 (tier BT.3a) - the second half of the pi bracket and the antipodal value.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
(0) Two share facts.
--------------------------------------------------------------------------- -/

/-- A sum of two positive shares is positive. -/
theorem btl11_add_pos (a b : RatV3) (ha : qLt qZero a) (hb : qLt qZero b) :
    qLt qZero (qAdd a b) := by
  have h1 : qLt (qAdd qZero b) (qAdd a b) := bt2_qLt_add_right ha
  have h2 : qLt b (qAdd a b) :=
    (bt2_qLt_congr_left (a := qAdd qZero b) (b := b) (c := qAdd a b)
      (bt2_qEq_symm (bt2n_zero_add b))).mp h1
  exact bt2_qLt_trans hb h2

/-- Regrouping a doubled sum. -/
theorem btl11_add_four (x e : RatV3) :
    qEq (qAdd (qAdd x e) (qAdd x e)) (qAdd (qAdd x x) (qAdd e e)) := by
  simp only [qEq, qAdd, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

/-! ---------------------------------------------------------------------------
(1) The cosine is positive below a point where it is positive.
--------------------------------------------------------------------------- -/

/-- **Positivity propagates down.** -/
theorem btl11_pos_down (x : RatV3) (_hx0 : qLt qZero x) (hx2 : qLe x qTwo)
    (hx : cutPos (cosRatCut x)) : ∀ r, qLt qZero r → qLe r x → cutPos (cosRatCut r) := by
  intro r hr0 hrle
  by_cases hrx : qLt r x
  . obtain ⟨d, hd0, hincl⟩ := btl10_cos_strict r x (bt2m_qLe_of_lt hr0) hx2 hrx
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hx
    subst hc
    have hs0 : qLt qZero (cosSum (2 * n + 1) x) := hn
    have hu : (cosRatCut x).L (qMul qHalf (cosSum (2 * n + 1) x)) :=
      ⟨ofRat (cosSum (2 * n + 1) x), ⟨⟨n, rfl⟩, bt2_qHalf_lt_self hs0⟩⟩
    have hv : (ofRat d).L (qMul qHalf d) := bt2_qHalf_lt_self hd0
    have hpos : qLt qZero (qAdd (qMul qHalf (cosSum (2 * n + 1) x)) (qMul qHalf d)) :=
      btl11_add_pos _ _ ((bt2_qLt_zero_half _).mpr hs0) ((bt2_qLt_zero_half _).mpr hd0)
    exact hincl qZero ⟨qMul qHalf (cosSum (2 * n + 1) x), qMul qHalf d, hu, hv, hpos⟩
  . have hxr : qLe x r := bt2n_qLe_of_not_qLt r x hrx
    have heq : qEq r x :=
      bt2_qLt_trichotomy hrx (fun hlt => bt2m_not_qLt_of_qLe hrle hlt)
    exact (btlr_cosRatCut_respects heq qZero).mpr hx

/-- Membership of the half turn from positivity data. -/
theorem btl11_piHalf_mem (x : RatV3) (hx2 : qLt x qTwo)
    (hall : ∀ r, qLt qZero r → qLe r x → cutPos (cosRatCut r)) : piHalfCut.L x :=
  Or.inr ⟨hx2, hall⟩

/-! ---------------------------------------------------------------------------
(2) A member of the half turn above 157/100.
--------------------------------------------------------------------------- -/

/-- The witness share 15707/10000, just below the quarter turn. -/
def btl11X : RatV3 := bt3Ratio 15707 10000 (by decide)

theorem btl11X_pos : qLt qZero btl11X := by decide

theorem btl11X_two : qLt btl11X qTwo := by decide

theorem btl11X_sq : qLe (qMul btl11X btl11X) (qOfInt (16 : Int)) := by decide

/-- The sixth cosine truncation is positive at the witness share. -/
theorem btl11X_cos : cutPos (cosRatCut btl11X) :=
  ⟨ofRat (cosSum 5 btl11X), ⟨⟨2, rfl⟩, (by decide : qLt qZero (cosSum 5 btl11X))⟩⟩

/-- The witness share is a member of the half turn. -/
theorem btl11X_mem : piHalfCut.L btl11X :=
  btl11_piHalf_mem btl11X btl11X_two
    (btl11_pos_down btl11X btl11X_pos (bt2m_qLe_of_lt btl11X_two) btl11X_cos)

/-- Twice the witness share exceeds 314/100. -/
theorem btl11X_double : qLt (bt3Ratio 314 100 (by decide)) (qAdd btl11X btl11X) := by
  decide

/-! ---------------------------------------------------------------------------
(3) 11/7 is an upper bound of the half turn.
--------------------------------------------------------------------------- -/

theorem btl11_117_pos : qLt qZero (bt3Ratio 11 7 (by decide)) := by decide

theorem btl11_117_sq : qLe (qMul (bt3Ratio 11 7 (by decide)) (bt3Ratio 11 7 (by decide)))
    (qOfInt (16 : Int)) := by decide

/-- **The cosine at 11/7 is not positive.** -/
theorem btl11_cos_117_not_pos : ¬ cutPos (cosRatCut (bt3Ratio 11 7 (by decide))) := by
  intro h
  obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := h
  subst hc
  have hn' : qLt qZero (cosSum (2 * n + 1) (bt3Ratio 11 7 (by decide))) := hn
  have hle : qLe (cosSum (2 * n + 1) (bt3Ratio 11 7 (by decide)))
      (cosSum (2 * 1 + 2) (bt3Ratio 11 7 (by decide))) :=
    btsr_cosSum_odd_le_even n 1 (bt3Ratio 11 7 (by decide)) btl11_117_sq
  have hneg : qLt (cosSum 4 (bt3Ratio 11 7 (by decide))) qZero := by decide
  have hlt : qLt (cosSum (2 * n + 1) (bt3Ratio 11 7 (by decide))) qZero :=
    bt2m_qLt_of_le_lt hle hneg
  exact absurd (bt2_qLt_trans hn' hlt) (bt2_qLt_irrefl qZero)

/-- **Every member of the half turn is below 11/7.** -/
theorem btl11_piHalf_upper : upper piHalfCut (bt3Ratio 11 7 (by decide)) := by
  intro s hs
  rcases hs with h | ⟨h2, hall⟩
  . exact bt2m_qLt_of_le_lt h btl11_117_pos
  . by_cases hlt : qLt s (bt3Ratio 11 7 (by decide))
    . exact hlt
    . exact absurd (hall (bt3Ratio 11 7 (by decide)) btl11_117_pos
        (bt2n_qLe_of_not_qLt s (bt3Ratio 11 7 (by decide)) hlt)) btl11_cos_117_not_pos

/-! ---------------------------------------------------------------------------
(4) The bracket of pi.
--------------------------------------------------------------------------- -/

theorem btl11_pi_lower :
    cLt (ofRat (bt3Ratio 314 100 (by decide))) piCut := by
  refine ⟨bt3Ratio 314 100 (by decide), ?_, ?_⟩
  . exact ⟨btl11X, btl11X, btl11X_mem, btl11X_mem, btl11X_double⟩
  . exact bt2_qLt_irrefl (bt3Ratio 314 100 (by decide))

theorem btl11_pi_upper :
    cLt piCut (ofRat (bt3Ratio 315 100 (by decide))) := by
  refine ⟨bt3Ratio 22 7 (by decide), ?_, ?_⟩
  . show qLt (bt3Ratio 22 7 (by decide)) (bt3Ratio 315 100 (by decide))
    decide
  . intro hmem
    obtain ⟨x, y, hx, hy, hq⟩ := hmem
    have hx' : qLt x (bt3Ratio 11 7 (by decide)) := btl11_piHalf_upper x hx
    have hy' : qLt y (bt3Ratio 11 7 (by decide)) := btl11_piHalf_upper y hy
    have hsum : qLt (qAdd x y) (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 11 7 (by decide))) :=
      bt2_qAdd_lt_add hx' hy'
    have heq : qEq (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 11 7 (by decide)))
        (bt3Ratio 22 7 (by decide)) := by decide
    have hlt : qLt (qAdd x y) (bt3Ratio 22 7 (by decide)) :=
      (bt2_qLt_congr_right heq).mp hsum
    exact absurd (bt2_qLt_trans hq hlt) (bt2_qLt_irrefl _)

/-! ---------------------------------------------------------------------------
(5) The double of a located real is located.
--------------------------------------------------------------------------- -/

theorem btl11_cAdd_near (A : Cut) (hA : IsReal A) :
    ∀ eps : RatV3, qLt qZero eps → ∃ z : RatV3,
      cLe (ofRat (qSub z eps)) (cAdd A A) ∧ cLe (cAdd A A) (ofRat (qAdd z eps)) := by
  intro eps heps
  have he : qLt qZero (qMul qHalf eps) := (bt2_qLt_zero_half eps).mpr heps
  obtain ⟨x, hxa, hax⟩ := locate_bracket A hA (qMul qHalf eps) he
  obtain ⟨h1, h2⟩ := cAdd_bracket hxa hax hxa hax
  refine ⟨qAdd (qAdd x x) eps, ?_, ?_⟩
  . have hz : qLe (qSub (qAdd (qAdd x x) eps) eps) (qAdd x x) :=
      bt2m_qLe_of_qEq (bspx_qSub_add_cancel (qAdd x x) eps)
    exact btl_cLe_trans (ofRat (qSub (qAdd (qAdd x x) eps) eps)) (ofRat (qAdd x x))
      (cAdd A A) (T_BT_2_2_ofRat_le _ _ hz) h1
  . have hs1 : qLe (qAdd (qAdd x (qMul qHalf eps)) (qAdd x (qMul qHalf eps)))
        (qAdd (qAdd x x) (qAdd (qMul qHalf eps) (qMul qHalf eps))) :=
      bt2m_qLe_of_qEq (btl11_add_four x (qMul qHalf eps))
    have hs2 : qLe (qAdd (qAdd x x) (qAdd (qMul qHalf eps) (qMul qHalf eps)))
        (qAdd (qAdd x x) eps) :=
      bt2m_qLe_of_qEq (bt2_qAdd_congr_right (a := qAdd x x) (bt2_qAdd_half_sum eps))
    have hs3 : qLe (qAdd (qAdd x x) eps) (qAdd (qAdd (qAdd x x) eps) eps) :=
      bt2m_qLe_self_add (a := qAdd (qAdd x x) eps) (d := eps) (bt2m_qLe_of_lt heps)
    exact btl_cLe_trans (cAdd A A)
      (ofRat (qAdd (qAdd x (qMul qHalf eps)) (qAdd x (qMul qHalf eps))))
      (ofRat (qAdd (qAdd (qAdd x x) eps) eps)) h2
      (T_BT_2_2_ofRat_le _ _ (bt2_qLe_trans hs1 (bt2_qLe_trans hs2 hs3)))

/-- **The double of a located real is located.** -/
theorem btl11_cAdd_located (A : Cut) (hA : IsReal A) : Located (cAdd A A) :=
  btl9_near_located (cAdd A A) (btl11_cAdd_near A hA)

/-! ---------------------------------------------------------------------------
(6) pi is a located real.
--------------------------------------------------------------------------- -/

theorem btl11_piCut_isReal : IsReal piCut :=
  ⟨T_BT_2_2_cAdd_isCut piHalfCut piHalfCut btl10_piHalf_isCut btl10_piHalf_isCut,
    btl11_cAdd_located piHalfCut ⟨btl10_piHalf_isCut, btl10_piHalf_located⟩⟩

/-- **T.BT.3.2 (i)**: pi is a located real, bracketed by 314/100 and 315/100. -/
theorem T_BT_3_2_pi_isReal : T_BT_3_2_pi_isReal_stmt :=
  ⟨btl11_piCut_isReal, btl11_pi_lower, btl11_pi_upper⟩

/-! ---------------------------------------------------------------------------
(7) Beyond 11/7 the cosine is not positive, and positivity shifts.
--------------------------------------------------------------------------- -/

/-- The pure positivity half of the half-turn definition, without the bound q < 2. -/
def btl12Pos (q : RatV3) : Prop := ∀ r, qLt qZero r → qLe r q → cutPos (cosRatCut r)

theorem btl12_mem_of_pos (q : RatV3) (hq2 : qLt q qTwo) (h : btl12Pos q) :
    piHalfCut.L q := Or.inr ⟨hq2, h⟩

theorem btl12_piHalf_isReal : IsReal piHalfCut :=
  ⟨btl10_piHalf_isCut, btl10_piHalf_located⟩

/-- The share 157/100 is a member of the half turn. -/
def btl12Y : RatV3 := bt3Ratio 157 100 (by decide)

theorem btl12Y_pos : qLt qZero btl12Y := by decide

theorem btl12Y_two : qLt btl12Y qTwo := by decide

theorem btl12Y_le : qLe btl12Y btl11X := by decide

theorem btl12Y_cos : cutPos (cosRatCut btl12Y) :=
  btl11_pos_down btl11X btl11X_pos (bt2m_qLe_of_lt btl11X_two) btl11X_cos btl12Y btl12Y_pos
    btl12Y_le

theorem btl12Y_mem : piHalfCut.L btl12Y :=
  btl11_piHalf_mem btl12Y btl12Y_two
    (fun r hr0 hrle => btl11_pos_down btl11X btl11X_pos (bt2m_qLe_of_lt btl11X_two)
      btl11X_cos r hr0 (bt2_qLe_trans hrle btl12Y_le))

/-- **Beyond 11/7 the cosine is not positive.** -/
theorem btl12_beyond (r : RatV3) (h117 : qLt (bt3Ratio 11 7 (by decide)) r)
    (hr2 : qLe r qTwo) : ¬ cutPos (cosRatCut r) := by
  intro hpos
  have h117le : qLe qZero (bt3Ratio 11 7 (by decide)) := by decide
  obtain ⟨d, hd0, hincl⟩ :=
    btl10_cos_strict (bt3Ratio 11 7 (by decide)) r h117le hr2 h117
  have hmem : (cAdd (cosRatCut r) (ofRat d)).L qZero :=
    ⟨qZero, qMul qHalf d, hpos, bt2_qHalf_lt_self hd0,
      (bt2_qLt_congr_right (bt2_qEq_trans (bt2_qAdd_comm qZero (qMul qHalf d))
        (bt2_qAdd_zero (qMul qHalf d)))).mpr ((bt2_qLt_zero_half d).mpr hd0)⟩
  exact btl11_cos_117_not_pos (hincl qZero hmem)

/-- The end of the window: a + z stays below three. -/
theorem btl12_shift_three (a z : RatV3) (ha2 : qLt a qTwo) (hz1 : qLt z qOne) :
    qLt (qAdd a z) (qOfInt (3 : Int)) := by
  have h1 : qLt (qAdd a z) (qAdd qTwo qOne) := bt2_qAdd_lt_add ha2 hz1
  have he : qEq (qAdd qTwo qOne) (qOfInt (3 : Int)) := by decide
  exact (bt2_qLt_congr_right he).mp h1

/-- **Positivity propagates along the shift.**  Adding a member of the rational cosine
at a member of the half turn stays in the positivity range: the reverse Lipschitz half
kills the sine of the step. -/
theorem btl12_pos_shift (a z : RatV3) (ha : piHalfCut.L a) (ha0 : qLt qZero a)
    (hz : (cosRatCut a).L z) : btl12Pos (qAdd a z) := by
  have ha2p : qLt a qTwo ∧ btl12Pos a := by
    rcases ha with h | h
    . exact absurd h (fun hle => bt2m_not_qLt_of_qLe hle ha0)
    . exact h
  rcases ha2p with ⟨ha2, hapos⟩
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen a
      (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) (bt2m_qLe_of_lt ha0))
      (bt2_qLe_trans (bt2m_qLe_of_lt ha2) (by decide : qLe qTwo (qOfInt (4 : Int))))
  have hz1 : qLt z qOne := by
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hz
    subst hc
    exact bt2_qLt_of_lt_le hn (btl7_cosSum_odd_le_one a h16a n)
  have hq3 : qLt (qAdd a z) (qOfInt (3 : Int)) := btl12_shift_three a z ha2 hz1
  intro r hr0 hrq
  by_cases hra : qLe r a
  . exact hapos r hr0 hra
  . have har : qLt a r := by
      simp only [qLe, qLt] at hra ⊢
      omega
    have hr4 : qLe r (qOfInt (4 : Int)) :=
      bt2_qLe_trans (bt2_qLe_trans hrq (bt2m_qLe_of_lt hq3))
        (by decide : qLe (qOfInt (3 : Int)) (qOfInt (4 : Int)))
    have h16r : qLe (qMul r r) (qOfInt (16 : Int)) :=
      btl_sq_le_sixteen r
        (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) (bt2m_qLe_of_lt hr0))
        hr4
    have hmem : ∃ u : RatV3, (cosRatCut a).L u ∧ qLt (qSub r a) u := by
      by_cases hlt : qLt (qSub r a) z
      . exact ⟨z, hz, hlt⟩
      . have h2 : qLe (qSub r a) z := bt2m_qLe_sub_of_add hrq
        have hnm1 : ¬ qLt z (qSub r a) := fun hc => bt2m_not_qLt_of_qLe h2 hc
        have heq : qEq z (qSub r a) := bt2_qLt_trichotomy hnm1 hlt
        obtain ⟨c, hcm, hcz⟩ := bspx_no_max_cosRatCut a h16a z hz
        exact ⟨c, hcm, (bt2_qLt_congr_left heq).mp hcz⟩
    obtain ⟨u, hu, hru⟩ := hmem
    have hlip := btl2_cos_lip_up btl8_lip_cos a r (bt2m_qLe_of_lt har) h16a h16r u hu
    exact btl_cosRatCut_down hlip (bt2_qSub_pos hru)

/-- **A positivity range below 11/7 is a member.** -/
theorem btl12_mem_of_pos_le (q : RatV3) (h : btl12Pos q)
    (hq117 : qLe q (bt3Ratio 11 7 (by decide))) : piHalfCut.L q := by
  refine btl12_mem_of_pos q ?_ h
  exact bt2m_qLt_of_le_lt hq117 (by decide : qLt (bt3Ratio 11 7 (by decide)) qTwo)

/-! ---------------------------------------------------------------------------
(8) The gap identity and a small pair of witnesses.
--------------------------------------------------------------------------- -/

/-- The difference of the two ends of a symmetric bracket is twice the radius. -/
theorem btl12_gap_id (x d : RatV3) :
    qEq (qSub (qAdd x d) (qSub x d)) (qAdd d d) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The neighbor above a bracket: a member and an upper bound of the half turn with a
prescribed small gap, the member positive and inside the window. -/
theorem btl12_pair (q d : RatV3) (hd0 : qLt qZero d)
    (hgap : qLt (qAdd d d) (qNeg q)) (hd4 : qLe d (bt3Ratio 1 4 (by decide))) :
    ∃ a b : RatV3, piHalfCut.L a ∧ upper piHalfCut b ∧ cutPos (cosRatCut a) ∧
      qLt qZero a ∧ qLt (qSub b a) (qNeg q) ∧
        qLe (bt3Ratio (-4) 1 (by decide)) a ∧ qLe b (bt3Ratio 4 1 (by decide)) := by
  obtain ⟨x, hxa, hax⟩ := locate_bracket piHalfCut btl12_piHalf_isReal d hd0
  have ha_mem : piHalfCut.L (qSub x d) := hxa (qSub x d) (bt2_qSub_lt_self hd0)
  have hb_up : upper piHalfCut (qAdd x d) := fun s hs => hax s hs
  have hXu : qLt btl11X (qAdd x d) := hb_up btl11X btl11X_mem
  have hlt1 : qLt (qSub btl11X d) x := by
    have h1 : qLt (qAdd btl11X (qNeg d)) (qAdd (qAdd x d) (qNeg d)) := bt2_qLt_add_right hXu
    have h2 : qEq (qAdd (qAdd x d) (qNeg d)) x := bspx_qSub_add_cancel x d
    exact (bt2_qLt_congr_right h2).mp h1
  have hlt2 : qLt (qSub (qSub btl11X d) d) (qSub x d) := by
    have h1 : qLt (qAdd (qSub btl11X d) (qNeg d)) (qAdd x (qNeg d)) := bt2_qLt_add_right hlt1
    have h2 : qEq (qAdd x (qNeg d)) (qSub x d) := bt2n_qEq_refl (qSub x d)
    exact (bt2_qLt_congr_right h2).mp h1
  have hsub : qEq (qSub (qSub btl11X d) d) (qSub btl11X (qAdd d d)) :=
    bspx_sub_sub btl11X d d
  have h2d : qLe (qAdd d d) (bt3Ratio 1 2 (by decide)) := by
    have h1 : qLe (qAdd d d) (qAdd d (bt3Ratio 1 4 (by decide))) := bt2m_qLe_add_left hd4
    have h2 : qLe (qAdd d (bt3Ratio 1 4 (by decide)))
        (qAdd (bt3Ratio 1 4 (by decide)) (bt3Ratio 1 4 (by decide))) := bt2m_qLe_add_right hd4
    have h3 : qEq (qAdd (bt3Ratio 1 4 (by decide)) (bt3Ratio 1 4 (by decide)))
        (bt3Ratio 1 2 (by decide)) := by decide
    exact bt2_qLe_trans (bt2_qLe_trans h1 h2) (bt2m_qLe_of_qEq h3)
  have hmono : qLe (qSub btl11X (bt3Ratio 1 2 (by decide))) (qSub btl11X (qAdd d d)) :=
    btl2_qLe_sub_sub_left h2d
  have hposX : qLt qZero (qSub btl11X (bt3Ratio 1 2 (by decide))) := by decide
  have hstep : qLt qZero (qSub btl11X (qAdd d d)) :=
    bt2n_qLt_of_qLt_of_qLe qZero (qSub btl11X (bt3Ratio 1 2 (by decide)))
      (qSub btl11X (qAdd d d)) hposX hmono
  have hstep' : qLt qZero (qSub (qSub btl11X d) d) :=
    (bt2_qLt_congr_right (bt2_qEq_symm hsub)).mp hstep
  have ha_pos : qLt qZero (qSub x d) := bt2_qLt_trans hstep' hlt2
  have ha2p : qLt (qSub x d) qTwo ∧ btl12Pos (qSub x d) := by
    rcases ha_mem with h | h
    . exact absurd h (fun hle => bt2m_not_qLt_of_qLe hle ha_pos)
    . exact h
  have ha_cos : cutPos (cosRatCut (qSub x d)) := ha2p.2 (qSub x d) ha_pos (bt2n_qLe_refl _)
  have hx_le : qLe x (bt3Ratio 11 7 (by decide)) := by
    by_cases hlt : qLt (bt3Ratio 11 7 (by decide)) x
    . exfalso
      have hmem : piHalfCut.L (bt3Ratio 11 7 (by decide)) := hxa _ hlt
      exact absurd (btl11_piHalf_upper _ hmem) (bt2_qLt_irrefl _)
    . exact bt2n_qLe_of_not_qLt (bt3Ratio 11 7 (by decide)) x hlt
  have hb4 : qLe (qAdd x d) (bt3Ratio 4 1 (by decide)) := by
    have h1 : qLe (qAdd x d) (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 1 4 (by decide))) :=
      bt2m_v_qLe_add2 hx_le hd4
    have h2 : qLt (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 1 4 (by decide)))
        (bt3Ratio 4 1 (by decide)) := by decide
    exact bt2m_qLe_of_lt (bt2m_qLt_of_le_lt h1 h2)
  have hgapq : qLt (qSub (qAdd x d) (qSub x d)) (qNeg q) :=
    (bt2_qLt_congr_left (btl12_gap_id x d)).mpr hgap
  exact ⟨qSub x d, qAdd x d, ha_mem, hb_up, ha_cos, ha_pos, hgapq,
    bt2_qLe_trans (by decide : qLe (bt3Ratio (-4) 1 (by decide)) qZero) (bt2m_qLe_of_lt ha_pos),
    hb4⟩

/-! ---------------------------------------------------------------------------
(9) The cosine of the half turn is zero.
--------------------------------------------------------------------------- -/

/-- Every element of cosCut piHalfCut is negative. -/
theorem btl12_cos_le_zero : cLe (cosCut piHalfCut) zero := by
  intro q hq
  obtain ⟨a, b, ha4, hb4, ha, hb, hcq⟩ := hq
  by_cases ha0 : qLt qZero a
  . have hpos := btl12_pos_shift a (qAdd q (qSub b a)) ha ha0 hcq
    have hle117 : qLe (qAdd a (qAdd q (qSub b a))) (bt3Ratio 11 7 (by decide)) := by
      by_cases hbig : qLt (bt3Ratio 11 7 (by decide)) (qAdd a (qAdd q (qSub b a)))
      . exfalso
        have hq0 : qLt qZero (qAdd a (qAdd q (qSub b a))) :=
          bt2_qLt_trans btl11_117_pos hbig
        by_cases h2 : qLe (qAdd a (qAdd q (qSub b a))) qTwo
        . exact btl12_beyond _ hbig h2 (hpos _ hq0 (bt2n_qLe_refl _))
        . have h2' : qLt qTwo (qAdd a (qAdd q (qSub b a))) := by
            simp only [qLe, qLt] at h2 ⊢
            omega
          exact btl12_beyond qTwo (by decide) (bt2n_qLe_refl qTwo)
            (hpos qTwo (by decide) (bt2m_qLe_of_lt h2'))
      . exact bt2n_qLe_of_not_qLt (bt3Ratio 11 7 (by decide)) _ hbig
    have hmem : piHalfCut.L (qAdd a (qAdd q (qSub b a))) :=
      btl12_mem_of_pos_le _ hpos hle117
    have hltb : qLt (qAdd a (qAdd q (qSub b a))) b := hb _ hmem
    have step1 : qEq (qAdd a (qAdd q (qSub b a))) (qAdd (qAdd a q) (qSub b a)) :=
      bt2_qEq_symm (bt2_qAdd_assoc a q (qSub b a))
    have step2 : qEq (qAdd (qAdd a q) (qSub b a)) (qAdd (qAdd q a) (qSub b a)) :=
      bt2_qAdd_congr_left (bt2_qAdd_comm a q)
    have step3 : qEq (qAdd (qAdd q a) (qSub b a)) (qAdd q (qAdd a (qSub b a))) :=
      bt2_qAdd_assoc q a (qSub b a)
    have step4 : qEq (qAdd q (qAdd a (qSub b a))) (qAdd q b) :=
      bt2_qAdd_congr_right (btl6_add_sub_cancel a b)
    have hid : qEq (qAdd a (qAdd q (qSub b a))) (qAdd q b) :=
      bt2_qEq_trans step1 (bt2_qEq_trans step2 (bt2_qEq_trans step3 step4))
    have hqb : qLt (qAdd q b) b := (bt2_qLt_congr_left hid).mp hltb
    have h1 : qLt (qAdd b q) b := (bt2_qLt_congr_left (bt2_qAdd_comm q b)).mp hqb
    have h2 : qLt (qAdd (qNeg b) (qAdd b q)) (qAdd (qNeg b) b) := bt2_qLt_add_left h1
    have h3 : qEq (qAdd (qNeg b) b) qZero :=
      bt2_qEq_trans (bt2_qAdd_comm (qNeg b) b) (bt2_qAdd_neg b)
    have h4 : qEq (qAdd (qNeg b) (qAdd b q)) q :=
      bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (qNeg b) b q))
        (bt2_qEq_trans (bt2_qAdd_congr_left h3) (bt2_qEq_symm (bt2n_zero_add q)))
    have h5 : qLt (qAdd (qNeg b) (qAdd b q)) qZero := (bt2_qLt_congr_right h3).mp h2
    exact (bt2_qLt_congr_left h4).mp h5
  . have hale : qLe a qZero := bt2n_qLe_of_not_qLt qZero a ha0
    have h16a : qLe (qMul a a) (qOfInt (16 : Int)) :=
      btl_sq_le_sixteen a ha4
        (bt2_qLe_trans hale (by decide : qLe qZero (qOfInt (4 : Int))))
    have hlt1 : qLt (qAdd q (qSub b a)) qOne := btl7_cos_le_one a h16a _ hcq
    have hqb : qLt q (qSub qOne (qSub b a)) :=
      (bt2_qLt_sub_right_iff (a := q) (b := qOne) (c := qSub b a)).mpr hlt1
    have hbX : qLt btl11X b := hb btl11X btl11X_mem
    have hna : qLe qZero (qNeg a) :=
      bt2m_qLe_congr bt2_qNeg_zero (bt2n_qEq_refl (qNeg a)) (bt2_qLe_neg hale)
    have hle : qLe b (qSub b a) := bt2m_qLe_self_add (a := b) (d := qNeg a) hna
    have hone : qLt qOne btl11X := by decide
    have honeb : qLt qOne b := bt2_qLt_trans hone hbX
    have honeX : qLt qOne (qSub b a) := bt2_qLt_of_lt_le honeb hle
    have hpos : qLt qZero (qSub (qSub b a) qOne) := bt2_qSub_pos honeX
    have hneg : qLt (qNeg (qSub (qSub b a) qOne)) qZero :=
      (bt2_qLt_congr_right (bt2_qNeg_zero)).mp (bt2_qNeg_lt_neg hpos)
    have hzero : qLt (qSub qOne (qSub b a)) qZero :=
      (bt2_qLt_congr_left (bspx_neg_sub (qSub b a) qOne)).mp hneg
    exact bt2_qLt_trans hqb hzero

/-- **Everything below zero is in cosCut piHalfCut.** -/
theorem btl12_zero_le_cos : cLe zero (cosCut piHalfCut) := by
  intro q hq
  have hdec : ∃ d : RatV3, qLt qZero d ∧ qLt (qAdd d d) (qNeg q) ∧
      qLe d (bt3Ratio 1 4 (by decide)) := by
    by_cases hq1 : qLt (bt3Ratio (-1) 2 (by decide)) q
    . have hneg : qLt (qNeg q) (bt3Ratio 1 2 (by decide)) :=
        (bt2_qLt_congr_right (by decide : qEq (qNeg (bt3Ratio (-1) 2 (by decide)))
          (bt3Ratio 1 2 (by decide)))).mp (bt2_qNeg_lt_neg hq1)
      refine ⟨qMul qHalf (qMul qHalf (qNeg q)), ?_, ?_, ?_⟩
      . exact (bt2_qLt_zero_half _).mpr
          ((bt2_qLt_zero_half _).mpr (bt2_qNeg_lt_zero hq))
      . have hid : qEq (qAdd (qMul qHalf (qMul qHalf (qNeg q)))
            (qMul qHalf (qMul qHalf (qNeg q)))) (qMul qHalf (qNeg q)) :=
          bt2_qAdd_half_sum (qMul qHalf (qNeg q))
        have hlt : qLt (qMul qHalf (qNeg q)) (qNeg q) :=
          bt2_qHalf_lt_self (bt2_qNeg_lt_zero hq)
        exact (bt2_qLt_congr_left hid).mpr hlt
      . have h1 : qLe (qMul qHalf (qNeg q)) (qMul qHalf (bt3Ratio 1 2 (by decide))) :=
          btl6_half_mono (bt2m_qLe_of_lt hneg)
        have h2 : qLe (qMul qHalf (qMul qHalf (qNeg q)))
            (qMul qHalf (qMul qHalf (bt3Ratio 1 2 (by decide)))) := btl6_half_mono h1
        have h3 : qEq (qMul qHalf (qMul qHalf (bt3Ratio 1 2 (by decide))))
            (bt3Ratio 1 8 (by decide)) := by decide
        have h4 : qLe (bt3Ratio 1 8 (by decide)) (bt3Ratio 1 4 (by decide)) := by decide
        exact bt2_qLe_trans (bt2_qLe_trans h2 (bt2m_qLe_of_qEq h3)) h4
    . have hle : qLe q (bt3Ratio (-1) 2 (by decide)) :=
        bt2n_qLe_of_not_qLt (bt3Ratio (-1) 2 (by decide)) q hq1
      have hnegh : qLe (bt3Ratio 1 2 (by decide)) (qNeg q) :=
        bt2m_qLe_congr (by decide : qEq (qNeg (bt3Ratio (-1) 2 (by decide)))
          (bt3Ratio 1 2 (by decide))) (bt2n_qEq_refl (qNeg q)) (bt2_qLe_neg hle)
      refine ⟨bt3Ratio 1 8 (by decide), by decide, ?_, ?_⟩
      . have h1 : qEq (qAdd (bt3Ratio 1 8 (by decide)) (bt3Ratio 1 8 (by decide)))
            (bt3Ratio 1 4 (by decide)) := by decide
        have h2 : qLt (bt3Ratio 1 4 (by decide)) (bt3Ratio 1 2 (by decide)) := by decide
        exact (bt2_qLt_congr_left h1).mpr (bt2_qLt_of_lt_le h2 hnegh)
      . have h1 : qLt (bt3Ratio 1 8 (by decide)) (bt3Ratio 1 4 (by decide)) := by decide
        exact bt2m_qLe_of_lt h1
  obtain ⟨d, hd0, hdgap, hd4⟩ := hdec
  obtain ⟨a, b, ha_mem, hb_up, ha_cos, ha_pos, hgap, ha4, hb4⟩ :=
    btl12_pair q d hd0 hdgap hd4
  have hinc := btl2_cosCut_ge_mem piHalfCut a b qZero ha_mem hb_up ha4 hb4 ha_cos
  refine hinc q ?_
  refine (bt2_qLt_sub_right_iff (a := q) (b := qZero) (c := qSub b a)).mpr ?_
  have h1 : qLt (qAdd (qSub b a) q) qZero := by
    have h2 : qLt (qAdd (qSub b a) q) (qAdd (qNeg q) q) := bt2_qLt_add_right hgap
    have h3 : qEq (qAdd (qNeg q) q) qZero :=
      bt2_qEq_trans (bt2_qAdd_comm (qNeg q) q) (bt2_qAdd_neg q)
    exact (bt2_qLt_congr_right h3).mp h2
  exact (bt2_qLt_congr_left (bt2_qAdd_comm (qSub b a) q)).mp h1

/-- **The cosine at the half turn is zero.** -/
theorem btl12_cos_eq : cEq (cosCut piHalfCut) zero :=
  fun q => ⟨btl12_cos_le_zero q, btl12_zero_le_cos q⟩

/-! ---------------------------------------------------------------------------
(10) The sine at the half turn and the antipodal value.
--------------------------------------------------------------------------- -/

theorem btl12_piHalf_win4 : InWindow (bt3Ratio 4 1 (by decide)) piHalfCut := by
  refine ⟨btl12_piHalf_isReal, ?_, ?_⟩
  . refine ⟨qZero, Or.inl (bt2n_qLe_refl qZero), ?_⟩
    show ¬ qLt qZero (qNeg (qOfInt (4 : Int)))
    decide
  . refine ⟨qTwo, ?_, ?_⟩
    . show qLt qTwo (bt3Ratio 4 1 (by decide))
      decide
    . intro hmem
      exact absurd (btl11_piHalf_upper qTwo hmem)
        (by decide : ¬ qLt qTwo (bt3Ratio 11 7 (by decide)))

theorem btl12_piHalf_win2 : InWindow (bt3Ratio 2 1 (by decide)) piHalfCut := by
  refine ⟨btl12_piHalf_isReal, ?_, ?_⟩
  . refine ⟨qZero, Or.inl (bt2n_qLe_refl qZero), ?_⟩
    show ¬ qLt qZero (qNeg (qOfInt (2 : Int)))
    decide
  . refine ⟨bt3Ratio 8 5 (by decide), ?_, ?_⟩
    . show qLt (bt3Ratio 8 5 (by decide)) (bt3Ratio 2 1 (by decide))
      decide
    . intro hmem
      exact absurd (btl11_piHalf_upper _ hmem)
        (by decide : ¬ qLt (bt3Ratio 8 5 (by decide)) (bt3Ratio 11 7 (by decide)))

/-- The sine of the half turn is positive. -/
theorem btl12_sin_pos : cLt zero (sinCut piHalfCut) := by
  have hb4 : qLe (bt3Ratio 11 7 (by decide)) (bt3Ratio 4 1 (by decide)) := by decide
  have h9 : qLe (bt3Ratio 9 10 (by decide)) (sinSum 1 btl12Y) := by decide
  have hcle := btsq_sinRatCut_ge_of_pos btl12Y (bt3Ratio 9 10 (by decide))
    (bt2m_qLe_of_lt btl12Y_pos) h9
  have hlt : qLt (qAdd (bt3Ratio 1 2 (by decide))
      (qSub (bt3Ratio 11 7 (by decide)) btl12Y)) (bt3Ratio 9 10 (by decide)) := by decide
  refine ⟨bt3Ratio 1 2 (by decide), ⟨btl12Y, bt3Ratio 11 7 (by decide),
    (bt2_qLe_trans (by decide : qLe (bt3Ratio (-4) 1 (by decide)) qZero)
      (bt2m_qLe_of_lt btl12Y_pos)), hb4, btl12Y_mem, btl11_piHalf_upper, hcle _ hlt⟩, ?_⟩
  show ¬ qLt (bt3Ratio 1 2 (by decide)) qZero
  decide

theorem btl12_cos_mul_self : cEq (cMul (cosCut piHalfCut) (cosCut piHalfCut)) zero :=
  bt2n_cEq_trans _ _ _ (bt2n_cMul_congr _ _ _ _ btl12_cos_eq btl12_cos_eq)
    (bt2n_cMul_zero_left zero)

/-- The sine squared is the unit. -/
theorem btl12_sin_sq : cEq (cMul (sinCut piHalfCut) (sinCut piHalfCut)) one := by
  have hunit : cEq (normSq (expI piHalfCut)) one :=
    T_BT_3_2_unit_circle piHalfCut btl12_piHalf_win4
  have hstep : cEq (normSq (expI piHalfCut))
      (cAdd zero (cMul (sinCut piHalfCut) (sinCut piHalfCut))) :=
    bt2n_cAdd_congr _ _ _ _ btl12_cos_mul_self (bt2n_cEq_refl _)
  have hcut : IsCut (sinCut piHalfCut) := btl5_sinCut_isCut piHalfCut btl12_piHalf_win4
  have hzero : cEq (cAdd zero (cMul (sinCut piHalfCut) (sinCut piHalfCut)))
      (cMul (sinCut piHalfCut) (sinCut piHalfCut)) :=
    bt2n_cAdd_zero_left _ (T_BT_2_2_cMul_downward _ _)
      (T_BT_2_2_cMul_no_max _ _ hcut hcut)
  exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (bt2n_cEq_trans _ _ _ hstep hzero)) hunit

/-- **T.BT.3.2 (iii)**: the phase exponential at pi is minus the complex unit. -/
theorem T_BT_3_2_antipodal : T_BT_3_2_antipodal_stmt := by
  show cpxEq (expI piCut) (cpxNeg cpxOne)
  have hhom := T_BT_3_2_hom piHalfCut piHalfCut btl12_piHalf_win2 btl12_piHalf_win2
  have hre : cEq (cSub (cMul (cosCut piHalfCut) (cosCut piHalfCut))
        (cMul (sinCut piHalfCut) (sinCut piHalfCut))) (cNeg (ofRat qOne)) := by
    have h1 : cEq (cSub (cMul (cosCut piHalfCut) (cosCut piHalfCut))
          (cMul (sinCut piHalfCut) (sinCut piHalfCut)))
        (cAdd zero (cNeg (ofRat qOne))) :=
      bt2n_cAdd_congr _ _ _ _ btl12_cos_mul_self (bt2n_cNeg_congr _ _ btl12_sin_sq)
    exact bt2n_cEq_trans _ _ _ h1
      (bt2n_cAdd_zero_left _ (bt2n_downward_cNeg _) (bt2n_no_max_cNeg _))
  have him : cEq (cAdd (cMul (cosCut piHalfCut) (sinCut piHalfCut))
        (cMul (sinCut piHalfCut) (cosCut piHalfCut))) (cNeg zero) := by
    have h1 : cEq (cMul (cosCut piHalfCut) (sinCut piHalfCut)) zero :=
      bt2n_cEq_trans _ _ _ (bt2n_cMul_congr _ _ _ _ btl12_cos_eq (bt2n_cEq_refl _))
        (bt2n_cMul_zero_left _)
    have h2 : cEq (cMul (sinCut piHalfCut) (cosCut piHalfCut)) zero :=
      bt2n_cEq_trans _ _ _ (bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) btl12_cos_eq)
        (bt2n_cMul_zero_right _)
    have h3 : cEq (cAdd (cMul (cosCut piHalfCut) (sinCut piHalfCut))
          (cMul (sinCut piHalfCut) (cosCut piHalfCut))) (cAdd zero zero) :=
      bt2n_cAdd_congr _ _ _ _ h1 h2
    exact bt2n_cEq_trans _ _ _ h3
      (bt2n_cEq_trans _ _ _ (bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero)
        (bt2n_cEq_symm _ _ bt2n_cNeg_zero))
  exact ⟨bt2n_cEq_trans _ _ _ hhom.1 hre, bt2n_cEq_trans _ _ _ hhom.2 him⟩

end Qubiticks
