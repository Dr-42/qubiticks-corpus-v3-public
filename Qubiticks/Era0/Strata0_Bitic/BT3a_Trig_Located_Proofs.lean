import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_LipUncond_Proofs

set_option linter.unusedSimpArgs false

/-!
T.BT.3.2 - LOCATEDNESS of the cut-level trigonometric cuts.

The cut-level cosine and the cut-level sine are 1-Lipschitz extensions of the
rational-level series, so each of them is trapped, at every positive width, between
two rational cuts.  Locatedness follows from that trappedness and nothing else: the
decision is the decidable strict order on shares, and the only arithmetic needed is
that twice the radius is smaller than the gap between the two queried shares.

The cosine half is unconditional (`btl8_cosCut_near`).  The sine half is stated with
the two halves of the sine Lipschitz bound as hypotheses, exactly as the library's own
sine upper inclusion `btl_sinCut_le_pos` / `_neg` are.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
The generic step: trapped at every width implies located.
--------------------------------------------------------------------------- -/

/-- A cut that can be trapped at every width between two rational cuts is located.
`cLe (ofRat (qSub z eps)) c` says every share below `z - eps` is in `c`, and
`cLe c (ofRat (qAdd z eps))` says every element of `c` is below `z + eps`. -/
theorem btl9_near_located (c : Cut)
    (hnear : forall eps : RatV3, qLt qZero eps -> ∃ z : RatV3,
      cLe (ofRat (qSub z eps)) c ∧ cLe c (ofRat (qAdd z eps))) : Located c := by
  intro p q hpq
  have hgap : qLt qZero (qSub q p) := bt2_qSub_pos hpq
  have heps : qLt qZero (qMul qHalf (qSub q p)) := (bt2_qLt_zero_half _).mpr hgap
  obtain ⟨z, h1, h2⟩ := hnear (qMul qHalf (qSub q p)) heps
  haveI : Decidable (qLt p (qSub z (qMul qHalf (qSub q p)))) :=
    bt3a_dec_qLt p (qSub z (qMul qHalf (qSub q p)))
  by_cases hz : qLt p (qSub z (qMul qHalf (qSub q p)))
  . exact Or.inl (h1 p hz)
  . refine Or.inr (fun hmem => ?_)
    have hqz : qLt q (qAdd z (qMul qHalf (qSub q p))) := h2 q hmem
    have hle : qLe (qSub z (qMul qHalf (qSub q p))) p :=
      bt2n_qLe_of_not_qLt p (qSub z (qMul qHalf (qSub q p))) hz
    have hle2 : qLe (qAdd (qSub z (qMul qHalf (qSub q p))) (qMul qHalf (qSub q p)))
        (qAdd p (qMul qHalf (qSub q p))) := bt2m_qLe_add_right hle
    have hz1 : qLe z (qAdd p (qMul qHalf (qSub q p))) :=
      bt2m_qLe_congr (bt2n_qAdd_qSub_cancel z (qMul qHalf (qSub q p))) (bt2n_qEq_refl _) hle2
    have hle3 : qLe (qAdd z (qMul qHalf (qSub q p)))
        (qAdd (qAdd p (qMul qHalf (qSub q p))) (qMul qHalf (qSub q p))) :=
      bt2m_qLe_add_right hz1
    have hsum : qEq (qAdd (qMul qHalf (qSub q p)) (qMul qHalf (qSub q p))) (qSub q p) :=
      bt2_qAdd_half_sum (qSub q p)
    have hstep : qEq (qAdd (qAdd p (qMul qHalf (qSub q p))) (qMul qHalf (qSub q p)))
        (qAdd p (qSub q p)) :=
      bt2_qEq_trans (bt2_qAdd_assoc p (qMul qHalf (qSub q p)) (qMul qHalf (qSub q p)))
        (bt2_qAdd_congr_right hsum)
    have hstep2 : qEq (qAdd p (qSub q p)) q := bt2n_qAdd_qSub_cancel_left q p
    have hle4 : qLe (qAdd z (qMul qHalf (qSub q p))) q :=
      bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qEq_trans hstep hstep2) hle3
    exact bt2m_not_qLt_of_qLe hle4 hqz

/-! ---------------------------------------------------------------------------
T.BT.3.2 (i) - the cosine.
--------------------------------------------------------------------------- -/

/-- The cut-level cosine is located.  Unconditional: the near form it consumes is
`btl8_cosCut_near`, which needs only the exact cosine Lipschitz bound. -/
theorem btl9_cosCut_located (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    Located (cosCut theta) :=
  btl9_near_located (cosCut theta) (btl8_cosCut_near theta hwin)

/-! ---------------------------------------------------------------------------
The sine: the same three steps, branch by branch on the sign of the left endpoint.
--------------------------------------------------------------------------- -/

/-- The lower inclusion of the sine at an arbitrary member of `sinRatCut a`. -/
theorem btl9_sinCut_ge_mem (theta : Cut) (a b u : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hu : (sinRatCut a).L u) :
    cLe (ofRat (qSub u (qSub b a))) (sinCut theta) := by
  intro q hq
  have h1 : qLt (qAdd q (qSub b a)) u := (bt2_qLt_sub_right_iff).mp hq
  exact ⟨a, b, hwa, hwb, ha, hb, btl_sinRatCut_down hu h1⟩

/-- The upper inclusion of the sine at an arbitrary rational upper bound of
`sinRatCut a`.  This is `btl2_sin_upper` wrapped in the two membership tests that
define `sinCut`. -/
theorem btl9_sinCut_le_of_upper (theta : Cut) (a b r : RatV3) (ha : theta.L a)
    (hb : upper theta b) (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hab : qLe a b) (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up)
    (hup : upper (sinRatCut a) r) :
    cLe (sinCut theta) (ofRat (qAdd r (qSub b a))) := by
  intro q hq
  obtain ⟨a', b', hwa', hwb', ha', hb', hmem⟩ := hq
  have hlt_ab : qLt a b := hb a ha
  have hlt_a'b : qLt a' b := hb a' ha'
  have hlt_ab' : qLt a b' := hb' a ha
  have hlt_a'b' : qLt a' b' := hb' a' ha'
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have ha'4 : qLe a' (qOfInt (4 : Int)) := bt2_qLe_trans (bt2m_qLe_of_lt hlt_a'b) hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have h16a' : qLe (qMul a' a') (qOfInt (16 : Int)) := btl_sq_le_sixteen a' hwa' ha'4
  have htail : (sinRatCut a).L (qSub q (qSub b a)) :=
    btl2_sin_upper a b a' b' q hlt_ab hlt_a'b hlt_ab' hlt_a'b' h16a h16a' hlip hlipup hmem
  have hu : qLt (qSub q (qSub b a)) r := hup (qSub q (qSub b a)) htail
  exact (bt2_qLt_congr_right (bt2_qAdd_comm (qSub b a) r)).mp ((bt2_qLt_sub_iff).mp hu)

/-- The near form of `sinCut` at one bracket of `theta`, for every prescribed width. -/
theorem btl9_sin_bracket_z (theta : Cut) (a b : RatV3) (eps : RatV3) (heps : qLt qZero eps)
    (ha : theta.L a) (hb : upper theta b) (hwa : qLe (qOfInt (-4 : Int)) a)
    (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b)
    (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up)
    (hgap : qLt (qSub b a) (qMul qHalf eps)) :
    ∃ z : RatV3, cLe (ofRat (qSub z eps)) (sinCut theta) ∧
      cLe (sinCut theta) (ofRat (qAdd z eps)) := by
  have hhalf : qLt qZero (qMul qHalf eps) := btl2_half_pos heps
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have hisr : IsReal (sinRatCut a) := by
    by_cases hA : qLe qZero a
    . exact btsr_sin_isReal_pos a hA h16a
    . exact btsr_sin_isReal_neg a (btsq_qLt_of_not_qLe hA) h16a
  obtain ⟨u, rc, hu, hrc, hrcgap⟩ :=
    bt2n_upper_close (sinRatCut a) hisr (qMul qHalf eps) hhalf
  refine ⟨qAdd (qSub u (qSub b a)) (qMul qHalf eps), ?_, ?_⟩
  . have hge : cLe (ofRat (qSub u (qSub b a))) (sinCut theta) :=
      btl9_sinCut_ge_mem theta a b u ha hb hwa hwb hu
    have hsub : qLt (qSub (qAdd (qSub u (qSub b a)) (qMul qHalf eps)) eps)
        (qSub u (qSub b a)) :=
      (bt2_qLt_sub_iff (q := qAdd (qSub u (qSub b a)) (qMul qHalf eps)) (u := eps)
        (y := qSub u (qSub b a))).mpr
        ((bt2_qLt_congr_right (bt2_qAdd_comm (qSub u (qSub b a)) eps)).mp
          ((bt2_qAdd_lt_iff (a := qSub u (qSub b a))).mpr (btl2_half_lt_self heps)))
    exact btl2_cLe_trans (btl2_ofRat_le (bt2m_qLe_of_lt hsub)) hge
  . have hle : cLe (sinCut theta) (ofRat (qAdd rc (qSub b a))) :=
      btl9_sinCut_le_of_upper theta a b rc ha hb hwa hwb hab hlip hlipup hrc
    have hA : qLe (qSub rc u) (qMul qHalf eps) := bt2m_qLe_of_lt hrcgap
    have hB : qLe (qAdd (qSub b a) (qSub b a)) (qAdd (qMul qHalf eps) (qMul qHalf eps)) :=
      bt2_qLe_trans
        (bt2m_qLe_add_right (bt2m_qLe_of_lt hgap))
        (bt2m_qLe_add_left (bt2m_qLe_of_lt hgap))
    have hAB : qLe (qAdd (qSub rc u) (qAdd (qSub b a) (qSub b a)))
        (qAdd (qMul qHalf eps) (qAdd (qMul qHalf eps) (qMul qHalf eps))) :=
      bt2_qLe_trans (bt2m_qLe_add_right hA) (bt2m_qLe_add_left hB)
    have hAB2 : qLe (qAdd (qSub rc u) (qAdd (qSub b a) (qSub b a)))
        (qAdd (qMul qHalf eps) eps) :=
      bt2m_qLe_congr (bt2_qEq_refl _) (btl2_half_half_sum eps) hAB
    have hUL : qLe (qSub (qAdd rc (qSub b a)) (qSub u (qSub b a)))
        (qAdd (qMul qHalf eps) eps) :=
      bt2m_qLe_congr (bt2_qEq_symm (btl2_gap_id rc u b a)) (bt2_qEq_refl _) hAB2
    have hzU : qLe (qAdd rc (qSub b a))
        (qAdd (qAdd (qSub u (qSub b a)) (qMul qHalf eps)) eps) :=
      bt2m_qLe_congr (bt2_qEq_refl _)
        (bt2_qEq_symm (bt2_qAdd_assoc (qSub u (qSub b a)) (qMul qHalf eps) eps))
        (bt2m_qLe_of_sub hUL)
    exact btl2_cLe_trans hle (btl2_ofRat_le hzU)

/-- The near form of `sinCut` at a cut argument: for every positive width there is a
share z with every share below z - eps in `sinCut theta` and every element of
`sinCut theta` below z + eps. -/
theorem btl9_sinCut_near (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta)
    (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up) :
    forall eps, qLt qZero eps -> ∃ z : RatV3,
      cLe (ofRat (qSub z eps)) (sinCut theta) ∧
        cLe (sinCut theta) (ofRat (qAdd z eps)) := by
  intro eps heps
  obtain ⟨⟨hresp, hne, hbdd, hdown, hnm⟩, hloc⟩ := hwin.1
  obtain ⟨a0, ha0, hna0⟩ := hwin.2.1
  obtain ⟨q4, hq4lt, hq4not⟩ := hwin.2.2
  have h4a0 : qLe (qOfInt (-4 : Int)) a0 := bt2_qLe_of_not_lt hna0
  have hbq4 : qLe q4 (qOfInt (4 : Int)) := bt2m_qLe_of_lt hq4lt
  have hle4q4 : forall s, theta.L s -> qLe s q4 := by
    intro s hs
    exact bt2_qLe_of_not_lt (fun hlt => hq4not (hdown s q4 hs hlt))
  have hle4 : forall s, theta.L s -> qLe s (qOfInt (4 : Int)) := by
    intro s hs
    exact bt2_qLe_trans (hle4q4 s hs) hbq4
  have hupper4 : upper theta (qOfInt (4 : Int)) := by
    intro s hs
    exact bt2m_qLt_of_le_lt (hle4q4 s hs) hq4lt
  have hhalf : qLt qZero (qMul qHalf eps) := btl2_half_pos heps
  obtain ⟨x, r, hx, hr, hgap⟩ := bt2n_upper_close theta hwin.1 (qMul qHalf eps) hhalf
  have hx4 : qLe x (qOfInt (4 : Int)) := hle4 x hx
  have hex : ∃ a b : RatV3, theta.L a ∧ upper theta b ∧ qLe (qOfInt (-4 : Int)) a ∧
      qLe b (qOfInt (4 : Int)) ∧ qLe a b ∧ qLt (qSub b a) (qMul qHalf eps) := by
    by_cases hxa0 : qLt x a0
    . have hgap0 : qLt (qSub r a0) (qMul qHalf eps) :=
        bt2_qLt_trans (bt2n_qSub_lt_sub_left r x a0 hxa0) hgap
      by_cases h4r : qLt (qOfInt (4 : Int)) r
      . exact ⟨a0, qOfInt (4 : Int), ha0, hupper4, h4a0, bt2m_qLe_of_qEq (bt2_qEq_refl _),
          hle4 a0 ha0, bt2_qLt_trans (bt2_qSub_lt_sub (x := a0) h4r) hgap0⟩
      . exact ⟨a0, r, ha0, hr, h4a0, bt2_qLe_of_not_lt h4r, bt2m_qLe_of_lt (hr a0 ha0),
          hgap0⟩
    . have hwax : qLe (qOfInt (-4 : Int)) x := bt2_qLe_trans h4a0 (bt2_qLe_of_not_lt hxa0)
      by_cases h4r : qLt (qOfInt (4 : Int)) r
      . exact ⟨x, qOfInt (4 : Int), hx, hupper4, hwax, bt2m_qLe_of_qEq (bt2_qEq_refl _), hx4,
          bt2_qLt_trans (bt2_qSub_lt_sub (x := x) h4r) hgap⟩
      . exact ⟨x, r, hx, hr, hwax, bt2_qLe_of_not_lt h4r, bt2m_qLe_of_lt (hr x hx), hgap⟩
  obtain ⟨a, b, ha, hb, hwa, hwb, hab, hg⟩ := hex
  exact btl9_sin_bracket_z theta a b eps heps ha hb hwa hwb hab hlip hlipup hg

/-- The cut-level sine is located.  The two halves of the sine Lipschitz bound are
taken as hypotheses; the cosine theorem above needs neither. -/
theorem btl9_sinCut_located (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta)
    (hlip_sin : btl_lip_sin) (hlip_sin_up : btl_sin_lip_up) : Located (sinCut theta) :=
  btl9_near_located (sinCut theta) (btl9_sinCut_near theta hwin hlip_sin hlip_sin_up)


/-- The two cut conditions together: the cut-level cosine is a located real on the
window.  This is the form the unit-circle and homomorphy assemblies consume. -/
theorem btl9_cosCut_isReal (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    IsReal (cosCut theta) :=
  ⟨btl5_cosCut_isCut theta hwin, btl9_cosCut_located theta hwin⟩

/-- The same for the sine. -/
theorem btl9_sinCut_isReal (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta)
    (hlip_sin : btl_lip_sin) (hlip_sin_up : btl_sin_lip_up) : IsReal (sinCut theta) :=
  ⟨btl5_sinCut_isCut theta hwin, btl9_sinCut_located theta hwin hlip_sin hlip_sin_up⟩

end Qubiticks
