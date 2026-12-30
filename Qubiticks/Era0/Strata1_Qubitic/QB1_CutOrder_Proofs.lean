import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Seal_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Located_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — constructive cut-order, cancellation and locatedness
helpers.

This module adds no statements about the corpus: it collects reusable
constructive lemmas about the Dedekind cuts of T.BT.2 that the later Qubitic
layers need (strict monotonicity of addition and non-negative multiplication,
negation, cancellation, locatedness of addition and negation, and injectivity
of multiplication by a positive rational).  Every proof is constructive; no
classical choice or non-constructive order decision is used.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Qubiticks

namespace QB1CutOrder

/-! ## Basic rational and cut helpers -/

/-- If a share is not an element of a cut, it is a rational upper bound of
that cut. -/
theorem qco_upper_of_not_mem {A : Cut} (hA : IsCut A) {q : RatV3}
    (hq : ¬ A.L q) : upper A q := by
  intro x hx
  rcases bt2n_qLt_trichotomy x q with hlt | heq | hgt
  · exact hlt
  · exact absurd ((hA.1 x q heq).mp hx) hq
  · exact absurd (hA.2.2.2.1 x q hx hgt) hq

/-- From `r - x < eps` one gets `-x < -r + eps`. -/
theorem qco_qNeg_lt_add {r x eps : RatV3}
    (h : qLt (qSub r x) eps) :
    qLt (qNeg x) (qAdd (qNeg r) eps) := by
  have h1 : qLt (qAdd (qSub r x) (qNeg r)) (qAdd eps (qNeg r)) :=
    bt2_qLt_add_right (c := qNeg r) h
  have hL : qEq (qAdd (qSub r x) (qNeg r)) (qNeg x) :=
    bt2_qEq_add_sub_self r (qNeg x)
  have hR : qEq (qAdd eps (qNeg r)) (qAdd (qNeg r) eps) :=
    bt2_qAdd_comm eps (qNeg r)
  exact (bt2_qLt_congr_left hL).mp ((bt2_qLt_congr_right hR).mp h1)

/-- The rational rearrangement `q + U < s + c` from `U - c < s - q`. -/
theorem qco_qLt_add_of_sub_lt (q s U c : RatV3)
    (h : qLt (qSub U c) (qSub s q)) : qLt (qAdd q U) (qAdd s c) := by
  have h1 : qLt (qAdd (qSub U c) c) (qAdd (qSub s q) c) :=
    bt2_qLt_add_right (c := c) h
  have hL : qEq (qAdd (qSub U c) c) U :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub U c) c) (bt2_qAdd_sub_self c U)
  have h1' : qLt U (qAdd (qSub s q) c) :=
    (bt2_qLt_congr_left hL).mp h1
  have h2 : qLt (qAdd q U) (qAdd q (qAdd (qSub s q) c)) :=
    bt2_qLt_add_left (c := q) h1'
  have hR : qEq (qAdd q (qAdd (qSub s q) c)) (qAdd s c) := by
    have ha : qEq (qAdd q (qAdd (qSub s q) c)) (qAdd (qAdd q (qSub s q)) c) :=
      bt2_qEq_symm (bt2_qAdd_assoc q (qSub s q) c)
    have hb : qEq (qAdd (qAdd q (qSub s q)) c) (qAdd s c) :=
      bt2_qAdd_congr_left (bt2_qAdd_sub_self q s)
    exact bt2_qEq_trans ha hb
  exact (bt2_qLt_congr_right hR).mp h2

/-- Right cancellation of a nonzero rational factor. -/
theorem qco_mul_inv_cancel_right (a q : RatV3) (hne : q.num ≠ 0) :
    qEq (qMul (qMul a (qInv q hne)) q) a := by
  have h1 : qEq (qMul (qMul a (qInv q hne)) q)
      (qMul a (qMul (qInv q hne) q)) := bt2_qMul_assoc a (qInv q hne) q
  have h2 : qEq (qMul (qInv q hne) q) qOne :=
    bt2_qEq_trans (bt2_qMul_comm (qInv q hne) q) (qMul_inv q hne)
  have h3 : qEq (qMul a (qMul (qInv q hne) q)) (qMul a qOne) :=
    bt2_qMul_congr_right h2
  have h4 : qEq (qMul a qOne) a := bt2_qMul_one a
  exact bt2_qEq_trans h1 (bt2_qEq_trans h3 h4)

/-- A positive rational below two given positive rationals. -/
theorem qco_half_min {B1 B2 : RatV3}
    (h1 : qLt qZero B1) (h2 : qLt qZero B2) :
    ∃ e : RatV3, qLt qZero e ∧ qLt e B1 ∧ qLt e B2 := by
  rcases bt2n_qLt_trichotomy B1 B2 with hlt | heq | hgt
  · refine ⟨qMul qHalf B1, (bt2_qLt_zero_half B1).mpr h1, ?_, ?_⟩
    · exact bt2_qHalf_lt_self h1
    · exact bt2_qLt_trans (bt2_qHalf_lt_self h1) hlt
  · refine ⟨qMul qHalf B1, (bt2_qLt_zero_half B1).mpr h1, bt2_qHalf_lt_self h1, ?_⟩
    exact (bt2_qLt_congr_right heq).mp (bt2_qHalf_lt_self h1)
  · refine ⟨qMul qHalf B2, (bt2_qLt_zero_half B2).mpr h2, ?_, bt2_qHalf_lt_self h2⟩
    exact bt2_qLt_trans (bt2_qHalf_lt_self h2) hgt

/-- A positive rational `e` with `e < c0/2` and `q*e < (c0/2)*delta`. -/
theorem qco_eps_mul_bound {q delta c0 : RatV3}
    (hq : qLt qZero q) (hdelta : qLt qZero delta) (hc0 : qLt qZero c0) :
    ∃ e : RatV3,
      qLt qZero e ∧
      qLt e (qMul qHalf c0) ∧
      qLt (qMul q e) (qMul (qMul qHalf c0) delta) := by
  let B1 : RatV3 := qMul qHalf c0
  have hB1pos : qLt qZero B1 := (bt2_qLt_zero_half c0).mpr hc0
  have hqne : q.num ≠ 0 := bt2m_qNe_of_pos hq
  let B2 : RatV3 := qMul (qMul B1 delta) (qInv q hqne)
  have hB1deltaPos : qLt qZero (qMul B1 delta) :=
    bt2n_qMul_pos B1 delta hB1pos hdelta
  have hB2pos : qLt qZero B2 :=
    bt2n_qMul_pos (qMul B1 delta) (qInv q hqne) hB1deltaPos
      (bt2m_qInv_pos hq hqne)
  obtain ⟨e, hepos, heB1, heB2⟩ := qco_half_min hB1pos hB2pos
  refine ⟨e, hepos, heB1, ?_⟩
  have hstep1 : qLt (qMul e q) (qMul B2 q) :=
    bt2_qMul_lt_mul_right_pos heB2 hq
  have hcancel : qEq (qMul B2 q) (qMul B1 delta) :=
    qco_mul_inv_cancel_right (qMul B1 delta) q hqne
  have hstep2 : qLt (qMul e q) (qMul B1 delta) :=
    (bt2_qLt_congr_right hcancel).mp hstep1
  exact (bt2_qLt_congr_left (bt2_qMul_comm e q)).mp hstep2

/-! ## Strict monotonicity of addition and negation -/

/-- Adding a fixed rational cut on the right preserves the strict order. -/
theorem cLt_cAdd_right {A B C : Cut} (hA : IsCut A) (hB : IsCut B) (hC : IsReal C)
    (h : cLt A B) : cLt (cAdd A C) (cAdd B C) := by
  obtain ⟨q, hqB, hqA⟩ := h
  have hqAup : upper A q := qco_upper_of_not_mem hA hqA
  obtain ⟨s, hsB, hqs⟩ := hB.2.2.2.2 q hqB
  let e : RatV3 := qSub s q
  have he : qLt qZero e := bt2_qSub_pos hqs
  obtain ⟨c, U, hcC, hUC, hUc⟩ := bt2n_upper_close C hC e he
  refine ⟨qAdd q U, ?_, ?_⟩
  · refine ⟨s, c, hsB, hcC, ?_⟩
    exact qco_qLt_add_of_sub_lt q s U c hUc
  · intro ht
    rcases ht with ⟨a, d, haA, hdC, hlt⟩
    have haq : qLt a q := hqAup a haA
    have hdU : qLt d U := hUC d hdC
    have hlt' : qLt (qAdd a d) (qAdd q U) := bt2_qAdd_lt_add haq hdU
    exact bt2_qLt_irrefl (qAdd q U) (bt2_qLt_trans hlt hlt')

/-- Negation reverses the strict order. -/
theorem cLt_cNeg {A B : Cut} (hA : IsCut A) (hB : IsCut B) (h : cLt A B) :
    cLt (cNeg B) (cNeg A) := by
  obtain ⟨q, hqB, hqA⟩ := h
  have hqAup : upper A q := qco_upper_of_not_mem hA hqA
  obtain ⟨s, hsB, hqs⟩ := hB.2.2.2.2 q hqB
  refine ⟨qNeg s, ?_, ?_⟩
  · exact ⟨q, hqAup, bt2_qNeg_lt_neg hqs⟩
  · intro ht
    rcases ht with ⟨r, hrB, hlt⟩
    have hsr : qLt s r := hrB s hsB
    have hneg : qLt (qNeg r) (qNeg s) := bt2_qNeg_lt_neg hsr
    exact bt2_qLt_irrefl (qNeg s) (bt2_qLt_trans hlt hneg)

/-! ## Locatedness of addition and negation -/

/-- The sum of two located cuts is located. -/
theorem IsReal_cAdd {A B : Cut} (hA : IsReal A) (hB : IsReal B) :
    IsReal (cAdd A B) := by
  refine ⟨T_BT_2_2_cAdd_isCut A B hA.1 hB.1, ?_⟩
  refine btl9_near_located (cAdd A B) ?_
  intro eps heps
  have hhalf : qLt qZero (qMul qHalf eps) := (bt2_qLt_zero_half eps).mpr heps
  obtain ⟨x1, r1, hx1, hr1, hg1⟩ := bt2n_upper_close A hA (qMul qHalf eps) hhalf
  obtain ⟨x2, r2, hx2, hr2, hg2⟩ := bt2n_upper_close B hB (qMul qHalf eps) hhalf
  have hdownA : downward A := hA.1.2.2.2.1
  have hdownB : downward B := hB.1.2.2.2.1
  have hx1_le : cLe (ofRat x1) A := fun q hq => hdownA x1 q hx1 hq
  have hr1_le : cLe A (ofRat r1) := fun q hq => hr1 q hq
  have hx2_le : cLe (ofRat x2) B := fun q hq => hdownB x2 q hx2 hq
  have hr2_le : cLe B (ofRat r2) := fun q hq => hr2 q hq
  have hbr := cAdd_bracket hx1_le hr1_le hx2_le hr2_le
  let L : RatV3 := qAdd x1 x2
  let U : RatV3 := qAdd r1 r2
  have hsum_gap : qLt (qAdd (qSub r1 x1) (qSub r2 x2))
      (qAdd (qMul qHalf eps) (qMul qHalf eps)) := bt2_qAdd_lt_add hg1 hg2
  have hL_eq : qEq (qSub U L) (qAdd (qSub r1 x1) (qSub r2 x2)) :=
    bt2n_qSub_add_sub r1 r2 x1 x2
  have hgap_tot : qLt (qSub U L) eps := by
    have h1 : qLt (qSub U L) (qAdd (qMul qHalf eps) (qMul qHalf eps)) :=
      (bt2_qLt_congr_left hL_eq).mpr hsum_gap
    exact (bt2_qLt_congr_right (bt2_qAdd_half_sum eps)).mp h1
  have hLU : qLt L U := bt2_qAdd_lt_add (hr1 x1 hx1) (hr2 x2 hx2)
  let z : RatV3 := bt2n_qMid L U
  have hLz : qLt L z := bt2n_qMid_lt_left L U hLU
  have hzU : qLt z U := bt2n_qMid_lt_right L U hLU
  have hUL : qLt U (qAdd L eps) := bt2m_lt_of_sub hgap_tot
  have hlow : qLt (qSub z eps) L := by
    have ha : qLt z (qAdd L eps) := bt2_qLt_trans hzU hUL
    have hb : qLt z (qAdd eps L) :=
      (bt2_qLt_congr_right (bt2_qAdd_comm L eps)).mp ha
    exact (bt2_qLt_sub_iff (q := z) (u := eps) (y := L)).mpr hb
  have hhigh : qLt U (qAdd z eps) := by
    have hstep : qLt (qAdd L eps) (qAdd z eps) := bt2_qLt_add_right (c := eps) hLz
    exact bt2_qLt_trans hUL hstep
  refine ⟨z, ?_, ?_⟩
  · exact T_BT_2_2_cLe_trans _ _ _
      (T_BT_2_2_ofRat_le _ _ (bt2_qLe_of_lt hlow)) hbr.1
  · exact T_BT_2_2_cLe_trans _ _ _ hbr.2
      (T_BT_2_2_ofRat_le _ _ (bt2_qLe_of_lt hhigh))

/-- The negation of a located cut is located. -/
theorem IsReal_cNeg {A : Cut} (hA : IsReal A) : IsReal (cNeg A) := by
  refine ⟨T_BT_2_2_cNeg_isCut A hA.1, ?_⟩
  refine btl9_near_located (cNeg A) ?_
  intro eps heps
  obtain ⟨x, r, hx, hr, hgap⟩ := bt2n_upper_close A hA eps heps
  have hcutA : IsCut A := hA.1
  have hdown : downward A := hcutA.2.2.2.1
  have hx_le : cLe (ofRat x) A := fun q hq => hdown x q hx hq
  have hr_le : cLe A (ofRat r) := fun q hq => hr q hq
  have hbr := cNeg_bracket hx_le hr_le
  have hxr : qLt x r := hr x hx
  have hneg_lt : qLt (qNeg r) (qNeg x) := bt2_qNeg_lt_neg hxr
  let z : RatV3 := bt2n_qMid (qNeg r) (qNeg x)
  have hza : qLt (qNeg r) z := bt2n_qMid_lt_left (qNeg r) (qNeg x) hneg_lt
  have hzb : qLt z (qNeg x) := bt2n_qMid_lt_right (qNeg r) (qNeg x) hneg_lt
  have hbridge : qLt (qNeg x) (qAdd (qNeg r) eps) := qco_qNeg_lt_add hgap
  refine ⟨z, ?_, ?_⟩
  · have hz_lt : qLt z (qAdd (qNeg r) eps) := bt2_qLt_trans hzb hbridge
    have hz_lt2 : qLt z (qAdd eps (qNeg r)) :=
      (bt2_qLt_congr_right (bt2_qAdd_comm (qNeg r) eps)).mp hz_lt
    have hlow : qLt (qSub z eps) (qNeg r) :=
      (bt2_qLt_sub_iff (q := z) (u := eps) (y := qNeg r)).mpr hz_lt2
    exact T_BT_2_2_cLe_trans _ _ _
      (T_BT_2_2_ofRat_le _ _ (bt2_qLe_of_lt hlow)) hbr.1
  · have hstep : qLt (qAdd (qNeg r) eps) (qAdd z eps) :=
      bt2_qLt_add_right (c := eps) hza
    have hhigh : qLt (qNeg x) (qAdd z eps) :=
      bt2_qLt_trans hbridge hstep
    exact T_BT_2_2_cLe_trans _ _ _ hbr.2
      (T_BT_2_2_ofRat_le _ _ (bt2_qLe_of_lt hhigh))

/-- A difference of cuts is positive when the first is strictly below the second. -/
theorem cLt_sub_of_lt {A B : Cut} (hA : IsReal A) (hB : IsCut B) (h : cLt A B) :
    cLt zero (cSub B A) := by
  have hC : IsReal (cNeg A) := IsReal_cNeg hA
  have h1 : cLt (cAdd A (cNeg A)) (cAdd B (cNeg A)) :=
    cLt_cAdd_right hA.1 hB hC h
  exact QB1.qb1_cLt_congr_left (T_BT_2_2_cAdd_neg A hA) h1

/-! ## Cancellation of addition and negation -/

/-- Addition on the right is cancellative on located cuts. -/
theorem cAdd_cancel_right {A B C : Cut} (hA : IsReal A) (hB : IsReal B) (hC : IsReal C)
    (h : cEq (cAdd A C) (cAdd B C)) : cEq A B := by
  have hnegC : cEq zero (cAdd C (cNeg C)) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_neg C hC)
  have hA0 : cEq A (cAdd A zero) :=
    bt2n_cEq_symm (cAdd A zero) A (T_BT_2_2_cAdd_zero A hA.1)
  have hA1 : cEq (cAdd A zero) (cAdd A (cAdd C (cNeg C))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) hnegC
  have hA2 : cEq (cAdd A (cAdd C (cNeg C))) (cAdd (cAdd A C) (cNeg C)) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc A C (cNeg C))
  have hAeq : cEq A (cAdd (cAdd A C) (cNeg C)) :=
    bt2_cEq_trans _ _ _ hA0 (bt2_cEq_trans _ _ _ hA1 hA2)
  have hB0 : cEq B (cAdd B zero) :=
    bt2n_cEq_symm (cAdd B zero) B (T_BT_2_2_cAdd_zero B hB.1)
  have hB1 : cEq (cAdd B zero) (cAdd B (cAdd C (cNeg C))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl B) hnegC
  have hB2 : cEq (cAdd B (cAdd C (cNeg C))) (cAdd (cAdd B C) (cNeg C)) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc B C (cNeg C))
  have hBeq : cEq B (cAdd (cAdd B C) (cNeg C)) :=
    bt2_cEq_trans _ _ _ hB0 (bt2_cEq_trans _ _ _ hB1 hB2)
  have hmid : cEq (cAdd (cAdd A C) (cNeg C)) (cAdd (cAdd B C) (cNeg C)) :=
    bt2_cAdd_congr_cEq h (bt2_cEq_refl (cNeg C))
  exact bt2_cEq_trans _ _ _ hAeq
    (bt2_cEq_trans _ _ _ hmid (bt2n_cEq_symm _ _ hBeq))

/-- Negation is injective on located cuts. -/
theorem cNeg_inj {A B : Cut} (hA : IsReal A) (hB : IsReal B)
    (h : cEq (cNeg A) (cNeg B)) : cEq A B := by
  have h1 : cEq (cNeg (cNeg A)) (cNeg (cNeg B)) := bt2n_cNeg_congr _ _ h
  have hA' : cEq (cNeg (cNeg A)) A := bt2n_cNeg_cNeg A hA
  have hB' : cEq (cNeg (cNeg B)) B := bt2n_cNeg_cNeg B hB
  exact bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hA')
    (bt2_cEq_trans _ _ _ h1 hB')

/-- Cancellation of a positive rational scale on located cuts. -/
theorem cMul_ofRat_cancel {r : RatV3} (hr : qLt qZero r) {A B : Cut}
    (hA : IsReal A) (hB : IsReal B)
    (h : cEq (cMul (ofRat r) A) (cMul (ofRat r) B)) : cEq A B := by
  have hne : r.num ≠ 0 := bt2m_qNe_of_pos hr
  exact QB2.seal_ofRat_scale_cancel (r := r) hne hA hB h

/-- The product of located cuts is located (re-exported from QB.2). -/
theorem cut_cMul_isReal (a b : Cut) (ha : IsReal a) (hb : IsReal b) :
    IsReal (cMul a b) :=
  QB2.seal_cMul_isReal a b ha hb

/-! ## Strict monotonicity of non-negative multiplication -/

/-- The positive part of a non-negative cut is the cut itself. -/
theorem qco_cPosPart_of_nonneg (a : Cut) (ha : IsCut a) (h0 : cLe zero a) :
    cEq (cPosPart a) a := by
  intro q
  constructor
  · intro hq
    rcases hq with ⟨x, hx, hx0, hqx⟩ | hqneg
    · exact ha.2.2.2.1 x q hx hqx
    · exact h0 q hqneg
  · intro hq
    rcases bt2n_qLt_trichotomy q qZero with hqneg | hqeq | hqpos
    · exact Or.inr hqneg
    · obtain ⟨x, hx, hqx⟩ := ha.2.2.2.2 q hq
      exact Or.inl ⟨x, hx, (bt2_qLt_congr_left hqeq).mp hqx, hqx⟩
    · obtain ⟨x, hx, hqx⟩ := ha.2.2.2.2 q hq
      exact Or.inl ⟨x, hx, bt2_qLt_trans hqpos hqx, hqx⟩

/-- For a non-negative cut, the positive part of its negation is the zero cut. -/
theorem qco_cPosPart_cNeg_of_nonneg {a : Cut} (h0 : cLe zero a) :
    cEq (cPosPart (cNeg a)) zero := by
  have hnegle : cLe (cNeg a) zero := by
    intro x hx
    rcases hx with ⟨U, hUa, hxU⟩
    have hUnn : qLe qZero U := by
      refine bt2_qLe_of_not_lt (a := U) (b := qZero) ?_
      intro hUneg
      have hUaU : a.L U := h0 U hUneg
      exact bt2_qLt_irrefl U (hUa U hUaU)
    have hnegUnn : qLe (qNeg U) qZero := by
      have hle1 : qLe (qNeg U) (qNeg qZero) := bt2_qLe_neg hUnn
      exact bt2m_qLe_congr (bt2_qEq_refl (qNeg U)) bt2n_qNeg_qZero hle1
    exact bt2_qLt_of_lt_le hxU hnegUnn
  intro r
  constructor
  · intro hr
    rcases hr with ⟨x, hx, hx0, hrx⟩ | hrneg
    · exact bt2_qLt_trans hrx (hnegle x hx)
    · exact hrneg
  · intro hrneg
    exact Or.inr hrneg

/-- For non-negative, located cuts the four-quadrant product agrees with the
non-negative product. -/
theorem qco_cMul_eq_cMulNonneg {a b : Cut} (ha : IsReal a) (hb : IsReal b)
    (ha0 : cLe zero a) (hb0 : cLe zero b) :
    cEq (cMul a b) (cMulNonneg a b) := by
  have hpa : cEq (cPosPart a) a := qco_cPosPart_of_nonneg a ha.1 ha0
  have hpb : cEq (cPosPart b) b := qco_cPosPart_of_nonneg b hb.1 hb0
  have hna : cEq (cPosPart (cNeg a)) zero := qco_cPosPart_cNeg_of_nonneg ha0
  have hnb : cEq (cPosPart (cNeg b)) zero := qco_cPosPart_cNeg_of_nonneg hb0
  have h1 : cEq (cMulNonneg (cPosPart a) (cPosPart b)) (cMulNonneg a b) :=
    bt2n_cMulNonneg_congr _ _ _ _ hpa hpb
  have h2 : cEq (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (cNeg (cMulNonneg a zero)) :=
    bt2n_cNeg_congr _ _ (bt2n_cMulNonneg_congr _ _ _ _ hpa hnb)
  have h3 : cEq (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
      (cNeg (cMulNonneg zero b)) :=
    bt2n_cNeg_congr _ _ (bt2n_cMulNonneg_congr _ _ _ _ hna hpb)
  have h4 : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))
      (cMulNonneg zero zero) :=
    bt2n_cMulNonneg_congr _ _ _ _ hna hnb
  have hT : cEq (cMul a b)
      (cAdd (cMulNonneg a b)
        (cAdd (cNeg (cMulNonneg a zero))
          (cAdd (cNeg (cMulNonneg zero b)) (cMulNonneg zero zero)))) :=
    bt2_cAdd_congr_cEq h1
      (bt2_cAdd_congr_cEq h2 (bt2_cAdd_congr_cEq h3 h4))
  have hm2 : cEq (cMulNonneg a zero) zero := bt2n_cMulNonneg_zero_right a
  have hm3 : cEq (cMulNonneg zero b) zero := bt2n_cMulNonneg_zero_left b
  have hm4 : cEq (cMulNonneg zero zero) zero := bt2n_cMulNonneg_zero_left zero
  have hz2 : cEq (cNeg (cMulNonneg a zero)) zero :=
    bt2_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hm2) bt2n_cNeg_zero
  have hz3 : cEq (cNeg (cMulNonneg zero b)) zero :=
    bt2_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hm3) bt2n_cNeg_zero
  have hz34 : cEq (cAdd (cNeg (cMulNonneg zero b)) (cMulNonneg zero zero)) zero := by
    have hc : cEq (cAdd (cNeg (cMulNonneg zero b)) (cMulNonneg zero zero))
        (cAdd zero zero) := bt2_cAdd_congr_cEq hz3 hm4
    have hz : cEq (cAdd zero zero) zero :=
      T_BT_2_2_cAdd_zero zero (T_BT_2_2_ofRat_isCut qZero)
    exact bt2_cEq_trans _ _ _ hc hz
  have hz234 : cEq (cAdd (cNeg (cMulNonneg a zero))
      (cAdd (cNeg (cMulNonneg zero b)) (cMulNonneg zero zero))) zero := by
    have hc : cEq (cAdd (cNeg (cMulNonneg a zero))
        (cAdd (cNeg (cMulNonneg zero b)) (cMulNonneg zero zero)))
        (cAdd zero zero) := bt2_cAdd_congr_cEq hz2 hz34
    have hz : cEq (cAdd zero zero) zero :=
      T_BT_2_2_cAdd_zero zero (T_BT_2_2_ofRat_isCut qZero)
    exact bt2_cEq_trans _ _ _ hc hz
  have hsum : cEq (cAdd (cMulNonneg a b)
      (cAdd (cNeg (cMulNonneg a zero))
        (cAdd (cNeg (cMulNonneg zero b)) (cMulNonneg zero zero))))
      (cAdd (cMulNonneg a b) zero) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl (cMulNonneg a b)) hz234
  have hzero : cEq (cAdd (cMulNonneg a b) zero) (cMulNonneg a b) :=
    bt2n_cAdd_zero_right (cMulNonneg a b) (bt2n_downward_cMulNonneg a b)
      (bt2_cMulNonneg_no_max a b)
  exact bt2_cEq_trans _ _ _ hT (bt2_cEq_trans _ _ _ hsum hzero)

/-- Multiplication by a positive cut is strictly increasing on non-negative cuts. -/
theorem cLt_cMulNonneg_right_pos {A B C : Cut} (hA : IsCut A) (hB : IsCut B)
    (hC : IsReal C) (hA0 : cLe zero A) (hB0 : cLe zero B) (hCpos : cLt zero C)
    (h : cLt A B) :
    cLt (cMulNonneg A C) (cMulNonneg B C) := by
  obtain ⟨q0, hq0B, hnq0A⟩ := h
  have hq0Aup : upper A q0 := qco_upper_of_not_mem hA hnq0A
  have hq0nn : qLe qZero q0 :=
    bt2_qLe_of_not_lt (a := q0) (b := qZero) (fun hlt => hnq0A (hA0 q0 hlt))
  obtain ⟨q, hqB, hqA, hqpos⟩ : ∃ q, B.L q ∧ ¬ A.L q ∧ qLt qZero q := by
    rcases bt2n_qLt_trichotomy qZero q0 with hpos | heq | hneg
    · exact ⟨q0, hq0B, hnq0A, hpos⟩
    · obtain ⟨s, hsB, hq0s⟩ := hB.2.2.2.2 q0 hq0B
      refine ⟨s, hsB, ?_, ?_⟩
      · intro hsA
        exact bt2n_qLt_asymm q0 s hq0s (hq0Aup s hsA)
      · exact (bt2_qLt_congr_left heq).mpr hq0s
    · exact absurd hneg (bt2m_not_qLt_of_qLe hq0nn)
  have hqAup : upper A q := qco_upper_of_not_mem hA hqA
  obtain ⟨b, hbB, hqb⟩ := hB.2.2.2.2 q hqB
  let delta : RatV3 := qSub b q
  have hdelta : qLt qZero delta := bt2_qSub_pos hqb
  obtain ⟨c00, hc00C, hc00not0⟩ := hCpos
  have hc00not0' : ¬ qLt c00 qZero := hc00not0
  have hc00nn : qLe qZero c00 :=
    bt2_qLe_of_not_lt (a := c00) (b := qZero) hc00not0'
  obtain ⟨c0, hc0C, hc00c0⟩ := hC.1.2.2.2.2 c00 hc00C
  have hc0pos : qLt qZero c0 := qLt_of_qLe_of_qLt qZero c00 c0 hc00nn hc00c0
  obtain ⟨e, hepos, heB1, hqe_lt⟩ := qco_eps_mul_bound hqpos hdelta hc0pos
  obtain ⟨c, U, hcC, hUC, hUc⟩ := bt2n_upper_close C hC e hepos
  have hc0U : qLt c0 U := hUC c0 hc0C
  have hU_lt_ce : qLt U (qAdd c e) := bt2m_lt_of_sub hUc
  have hc0_lt_ce : qLt c0 (qAdd c e) := bt2_qLt_trans hc0U hU_lt_ce
  have hc0_lt_ec : qLt c0 (qAdd e c) :=
    (bt2_qLt_congr_right (bt2_qAdd_comm c e)).mp hc0_lt_ce
  have hsub_lt_c : qLt (qSub c0 e) c :=
    (bt2_qLt_sub_iff (q := c0) (u := e) (y := c)).mpr hc0_lt_ec
  have hB1_lt_sub : qLt (qMul qHalf c0) (qSub c0 e) := by
    have hstep : qLt (qAdd e (qMul qHalf c0))
        (qAdd (qMul qHalf c0) (qMul qHalf c0)) :=
      bt2_qLt_add_right (c := qMul qHalf c0) heB1
    have hhalf : qEq (qAdd (qMul qHalf c0) (qMul qHalf c0)) c0 :=
      bt2_qAdd_half_sum c0
    have hstep2 : qLt (qAdd e (qMul qHalf c0)) c0 :=
      (bt2_qLt_congr_right hhalf).mp hstep
    have hcomm : qEq (qAdd e (qMul qHalf c0)) (qAdd (qMul qHalf c0) e) :=
      bt2_qAdd_comm e (qMul qHalf c0)
    have hsum_lt : qLt (qAdd (qMul qHalf c0) e) c0 :=
      (bt2_qLt_congr_left hcomm).mp hstep2
    exact (bt2_qLt_sub_right_iff (a := qMul qHalf c0) (b := c0) (c := e)).mpr hsum_lt
  have hB1_lt_c : qLt (qMul qHalf c0) c := bt2_qLt_trans hB1_lt_sub hsub_lt_c
  have hcpos_actual : qLt qZero c :=
    bt2_qLt_trans ((bt2_qLt_zero_half c0).mpr hc0pos) hB1_lt_c
  have hUpos : qLt qZero U := bt2_qLt_trans hc0pos hc0U
  have hqU_lt : qLt (qMul q U) (qMul q (qAdd c e)) := by
    have h1 : qLt (qMul U q) (qMul (qAdd c e) q) :=
      bt2_qMul_lt_mul_right_pos hU_lt_ce hqpos
    have h2 : qLt (qMul U q) (qMul q (qAdd c e)) :=
      (bt2_qLt_congr_right (bt2_qMul_comm (qAdd c e) q)).mp h1
    exact (bt2_qLt_congr_left (bt2_qMul_comm U q)).mp h2
  have hdist : qEq (qMul q (qAdd c e)) (qAdd (qMul q c) (qMul q e)) :=
    bt2_qMul_distrib q c e
  have hqU_lt2 : qLt (qMul q U) (qAdd (qMul q c) (qMul q e)) :=
    (bt2_qLt_congr_right hdist).mp hqU_lt
  have hB1d_lt_cd : qLt (qMul (qMul qHalf c0) delta) (qMul c delta) :=
    bt2_qMul_lt_mul_right_pos hB1_lt_c hdelta
  have hqe_lt_cd : qLt (qMul q e) (qMul c delta) :=
    bt2_qLt_trans hqe_lt hB1d_lt_cd
  have hadd : qLt (qAdd (qMul q c) (qMul q e))
      (qAdd (qMul q c) (qMul c delta)) :=
    bt2_qLt_add_left (c := qMul q c) hqe_lt_cd
  have h3 : qLt (qMul q U) (qAdd (qMul q c) (qMul c delta)) :=
    bt2_qLt_trans hqU_lt2 hadd
  have hq_delta : qEq (qAdd q delta) b := bt2n_qAdd_qSub_cancel_left b q
  have hR : qEq (qAdd (qMul q c) (qMul c delta)) (qMul b c) := by
    have hR1 : qEq (qAdd (qMul q c) (qMul c delta))
        (qAdd (qMul c q) (qMul c delta)) :=
      bt2_qAdd_congr_left (bt2_qMul_comm q c)
    have hR2 : qEq (qAdd (qMul c q) (qMul c delta))
        (qMul c (qAdd q delta)) :=
      bt2_qEq_symm (bt2_qMul_distrib c q delta)
    have hR3 : qEq (qMul c (qAdd q delta)) (qMul c b) :=
      bt2_qMul_congr_right hq_delta
    have hR4 : qEq (qMul c b) (qMul b c) := bt2_qMul_comm c b
    exact bt2_qEq_trans hR1 (bt2_qEq_trans hR2 (bt2_qEq_trans hR3 hR4))
  have hqU_lt_bc : qLt (qMul q U) (qMul b c) :=
    (bt2_qLt_congr_right hR).mp h3
  have htpos : qLt qZero (qMul q U) := bt2n_qMul_pos q U hqpos hUpos
  refine ⟨qMul q U, ?_, ?_⟩
  · exact Or.inr ⟨b, c, hbB, hcC, bt2_qLt_trans hqpos hqb, hcpos_actual, hqU_lt_bc⟩
  · intro ht
    rcases ht with htneg | ⟨a, d, haA, hdC, hapos, hdpos, hlt⟩
    · exact bt2m_not_qLt_of_qLe (bt2_qLe_of_lt htpos) htneg
    · have haq : qLt a q := hqAup a haA
      have hdU : qLt d U := hUC d hdC
      have h1 : qLt (qMul a d) (qMul q d) := bt2_qMul_lt_mul_right_pos haq hdpos
      have h2 : qLt (qMul q d) (qMul q U) := bt2_qMul_lt_mul_left_pos hdU hqpos
      have h3 : qLt (qMul a d) (qMul q U) := bt2_qLt_trans h1 h2
      exact bt2_qLt_irrefl (qMul q U) (bt2_qLt_trans hlt h3)

/-- If a cut is strictly above zero then it contains the whole zero cut. -/
theorem qco_cLe_zero_of_cLt {C : Cut} (hC : IsCut C) (h : cLt zero C) :
    cLe zero C := by
  obtain ⟨q, hqC, hqnot0⟩ := h
  have hqnn : qLe qZero q := bt2_qLe_of_not_lt (a := q) (b := qZero) hqnot0
  intro r hr
  have hrq : qLt r q := bt2_qLt_of_lt_le hr hqnn
  exact hC.2.2.2.1 q r hqC hrq

/-- Multiplication by a positive cut is strictly increasing on non-negative,
located cuts (the `cMul` form). -/
theorem cLt_cMul_right_pos {A B C : Cut} (hA : IsReal A) (hB : IsReal B)
    (hC : IsReal C) (hA0 : cLe zero A) (hB0 : cLe zero B) (hCpos : cLt zero C)
    (h : cLt A B) :
    cLt (cMul A C) (cMul B C) := by
  have hC0 : cLe zero C := qco_cLe_zero_of_cLt hC.1 hCpos
  have hAC : cEq (cMul A C) (cMulNonneg A C) :=
    qco_cMul_eq_cMulNonneg hA hC hA0 hC0
  have hBC : cEq (cMul B C) (cMulNonneg B C) :=
    qco_cMul_eq_cMulNonneg hB hC hB0 hC0
  have hbase : cLt (cMulNonneg A C) (cMulNonneg B C) :=
    cLt_cMulNonneg_right_pos hA.1 hB.1 hC hA0 hB0 hCpos h
  have h1 : cLt (cMul A C) (cMulNonneg B C) :=
    QB1.qb1_cLt_congr_left (bt2n_cEq_symm _ _ hAC) hbase
  exact QB1.qb1_cLt_congr_right (bt2n_cEq_symm _ _ hBC) h1

/-! ## Positive-cut cancellation -/

/-- One inclusion direction for positive-cut cancellation. -/
theorem qco_cLe_of_cMul_eq_of_nonneg {A B C : Cut} (hA : IsReal A) (hB : IsReal B)
    (hC : IsReal C) (hA0 : cLe zero A) (hB0 : cLe zero B) (hCpos : cLt zero C)
    (h : cEq (cMul A C) (cMul B C)) : cLe A B := by
  have hC0 : cLe zero C := qco_cLe_zero_of_cLt hC.1 hCpos
  have hACeq : cEq (cMul A C) (cMulNonneg A C) :=
    qco_cMul_eq_cMulNonneg hA hC hA0 hC0
  have hBCeq : cEq (cMul B C) (cMulNonneg B C) :=
    qco_cMul_eq_cMulNonneg hB hC hB0 hC0
  have hdownA : downward A := hA.1.2.2.2.1
  have hnoA : no_max A := hA.1.2.2.2.2
  have hdownB : downward B := hB.1.2.2.2.1
  have hnoB : no_max B := hB.1.2.2.2.2
  obtain ⟨c00, hc00C, hc00not0⟩ := hCpos
  have hc00not0' : ¬ qLt c00 qZero := hc00not0
  have hc00nn : qLe qZero c00 :=
    bt2_qLe_of_not_lt (a := c00) (b := qZero) hc00not0'
  obtain ⟨c0, hc0C, hc00c0⟩ := hC.1.2.2.2.2 c00 hc00C
  have hc0pos : qLt qZero c0 := qLt_of_qLe_of_qLt qZero c00 c0 hc00nn hc00c0
  have hpos_mem : ∀ q, A.L q → qLt qZero q → B.L q := by
    intro q hqA hqpos
    obtain ⟨s, hsA, hqs⟩ := hnoA q hqA
    let delta : RatV3 := qSub s q
    have hdelta : qLt qZero delta := bt2_qSub_pos hqs
    have hs0 : qLt qZero s := bt2_qLt_trans hqpos hqs
    obtain ⟨e, hepos, heB1, hqe_lt⟩ := qco_eps_mul_bound hqpos hdelta hc0pos
    obtain ⟨c, U, hcC, hUC, hUc⟩ := bt2n_upper_close C hC e hepos
    have hc0U : qLt c0 U := hUC c0 hc0C
    have hU_lt_ce : qLt U (qAdd c e) := bt2m_lt_of_sub hUc
    have hc0_lt_ce : qLt c0 (qAdd c e) := bt2_qLt_trans hc0U hU_lt_ce
    have hc0_lt_ec : qLt c0 (qAdd e c) :=
      (bt2_qLt_congr_right (bt2_qAdd_comm c e)).mp hc0_lt_ce
    have hsub_lt_c : qLt (qSub c0 e) c :=
      (bt2_qLt_sub_iff (q := c0) (u := e) (y := c)).mpr hc0_lt_ec
    have hB1_lt_sub : qLt (qMul qHalf c0) (qSub c0 e) := by
      have hstep : qLt (qAdd e (qMul qHalf c0))
          (qAdd (qMul qHalf c0) (qMul qHalf c0)) :=
        bt2_qLt_add_right (c := qMul qHalf c0) heB1
      have hhalf : qEq (qAdd (qMul qHalf c0) (qMul qHalf c0)) c0 :=
        bt2_qAdd_half_sum c0
      have hstep2 : qLt (qAdd e (qMul qHalf c0)) c0 :=
        (bt2_qLt_congr_right hhalf).mp hstep
      have hcomm : qEq (qAdd e (qMul qHalf c0)) (qAdd (qMul qHalf c0) e) :=
        bt2_qAdd_comm e (qMul qHalf c0)
      have hsum_lt : qLt (qAdd (qMul qHalf c0) e) c0 :=
        (bt2_qLt_congr_left hcomm).mp hstep2
      exact (bt2_qLt_sub_right_iff (a := qMul qHalf c0) (b := c0) (c := e)).mpr hsum_lt
    have hB1_lt_c : qLt (qMul qHalf c0) c := bt2_qLt_trans hB1_lt_sub hsub_lt_c
    have hcpos : qLt qZero c :=
      bt2_qLt_trans ((bt2_qLt_zero_half c0).mpr hc0pos) hB1_lt_c
    have hUpos : qLt qZero U := bt2_qLt_trans hc0pos hc0U
    have hqU_lt : qLt (qMul q U) (qMul q (qAdd c e)) := by
      have h1 : qLt (qMul U q) (qMul (qAdd c e) q) :=
        bt2_qMul_lt_mul_right_pos hU_lt_ce hqpos
      have h2 : qLt (qMul U q) (qMul q (qAdd c e)) :=
        (bt2_qLt_congr_right (bt2_qMul_comm (qAdd c e) q)).mp h1
      exact (bt2_qLt_congr_left (bt2_qMul_comm U q)).mp h2
    have hdist : qEq (qMul q (qAdd c e)) (qAdd (qMul q c) (qMul q e)) :=
      bt2_qMul_distrib q c e
    have hqU_lt2 : qLt (qMul q U) (qAdd (qMul q c) (qMul q e)) :=
      (bt2_qLt_congr_right hdist).mp hqU_lt
    have hB1d_lt_cd : qLt (qMul (qMul qHalf c0) delta) (qMul c delta) :=
      bt2_qMul_lt_mul_right_pos hB1_lt_c hdelta
    have hqe_lt_cd : qLt (qMul q e) (qMul c delta) :=
      bt2_qLt_trans hqe_lt hB1d_lt_cd
    have hadd : qLt (qAdd (qMul q c) (qMul q e))
        (qAdd (qMul q c) (qMul c delta)) :=
      bt2_qLt_add_left (c := qMul q c) hqe_lt_cd
    have h3 : qLt (qMul q U) (qAdd (qMul q c) (qMul c delta)) :=
      bt2_qLt_trans hqU_lt2 hadd
    have hq_delta : qEq (qAdd q delta) s := bt2n_qAdd_qSub_cancel_left s q
    have hR : qEq (qAdd (qMul q c) (qMul c delta)) (qMul s c) := by
      have hR1 : qEq (qAdd (qMul q c) (qMul c delta))
          (qAdd (qMul c q) (qMul c delta)) :=
        bt2_qAdd_congr_left (bt2_qMul_comm q c)
      have hR2 : qEq (qAdd (qMul c q) (qMul c delta))
          (qMul c (qAdd q delta)) :=
        bt2_qEq_symm (bt2_qMul_distrib c q delta)
      have hR3 : qEq (qMul c (qAdd q delta)) (qMul c s) :=
        bt2_qMul_congr_right hq_delta
      have hR4 : qEq (qMul c s) (qMul s c) := bt2_qMul_comm c s
      exact bt2_qEq_trans hR1 (bt2_qEq_trans hR2 (bt2_qEq_trans hR3 hR4))
    have hqU_lt_sc : qLt (qMul q U) (qMul s c) :=
      (bt2_qLt_congr_right hR).mp h3
    have hmemA_nonneg : (cMulNonneg A C).L (qMul q U) :=
      Or.inr ⟨s, c, hsA, hcC, hs0, hcpos, hqU_lt_sc⟩
    have hmemAC : (cMul A C).L (qMul q U) :=
      (hACeq (qMul q U)).mpr hmemA_nonneg
    have hmemBC : (cMul B C).L (qMul q U) :=
      (h (qMul q U)).mp hmemAC
    have hmemB_nonneg : (cMulNonneg B C).L (qMul q U) :=
      (hBCeq (qMul q U)).mp hmemBC
    have htpos : qLt qZero (qMul q U) := bt2n_qMul_pos q U hqpos hUpos
    rcases hmemB_nonneg with htneg | ⟨b, d, hbB, hdC, hbpos, hdpos, hlt⟩
    · exact absurd htneg (bt2m_not_qLt_of_qLe (bt2_qLe_of_lt htpos))
    · have hdU : qLt d U := hUC d hdC
      have hbd_lt_bU : qLt (qMul b d) (qMul b U) :=
        bt2_qMul_lt_mul_left_pos hdU hbpos
      have ht_lt_bU : qLt (qMul q U) (qMul b U) :=
        bt2_qLt_trans hlt hbd_lt_bU
      have hqb : qLt q b := bt2m_qLt_of_mul_right ht_lt_bU hUpos
      exact hdownB b q hbB hqb
  intro q hqA
  rcases bt2n_qLt_trichotomy q qZero with hqneg | hqeq | hqpos
  · exact hB0 q hqneg
  · obtain ⟨s, hsA, hqs⟩ := hnoA q hqA
    have hs0 : qLt qZero s := (bt2_qLt_congr_left hqeq).mp hqs
    have hsB : B.L s := hpos_mem s hsA hs0
    exact hdownB s q hsB hqs
  · exact hpos_mem q hqA hqpos

/-- Positive-cut cancellation: for non-negative, located cuts `A`, `B` and a
positive located cut `C`, equality of the products with `C` forces equality
of `A` and `B`. -/
theorem cMul_cancel_right_pos_of_nonneg {A B C : Cut} (hA : IsReal A) (hB : IsReal B)
    (hC : IsReal C) (hA0 : cLe zero A) (hB0 : cLe zero B) (hCpos : cLt zero C)
    (h : cEq (cMul A C) (cMul B C)) : cEq A B := by
  have hAB : cLe A B :=
    qco_cLe_of_cMul_eq_of_nonneg hA hB hC hA0 hB0 hCpos h
  have hBA : cLe B A :=
    qco_cLe_of_cMul_eq_of_nonneg hB hA hC hB0 hA0 hCpos (bt2n_cEq_symm _ _ h)
  intro q
  constructor
  · exact hAB q
  · exact hBA q

end QB1CutOrder

end Qubiticks
