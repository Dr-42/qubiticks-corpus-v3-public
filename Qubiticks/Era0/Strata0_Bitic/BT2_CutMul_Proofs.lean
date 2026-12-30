import Qubiticks.Era0.Strata0_Bitic.BT2_Cut_Proofs

/-!
Era 0 • Strata 0 (Bitic) — T.BT.2 — PROOFS, module 3 of 4: the product of cuts.

Pure move split of BT2_Continuum_Proofs.lean: no proof, statement, name or tactic was
changed.  This module holds the cMul helpers (positive parts, the one-quadrant product and
its boundedness/no-greatest-element facts) and the cMul theorems proved today: respects,
downward, bounded, no_max, isCut, comm and zero.

Axiom ceiling for this tier: {propext, Quot.sound}.
-/

namespace Qubiticks


theorem bt2_cAdd_threshold (p q : RatV3) (h : qEq p q) (U V : Cut) :
    (cAdd U V).L p ↔ (cAdd U V).L q := by
  constructor
  · rintro ⟨x, y, hx, hy, hp⟩
    exact ⟨x, y, hx, hy, (bt2_qLt_congr_left h).mp hp⟩
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨x, y, hx, hy, (bt2_qLt_congr_left h).mpr hq⟩


theorem bt2_cAdd_downward (U V : Cut) {q r : RatV3} (hq : (cAdd U V).L q) (hqr : qLt r q) :
    (cAdd U V).L r := by
  obtain ⟨x, y, hx, hy, hqxy⟩ := hq
  exact ⟨x, y, hx, hy, bt2_qLt_trans hqr hqxy⟩


theorem T_BT_2_2_cMul_respects (a b : Cut) : T_BT_2_2_cMul_respects_stmt a b := by
  intro _ha _hb p q hpq
  have hcongr : (cMul a b).L p ↔ (cMul a b).L q := bt2_cAdd_threshold p q hpq _ _
  exact hcongr


theorem T_BT_2_2_cMul_downward (a b : Cut) : T_BT_2_2_cMul_downward_stmt a b := by
  intro q r hq hqr
  obtain ⟨x, y, hx, hy, hqxy⟩ := hq
  have hm : qLt (qSub q x) y := (bt2_qLt_sub_iff (q := q) (u := x) (y := y)).mpr hqxy
  obtain ⟨y', h1, h2⟩ := bt2_qLt_mid hm
  have hsub : qLt (qSub r x) (qSub q x) := bt2_qSub_lt_sub hqr
  have h3 : qLt (qSub r x) y' := bt2_qLt_trans hsub h1
  have hlast : qLt r (qAdd x y') :=
    (bt2_qLt_sub_iff (q := r) (u := x) (y := y')).mp h3
  exact ⟨x, y', hx, bt2_cAdd_downward _ _ hy h2, hlast⟩


theorem bt2_cAdd_congr_cEq {U U' V V' : Cut} (h1 : cEq U U') (h2 : cEq V V') :
    cEq (cAdd U V) (cAdd U' V') := by
  intro q
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨x, y, (h1 x).mp hx, (h2 y).mp hy, hq⟩
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨x, y, (h1 x).mpr hx, (h2 y).mpr hy, hq⟩


theorem bt2_cNeg_congr_cEq {U V : Cut} (h : cEq U V) : cEq (cNeg U) (cNeg V) := by
  intro q
  constructor
  · rintro ⟨r, hr, hq⟩
    exact ⟨r, fun s hs => hr s ((h s).mpr hs), hq⟩
  · rintro ⟨r, hr, hq⟩
    exact ⟨r, fun s hs => hr s ((h s).mp hs), hq⟩


theorem bt2_cMulNonneg_comm (U V : Cut) : cEq (cMulNonneg U V) (cMulNonneg V U) := by
  have hswap : ∀ x y : RatV3, qEq (qMul x y) (qMul y x) := fun x y => bt2_qMul_comm x y
  intro q
  constructor
  · rintro (hq | ⟨x, y, hx, hy, hpx, hpy, hqxy⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨y, x, hy, hx, hpy, hpx, (bt2_qLt_congr_right (hswap x y)).mp hqxy⟩
  · rintro (hq | ⟨x, y, hx, hy, hpx, hpy, hqxy⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨y, x, hy, hx, hpy, hpx, (bt2_qLt_congr_right (hswap y x)).mpr hqxy⟩


theorem bt2_cAdd_swap2 (U V W : Cut) : cEq (cAdd U (cAdd V W)) (cAdd V (cAdd U W)) := by
  have h1 : cEq (cAdd U (cAdd V W)) (cAdd (cAdd U V) W) :=
    T_BT_2_2_cEq_symm _ _ (T_BT_2_2_cAdd_assoc U V W)
  have h2 : cEq (cAdd (cAdd U V) W) (cAdd (cAdd V U) W) :=
    bt2_cAdd_congr_cEq (T_BT_2_2_cAdd_comm U V) (T_BT_2_2_cEq_refl W)
  have h3 : cEq (cAdd (cAdd V U) W) (cAdd V (cAdd U W)) :=
    T_BT_2_2_cAdd_assoc V U W
  exact T_BT_2_2_cEq_trans _ _ _ h1 (T_BT_2_2_cEq_trans _ _ _ h2 h3)


theorem T_BT_2_2_cMul_comm (a b : Cut) : T_BT_2_2_cMul_comm_stmt a b := by
  let X1 := cMulNonneg (cPosPart a) (cPosPart b)
  let X2 := cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))
  let X3 := cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))
  let X4 := cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))
  let Y1 := cMulNonneg (cPosPart b) (cPosPart a)
  let Y2 := cNeg (cMulNonneg (cPosPart b) (cPosPart (cNeg a)))
  let Y3 := cNeg (cMulNonneg (cPosPart (cNeg b)) (cPosPart a))
  let Y4 := cMulNonneg (cPosPart (cNeg b)) (cPosPart (cNeg a))
  have h1 : cEq X1 Y1 := bt2_cMulNonneg_comm _ _
  have h2 : cEq X2 Y3 := bt2_cNeg_congr_cEq (bt2_cMulNonneg_comm _ _)
  have h3 : cEq X3 Y2 := bt2_cNeg_congr_cEq (bt2_cMulNonneg_comm _ _)
  have h4 : cEq X4 Y4 := bt2_cMulNonneg_comm _ _
  have hinner : cEq (cAdd X2 (cAdd X3 X4)) (cAdd Y2 (cAdd Y3 Y4)) :=
    T_BT_2_2_cEq_trans _ _ _
      (bt2_cAdd_congr_cEq h2 (bt2_cAdd_congr_cEq h3 h4))
      (bt2_cAdd_swap2 Y3 Y2 Y4)
  show cEq (cAdd X1 (cAdd X2 (cAdd X3 X4))) (cAdd Y1 (cAdd Y2 (cAdd Y3 Y4)))
  exact bt2_cAdd_congr_cEq h1 hinner


theorem bt2_cPosPart_bounded {U : Cut} (h : bounded U) : bounded (cPosPart U) := by
  obtain ⟨M, hM⟩ := h
  by_cases hM0 : qLt qZero M
  · refine ⟨M, ?_⟩
    rintro q (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact bt2_qLt_trans hqx (hM x hx)
    · exact bt2_qLt_trans hq0 hM0
  · refine ⟨qZero, ?_⟩
    rintro q (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact absurd (bt2_qLt_trans hx0 (hM x hx)) hM0
    · exact hq0


theorem bt2_cMulNonneg_bounded {U V : Cut} (hU : bounded U) (hV : bounded V) :
    bounded (cMulNonneg U V) := by
  obtain ⟨M, hM⟩ := hU
  obtain ⟨N, hN⟩ := hV
  by_cases hpos : qLt qZero (qMul M N)
  · refine ⟨qMul M N, ?_⟩
    rintro q (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact bt2_qLt_trans hq0 hpos
    · exact bt2_qLt_trans hqxy (bt2_qMul_lt_mul_pos hx0 (hM x hx) hy0 (hN y hy))
  · refine ⟨qZero, ?_⟩
    rintro q (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact hq0
    · exact absurd (bt2_qLt_trans (bt2_qLt_zero_mul hx0 hy0)
        (bt2_qMul_lt_mul_pos hx0 (hM x hx) hy0 (hN y hy))) hpos


theorem bt2_cMulNonneg_nonempty (U V : Cut) : nonempty (cMulNonneg U V) :=
  ⟨qSub qZero qOne, Or.inl (bt2_qSub_one qZero)⟩


theorem bt2_cMulNonneg_no_max (U V : Cut) : no_max (cMulNonneg U V) := by
  rintro q (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
  · exact ⟨qMul qHalf q, Or.inl (bt2_qMul_half_zero hq0), bt2_qLt_neg_half hq0⟩
  · obtain ⟨t, hqt, htx⟩ := bt2_qLt_mid hqxy
    exact ⟨t, Or.inr ⟨x, y, hx, hy, hx0, hy0, htx⟩, hqt⟩


theorem bt2_cMul_bounded (a b : Cut) (ha : IsCut a) (hb : IsCut b) : bounded (cMul a b) := by
  have hPa : bounded (cPosPart a) := bt2_cPosPart_bounded ha.2.2.1
  have hPb : bounded (cPosPart b) := bt2_cPosPart_bounded hb.2.2.1
  have hNa : bounded (cPosPart (cNeg a)) := bt2_cPosPart_bounded (T_BT_2_2_cNeg_bounded a ha.2.1)
  have hNb : bounded (cPosPart (cNeg b)) := bt2_cPosPart_bounded (T_BT_2_2_cNeg_bounded b hb.2.1)
  have h1 : bounded (cMulNonneg (cPosPart a) (cPosPart b)) := bt2_cMulNonneg_bounded hPa hPb
  have h2 : bounded (cMulNonneg (cPosPart a) (cPosPart (cNeg b))) := bt2_cMulNonneg_bounded hPa hNb
  have h3 : bounded (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)) := bt2_cMulNonneg_bounded hNa hPb
  have h4 : bounded (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) := bt2_cMulNonneg_bounded hNa hNb
  have h5 : bounded (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))) :=
    T_BT_2_2_cNeg_bounded _ (bt2_cMulNonneg_nonempty _ _)
  have h6 : bounded (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))) :=
    T_BT_2_2_cNeg_bounded _ (bt2_cMulNonneg_nonempty _ _)
  have h7 : bounded (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))))) :=
    T_BT_2_2_cAdd_bounded _ _ h5 (T_BT_2_2_cAdd_bounded _ _ h6 h4)
  exact T_BT_2_2_cAdd_bounded _ _ h1 h7


theorem bt2_cMul_no_max (a b : Cut) (_ha : IsCut a) (_hb : IsCut b) : no_max (cMul a b) := by
  have h1 : no_max (cMulNonneg (cPosPart a) (cPosPart b)) := bt2_cMulNonneg_no_max _ _
  have h2 : no_max (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))) :=
    T_BT_2_2_cNeg_no_max _
  have h3 : no_max (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))) :=
    T_BT_2_2_cNeg_no_max _
  have h4 : no_max (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) :=
    bt2_cMulNonneg_no_max _ _
  have h5 : no_max (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))) :=
    T_BT_2_2_cAdd_no_max _ _ h3 h4
  have h6 : no_max (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))))) :=
    T_BT_2_2_cAdd_no_max _ _ h2 h5
  exact T_BT_2_2_cAdd_no_max _ _ h1 h6


theorem T_BT_2_2_cMul_bounded (a b : Cut) : T_BT_2_2_cMul_bounded_stmt a b := by
  have hb : IsCut a → IsCut b → bounded (cMul a b) := bt2_cMul_bounded a b
  exact hb


theorem T_BT_2_2_cMul_no_max (a b : Cut) : T_BT_2_2_cMul_no_max_stmt a b := by
  have hnm : IsCut a → IsCut b → no_max (cMul a b) := bt2_cMul_no_max a b
  exact hnm


theorem T_BT_2_2_cMul_isCut (a b : Cut) : T_BT_2_2_cMul_isCut_stmt a b := by
  intro ha hb
  have hPa : bounded (cPosPart a) := bt2_cPosPart_bounded ha.2.2.1
  have hPb : bounded (cPosPart b) := bt2_cPosPart_bounded hb.2.2.1
  have hNa : bounded (cPosPart (cNeg a)) := bt2_cPosPart_bounded (T_BT_2_2_cNeg_bounded a ha.2.1)
  have hNb : bounded (cPosPart (cNeg b)) := bt2_cPosPart_bounded (T_BT_2_2_cNeg_bounded b hb.2.1)
  have hn1 : nonempty (cMulNonneg (cPosPart a) (cPosPart b)) := bt2_cMulNonneg_nonempty _ _
  have hn2 : nonempty (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))) :=
    T_BT_2_2_cNeg_nonempty _ (bt2_cMulNonneg_bounded hPa hNb)
  have hn3 : nonempty (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))) :=
    T_BT_2_2_cNeg_nonempty _ (bt2_cMulNonneg_bounded hNa hPb)
  have hn4 : nonempty (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) :=
    bt2_cMulNonneg_nonempty _ _
  have h1 : respects (cMul a b) := T_BT_2_2_cMul_respects a b ha.1 hb.1
  have h2 : nonempty (cMul a b) :=
    T_BT_2_2_cAdd_nonempty _ _ hn1
      (T_BT_2_2_cAdd_nonempty _ _ hn2 (T_BT_2_2_cAdd_nonempty _ _ hn3 hn4))
  have h3 : bounded (cMul a b) := bt2_cMul_bounded a b ha hb
  have h4 : downward (cMul a b) := T_BT_2_2_cMul_downward a b
  have h5 : no_max (cMul a b) := bt2_cMul_no_max a b ha hb
  exact ⟨h1, h2, h3, h4, h5⟩


theorem bt2_cEq_refl (a : Cut) : cEq a a := T_BT_2_2_cEq_refl a


theorem bt2_cEq_trans (a b c : Cut) (h1 : cEq a b) (h2 : cEq b c) : cEq a c :=
  T_BT_2_2_cEq_trans a b c h1 h2


theorem bt2_cMulNonneg_congr {U U' V V' : Cut} (h1 : cEq U U') (h2 : cEq V V') :
    cEq (cMulNonneg U V) (cMulNonneg U' V') := by
  intro q
  constructor
  · rintro (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact Or.inl hq0
    · exact Or.inr ⟨x, y, (h1 x).mp hx, (h2 y).mp hy, hx0, hy0, hqxy⟩
  · rintro (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact Or.inl hq0
    · exact Or.inr ⟨x, y, (h1 x).mpr hx, (h2 y).mpr hy, hx0, hy0, hqxy⟩


theorem bt2_cNeg_zero_cut : cEq (cNeg (ofRat qZero)) (ofRat qZero) := by
  intro q
  constructor
  · rintro ⟨r, hr, hqr⟩
    have hr0 : qLe qZero r := by
      refine bt2_qLe_of_not_lt ?_
      intro hrlt
      obtain ⟨m, hrm, hm0⟩ := bt2_qLt_mid hrlt
      exact bt2_qLt_irrefl r (bt2_qLt_trans hrm (hr m hm0))
    have hneg : qLe (qNeg r) (qNeg qZero) := bt2_qLe_neg hr0
    exact (bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qLt_of_lt_le hqr hneg)
  · intro hq
    exact ⟨qZero, fun s hs => hs, (bt2_qLt_congr_right (bt2_qEq_symm bt2_qNeg_zero)).mpr hq⟩


theorem bt2_cAdd_zero_self : cEq (cAdd (ofRat qZero) (ofRat qZero)) (ofRat qZero) := by
  intro q
  constructor
  · rintro ⟨x, y, hx, hy, hqxy⟩
    have hy' : qLt y (qNeg qZero) := (bt2_qLt_congr_right bt2_qNeg_zero).mpr hy
    exact bt2_qLt_trans hqxy (bt2_qAdd_neg_zero hx hy')
  · intro hq
    have hd : qLt (qMul qHalf q) qZero := bt2_qMul_half_zero hq
    have hd' : qLt (qMul qHalf (qMul qHalf q)) qZero := bt2_qMul_half_zero hd
    refine ⟨qMul qHalf (qMul qHalf q), qMul qHalf (qMul qHalf q), hd', hd', ?_⟩
    exact (bt2_qLt_congr_right (bt2_qAdd_quarter q)).mpr (bt2_qLt_neg_half hq)


theorem bt2_cPosPart_zero : cEq (cPosPart zero) (ofRat qZero) := by
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact absurd (bt2_qLt_trans hx0 hx) (bt2_qLt_irrefl qZero)
    · exact hq0
  · intro hq
    exact Or.inr hq


theorem bt2_cPosPart_cNeg_zero : cEq (cPosPart (cNeg zero)) (ofRat qZero) := by
  have h : cEq (cNeg zero) (ofRat qZero) := bt2_cNeg_zero_cut
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact absurd (bt2_qLt_trans hx0 ((h x).mp hx)) (bt2_qLt_irrefl qZero)
    · exact hq0
  · intro hq
    exact Or.inr hq


theorem bt2_cMulNonneg_zero_right (U : Cut) : cEq (cMulNonneg U (ofRat qZero)) (ofRat qZero) := by
  intro q
  constructor
  · rintro (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact hq0
    · exact absurd (bt2_qLt_trans hy0 hy) (bt2_qLt_irrefl qZero)
  · intro hq
    exact Or.inl hq


theorem bt2_cMulNonneg_zero_left (V : Cut) : cEq (cMulNonneg (ofRat qZero) V) (ofRat qZero) := by
  intro q
  constructor
  · rintro (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact hq0
    · exact absurd (bt2_qLt_trans hx0 hx) (bt2_qLt_irrefl qZero)
  · intro hq
    exact Or.inl hq


theorem T_BT_2_2_cMul_zero (a : Cut) : T_BT_2_2_cMul_zero_stmt a := by
  intro _ha
  have h1 : cEq (cMulNonneg (cPosPart a) (cPosPart zero)) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cMulNonneg_congr (bt2_cEq_refl _) bt2_cPosPart_zero)
      (bt2_cMulNonneg_zero_right _)
  have h2 : cEq (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg zero)))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cNeg_congr_cEq (bt2_cEq_trans _ _ _
        (bt2_cMulNonneg_congr (bt2_cEq_refl _) bt2_cPosPart_cNeg_zero)
        (bt2_cMulNonneg_zero_right _)))
      bt2_cNeg_zero_cut
  have h3 : cEq (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart zero))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cNeg_congr_cEq (bt2_cEq_trans _ _ _
        (bt2_cMulNonneg_congr (bt2_cEq_refl _) bt2_cPosPart_zero)
        (bt2_cMulNonneg_zero_right _)))
      bt2_cNeg_zero_cut
  have h4 : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg zero))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cMulNonneg_congr (bt2_cEq_refl _) bt2_cPosPart_cNeg_zero)
      (bt2_cMulNonneg_zero_right _)
  have hinner : cEq (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg zero))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart zero)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg zero)))))
      (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))) :=
    bt2_cAdd_congr_cEq h2 (bt2_cAdd_congr_cEq h3 h4)
  have hall : cEq (cAdd (cMulNonneg (cPosPart a) (cPosPart zero))
      (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg zero))))
        (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart zero)))
          (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg zero))))))
      (cAdd (ofRat qZero) (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero)))) :=
    bt2_cAdd_congr_cEq h1 hinner
  have hX : cEq (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero)))
      (cAdd (ofRat qZero) (ofRat qZero)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) bt2_cAdd_zero_self
  have hA : cEq (cAdd (ofRat qZero) (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))))
      (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) hX
  have hA2 : cEq (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero)))
      (cAdd (ofRat qZero) (ofRat qZero)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) bt2_cAdd_zero_self
  have hS : cEq (cAdd (ofRat qZero) (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))))
      (ofRat qZero) :=
    bt2_cEq_trans _ _ _ hA (bt2_cEq_trans _ _ _ hA2 bt2_cAdd_zero_self)
  exact bt2_cEq_trans _ _ _ hall hS


-- ---------------------------------------------------------------------------
-- the product of two cuts is non-empty (the four quadrants are)
-- ---------------------------------------------------------------------------

theorem T_BT_2_2_cMul_nonempty (a b : Cut) : T_BT_2_2_cMul_nonempty_stmt a b := by
  intro ha hb
  have hPa : bounded (cPosPart a) := bt2_cPosPart_bounded ha.2.2.1
  have hPb : bounded (cPosPart b) := bt2_cPosPart_bounded hb.2.2.1
  have hNa : bounded (cPosPart (cNeg a)) :=
    bt2_cPosPart_bounded (T_BT_2_2_cNeg_bounded a ha.2.1)
  have hNb : bounded (cPosPart (cNeg b)) :=
    bt2_cPosPart_bounded (T_BT_2_2_cNeg_bounded b hb.2.1)
  have hn1 : nonempty (cMulNonneg (cPosPart a) (cPosPart b)) := bt2_cMulNonneg_nonempty _ _
  have hn2 : nonempty (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))) :=
    T_BT_2_2_cNeg_nonempty _ (bt2_cMulNonneg_bounded hPa hNb)
  have hn3 : nonempty (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))) :=
    T_BT_2_2_cNeg_nonempty _ (bt2_cMulNonneg_bounded hNa hPb)
  have hn4 : nonempty (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) :=
    bt2_cMulNonneg_nonempty _ _
  exact T_BT_2_2_cAdd_nonempty _ _ hn1
    (T_BT_2_2_cAdd_nonempty _ _ hn2 (T_BT_2_2_cAdd_nonempty _ _ hn3 hn4))

-- ---------------------------------------------------------------------------
-- the rational embedding is multiplicative
-- ---------------------------------------------------------------------------

theorem bt2m_qNe_of_pos {a : RatV3} (h : qLt qZero a) : a.num ≠ 0 := by
  have h1 : (0 : Int) < a.num := (bt2_qLt_zero_iff a).mp h
  omega

theorem bt2m_qLt_zero_of_ne {a : RatV3} (ha : qLe qZero a) (hne : ¬ qEq a qZero) :
    qLt qZero a := by
  rw [bt2_qLt_zero_iff]
  simp only [qLe, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] at ha
  have hne' : a.num ≠ 0 := by
    intro h0
    exact hne (by simp only [qEq, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul, h0])
  omega

theorem bt2m_qLe_of_lt {a b : RatV3} (h : qLt a b) : qLe a b := by
  simp only [qLe, qLt] at h ⊢
  exact Int.le_of_lt h

theorem bt2m_qLe_mul_nonneg {a b : RatV3} (ha : qLe qZero a) (hb : qLe qZero b) :
    qLe qZero (qMul a b) := by
  simp only [qLe, qZero, qMul, Int.natCast_one, Int.natCast_mul, Int.zero_mul,
    Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem bt2m_qLt_of_le_lt {a b c : RatV3} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have ha : (0 : Int) ≤ (a.den : Int) := by have := a.den_pos; omega
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 (by have := a.den_pos; omega)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ < (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (by have := b.den_pos; omega)

theorem bt2m_qMul_zero_right (a : RatV3) : qEq (qMul a qZero) qZero := by
  simp only [qEq, qMul, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_zero,
    Int.zero_mul]

theorem bt2m_qMul_inv (a : RatV3) (h : a.num ≠ 0) : qEq (qMul a (qInv a h)) qOne := by
  by_cases hpos : 0 < a.num
  · have hs : (if 0 < a.num then (a.den : Int) else -(a.den : Int)) = (a.den : Int) :=
      ite_eq_left hpos
    have hn : (((a.num.natAbs : Nat)) : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    simp only [qEq, qMul, qInv, hs, qOne, Int.natCast_one, Int.natCast_mul, Int.mul_one, Int.one_mul]
    rw [hn]
    ac_rfl
  · have hle : a.num ≤ 0 := by omega
    have hs : (if 0 < a.num then (a.den : Int) else -(a.den : Int)) = -(a.den : Int) :=
      ite_eq_right hpos
    have hn : (((a.num.natAbs : Nat)) : Int) = -a.num := Int.ofNat_natAbs_of_nonpos hle
    simp only [qEq, qMul, qInv, hs, qOne, Int.natCast_one, Int.natCast_mul, Int.mul_one, Int.one_mul]
    rw [hn]
    rw [Int.mul_neg, Int.mul_neg]
    rw [show a.num * (a.den : Int) = (a.den : Int) * a.num from by ac_rfl]

theorem bt2m_qLt_of_mul_right {a b c : RatV3} (h : qLt (qMul a c) (qMul b c)) (hc : qLt qZero c) :
    qLt a b := by
  have hn : (0 : Int) < c.num := (bt2_qLt_zero_iff c).mp hc
  have hd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hpos : (0 : Int) < c.num * (c.den : Int) := Int.mul_pos hn hd
  have h1 : (a.num * (b.den : Int)) * (c.num * (c.den : Int))
      < (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [qLt, qMul, Int.natCast_mul] at h
    rw [show (a.num * (b.den : Int)) * (c.num * (c.den : Int))
          = (a.num * c.num) * ((b.den : Int) * (c.den : Int)) from by ac_rfl,
        show (b.num * (a.den : Int)) * (c.num * (c.den : Int))
          = (b.num * c.num) * ((a.den : Int) * (c.den : Int)) from by ac_rfl]
    exact h
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hpos)

theorem bt2m_qMul_div_self {b c : RatV3} (_hc : qLt qZero c) (hne : c.num ≠ 0) :
    qEq (qMul c (qMul b (qInv c hne))) b := by
  have h1 : qEq (qMul c (qMul b (qInv c hne))) (qMul (qMul c b) (qInv c hne)) :=
    bt2_qEq_symm (bt2_qMul_assoc c b (qInv c hne))
  have h2 : qEq (qMul (qMul c b) (qInv c hne)) (qMul (qMul b c) (qInv c hne)) :=
    bt2_qMul_congr_left (bt2_qMul_comm c b)
  have h3 : qEq (qMul (qMul b c) (qInv c hne)) (qMul b (qMul c (qInv c hne))) :=
    bt2_qMul_assoc b c (qInv c hne)
  have h4 : qEq (qMul b (qMul c (qInv c hne))) (qMul b qOne) :=
    bt2_qMul_congr_right (bt2m_qMul_inv c hne)
  have h5 : qEq (qMul b qOne) b := bt2_qMul_one b
  exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h2) h3) h4) h5

theorem bt2m_qInv_pos {c : RatV3} (hc : qLt qZero c) (hne : c.num ≠ 0) :
    qLt qZero (qInv c hne) := by
  have hn : (0 : Int) < c.num := (bt2_qLt_zero_iff c).mp hc
  have hd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  rw [bt2_qLt_zero_iff]
  simp only [qInv]
  rw [ite_eq_left hn]
  exact hd

theorem bt2m_qLt_div_left_iff {a b c : RatV3} (hc : qLt qZero c) (hne : c.num ≠ 0) :
    qLt (qMul b (qInv c hne)) a ↔ qLt b (qMul a c) := by
  constructor
  · intro h
    have h1 : qLt (qMul (qMul b (qInv c hne)) c) (qMul a c) := bt2_qMul_lt_mul_right_pos h hc
    have h2 : qEq (qMul (qMul b (qInv c hne)) c) b :=
      bt2_qEq_trans (bt2_qMul_comm (qMul b (qInv c hne)) c) (bt2m_qMul_div_self hc hne)
    exact (bt2_qLt_congr_left h2).mp h1
  · intro h
    have hci : qLt qZero (qInv c hne) := bt2m_qInv_pos hc hne
    have h1 : qLt (qMul b (qInv c hne)) (qMul (qMul a c) (qInv c hne)) :=
      bt2_qMul_lt_mul_right_pos h hci
    have h2 : qEq (qMul (qMul a c) (qInv c hne)) a :=
      bt2_qEq_trans (bt2_qMul_assoc a c (qInv c hne))
        (bt2_qEq_trans (bt2_qMul_congr_right (bt2m_qMul_inv c hne)) (bt2_qMul_one a))
    exact (bt2_qLt_congr_right h2).mp h1

theorem bt2m_qMul_nonpos_of_le {a b : RatV3} (ha : qLe a qZero) (hb : qLe qZero b) :
    qLe (qMul a b) qZero := by
  simp only [qLe, qZero, qMul, Int.natCast_one, Int.natCast_mul, Int.zero_mul,
    Int.mul_one] at ha hb ⊢
  exact Int.mul_nonpos_of_nonpos_of_nonneg ha hb

theorem bt2m_density {q x y : RatV3} (hq : qLe qZero q) (hy : qLt qZero y)
    (h : qLt q (qMul x y)) :
    ∃ x' y', qLt x' x ∧ qLt y' y ∧ qLt qZero x' ∧ qLt qZero y' ∧ qLt q (qMul x' y') := by
  have hyn : y.num ≠ 0 := bt2m_qNe_of_pos hy
  have hx : qLt qZero x := by
    by_cases hx0 : qLt qZero x
    · exact hx0
    · exfalso
      have h1 : qLe x qZero := bt2_qLe_of_not_lt hx0
      have h2 : qLe (qMul x y) qZero := bt2m_qMul_nonpos_of_le h1 (bt2m_qLe_of_lt hy)
      have h3 : qLt qZero (qMul x y) := bt2m_qLt_of_le_lt hq h
      exact absurd (bt2_qLt_of_lt_le h3 h2) (bt2_qLt_irrefl qZero)
  have hqx' : qLt (qMul q (qInv y hyn)) x := (bt2m_qLt_div_left_iff hy hyn).mpr h
  obtain ⟨x', hqx', hx'x⟩ := bt2_qLt_mid hqx'
  have hx'0 : qLt qZero x' :=
    bt2m_qLt_of_le_lt (bt2m_qLe_mul_nonneg hq (bt2m_qLe_of_lt (bt2m_qInv_pos hy hyn))) hqx'
  have hx'n : x'.num ≠ 0 := bt2m_qNe_of_pos hx'0
  have hx'y : qLt q (qMul x' y) := (bt2m_qLt_div_left_iff hy hyn).mp hqx'
  have hqy' : qLt (qMul q (qInv x' hx'n)) y :=
    (bt2m_qLt_div_left_iff hx'0 hx'n).mpr ((bt2_qLt_congr_right (bt2_qMul_comm y x')).mpr hx'y)
  obtain ⟨y', hqy', hy'y⟩ := bt2_qLt_mid hqy'
  have hy'0 : qLt qZero y' :=
    bt2m_qLt_of_le_lt (bt2m_qLe_mul_nonneg hq (bt2m_qLe_of_lt (bt2m_qInv_pos hx'0 hx'n))) hqy'
  have hq'y' : qLt q (qMul y' x') := (bt2m_qLt_div_left_iff hx'0 hx'n).mp hqy'
  have hfin : qLt q (qMul x' y') :=
    (bt2_qLt_congr_right (bt2_qMul_comm y' x')).mp hq'y'
  exact ⟨x', y', hx'x, hy'y, hx'0, hy'0, hfin⟩


theorem bt2m_qMul_zero_left (a : RatV3) : qEq (qMul qZero a) qZero :=
  bt2_qEq_trans (bt2_qMul_comm qZero a) (bt2m_qMul_zero_right a)

theorem bt2m_qMul_neg_left (a b : RatV3) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  simp only [qEq, qMul, qNeg, Int.neg_mul, Int.natCast_mul]

theorem bt2m_qMul_neg_right (a b : RatV3) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  simp only [qEq, qMul, qNeg, Int.mul_neg, Int.natCast_mul]

theorem bt2m_qMul_neg_neg (a b : RatV3) : qEq (qMul (qNeg a) (qNeg b)) (qMul a b) := by
  simp only [qEq, qMul, qNeg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.natCast_mul]

theorem bt2m_qNeg_mul_neg (a b : RatV3) : qEq (qNeg (qMul a (qNeg b))) (qMul a b) :=
  bt2_qEq_trans (bt2_qNeg_mul a (qNeg b)) (bt2_qMul_congr_right (bt2_qNeg_neg b))

theorem bt2m_qAdd_mul (a b c : RatV3) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) :=
  bt2_qEq_trans (bt2_qMul_comm (qAdd a b) c)
    (bt2_qEq_trans (bt2_qMul_distrib c a b)
      (bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qMul_comm c a))
        (bt2_qAdd_congr_right (bt2_qMul_comm c b))))

theorem bt2m_qNeg_congr {a b : RatV3} (h : qEq a b) : qEq (qNeg a) (qNeg b) := by
  simp only [qEq, qNeg] at h ⊢
  rw [Int.neg_mul, Int.neg_mul]
  exact congrArg Neg.neg h

theorem bt2m_qNeg_pos_iff {a : RatV3} : qLt qZero (qNeg a) ↔ qLt a qZero := by
  constructor
  · intro h
    have h1 : qLt (qNeg (qNeg a)) (qNeg qZero) := bt2_qNeg_lt_neg h
    exact (bt2_qLt_congr_left (bt2_qNeg_neg a)).mp ((bt2_qLt_congr_right bt2_qNeg_zero).mp h1)
  · intro h
    exact bt2_qNeg_lt_zero h

theorem bt2m_qAdd_swap4 (A B C D : RatV3) :
    qEq (qAdd (qAdd A B) (qAdd C D)) (qAdd A (qAdd C (qAdd B D))) := by
  have h1 : qEq (qAdd (qAdd A B) (qAdd C D)) (qAdd A (qAdd B (qAdd C D))) :=
    bt2_qAdd_assoc A B (qAdd C D)
  have h2 : qEq (qAdd A (qAdd B (qAdd C D))) (qAdd A (qAdd (qAdd C D) B)) :=
    bt2_qAdd_congr_right (bt2_qAdd_comm B (qAdd C D))
  have h3 : qEq (qAdd A (qAdd (qAdd C D) B)) (qAdd A (qAdd C (qAdd D B))) :=
    bt2_qAdd_congr_right (bt2_qAdd_assoc C D B)
  have h4 : qEq (qAdd A (qAdd C (qAdd D B))) (qAdd A (qAdd C (qAdd B D))) :=
    bt2_qAdd_congr_right (bt2_qAdd_congr_right (bt2_qAdd_comm D B))
  exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h2) h3) h4

theorem bt2m_qSub_mul (x y u v : RatV3) :
    qEq (qMul (qAdd x (qNeg y)) (qAdd u (qNeg v)))
      (qAdd (qMul x u) (qAdd (qNeg (qMul x v)) (qAdd (qNeg (qMul y u)) (qMul y v)))) := by
  have h1 : qEq (qMul (qAdd x (qNeg y)) (qAdd u (qNeg v)))
      (qAdd (qMul (qAdd x (qNeg y)) u) (qMul (qAdd x (qNeg y)) (qNeg v))) :=
    bt2_qMul_distrib (qAdd x (qNeg y)) u (qNeg v)
  have h2 : qEq (qMul (qAdd x (qNeg y)) u) (qAdd (qMul x u) (qMul (qNeg y) u)) :=
    bt2m_qAdd_mul x (qNeg y) u
  have h2b : qEq (qAdd (qMul x u) (qMul (qNeg y) u))
      (qAdd (qMul x u) (qNeg (qMul y u))) :=
    bt2_qAdd_congr_right (bt2m_qMul_neg_left y u)
  have h3 : qEq (qMul (qAdd x (qNeg y)) (qNeg v))
      (qAdd (qMul x (qNeg v)) (qMul (qNeg y) (qNeg v))) :=
    bt2m_qAdd_mul x (qNeg y) (qNeg v)
  have h3b : qEq (qAdd (qMul x (qNeg v)) (qMul (qNeg y) (qNeg v)))
      (qAdd (qNeg (qMul x v)) (qMul y v)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_qMul_neg_right x v))
      (bt2_qAdd_congr_right (bt2m_qMul_neg_neg y v))
  have h4 : qEq (qAdd (qAdd (qMul x u) (qNeg (qMul y u)))
        (qAdd (qNeg (qMul x v)) (qMul y v)))
      (qAdd (qMul x u) (qAdd (qNeg (qMul x v)) (qAdd (qNeg (qMul y u)) (qMul y v)))) :=
    bt2m_qAdd_swap4 (qMul x u) (qNeg (qMul y u)) (qNeg (qMul x v)) (qMul y v)
  exact bt2_qEq_trans h1
    (bt2_qEq_trans
      (bt2_qAdd_congr_left (bt2_qEq_trans h2 h2b))
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qEq_trans h3 h3b)) h4))


theorem bt2m_cPosPart_ofRat_pos {p : RatV3} (h : qLt qZero p) :
    cEq (cPosPart (ofRat p)) (ofRat p) := by
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact bt2_qLt_trans hqx hx
    · exact bt2_qLt_trans hq0 h
  · intro hq
    by_cases hq0 : qLt qZero q
    · obtain ⟨x, hqx, hxp⟩ := bt2_qLt_mid hq
      exact Or.inl ⟨x, hxp, bt2_qLt_trans hq0 hqx, hqx⟩
    · by_cases hqneg : qLt q qZero
      · exact Or.inr hqneg
      · have hz : qEq q qZero := bt2_qLt_trichotomy hqneg hq0
        obtain ⟨x, h0x, hxp⟩ := bt2_qLt_mid h
        exact Or.inl ⟨x, hxp, h0x, (bt2_qLt_congr_left (bt2_qEq_symm hz)).mp h0x⟩

theorem bt2m_cPosPart_ofRat_nonpos {p : RatV3} (h : ¬ qLt qZero p) :
    cEq (cPosPart (ofRat p)) (ofRat qZero) := by
  have hp : qLe p qZero := bt2_qLe_of_not_lt h
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact absurd (bt2_qLt_trans hx0 (bt2_qLt_of_lt_le hx hp)) (bt2_qLt_irrefl qZero)
    · exact hq0
  · intro hq
    exact Or.inr hq

def bt2m_posPart (p : RatV3) : RatV3 := if qLt qZero p then p else qZero

theorem bt2m_posPart_pos {p : RatV3} (h : qLt qZero p) : bt2m_posPart p = p := by
  simp [bt2m_posPart, h]

theorem bt2m_posPart_neg {p : RatV3} (h : ¬ qLt qZero p) : bt2m_posPart p = qZero := by
  simp [bt2m_posPart, h]

theorem bt2m_posPart_nonneg (p : RatV3) : qLe qZero (bt2m_posPart p) := by
  by_cases h : qLt qZero p
  · rw [bt2m_posPart_pos h]
    exact bt2m_qLe_of_lt h
  · rw [bt2m_posPart_neg h]
    exact bt2_qLe_of_not_lt (bt2_qLt_irrefl qZero)

theorem bt2m_cPosPart_ofRat (p : RatV3) :
    cEq (cPosPart (ofRat p)) (ofRat (bt2m_posPart p)) := by
  by_cases h : qLt qZero p
  · rw [bt2m_posPart_pos h]
    exact bt2m_cPosPart_ofRat_pos h
  · rw [bt2m_posPart_neg h]
    exact bt2m_cPosPart_ofRat_nonpos h

theorem bt2m_cPosPart_congr {U V : Cut} (h : cEq U V) : cEq (cPosPart U) (cPosPart V) := by
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact Or.inl ⟨x, (h x).mp hx, hx0, hqx⟩
    · exact Or.inr hq0
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact Or.inl ⟨x, (h x).mpr hx, hx0, hqx⟩
    · exact Or.inr hq0

theorem bt2m_cNeg_ofRat (p : RatV3) : cEq (cNeg (ofRat p)) (ofRat (qNeg p)) :=
  T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_neg p)

theorem bt2m_cPosPart_cNeg_ofRat (p : RatV3) :
    cEq (cPosPart (cNeg (ofRat p))) (ofRat (bt2m_posPart (qNeg p))) :=
  bt2_cEq_trans _ _ _ (bt2m_cPosPart_congr (bt2m_cNeg_ofRat p)) (bt2m_cPosPart_ofRat (qNeg p))

theorem bt2m_ofRat_congr {a b : RatV3} (h : qEq a b) : cEq (ofRat a) (ofRat b) :=
  fun q => bt2_qLt_congr_right (a := q) h

theorem bt2m_cMulNonneg_ofRat {a b : RatV3} (ha : qLe qZero a) (hb : qLe qZero b) :
    cEq (cMulNonneg (ofRat a) (ofRat b)) (ofRat (qMul a b)) := by
  have hab : qLe qZero (qMul a b) := bt2m_qLe_mul_nonneg ha hb
  intro q
  constructor
  · rintro (hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩)
    · exact bt2_qLt_of_lt_le hq0 hab
    · exact bt2_qLt_trans hqxy (bt2_qMul_lt_mul_pos hx0 hx hy0 hy)
  · intro hq
    by_cases hq0 : qLt q qZero
    · exact Or.inl hq0
    · have hqle : qLe qZero q := bt2_qLe_of_not_lt hq0
      have hpos : qLt qZero (qMul a b) := bt2m_qLt_of_le_lt hqle hq
      have han : qLt qZero a := by
        refine bt2m_qLt_zero_of_ne ha ?_
        intro hz
        have h1 : qEq (qMul a b) qZero :=
          bt2_qEq_trans (bt2_qMul_congr_left hz) (bt2m_qMul_zero_left b)
        exact (bt2_qLt_irrefl qZero) ((bt2_qLt_congr_right h1).mp hpos)
      have hbn : qLt qZero b := by
        refine bt2m_qLt_zero_of_ne hb ?_
        intro hz
        have h1 : qEq (qMul a b) qZero :=
          bt2_qEq_trans (bt2_qMul_congr_right hz) (bt2m_qMul_zero_right a)
        exact (bt2_qLt_irrefl qZero) ((bt2_qLt_congr_right h1).mp hpos)
      obtain ⟨x, y, hxy1, hxy2, hx0, hy0, hqxy⟩ := bt2m_density hqle hbn hq
      exact Or.inr ⟨x, y, hxy1, hxy2, hx0, hy0, hqxy⟩

theorem bt2m_posPart_sub_self (p : RatV3) :
    qEq (qAdd (bt2m_posPart p) (qNeg (bt2m_posPart (qNeg p)))) p := by
  by_cases hp : qLt qZero p
  · have hnp : bt2m_posPart (qNeg p) = qZero := by
      refine bt2m_posPart_neg ?_
      intro hcon
      exact (bt2_qLt_irrefl qZero) (bt2_qLt_trans hp (bt2m_qNeg_pos_iff.mp hcon))
    rw [bt2m_posPart_pos hp, hnp]
    exact bt2_qEq_trans (bt2_qAdd_congr_right bt2_qNeg_zero) (bt2_qAdd_zero p)
  · have hpn : bt2m_posPart p = qZero := bt2m_posPart_neg hp
    by_cases hnp : qLt qZero (qNeg p)
    · rw [hpn, bt2m_posPart_pos hnp]
      exact bt2_qEq_trans
        (bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg (qNeg p)))
          (bt2_qAdd_zero (qNeg (qNeg p))))
        (bt2_qNeg_neg p)
    · have hnz : bt2m_posPart (qNeg p) = qZero := bt2m_posPart_neg hnp
      rw [hpn, hnz]
      have hz : qEq qZero p :=
        bt2_qEq_symm (bt2_qLt_trichotomy (fun hc => hnp (bt2m_qNeg_pos_iff.mpr hc)) hp)
      have h1 : qEq (qAdd qZero (qNeg qZero)) qZero :=
        bt2_qEq_trans (bt2_qAdd_congr_right bt2_qNeg_zero)
          (bt2_qEq_trans (bt2_qAdd_comm qZero qZero) (bt2_qAdd_zero qZero))
      exact bt2_qEq_trans h1 hz

theorem bt2m_posPart_identity (p q : RatV3) :
    qEq (qAdd (qMul (bt2m_posPart p) (bt2m_posPart q))
      (qAdd (qNeg (qMul (bt2m_posPart p) (bt2m_posPart (qNeg q))))
        (qAdd (qNeg (qMul (bt2m_posPart (qNeg p)) (bt2m_posPart q)))
          (qMul (bt2m_posPart (qNeg p)) (bt2m_posPart (qNeg q))))))
      (qMul p q) := by
  have hp := bt2m_posPart_sub_self p
  have hq := bt2m_posPart_sub_self q
  have h1 : qEq (qMul (qAdd (bt2m_posPart p) (qNeg (bt2m_posPart (qNeg p))))
      (qAdd (bt2m_posPart q) (qNeg (bt2m_posPart (qNeg q))))) (qMul p q) :=
    bt2_qEq_trans (bt2_qMul_congr_left hp) (bt2_qMul_congr_right hq)
  have h2 := bt2m_qSub_mul (bt2m_posPart p) (bt2m_posPart (qNeg p))
    (bt2m_posPart q) (bt2m_posPart (qNeg q))
  exact bt2_qEq_trans (bt2_qEq_symm h2) h1


theorem T_BT_2_2_ofRat_mul (p q : RatV3) : T_BT_2_2_ofRat_mul_stmt p q := by
  let P := bt2m_posPart p
  let Q := bt2m_posPart q
  let NP := bt2m_posPart (qNeg p)
  let NQ := bt2m_posPart (qNeg q)
  let A1 := qMul P Q
  let A2 := qNeg (qMul P NQ)
  let A3 := qNeg (qMul NP Q)
  let A4 := qMul NP NQ
  have hT1 : cEq (cMulNonneg (cPosPart (ofRat p)) (cPosPart (ofRat q))) (ofRat A1) :=
    bt2_cEq_trans _ _ _
      (bt2_cMulNonneg_congr (bt2m_cPosPart_ofRat p) (bt2m_cPosPart_ofRat q))
      (bt2m_cMulNonneg_ofRat (bt2m_posPart_nonneg p) (bt2m_posPart_nonneg q))
  have hT2 : cEq (cNeg (cMulNonneg (cPosPart (ofRat p)) (cPosPart (cNeg (ofRat q)))))
      (ofRat A2) :=
    bt2_cEq_trans _ _ _
      (bt2_cNeg_congr_cEq (bt2_cEq_trans _ _ _
        (bt2_cMulNonneg_congr (bt2m_cPosPart_ofRat p) (bt2m_cPosPart_cNeg_ofRat q))
        (bt2m_cMulNonneg_ofRat (bt2m_posPart_nonneg p) (bt2m_posPart_nonneg (qNeg q)))))
      (bt2m_cNeg_ofRat (qMul P NQ))
  have hT3 : cEq (cNeg (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (ofRat q))))
      (ofRat A3) :=
    bt2_cEq_trans _ _ _
      (bt2_cNeg_congr_cEq (bt2_cEq_trans _ _ _
        (bt2_cMulNonneg_congr (bt2m_cPosPart_cNeg_ofRat p) (bt2m_cPosPart_ofRat q))
        (bt2m_cMulNonneg_ofRat (bt2m_posPart_nonneg (qNeg p)) (bt2m_posPart_nonneg q))))
      (bt2m_cNeg_ofRat (qMul NP Q))
  have hT4 : cEq (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (cNeg (ofRat q))))
      (ofRat A4) :=
    bt2_cEq_trans _ _ _
      (bt2_cMulNonneg_congr (bt2m_cPosPart_cNeg_ofRat p) (bt2m_cPosPart_cNeg_ofRat q))
      (bt2m_cMulNonneg_ofRat (bt2m_posPart_nonneg (qNeg p)) (bt2m_posPart_nonneg (qNeg q)))
  have hall : cEq (cMul (ofRat p) (ofRat q))
      (cAdd (ofRat A1) (cAdd (ofRat A2) (cAdd (ofRat A3) (ofRat A4)))) :=
    bt2_cAdd_congr_cEq hT1 (bt2_cAdd_congr_cEq hT2 (bt2_cAdd_congr_cEq hT3 hT4))
  have h34 : cEq (cAdd (ofRat A3) (ofRat A4)) (ofRat (qAdd A3 A4)) :=
    T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_add A3 A4)
  have h2sum : cEq (cAdd (ofRat A2) (cAdd (ofRat A3) (ofRat A4)))
      (ofRat (qAdd A2 (qAdd A3 A4))) :=
    bt2_cEq_trans _ _ _ (bt2_cAdd_congr_cEq (bt2_cEq_refl (ofRat A2)) h34)
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_add A2 (qAdd A3 A4)))
  have h1sum : cEq (cAdd (ofRat A1) (cAdd (ofRat A2) (cAdd (ofRat A3) (ofRat A4))))
      (ofRat (qAdd A1 (qAdd A2 (qAdd A3 A4)))) :=
    bt2_cEq_trans _ _ _ (bt2_cAdd_congr_cEq (bt2_cEq_refl (ofRat A1)) h2sum)
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_add A1 (qAdd A2 (qAdd A3 A4))))
  have hid : cEq (ofRat (qAdd A1 (qAdd A2 (qAdd A3 A4)))) (ofRat (qMul p q)) :=
    bt2m_ofRat_congr (bt2m_posPart_identity p q)
  have hfin : cEq (cMul (ofRat p) (ofRat q)) (ofRat (qMul p q)) :=
    bt2_cEq_trans _ _ _ hall (bt2_cEq_trans _ _ _ h1sum hid)
  exact T_BT_2_2_cEq_symm _ _ hfin


-- ---------------------------------------------------------------------------
-- rational positive/negative parts and the monotonicity of the cut operations
-- ---------------------------------------------------------------------------
def bt2m_qPos (r : RatV3) : RatV3 := if qLt qZero r then r else qZero

def bt2m_qNegPart (r : RatV3) : RatV3 := bt2m_qPos (qNeg r)

theorem bt2m_qPos_pos {r : RatV3} (h : qLt qZero r) : bt2m_qPos r = r := by simp [bt2m_qPos, h]

theorem bt2m_qPos_neg {r : RatV3} (h : ¬ qLt qZero r) : bt2m_qPos r = qZero := by simp [bt2m_qPos, h]

theorem bt2m_qPos_nonneg (r : RatV3) : qLe qZero (bt2m_qPos r) := by
  by_cases h : qLt qZero r
  · rw [bt2m_qPos_pos h]
    exact bt2m_qLe_of_lt h
  · rw [bt2m_qPos_neg h]
    exact bt2_qLe_of_not_lt (bt2_qLt_irrefl qZero)

theorem bt2m_qNegPart_nonneg (r : RatV3) : qLe qZero (bt2m_qNegPart r) := bt2m_qPos_nonneg (qNeg r)

theorem bt2m2_cPosPart_ofRat (r : RatV3) : cEq (cPosPart (ofRat r)) (ofRat (bt2m_qPos r)) :=
  bt2m_cPosPart_ofRat r

theorem bt2m2_cPosPart_cNeg_ofRat (r : RatV3) :
    cEq (cPosPart (cNeg (ofRat r))) (ofRat (bt2m_qNegPart r)) :=
  bt2m_cPosPart_cNeg_ofRat r

theorem bt2m_cPosPart_mono {U V : Cut} (h : cLe U V) : cLe (cPosPart U) (cPosPart V) := by
  intro q hq
  rcases hq with ⟨x, hx, hx0, hqx⟩ | hq0
  · exact Or.inl ⟨x, h x hx, hx0, hqx⟩
  · exact Or.inr hq0

theorem bt2m_cMulNonneg_mono {U U' V V' : Cut} (h1 : cLe U U') (h2 : cLe V V') :
    cLe (cMulNonneg U V) (cMulNonneg U' V') := by
  intro q hq
  rcases hq with hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩
  · exact Or.inl hq0
  · exact Or.inr ⟨x, y, h1 x hx, h2 y hy, hx0, hy0, hqxy⟩

theorem bt2m_cNeg_anti {U V : Cut} (h : cLe U V) : cLe (cNeg V) (cNeg U) := by
  rintro q ⟨r, hr, hqr⟩
  exact ⟨r, fun s hs => hr s (h s hs), hqr⟩

theorem bt2m_cAdd_mono {U U' V V' : Cut} (h1 : cLe U U') (h2 : cLe V V') :
    cLe (cAdd U V) (cAdd U' V') := by
  rintro q ⟨x, y, hx, hy, hq⟩
  exact ⟨x, y, h1 x hx, h2 y hy, hq⟩


-- ---------------------------------------------------------------------------
-- cuts that are uniformly near each other are equal (the author's squeeze)
-- ---------------------------------------------------------------------------
theorem y_qLt_of_add_lt_add {a b c : RatV3} (h : qLt (qAdd a c) (qAdd b c)) : qLt a b := by
  by_cases hab : qLt a b
  · exact hab
  · exfalso
    by_cases hba : qLt b a
    · exact (bt2_qLt_irrefl (qAdd a c)) (bt2_qLt_trans h (bt2_qLt_add_right (c := c) hba))
    · have heq : qEq a b := bt2_qLt_trichotomy hab hba
      have hcong : qEq (qAdd a c) (qAdd b c) := bt2_qAdd_congr_left heq
      exact (bt2_qLt_irrefl (qAdd a c)) ((bt2_qLt_congr_right hcong).mpr h)

theorem cEq_of_near {A B : Cut} (hA : no_max A) (hB : no_max B)
    (hnear : ∀ eps, qLt qZero eps → ∃ z,
      cLe (ofRat (qSub z eps)) A ∧ cLe A (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps)) B ∧ cLe B (ofRat (qAdd z eps))) : cEq A B := by
  have hstep : ∀ (C D : Cut), no_max C → (∀ eps, qLt qZero eps → ∃ z,
      cLe (ofRat (qSub z eps)) C ∧ cLe C (ofRat (qAdd z eps)) ∧
      cLe (ofRat (qSub z eps)) D ∧ cLe D (ofRat (qAdd z eps))) →
      ∀ q, C.L q → D.L q := by
    intro C D _hC hnear' q hq
    obtain ⟨q', hq', hqq'⟩ := _hC q hq
    have hX : qLt qZero (qSub q' q) := bt2_qSub_pos hqq'
    have heps : qLt qZero (qMul qHalf (qSub q' q)) := (bt2_qLt_zero_half (qSub q' q)).mpr hX
    obtain ⟨z, _hz1, hz2, hz3, _hz4⟩ := hnear' (qMul qHalf (qSub q' q)) heps
    have hqz : qLt q' (qAdd z (qMul qHalf (qSub q' q))) := hz2 q' hq'
    have hsplit : qEq (qAdd (qAdd q (qMul qHalf (qSub q' q))) (qMul qHalf (qSub q' q))) q' := by
      have h1 : qEq (qAdd (qMul qHalf (qSub q' q)) (qMul qHalf (qSub q' q))) (qSub q' q) :=
        bt2_qAdd_half_sum (qSub q' q)
      have h2 : qEq (qAdd (qAdd q (qMul qHalf (qSub q' q))) (qMul qHalf (qSub q' q)))
          (qAdd q (qAdd (qMul qHalf (qSub q' q)) (qMul qHalf (qSub q' q)))) :=
        bt2_qAdd_assoc q (qMul qHalf (qSub q' q)) (qMul qHalf (qSub q' q))
      exact bt2_qEq_trans h2 (bt2_qEq_trans (bt2_qAdd_congr_right h1) (bt2_qAdd_sub_self q q'))
    have hcancel : qLt (qAdd (qAdd q (qMul qHalf (qSub q' q))) (qMul qHalf (qSub q' q)))
        (qAdd z (qMul qHalf (qSub q' q))) := (bt2_qLt_congr_left hsplit).mpr hqz
    have hqeps : qLt (qAdd (qMul qHalf (qSub q' q)) q) z := by
      have h1 : qLt (qAdd q (qMul qHalf (qSub q' q))) z :=
        y_qLt_of_add_lt_add (c := qMul qHalf (qSub q' q)) hcancel
      exact (bt2_qLt_congr_left (bt2_qAdd_comm q (qMul qHalf (qSub q' q)))).mp h1
    have hmem : (ofRat (qSub z (qMul qHalf (qSub q' q)))).L q :=
      (bt2_qLt_add_sub_iff (a := qMul qHalf (qSub q' q)) (x := q) (b := z)).mp hqeps
    exact hz3 q hmem
  intro q
  exact ⟨fun hq => hstep A B hA hnear q hq, fun hq => hstep B A hB
    (fun eps heps => by
      obtain ⟨z, h1, h2, h3, h4⟩ := hnear eps heps
      exact ⟨z, h3, h4, h1, h2⟩) q hq⟩


-- ---------------------------------------------------------------------------
-- rational order arithmetic for the positive/negative parts
-- ---------------------------------------------------------------------------
theorem bt2m_qLe_add_right {a b c : RatV3} (h : qLe a b) : qLe (qAdd a c) (qAdd b c) := by
  simp only [qLe, qAdd, Int.natCast_mul] at h ⊢
  rw [Int.add_mul, Int.add_mul]
  have hd : (0 : Int) ≤ (c.den : Int) := by have := c.den_pos; omega
  have hd2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg hd hd
  have hstep : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
      ≤ (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h hd2
  have h1 : (a.num * (c.den : Int)) * (b.den * (c.den : Int))
      ≤ (b.num * (c.den : Int)) * (a.den * (c.den : Int)) := by
    rw [show (a.num * (c.den : Int)) * (b.den * (c.den : Int))
          = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) from by ac_rfl,
        show (b.num * (c.den : Int)) * (a.den * (c.den : Int))
          = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) from by ac_rfl]
    exact hstep
  have h2 : (c.num * (a.den : Int)) * (b.den * (c.den : Int))
      ≤ (c.num * (b.den : Int)) * (a.den * (c.den : Int)) :=
    Int.le_of_eq (by ac_rfl)
  exact Int.add_le_add h1 h2

theorem bt2m_qLe_add_left {a b c : RatV3} (h : qLe a b) : qLe (qAdd c a) (qAdd c b) := by
  simp only [qLe, qAdd, Int.natCast_mul] at h ⊢
  rw [Int.add_mul, Int.add_mul]
  have hd : (0 : Int) ≤ (c.den : Int) := by have := c.den_pos; omega
  have hd2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg hd hd
  have hstep : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
      ≤ (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h hd2
  have h1 : (c.num * (a.den : Int)) * (c.den * (b.den : Int))
      ≤ (c.num * (b.den : Int)) * (c.den * (a.den : Int)) :=
    Int.le_of_eq (by ac_rfl)
  have h2 : (a.num * (c.den : Int)) * (c.den * (b.den : Int))
      ≤ (b.num * (c.den : Int)) * (c.den * (a.den : Int)) := by
    rw [show (a.num * (c.den : Int)) * (c.den * (b.den : Int))
          = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) from by ac_rfl,
        show (b.num * (c.den : Int)) * (c.den * (a.den : Int))
          = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) from by ac_rfl]
    exact hstep
  exact Int.add_le_add h1 h2


theorem bt2m_qLe_of_qEq {a b : RatV3} (h : qEq a b) : qLe a b := by
  simp only [qLe, qEq] at h ⊢
  exact Int.le_of_eq h

theorem bt2m_not_qLt_of_qLe {a b : RatV3} (hle : qLe a b) (hlt : qLt b a) : False := by
  simp only [qLe, qLt] at hle hlt
  omega

theorem bt2m_qLe_congr {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') (h : qLe a b) :
    qLe a' b' := by
  refine bt2_qLe_of_not_lt ?_
  intro hlt
  have hba : qLt b a :=
    (bt2_qLt_congr_right (bt2_qEq_symm h1)).mp
      ((bt2_qLt_congr_left (bt2_qEq_symm h2)).mp hlt)
  exact bt2m_not_qLt_of_qLe h hba

theorem bt2m_qNeg_add (a b : RatV3) : qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) := by
  simp only [qEq, qNeg, qAdd, Int.natCast_mul, Int.neg_mul, Int.neg_add, Int.add_mul]

theorem bt2m_qPos_le_add (z δ : RatV3) (hδ : qLt qZero δ) :
    qLe (bt2m_qPos (qAdd z δ)) (qAdd (bt2m_qPos z) δ) := by
  by_cases hz : qLt qZero z
  · rw [bt2m_qPos_pos (bt2_qAdd_lt_add hz hδ), bt2m_qPos_pos hz]
    exact bt2_qLe_of_not_lt (bt2_qLt_irrefl (qAdd z δ))
  · rw [bt2m_qPos_neg hz]
    by_cases hzδ : qLt qZero (qAdd z δ)
    · rw [bt2m_qPos_pos hzδ]
      exact bt2m_qLe_add_right (bt2_qLe_of_not_lt hz)
    · rw [bt2m_qPos_neg hzδ]
      have hδnum : (0 : Int) < δ.num := (bt2_qLt_zero_iff δ).mp hδ
      simp only [qLe, qAdd, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul]
      omega

theorem bt2m_qNegPart_le_add (z δ : RatV3) (hδ : qLt qZero δ) :
    qLe (bt2m_qNegPart z) (qAdd (bt2m_qNegPart (qAdd z δ)) δ) := by
  show qLe (bt2m_qPos (qNeg z)) (qAdd (bt2m_qPos (qNeg (qAdd z δ))) δ)
  have hstep : qEq (qAdd (qAdd (qNeg z) (qNeg δ)) δ) (qNeg z) :=
    bt2_qEq_trans (bt2_qAdd_assoc (qNeg z) (qNeg δ) δ)
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qEq_trans (bt2_qAdd_comm (qNeg δ) δ) (bt2_qAdd_neg δ)))
        (bt2_qAdd_zero (qNeg z)))
  by_cases hz : qLt qZero (qNeg z)
  · rw [bt2m_qPos_pos hz]
    by_cases hzδ : qLt qZero (qNeg (qAdd z δ))
    · rw [bt2m_qPos_pos hzδ]
      have heq : qEq (qAdd (qNeg (qAdd z δ)) δ) (qNeg z) :=
        bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_qNeg_add z δ)) hstep
      exact bt2m_qLe_of_qEq (bt2_qEq_symm heq)
    · rw [bt2m_qPos_neg hzδ]
      have hzle : qLe (qNeg (qAdd z δ)) qZero := bt2_qLe_of_not_lt hzδ
      have hle1 : qLe (qAdd (qNeg (qAdd z δ)) δ) (qAdd qZero δ) := bt2m_qLe_add_right hzle
      have heq : qEq (qNeg z) (qAdd (qNeg (qAdd z δ)) δ) :=
        bt2_qEq_symm (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_qNeg_add z δ)) hstep)
      exact bt2m_qLe_congr (bt2_qEq_symm heq) (bt2_qEq_refl (qAdd qZero δ)) hle1
  · rw [bt2m_qPos_neg hz]
    by_cases hzδ : qLt qZero (qNeg (qAdd z δ))
    · rw [bt2m_qPos_pos hzδ]
      have hlt0 : qLt (qAdd qZero qZero) (qAdd (qNeg (qAdd z δ)) δ) := bt2_qAdd_lt_add hzδ hδ
      have heq0 : qEq (qAdd qZero qZero) qZero :=
        bt2_qEq_trans (bt2_qAdd_comm qZero qZero) (bt2_qAdd_zero qZero)
      exact bt2m_qLe_of_lt ((bt2_qLt_congr_left heq0).mpr hlt0)
    · rw [bt2m_qPos_neg hzδ]
      have hδnum : (0 : Int) < δ.num := (bt2_qLt_zero_iff δ).mp hδ
      simp only [qLe, qAdd, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul]
      omega

theorem bt2m_qPos_le_of_lt {z M : RatV3} (h0 : qLt qZero M) (h : qLt z M) :
    qLe (bt2m_qPos z) M := by
  by_cases hz : qLt qZero z
  · rw [bt2m_qPos_pos hz]
    exact bt2m_qLe_of_lt h
  · rw [bt2m_qPos_neg hz]
    exact bt2m_qLe_of_lt h0

theorem bt2m_qNegPart_le_of_lt {z M : RatV3} (h0 : qLt qZero M) (h : qLt (qNeg M) z) :
    qLe (bt2m_qNegPart z) M := by
  have hneg : qLt (qNeg z) M :=
    (bt2_qLt_congr_right (bt2_qNeg_neg M)).mp (bt2_qNeg_lt_neg h)
  exact bt2m_qPos_le_of_lt h0 hneg


-- ---------------------------------------------------------------------------
-- the unit law: multiplying by one fixes a cut
-- ---------------------------------------------------------------------------
theorem bt2m_qSub_add_sub (x w eps : RatV3) :
    qEq (qSub (qAdd x w) eps) (qAdd x (qSub w eps)) :=
  bt2_qAdd_assoc x w (qNeg eps)

theorem bt2m_cLe_of_cEq {U V : Cut} (h : cEq U V) : cLe U V := fun q hq => (h q).mp hq

theorem bt2m_qOne_pos : qLt qZero qOne := by decide

theorem bt2m_qNegOne_neg : ¬ qLt qZero (qNeg qOne) := by decide

theorem bt2m_qOne_nonneg : qLe qZero qOne := bt2m_qLe_of_lt bt2m_qOne_pos

theorem bt2m_cPosPart_one : cEq (cPosPart one) (ofRat qOne) := by
  have h := bt2m_cPosPart_ofRat qOne
  have heq : qEq (bt2m_qPos qOne) qOne := by
    rw [bt2m_qPos_pos bt2m_qOne_pos]
  exact bt2_cEq_trans _ _ _ h (bt2m_ofRat_congr heq)

theorem bt2m_cPosPart_cNeg_one : cEq (cPosPart (cNeg one)) (ofRat qZero) := by
  have h := bt2m_cPosPart_cNeg_ofRat qOne
  have heq : qEq (bt2m_qPos (qNeg qOne)) qZero := by
    rw [bt2m_qPos_neg bt2m_qNegOne_neg]
  exact bt2_cEq_trans _ _ _ h (bt2m_ofRat_congr heq)

theorem bt2m_cAdd4_ofRat (A B C D : RatV3) :
    cEq (ofRat (qAdd A (qAdd B (qAdd C D))))
      (cAdd (ofRat A) (cAdd (ofRat B) (cAdd (ofRat C) (ofRat D)))) := by
  have h1 : cEq (ofRat (qAdd C D)) (cAdd (ofRat C) (ofRat D)) := T_BT_2_2_ofRat_add C D
  have h2 : cEq (ofRat (qAdd B (qAdd C D))) (cAdd (ofRat B) (ofRat (qAdd C D))) :=
    T_BT_2_2_ofRat_add B (qAdd C D)
  have h3 : cEq (cAdd (ofRat B) (ofRat (qAdd C D)))
      (cAdd (ofRat B) (cAdd (ofRat C) (ofRat D))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl (ofRat B)) h1
  have h4 : cEq (ofRat (qAdd A (qAdd B (qAdd C D))))
      (cAdd (ofRat A) (ofRat (qAdd B (qAdd C D)))) :=
    T_BT_2_2_ofRat_add A (qAdd B (qAdd C D))
  have h5 : cEq (cAdd (ofRat A) (ofRat (qAdd B (qAdd C D))))
      (cAdd (ofRat A) (cAdd (ofRat B) (cAdd (ofRat C) (ofRat D)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl (ofRat A)) (bt2_cEq_trans _ _ _ h2 h3)
  exact bt2_cEq_trans _ _ _ h4 h5

theorem bt2m_cMul_one_bracket (a : Cut) (x δ : RatV3)
    (hx : cLe (ofRat x) a) (hax : cLe a (ofRat (qAdd x δ))) :
    cLe (ofRat x) (cMul a one) ∧ cLe (cMul a one) (ofRat (qAdd x δ)) := by
  have hApos_in : cLe (ofRat (bt2m_qPos x)) (cPosPart a) :=
    bt2_cLe_of_cEq (bt2m_cPosPart_ofRat x) (bt2m_cPosPart_mono hx)
  have hApos_out : cLe (cPosPart a) (ofRat (bt2m_qPos (qAdd x δ))) :=
    bt2_cLe_of_cEq_right (bt2m_cPosPart_ofRat (qAdd x δ)) (bt2m_cPosPart_mono hax)
  have hnegbr := cNeg_bracket hx hax
  have hAneg_in : cLe (ofRat (bt2m_qNegPart (qAdd x δ))) (cPosPart (cNeg a)) :=
    bt2_cLe_of_cEq (bt2m_cPosPart_cNeg_ofRat (qAdd x δ))
      (bt2m_cPosPart_mono (bt2_cLe_of_cEq
        (T_BT_2_2_cEq_symm _ _ (bt2m_cNeg_ofRat (qAdd x δ))) hnegbr.1))
  have hAneg_out : cLe (cPosPart (cNeg a)) (ofRat (bt2m_qNegPart x)) :=
    bt2_cLe_of_cEq_right (bt2m_cPosPart_cNeg_ofRat x)
      (bt2m_cPosPart_mono (bt2_cLe_of_cEq_right
        (T_BT_2_2_cEq_symm _ _ (bt2m_cNeg_ofRat x)) hnegbr.2))
  have hrefl : cLe (ofRat qOne) (ofRat qOne) := bt2m_cLe_of_cEq (bt2_cEq_refl (ofRat qOne))
  have hP1r : cEq (cMulNonneg (cPosPart a) (cPosPart one)) (cMulNonneg (cPosPart a) (ofRat qOne)) :=
    bt2_cMulNonneg_congr (bt2_cEq_refl (cPosPart a)) bt2m_cPosPart_one
  have hP2z : cEq (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg one)))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr (bt2_cEq_refl (cPosPart a)) bt2m_cPosPart_cNeg_one))
      (bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq (bt2_cMulNonneg_zero_right (cPosPart a)))
        bt2_cNeg_zero_cut)
  have hP3r : cEq (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart one)))
      (cNeg (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne))) :=
    bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr (bt2_cEq_refl (cPosPart (cNeg a))) bt2m_cPosPart_one)
  have hP4z : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg one))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _ (bt2_cMulNonneg_congr (bt2_cEq_refl (cPosPart (cNeg a))) bt2m_cPosPart_cNeg_one)
      (bt2_cMulNonneg_zero_right (cPosPart (cNeg a)))
  have hrew : cEq (cMul a one)
      (cAdd (cMulNonneg (cPosPart a) (ofRat qOne))
        (cAdd (ofRat qZero)
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne))) (ofRat qZero)))) :=
    bt2_cAdd_congr_cEq hP1r (bt2_cAdd_congr_cEq hP2z (bt2_cAdd_congr_cEq hP3r hP4z))
  have hP1lo : cLe (ofRat (bt2m_qPos x)) (cMulNonneg (cPosPart a) (ofRat qOne)) := by
    have hmono := bt2m_cMulNonneg_mono hApos_in hrefl
    have hid : cEq (cMulNonneg (ofRat (bt2m_qPos x)) (ofRat qOne)) (ofRat (bt2m_qPos x)) :=
      bt2_cEq_trans _ _ _ (bt2m_cMulNonneg_ofRat (bt2m_qPos_nonneg x) bt2m_qOne_nonneg)
        (bt2m_ofRat_congr (bt2_qMul_one (bt2m_qPos x)))
    exact bt2_cLe_of_cEq hid hmono
  have hP1up : cLe (cMulNonneg (cPosPart a) (ofRat qOne)) (ofRat (bt2m_qPos (qAdd x δ))) := by
    have hmono := bt2m_cMulNonneg_mono hApos_out hrefl
    have hid : cEq (cMulNonneg (ofRat (bt2m_qPos (qAdd x δ))) (ofRat qOne))
        (ofRat (bt2m_qPos (qAdd x δ))) :=
      bt2_cEq_trans _ _ _ (bt2m_cMulNonneg_ofRat (bt2m_qPos_nonneg (qAdd x δ)) bt2m_qOne_nonneg)
        (bt2m_ofRat_congr (bt2_qMul_one (bt2m_qPos (qAdd x δ))))
    exact bt2_cLe_of_cEq_right hid hmono
  have hP3lo : cLe (ofRat (qNeg (bt2m_qNegPart x)))
      (cNeg (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne))) := by
    have hmono := bt2m_cMulNonneg_mono hAneg_out hrefl
    have hid : cEq (cMulNonneg (ofRat (bt2m_qNegPart x)) (ofRat qOne)) (ofRat (bt2m_qNegPart x)) :=
      bt2_cEq_trans _ _ _ (bt2m_cMulNonneg_ofRat (bt2m_qNegPart_nonneg x) bt2m_qOne_nonneg)
        (bt2m_ofRat_congr (bt2_qMul_one (bt2m_qNegPart x)))
    have hbound : cLe (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne))
        (ofRat (bt2m_qNegPart x)) := bt2_cLe_of_cEq_right hid hmono
    exact bt2_cLe_of_cEq (bt2m_cNeg_ofRat (bt2m_qNegPart x)) (bt2m_cNeg_anti hbound)
  have hP3up : cLe (cNeg (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne)))
      (ofRat (qNeg (bt2m_qNegPart (qAdd x δ)))) := by
    have hmono := bt2m_cMulNonneg_mono hAneg_in hrefl
    have hid : cEq (cMulNonneg (ofRat (bt2m_qNegPart (qAdd x δ))) (ofRat qOne))
        (ofRat (bt2m_qNegPart (qAdd x δ))) :=
      bt2_cEq_trans _ _ _ (bt2m_cMulNonneg_ofRat (bt2m_qNegPart_nonneg (qAdd x δ)) bt2m_qOne_nonneg)
        (bt2m_ofRat_congr (bt2_qMul_one (bt2m_qNegPart (qAdd x δ))))
    have hceq : cEq (cNeg (cMulNonneg (ofRat (bt2m_qNegPart (qAdd x δ))) (ofRat qOne)))
        (ofRat (qNeg (bt2m_qNegPart (qAdd x δ)))) :=
      bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq hid) (bt2m_cNeg_ofRat (bt2m_qNegPart (qAdd x δ)))
    exact bt2_cLe_of_cEq_right hceq (bt2m_cNeg_anti hmono)
  have hzrefl : cLe (ofRat qZero) (ofRat qZero) := bt2m_cLe_of_cEq (bt2_cEq_refl (ofRat qZero))
  have hloQ : cLe (cAdd (ofRat (bt2m_qPos x))
      (cAdd (ofRat qZero) (cAdd (ofRat (qNeg (bt2m_qNegPart x))) (ofRat qZero))))
      (cAdd (cMulNonneg (cPosPart a) (ofRat qOne))
        (cAdd (ofRat qZero)
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne))) (ofRat qZero)))) :=
    bt2m_cAdd_mono hP1lo (bt2m_cAdd_mono hzrefl (bt2m_cAdd_mono hP3lo hzrefl))
  have hupQ : cLe (cAdd (cMulNonneg (cPosPart a) (ofRat qOne))
        (cAdd (ofRat qZero)
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (ofRat qOne))) (ofRat qZero))))
      (cAdd (ofRat (bt2m_qPos (qAdd x δ)))
        (cAdd (ofRat qZero) (cAdd (ofRat (qNeg (bt2m_qNegPart (qAdd x δ)))) (ofRat qZero)))) :=
    bt2m_cAdd_mono hP1up (bt2m_cAdd_mono hzrefl (bt2m_cAdd_mono hP3up hzrefl))
  have hval : qEq (qAdd (bt2m_qPos x) (qAdd qZero (qAdd (qNeg (bt2m_qNegPart x)) qZero))) x := by
    have h1 : qEq (qAdd (qNeg (bt2m_qNegPart x)) qZero) (qNeg (bt2m_qNegPart x)) :=
      bt2_qAdd_zero (qNeg (bt2m_qNegPart x))
    have h2 : qEq (qAdd qZero (qAdd (qNeg (bt2m_qNegPart x)) qZero)) (qNeg (bt2m_qNegPart x)) :=
      bt2_qEq_trans (bt2_qAdd_congr_right h1)
        (bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg (bt2m_qNegPart x)))
          (bt2_qAdd_zero (qNeg (bt2m_qNegPart x))))
    exact bt2_qEq_trans (bt2_qAdd_congr_right h2) (bt2m_posPart_sub_self x)
  have hval2 : qEq (qAdd (bt2m_qPos (qAdd x δ)) (qAdd qZero (qAdd (qNeg (bt2m_qNegPart (qAdd x δ))) qZero)))
      (qAdd x δ) := by
    have h1 : qEq (qAdd (qNeg (bt2m_qNegPart (qAdd x δ))) qZero) (qNeg (bt2m_qNegPart (qAdd x δ))) :=
      bt2_qAdd_zero (qNeg (bt2m_qNegPart (qAdd x δ)))
    have h2 : qEq (qAdd qZero (qAdd (qNeg (bt2m_qNegPart (qAdd x δ))) qZero))
        (qNeg (bt2m_qNegPart (qAdd x δ))) :=
      bt2_qEq_trans (bt2_qAdd_congr_right h1)
        (bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg (bt2m_qNegPart (qAdd x δ))))
          (bt2_qAdd_zero (qNeg (bt2m_qNegPart (qAdd x δ)))))
    exact bt2_qEq_trans (bt2_qAdd_congr_right h2) (bt2m_posPart_sub_self (qAdd x δ))
  have hlofin : cEq (cAdd (ofRat (bt2m_qPos x))
      (cAdd (ofRat qZero) (cAdd (ofRat (qNeg (bt2m_qNegPart x))) (ofRat qZero)))) (ofRat x) :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cEq_symm _ _ (bt2m_cAdd4_ofRat (bt2m_qPos x) qZero (qNeg (bt2m_qNegPart x)) qZero))
      (bt2m_ofRat_congr hval)
  have hupfin : cEq (cAdd (ofRat (bt2m_qPos (qAdd x δ)))
      (cAdd (ofRat qZero) (cAdd (ofRat (qNeg (bt2m_qNegPart (qAdd x δ)))) (ofRat qZero))))
      (ofRat (qAdd x δ)) :=
    bt2_cEq_trans _ _ _
      (T_BT_2_2_cEq_symm _ _ (bt2m_cAdd4_ofRat (bt2m_qPos (qAdd x δ)) qZero (qNeg (bt2m_qNegPart (qAdd x δ))) qZero))
      (bt2m_ofRat_congr hval2)
  exact ⟨bt2_cLe_of_cEq hlofin (bt2_cLe_of_cEq_right (T_BT_2_2_cEq_symm _ _ hrew) hloQ),
    bt2_cLe_of_cEq (T_BT_2_2_cEq_symm _ _ hrew) (bt2_cLe_of_cEq_right hupfin hupQ)⟩


theorem T_BT_2_2_cMul_one (a : Cut) : T_BT_2_2_cMul_one_stmt a := by
  intro ha
  have hcut : IsCut a := ha.1
  have hnmA : no_max (cMul a one) :=
    T_BT_2_2_cMul_no_max a one hcut (T_BT_2_2_ofRat_isCut qOne)
  have hnmB : no_max a := hcut.2.2.2.2
  refine cEq_of_near hnmA hnmB ?_
  intro eps heps
  obtain ⟨x0, hx0⟩ := hcut.2.1
  obtain ⟨M, hM⟩ := hcut.2.2.1
  have hδp : qLt qZero (qMul qHalf eps) := (bt2_qLt_zero_half eps).mpr heps
  obtain ⟨x, hxlo, hxhi, _hxx0, _hxM⟩ :=
    locate_bracket_bdd a ha x0 M (qMul qHalf eps) hx0 hM hδp
  have hwpos : qLt qZero (qMul qHalf (qMul qHalf eps)) := (bt2_qLt_zero_half (qMul qHalf eps)).mpr hδp
  have hwδ : qLt (qMul qHalf (qMul qHalf eps)) (qMul qHalf eps) := bt2_qHalf_lt_self hδp
  have hδeps : qLt (qMul qHalf eps) eps := bt2_qHalf_lt_self heps
  have hweps : qLt (qMul qHalf (qMul qHalf eps)) eps := bt2_qLt_trans hwδ hδeps
  obtain ⟨hb1, hb2⟩ := bt2m_cMul_one_bracket a x (qMul qHalf eps) hxlo hxhi
  refine ⟨qAdd x (qMul qHalf (qMul qHalf eps)), ?_, ?_, ?_, ?_⟩
  · have hle : qLe (qSub (qAdd x (qMul qHalf (qMul qHalf eps))) eps) x := by
      have hneg : qLt (qSub (qMul qHalf (qMul qHalf eps)) eps) qZero :=
        bt2_qSub_lt_zero hweps
      have hstep : qLt (qAdd x (qSub (qMul qHalf (qMul qHalf eps)) eps)) (qAdd x qZero) :=
        bt2_qLt_add_left hneg
      have hlast : qLt (qSub (qAdd x (qMul qHalf (qMul qHalf eps))) eps) x := by
        have heq1 : qEq (qSub (qAdd x (qMul qHalf (qMul qHalf eps))) eps)
            (qAdd x (qSub (qMul qHalf (qMul qHalf eps)) eps)) :=
          bt2m_qSub_add_sub x (qMul qHalf (qMul qHalf eps)) eps
        have heq2 : qEq (qAdd x qZero) x := bt2_qAdd_zero x
        exact (bt2_qLt_congr_left heq1).mpr ((bt2_qLt_congr_right heq2).mp hstep)
      exact bt2m_qLe_of_lt hlast
    exact T_BT_2_2_cLe_trans _ _ _ (T_BT_2_2_ofRat_le _ _ hle) hb1
  · have hle : qLe (qAdd x (qMul qHalf eps)) (qAdd (qAdd x (qMul qHalf (qMul qHalf eps))) eps) := by
      have hepsw : qLt eps (qAdd (qMul qHalf (qMul qHalf eps)) eps) :=
        (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero eps)
          (bt2_qAdd_zero eps))).mp (bt2_qLt_add_right (c := eps) hwpos)
      have h1 : qLe (qAdd x (qMul qHalf eps))
          (qAdd x (qAdd (qMul qHalf (qMul qHalf eps)) eps)) :=
        bt2m_qLe_add_left (bt2m_qLe_of_lt (bt2_qLt_trans hδeps hepsw))
      have heq : qEq (qAdd x (qAdd (qMul qHalf (qMul qHalf eps)) eps))
          (qAdd (qAdd x (qMul qHalf (qMul qHalf eps))) eps) :=
        bt2_qEq_symm (bt2_qAdd_assoc x (qMul qHalf (qMul qHalf eps)) eps)
      exact bt2m_qLe_congr (bt2_qEq_refl _) heq h1
    exact T_BT_2_2_cLe_trans _ _ _ hb2 (T_BT_2_2_ofRat_le _ _ hle)
  · have hle : qLe (qSub (qAdd x (qMul qHalf (qMul qHalf eps))) eps) x := by
      have hneg : qLt (qSub (qMul qHalf (qMul qHalf eps)) eps) qZero :=
        bt2_qSub_lt_zero hweps
      have hstep : qLt (qAdd x (qSub (qMul qHalf (qMul qHalf eps)) eps)) (qAdd x qZero) :=
        bt2_qLt_add_left hneg
      have heq1 : qEq (qSub (qAdd x (qMul qHalf (qMul qHalf eps))) eps)
          (qAdd x (qSub (qMul qHalf (qMul qHalf eps)) eps)) :=
        bt2m_qSub_add_sub x (qMul qHalf (qMul qHalf eps)) eps
      have heq2 : qEq (qAdd x qZero) x := bt2_qAdd_zero x
      exact bt2m_qLe_of_lt
        ((bt2_qLt_congr_left heq1).mpr ((bt2_qLt_congr_right heq2).mp hstep))
    exact T_BT_2_2_cLe_trans _ _ _ (T_BT_2_2_ofRat_le _ _ hle) hxlo
  · have hle : qLe (qAdd x (qMul qHalf eps)) (qAdd (qAdd x (qMul qHalf (qMul qHalf eps))) eps) := by
      have hepsw : qLt eps (qAdd (qMul qHalf (qMul qHalf eps)) eps) :=
        (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero eps)
          (bt2_qAdd_zero eps))).mp (bt2_qLt_add_right (c := eps) hwpos)
      have h1 : qLe (qAdd x (qMul qHalf eps))
          (qAdd x (qAdd (qMul qHalf (qMul qHalf eps)) eps)) :=
        bt2m_qLe_add_left (bt2m_qLe_of_lt (bt2_qLt_trans hδeps hepsw))
      have heq : qEq (qAdd x (qAdd (qMul qHalf (qMul qHalf eps)) eps))
          (qAdd (qAdd x (qMul qHalf (qMul qHalf eps))) eps) :=
        bt2_qEq_symm (bt2_qAdd_assoc x (qMul qHalf (qMul qHalf eps)) eps)
      exact bt2m_qLe_congr (bt2_qEq_refl _) heq h1
    exact T_BT_2_2_cLe_trans _ _ _ hxhi (T_BT_2_2_ofRat_le _ _ hle)


-- ---------------------------------------------------------------------------
-- product and difference bounds for the general sandwich
-- ---------------------------------------------------------------------------
theorem bt2m_qLe_mul_right {a b c : RatV3} (h : qLe a b) (hc : qLe qZero c) :
    qLe (qMul a c) (qMul b c) := by
  have hc0 : (0 : Int) ≤ c.num := by
    simpa only [qLe, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using hc
  have hd : (0 : Int) ≤ (c.den : Int) := by have := c.den_pos; omega
  have hmul : (0 : Int) ≤ c.num * (c.den : Int) := Int.mul_nonneg hc0 hd
  simp only [qLe, qMul, Int.natCast_mul] at h ⊢
  have h' : (a.num * (b.den : Int)) * (c.num * (c.den : Int))
      ≤ (b.num * (a.den : Int)) * (c.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h hmul
  rw [show (a.num * (b.den : Int)) * (c.num * (c.den : Int))
        = (a.num * c.num) * ((b.den : Int) * (c.den : Int)) from by ac_rfl,
      show (b.num * (a.den : Int)) * (c.num * (c.den : Int))
        = (b.num * c.num) * ((a.den : Int) * (c.den : Int)) from by ac_rfl] at h'
  exact h'

theorem bt2m_qLe_mul_left {a b c : RatV3} (h : qLe a b) (hc : qLe qZero c) :
    qLe (qMul c a) (qMul c b) := by
  have h1 : qLe (qMul a c) (qMul b c) := bt2m_qLe_mul_right h hc
  exact bt2m_qLe_congr (bt2_qMul_comm a c) (bt2_qMul_comm b c) h1

theorem bt2m_qLe_sub_of_add {a b c : RatV3} (h : qLe a (qAdd b c)) : qLe (qSub a b) c := by
  refine bt2_qLe_of_not_lt ?_
  intro hlt
  have h1 : qLt (qAdd b c) (qAdd b (qSub a b)) := bt2_qLt_add_left hlt
  have h2 : qEq (qAdd b (qSub a b)) a := bt2_qAdd_sub_self b a
  exact bt2m_not_qLt_of_qLe h ((bt2_qLt_congr_right h2).mp h1)

theorem bt2m_qLe_zero_sub {a b : RatV3} (h : qLe a b) : qLe qZero (qSub b a) := by
  refine bt2_qLe_of_not_lt ?_
  intro hlt
  have h1 : qLt (qAdd a (qSub b a)) (qAdd a qZero) := bt2_qLt_add_left hlt
  have h2 : qEq (qAdd a (qSub b a)) b := bt2_qAdd_sub_self a b
  have h3 : qLt b a := (bt2_qLt_congr_right (bt2_qAdd_zero a)).mp ((bt2_qLt_congr_left h2).mp h1)
  exact bt2m_not_qLt_of_qLe h h3

theorem bt2m_qLe_self_add {a d : RatV3} (hd : qLe qZero d) : qLe a (qAdd a d) :=
  bt2m_qLe_congr (bt2_qAdd_zero a) (bt2_qEq_refl (qAdd a d)) (bt2m_qLe_add_left hd)

theorem bt2m_qLe_of_le_of_add {a b d : RatV3} (h : qLe a b) (hd : qLe qZero d) :
    qLe a (qAdd b d) :=
  bt2_qLe_trans h (bt2m_qLe_self_add hd)

theorem bt2m_prod_bound {f g δ M : RatV3} (hδ0 : qLe qZero δ) (hfg : qLe f δ)
    (hg0 : qLe qZero g) (hgd : qLe g M) : qLe (qMul f g) (qMul δ M) :=
  bt2_qLe_trans (bt2m_qLe_mul_right hfg hg0) (bt2m_qLe_mul_left hgd hδ0)

theorem bt2m_prod_bound2 {f g δ M : RatV3} (hδ0 : qLe qZero δ) (hfg : qLe f δ)
    (hg0 : qLe qZero g) (hgM : qLe g (qAdd M δ)) (hδM : qLe δ M) :
    qLe (qMul f g) (qAdd (qMul M δ) (qMul M δ)) := by
  have h1 : qLe (qMul f g) (qMul δ (qAdd M δ)) :=
    bt2_qLe_trans (bt2m_qLe_mul_right hfg hg0) (bt2m_qLe_mul_left hgM hδ0)
  have h3 : qLe (qMul δ (qAdd M δ)) (qAdd (qMul δ M) (qMul δ δ)) :=
    bt2m_qLe_of_qEq (bt2_qMul_distrib δ M δ)
  have h4 : qLe (qMul δ δ) (qMul M δ) := bt2m_qLe_mul_right hδM hδ0
  have h4b : qLe (qMul δ M) (qMul M δ) := bt2m_qLe_of_qEq (bt2_qMul_comm δ M)
  have h5 : qLe (qAdd (qMul δ M) (qMul δ δ)) (qAdd (qMul M δ) (qMul δ δ)) :=
    bt2m_qLe_add_right h4b
  have h6 : qLe (qAdd (qMul M δ) (qMul δ δ)) (qAdd (qMul M δ) (qMul M δ)) :=
    bt2m_qLe_add_left h4
  exact bt2_qLe_trans h1 (bt2_qLe_trans h3 (bt2_qLe_trans h5 h6))


-- ---------------------------------------------------------------------------
-- the general sandwich: the two rational ends of the product of bracketed cuts
-- ---------------------------------------------------------------------------
set_option linter.unusedSimpArgs false in
theorem bt2m_v_mul_sub_right (a b c : RatV3) : qEq (qSub (qMul a c) (qMul b c)) (qMul (qSub a b) c) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_left_neg, Int.neg_zero, Int.add_zero,
    Int.zero_add]

set_option linter.unusedSimpArgs false in
theorem bt2m_v_mul_sub_left (c a b : RatV3) : qEq (qSub (qMul c a) (qMul c b)) (qMul c (qSub a b)) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_left_neg, Int.neg_zero, Int.add_zero,
    Int.zero_add]

set_option linter.unusedSimpArgs false in
theorem bt2m_v_sub_cancel {a X Y : RatV3} : qEq (qSub (qAdd a X) (qAdd a Y)) (qSub X Y) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2m_v_sub_split {X1 X2 Y1 Y2 : RatV3} :
    qEq (qSub (qAdd X1 X2) (qAdd Y1 Y2)) (qAdd (qSub X1 Y1) (qSub X2 Y2)) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2m_v_neg_sub {a b : RatV3} : qEq (qSub (qNeg a) (qNeg b)) (qSub b a) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2m_v_split_diff (a b c d : RatV3) :
    qEq (qSub (qMul a b) (qMul c d))
      (qAdd (qSub (qMul a b) (qMul a d)) (qSub (qMul a d) (qMul c d))) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega


theorem bt2m_v_lo_chain (P Q N Nq P' Q' N' Nq' : RatV3) :
    qEq (qSub (qAdd (qMul P Q) (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq))))
        (qAdd (qMul P Q) (qAdd (qNeg (qMul P' Nq)) (qAdd (qNeg (qMul N Q')) (qMul N' Nq')))))
      (qAdd (qMul (qSub P' P) Nq)
        (qAdd (qMul N (qSub Q' Q))
          (qAdd (qMul N (qSub Nq Nq')) (qMul (qSub N N') Nq')))) := by
  have h1 : qEq (qSub (qAdd (qMul P Q) (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq))))
        (qAdd (qMul P Q) (qAdd (qNeg (qMul P' Nq)) (qAdd (qNeg (qMul N Q')) (qMul N' Nq')))))
      (qSub (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))
        (qAdd (qNeg (qMul P' Nq)) (qAdd (qNeg (qMul N Q')) (qMul N' Nq')))) :=
    bt2m_v_sub_cancel
  have h3 : qEq (qSub (qNeg (qMul P Nq)) (qNeg (qMul P' Nq))) (qMul (qSub P' P) Nq) :=
    bt2_qEq_trans bt2m_v_neg_sub (bt2m_v_mul_sub_right P' P Nq)
  have h5 : qEq (qSub (qNeg (qMul N Q)) (qNeg (qMul N Q'))) (qMul N (qSub Q' Q)) :=
    bt2_qEq_trans bt2m_v_neg_sub (bt2m_v_mul_sub_left N Q' Q)
  have h6 : qEq (qSub (qMul N Nq) (qMul N' Nq'))
      (qAdd (qMul N (qSub Nq Nq')) (qMul (qSub N N') Nq')) :=
    bt2_qEq_trans (bt2m_v_split_diff N Nq N' Nq')
      (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_v_mul_sub_left N Nq Nq'))
        (bt2_qAdd_congr_right (bt2m_v_mul_sub_right N N' Nq')))
  have h4 : qEq (qSub (qAdd (qNeg (qMul N Q)) (qMul N Nq))
        (qAdd (qNeg (qMul N Q')) (qMul N' Nq')))
      (qAdd (qSub (qNeg (qMul N Q)) (qNeg (qMul N Q')))
        (qSub (qMul N Nq) (qMul N' Nq'))) :=
    bt2m_v_sub_split
  have h4' : qEq (qSub (qAdd (qNeg (qMul N Q)) (qMul N Nq))
        (qAdd (qNeg (qMul N Q')) (qMul N' Nq')))
      (qAdd (qMul N (qSub Q' Q))
        (qAdd (qMul N (qSub Nq Nq')) (qMul (qSub N N') Nq'))) :=
    bt2_qEq_trans h4
      (bt2_qEq_trans (bt2_qAdd_congr_left h5) (bt2_qAdd_congr_right h6))
  have h2 : qEq (qSub (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))
        (qAdd (qNeg (qMul P' Nq)) (qAdd (qNeg (qMul N Q')) (qMul N' Nq'))))
      (qAdd (qSub (qNeg (qMul P Nq)) (qNeg (qMul P' Nq)))
        (qSub (qAdd (qNeg (qMul N Q)) (qMul N Nq))
          (qAdd (qNeg (qMul N Q')) (qMul N' Nq')))) :=
    bt2m_v_sub_split
  have h2' : qEq (qSub (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))
        (qAdd (qNeg (qMul P' Nq)) (qAdd (qNeg (qMul N Q')) (qMul N' Nq'))))
      (qAdd (qMul (qSub P' P) Nq)
        (qAdd (qMul N (qSub Q' Q))
          (qAdd (qMul N (qSub Nq Nq')) (qMul (qSub N N') Nq')))) :=
    bt2_qEq_trans h2
      (bt2_qEq_trans (bt2_qAdd_congr_left h3) (bt2_qAdd_congr_right h4'))
  exact bt2_qEq_trans h1 h2'


set_option linter.unusedSimpArgs false in
theorem bt2m_v_sub_congr_left {a b c : RatV3} (h : qEq a b) : qEq (qSub a c) (qSub b c) := by
  have hh : a.num * (b.den : Int) = b.num * (a.den : Int) := h
  have hm : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
      = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by rw [hh]
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add] at ⊢
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hm ⊢
  omega

def bt2m_lo (x y δ : RatV3) : RatV3 :=
  qAdd (qMul (bt2m_qPos x) (bt2m_qPos y))
    (qAdd (qNeg (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y)))
      (qAdd (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ))))
        (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qNegPart (qAdd y δ)))))

def bt2m_hi (x y δ : RatV3) : RatV3 :=
  qAdd (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ)))
    (qAdd (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ))))
      (qAdd (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y)))
        (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))))

theorem bt2m_v_lo_decomp (x y δ : RatV3) :
    qEq (qSub (qMul x y) (bt2m_lo x y δ))
      (qAdd (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qNegPart y))
        (qAdd (qMul (bt2m_qNegPart x) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
          (qAdd (qMul (bt2m_qNegPart x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
            (qMul (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ)))
              (bt2m_qNegPart (qAdd y δ)))))) := by
  have hid : qEq (qAdd (qMul (bt2m_qPos x) (bt2m_qPos y))
      (qAdd (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart y)))
        (qAdd (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos y)))
          (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))))) (qMul x y) := bt2m_posPart_identity x y
  have h1 : qEq (qSub (qMul x y) (bt2m_lo x y δ))
      (qSub (qAdd (qMul (bt2m_qPos x) (bt2m_qPos y))
        (qAdd (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart y)))
          (qAdd (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos y)))
            (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))))) (bt2m_lo x y δ)) :=
    bt2m_v_sub_congr_left (bt2_qEq_symm hid)
  exact bt2_qEq_trans h1 (bt2m_v_lo_chain _ _ _ _ _ _ _ _)


theorem bt2m_v_qLe_sub_swap {a b c : RatV3} (h : qLe (qSub a b) c) : qLe (qSub a c) b := by
  have h1 : qLe (qAdd (qSub a b) b) (qAdd c b) := bt2m_qLe_add_right h
  have h2 : qEq (qAdd (qSub a b) b) a :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub a b) b) (bt2_qAdd_sub_self b a)
  have h3 : qLe a (qAdd c b) := bt2m_qLe_congr h2 (bt2_qEq_refl _) h1
  exact bt2m_qLe_sub_of_add h3

set_option linter.unusedSimpArgs false in
theorem bt2m_v_one_mul (X : RatV3) : qEq (qMul qOne X) X :=
  bt2_qEq_trans (bt2_qMul_comm qOne X) (bt2_qMul_one X)

theorem bt2m_v_four_fold (X : RatV3) :
    qEq (qAdd X (qAdd X (qAdd X X))) (qMul (qOfInt (4 : Int)) X) := by
  have h4 : qEq (qOfInt (4 : Int)) (qAdd (qOfInt (2 : Int)) (qOfInt (2 : Int))) := by
    simp only [qEq, qOfInt, qAdd]
    decide
  have h2 : qEq (qOfInt (2 : Int)) (qAdd qOne qOne) := by
    simp only [qEq, qOfInt, qAdd, qOne]
    decide
  have hB : qEq (qMul (qOfInt (2 : Int)) X) (qAdd X X) :=
    bt2_qEq_trans (bt2_qMul_congr_left h2)
      (bt2_qEq_trans (bt2m_qAdd_mul qOne qOne X)
        (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_v_one_mul X))
          (bt2_qAdd_congr_right (bt2m_v_one_mul X))))
  have hA : qEq (qMul (qOfInt (4 : Int)) X) (qAdd (qMul (qOfInt (2 : Int)) X) (qMul (qOfInt (2 : Int)) X)) :=
    bt2_qEq_trans (bt2_qMul_congr_left h4) (bt2m_qAdd_mul (qOfInt (2 : Int)) (qOfInt (2 : Int)) X)
  have hAB : qEq (qMul (qOfInt (4 : Int)) X) (qAdd (qAdd X X) (qAdd X X)) :=
    bt2_qEq_trans hA
      (bt2_qEq_trans (bt2_qAdd_congr_left (b := qMul (qOfInt (2 : Int)) X) hB)
        (bt2_qAdd_congr_right (a := qAdd X X) hB))
  have hAC : qEq (qAdd (qAdd X X) (qAdd X X)) (qAdd X (qAdd X (qAdd X X))) :=
    bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_comm X X)) (bt2_qAdd_assoc X X (qAdd X X))
  exact bt2_qEq_symm (bt2_qEq_trans hAB hAC)

theorem bt2m_v_4_le_8 : qLe (qOfInt (4 : Int)) (qOfInt (8 : Int)) := by
  simp only [qLe, qOfInt]
  omega

theorem bt2m_v_qLe_add2 {a a' b b' : RatV3} (h1 : qLe a a') (h2 : qLe b b') :
    qLe (qAdd a b) (qAdd a' b') :=
  bt2_qLe_trans (bt2m_qLe_add_right h1) (bt2m_qLe_add_left h2)

theorem bt2m_v_prod_bound_c {f g δ M : RatV3} (hδ0 : qLe qZero δ) (hfg : qLe f δ)
    (hg0 : qLe qZero g) (hgd : qLe g M) : qLe (qMul g f) (qMul M δ) :=
  bt2m_qLe_congr (bt2_qMul_comm f g) (bt2_qMul_comm δ M) (bt2m_prod_bound hδ0 hfg hg0 hgd)

theorem bt2m_v_lo_bound (x y δ M : RatV3) (hδ : qLt qZero δ) (_hδM : qLt δ M) (hM0 : qLt qZero M)
    (_hxM : qLt x M) (hxM' : qLt (qNeg M) x) (_hyM : qLt y M) (hyM' : qLt (qNeg M) y) :
    qLe (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) (bt2m_lo x y δ) := by
  have hδ0 : qLe qZero δ := bt2m_qLe_of_lt hδ
  have hMδ0 : qLe qZero (qMul M δ) := bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt hM0) hδ0
  have hPxσ : qLe (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) δ :=
    bt2m_qLe_sub_of_add (bt2m_qPos_le_add x δ hδ)
  have hPyσ : qLe (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)) δ :=
    bt2m_qLe_sub_of_add (bt2m_qPos_le_add y δ hδ)
  have hNxσ : qLe (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ))) δ :=
    bt2m_qLe_sub_of_add (bt2m_qNegPart_le_add x δ hδ)
  have hNyσ : qLe (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))) δ :=
    bt2m_qLe_sub_of_add (bt2m_qNegPart_le_add y δ hδ)
  have hNyM : qLe (bt2m_qNegPart y) M := bt2m_qNegPart_le_of_lt (z := y) hM0 hyM'
  have hNxM : qLe (bt2m_qNegPart x) M := bt2m_qNegPart_le_of_lt (z := x) hM0 hxM'
  have hyδM : qLt (qNeg M) (qAdd y δ) := by
    have h2 : qLt y (qAdd y δ) := by
      have h0 : qLt (qAdd y qZero) (qAdd y δ) := bt2_qLt_add_left hδ
      exact (bt2_qLt_congr_left (bt2_qAdd_zero y)).mp h0
    exact bt2_qLt_trans hyM' h2
  have hxδM : qLt (qNeg M) (qAdd x δ) := by
    have h2 : qLt x (qAdd x δ) := by
      have h0 : qLt (qAdd x qZero) (qAdd x δ) := bt2_qLt_add_left hδ
      exact (bt2_qLt_congr_left (bt2_qAdd_zero x)).mp h0
    exact bt2_qLt_trans hxM' h2
  have hNyσM : qLe (bt2m_qNegPart (qAdd y δ)) M := bt2m_qNegPart_le_of_lt (z := qAdd y δ) hM0 hyδM
  have hT1 : qLe (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qNegPart y))
      (qMul δ M) := bt2m_prod_bound hδ0 hPxσ (bt2m_qNegPart_nonneg y) hNyM
  have hT2 : qLe (qMul (bt2m_qNegPart x) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
      (qMul M δ) := bt2m_v_prod_bound_c hδ0 hPyσ (bt2m_qNegPart_nonneg x) hNxM
  have hT3 : qLe (qMul (bt2m_qNegPart x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
      (qMul M δ) := bt2m_v_prod_bound_c hδ0 hNyσ (bt2m_qNegPart_nonneg x) hNxM
  have hT4 : qLe (qMul (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ)))
      (bt2m_qNegPart (qAdd y δ))) (qMul M δ) :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qMul_comm δ M)
      (bt2m_prod_bound hδ0 hNxσ (bt2m_qNegPart_nonneg (qAdd y δ)) hNyσM)
  have hrest : qLe (qAdd (qMul (bt2m_qNegPart x) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
        (qAdd (qMul (bt2m_qNegPart x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
          (qMul (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ)))
            (bt2m_qNegPart (qAdd y δ)))))
      (qAdd (qMul M δ) (qAdd (qMul M δ) (qMul M δ))) :=
    bt2m_v_qLe_add2 hT2 (bt2m_v_qLe_add2 hT3 hT4)
  have hsum : qLe (qAdd (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qNegPart y))
        (qAdd (qMul (bt2m_qNegPart x) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
          (qAdd (qMul (bt2m_qNegPart x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
            (qMul (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ)))
              (bt2m_qNegPart (qAdd y δ))))))
      (qAdd (qMul δ M) (qAdd (qMul M δ) (qAdd (qMul M δ) (qMul M δ)))) :=
    bt2m_v_qLe_add2 hT1 hrest
  have hfold : qEq (qAdd (qMul δ M) (qAdd (qMul M δ) (qAdd (qMul M δ) (qMul M δ))))
      (qMul (qOfInt (4 : Int)) (qMul M δ)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qMul_comm δ M)) (bt2m_v_four_fold (qMul M δ))
  have h48 : qLe (qMul (qOfInt (4 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ)) :=
    bt2m_qLe_mul_right bt2m_v_4_le_8 hMδ0
  have hD : qLe (qSub (qMul x y) (bt2m_lo x y δ)) (qMul (qOfInt (8 : Int)) (qMul M δ)) :=
    bt2m_qLe_congr (bt2_qEq_symm (bt2m_v_lo_decomp x y δ)) (bt2_qEq_refl _)
      (bt2_qLe_trans (bt2m_qLe_congr (bt2_qEq_refl _) hfold hsum) h48)
  exact bt2m_v_qLe_sub_swap hD


set_option linter.unusedSimpArgs false in
theorem bt2m_v_sub_self (a : RatV3) : qEq (qSub a a) qZero := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, qZero, Int.natCast_mul, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2m_v_sub_congr_right {a b c : RatV3} (h : qEq a b) : qEq (qSub c a) (qSub c b) := by
  have hh : a.num * (b.den : Int) = b.num * (a.den : Int) := h
  have hm : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
      = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by rw [hh]
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add] at ⊢
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hm ⊢
  omega

theorem bt2m_v_hi_chain (P Q N Nq P' Q' N' Nq' : RatV3) :
    qEq (qSub (qAdd (qMul P' Q') (qAdd (qNeg (qMul P Nq')) (qAdd (qNeg (qMul N' Q)) (qMul N Nq))))
        (qAdd (qMul P Q) (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))))
      (qAdd (qAdd (qMul P' (qSub Q' Q)) (qMul (qSub P' P) Q))
        (qAdd (qMul P (qSub Nq Nq')) (qMul Q (qSub N N')))) := by
  have hzz : qEq (qSub (qMul N Nq) (qMul N Nq)) qZero := bt2m_v_sub_self (qMul N Nq)
  have hB1 : qEq (qSub (qNeg (qMul P Nq')) (qNeg (qMul P Nq))) (qMul P (qSub Nq Nq')) :=
    bt2_qEq_trans bt2m_v_neg_sub (bt2m_v_mul_sub_left P Nq Nq')
  have hB2 : qEq (qSub (qNeg (qMul N' Q)) (qNeg (qMul N Q))) (qMul Q (qSub N N')) :=
    bt2_qEq_trans bt2m_v_neg_sub
      (bt2_qEq_trans (bt2m_v_mul_sub_right N N' Q) (bt2_qMul_comm (qSub N N') Q))
  have hA : qEq (qSub (qMul P' Q') (qMul P Q))
      (qAdd (qMul P' (qSub Q' Q)) (qMul (qSub P' P) Q)) :=
    bt2_qEq_trans (bt2m_v_split_diff P' Q' P Q)
      (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_v_mul_sub_left P' Q' Q))
        (bt2_qAdd_congr_right (bt2m_v_mul_sub_right P' P Q)))
  have hB : qEq (qSub (qAdd (qNeg (qMul P Nq')) (qAdd (qNeg (qMul N' Q)) (qMul N Nq)))
        (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq))))
      (qAdd (qAdd (qMul P (qSub Nq Nq')) (qMul Q (qSub N N'))) qZero) := by
    have hs1 : qEq (qSub (qAdd (qNeg (qMul P Nq')) (qAdd (qNeg (qMul N' Q)) (qMul N Nq)))
          (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq))))
        (qAdd (qSub (qNeg (qMul P Nq')) (qNeg (qMul P Nq)))
          (qSub (qAdd (qNeg (qMul N' Q)) (qMul N Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))) :=
      bt2m_v_sub_split
    have hs2 : qEq (qSub (qAdd (qNeg (qMul N' Q)) (qMul N Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))
        (qAdd (qSub (qNeg (qMul N' Q)) (qNeg (qMul N Q))) (qSub (qMul N Nq) (qMul N Nq))) :=
      bt2m_v_sub_split
    have hs3 : qEq (qAdd (qSub (qNeg (qMul N' Q)) (qNeg (qMul N Q))) (qSub (qMul N Nq) (qMul N Nq)))
        (qAdd (qMul Q (qSub N N')) qZero) :=
      bt2_qEq_trans (bt2_qAdd_congr_left hB2) (bt2_qAdd_congr_right hzz)
    have hstep : qEq (qAdd (qSub (qNeg (qMul P Nq')) (qNeg (qMul P Nq)))
        (qSub (qAdd (qNeg (qMul N' Q)) (qMul N Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq))))
        (qAdd (qMul P (qSub Nq Nq')) (qAdd (qMul Q (qSub N N')) qZero)) :=
      bt2_qEq_trans (bt2_qAdd_congr_left hB1)
        (bt2_qAdd_congr_right (bt2_qEq_trans hs2 hs3))
    exact bt2_qEq_trans hs1 (bt2_qEq_trans hstep
      (bt2_qEq_symm (bt2_qAdd_assoc (qMul P (qSub Nq Nq')) (qMul Q (qSub N N')) qZero)))
  have hsplit : qEq (qSub (qAdd (qMul P' Q') (qAdd (qNeg (qMul P Nq')) (qAdd (qNeg (qMul N' Q)) (qMul N Nq))))
        (qAdd (qMul P Q) (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))))
      (qAdd (qSub (qMul P' Q') (qMul P Q))
        (qSub (qAdd (qNeg (qMul P Nq')) (qAdd (qNeg (qMul N' Q)) (qMul N Nq)))
          (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq))))) :=
    bt2m_v_sub_split
  have h1 : qEq (qAdd (qSub (qMul P' Q') (qMul P Q))
        (qSub (qAdd (qNeg (qMul P Nq')) (qAdd (qNeg (qMul N' Q)) (qMul N Nq)))
          (qAdd (qNeg (qMul P Nq)) (qAdd (qNeg (qMul N Q)) (qMul N Nq)))))
      (qAdd (qAdd (qMul P' (qSub Q' Q)) (qMul (qSub P' P) Q))
        (qAdd (qAdd (qMul P (qSub Nq Nq')) (qMul Q (qSub N N'))) qZero)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left hA) (bt2_qAdd_congr_right hB)
  have h2 : qEq (qAdd (qAdd (qMul P' (qSub Q' Q)) (qMul (qSub P' P) Q))
        (qAdd (qAdd (qMul P (qSub Nq Nq')) (qMul Q (qSub N N'))) qZero))
      (qAdd (qAdd (qMul P' (qSub Q' Q)) (qMul (qSub P' P) Q))
        (qAdd (qMul P (qSub Nq Nq')) (qMul Q (qSub N N')))) :=
    bt2_qAdd_congr_right (bt2_qAdd_zero _)
  exact bt2_qEq_trans hsplit (bt2_qEq_trans h1 h2)

theorem bt2m_v_hi_decomp (x y δ : RatV3) :
    qEq (qSub (bt2m_hi x y δ) (qMul x y))
      (qAdd (qAdd (qMul (bt2m_qPos (qAdd x δ)) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
          (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qPos y)))
        (qAdd (qMul (bt2m_qPos x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
          (qMul (bt2m_qPos y) (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ)))))) := by
  have hid : qEq (qAdd (qMul (bt2m_qPos x) (bt2m_qPos y))
      (qAdd (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart y)))
        (qAdd (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos y)))
          (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))))) (qMul x y) := bt2m_posPart_identity x y
  have h1 : qEq (qSub (bt2m_hi x y δ) (qMul x y))
      (qSub (qAdd (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ)))
        (qAdd (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ))))
          (qAdd (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y)))
            (qMul (bt2m_qNegPart x) (bt2m_qNegPart y)))))
        (qAdd (qMul (bt2m_qPos x) (bt2m_qPos y))
          (qAdd (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart y)))
            (qAdd (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos y)))
              (qMul (bt2m_qNegPart x) (bt2m_qNegPart y)))))) :=
    bt2m_v_sub_congr_right (bt2_qEq_symm hid)
  exact bt2_qEq_trans h1 (bt2m_v_hi_chain _ _ _ _ _ _ _ _)


-- ---------------------------------------------------------------------------
-- the rational sandwich: cMul a b between the rational ends Lo and Hi
-- ---------------------------------------------------------------------------
theorem bt2m_le_double {a X : RatV3} (h : qLe a X) (hX : qLe qZero X) : qLe a (qAdd X X) :=
  bt2_qLe_trans h (bt2m_qLe_self_add hX)

set_option linter.unusedSimpArgs false in
theorem bt2m_ofInt8 {X : RatV3} :
    qEq (qMul (qOfInt (8 : Int)) X) (qAdd (qMul (qOfInt (4 : Int)) X) (qMul (qOfInt (4 : Int)) X)) := by
  have hc : qEq (qOfInt (8 : Int)) (qAdd (qOfInt (4 : Int)) (qOfInt (4 : Int))) := by
    simp only [qEq, qOfInt, qAdd]
    decide
  exact bt2_qEq_trans (bt2_qMul_congr_left hc) (bt2m_qAdd_mul (qOfInt (4 : Int)) (qOfInt (4 : Int)) X)

theorem z_four_double {X : RatV3} :
    qEq (qMul (qOfInt (4 : Int)) (qAdd X X)) (qMul (qOfInt (8 : Int)) X) := by
  have h1 : qEq (qMul (qOfInt (4 : Int)) (qAdd X X))
      (qAdd (qMul (qOfInt (4 : Int)) X) (qMul (qOfInt (4 : Int)) X)) :=
    bt2_qMul_distrib (qOfInt (4 : Int)) X X
  exact bt2_qEq_trans h1 (bt2_qEq_symm (bt2m_ofInt8 (X := X)))

theorem bt2m_four_fold2 (Y : RatV3) :
    qEq (qAdd (qAdd Y Y) (qAdd Y Y)) (qMul (qOfInt (4 : Int)) Y) := by
  have h2 : qEq (qOfInt (4 : Int)) (qAdd (qOfInt (2 : Int)) (qOfInt (2 : Int))) := by
    simp only [qEq, qOfInt, qAdd]
    decide
  have h2' : qEq (qOfInt (2 : Int)) (qAdd qOne qOne) := by
    simp only [qEq, qOfInt, qAdd, qOne]
    decide
  have hY : qEq (qMul (qOfInt (2 : Int)) Y) (qAdd Y Y) :=
    bt2_qEq_trans (bt2_qMul_congr_left h2')
      (bt2_qEq_trans (bt2m_qAdd_mul qOne qOne Y)
        (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_v_one_mul Y))
          (bt2_qAdd_congr_right (bt2m_v_one_mul Y))))
  have hA : qEq (qMul (qOfInt (4 : Int)) Y)
      (qAdd (qMul (qOfInt (2 : Int)) Y) (qMul (qOfInt (2 : Int)) Y)) :=
    bt2_qEq_trans (bt2_qMul_congr_left h2) (bt2m_qAdd_mul (qOfInt (2 : Int)) (qOfInt (2 : Int)) Y)
  exact bt2_qEq_symm (bt2_qEq_trans hA (bt2_qEq_trans (bt2_qAdd_congr_left hY)
    (bt2_qAdd_congr_right hY)))

set_option linter.unusedSimpArgs false in
theorem bt2m_dist_comm (M δ : RatV3) :
    qEq (qMul δ (qAdd M M)) (qAdd (qMul M δ) (qMul M δ)) := by
  simp only [qEq, qAdd, qMul, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm]

theorem bt2m_qLe_of_sub {a b c : RatV3} (h : qLe (qSub a b) c) : qLe a (qAdd b c) := by
  have h1 : qLe (qAdd (qSub a b) b) (qAdd c b) := bt2m_qLe_add_right h
  have h2 : qEq (qAdd (qSub a b) b) a :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub a b) b) (bt2_qAdd_sub_self b a)
  have h3 : qLe a (qAdd c b) := bt2m_qLe_congr h2 (bt2_qEq_refl _) h1
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qAdd_comm c b) h3

theorem bt2m_hi_bound (x y δ M : RatV3) (hδ : qLt qZero δ) (hδM : qLt δ M) (hM0 : qLt qZero M)
    (hxM : qLt x M) (hxM' : qLt (qNeg M) x) (hyM : qLt y M) (hyM' : qLt (qNeg M) y) :
    qLe (bt2m_hi x y δ) (qAdd (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) := by
  have hδ0 : qLe qZero δ := bt2m_qLe_of_lt hδ
  have hδMle : qLe δ M := bt2m_qLe_of_lt hδM
  have hM0le : qLe qZero M := bt2m_qLe_of_lt hM0
  have hX0 : qLe qZero (qMul M δ) := bt2m_qLe_mul_nonneg hM0le hδ0
  have hMM0 : qLe qZero (qAdd M M) := bt2_qLe_trans hM0le (bt2m_qLe_self_add hM0le)
  have hPxσ : qLe (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) δ :=
    bt2m_qLe_sub_of_add (bt2m_qPos_le_add x δ hδ)
  have hPyσ : qLe (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)) δ :=
    bt2m_qLe_sub_of_add (bt2m_qPos_le_add y δ hδ)
  have hNxσ : qLe (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ))) δ :=
    bt2m_qLe_sub_of_add (bt2m_qNegPart_le_add x δ hδ)
  have hNyσ : qLe (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))) δ :=
    bt2m_qLe_sub_of_add (bt2m_qNegPart_le_add y δ hδ)
  have hNyM : qLe (bt2m_qNegPart y) M := bt2m_qNegPart_le_of_lt (z := y) hM0 hyM'
  have hNxM : qLe (bt2m_qNegPart x) M := bt2m_qNegPart_le_of_lt (z := x) hM0 hxM'
  have hPxM : qLe (bt2m_qPos x) M := bt2m_qPos_le_of_lt hM0 hxM
  have hPyM : qLe (bt2m_qPos y) M := bt2m_qPos_le_of_lt hM0 hyM
  have hxδlt : qLt (qAdd x δ) (qAdd M δ) := bt2_qLt_add_right (c := δ) hxM
  have h0Mδ : qLt qZero (qAdd M δ) := by
    have h1 : qLt (qAdd qZero qZero) (qAdd M δ) := bt2_qAdd_lt_add hM0 hδ
    exact (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero qZero)
      (bt2_qAdd_zero qZero))).mpr h1
  have hPxσ2 : qLe (bt2m_qPos (qAdd x δ)) (qAdd M M) :=
    bt2_qLe_trans (bt2m_qPos_le_of_lt h0Mδ hxδlt) (bt2m_qLe_add_left (c := M) hδMle)
  have hA1 : qLe (qMul (bt2m_qPos (qAdd x δ)) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
      (qAdd (qMul M δ) (qMul M δ)) :=
    bt2m_qLe_congr (bt2_qMul_comm (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y))
        (bt2m_qPos (qAdd x δ))) (bt2m_dist_comm M δ)
      (bt2m_prod_bound (M := qAdd M M) hδ0 hPyσ (bt2m_qPos_nonneg (qAdd x δ)) hPxσ2)
  have hA2 : qLe (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qPos y))
      (qAdd (qMul M δ) (qMul M δ)) :=
    bt2m_le_double (bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qMul_comm δ M)
      (bt2m_prod_bound hδ0 hPxσ (bt2m_qPos_nonneg y) hPyM)) hX0
  have hB1 : qLe (qMul (bt2m_qPos x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
      (qAdd (qMul M δ) (qMul M δ)) :=
    bt2m_le_double (bt2m_v_prod_bound_c hδ0 hNyσ (bt2m_qPos_nonneg x) hPxM) hX0
  have hB2 : qLe (qMul (bt2m_qPos y) (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ))))
      (qAdd (qMul M δ) (qMul M δ)) :=
    bt2m_le_double (bt2m_v_prod_bound_c hδ0 hNxσ (bt2m_qPos_nonneg y) hPyM) hX0
  have hAB : qLe (qAdd (qMul (bt2m_qPos (qAdd x δ)) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
        (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qPos y)))
      (qAdd (qAdd (qMul M δ) (qMul M δ)) (qAdd (qMul M δ) (qMul M δ))) :=
    bt2m_v_qLe_add2 hA1 hA2
  have hCD : qLe (qAdd (qMul (bt2m_qPos x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
        (qMul (bt2m_qPos y) (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ)))))
      (qAdd (qAdd (qMul M δ) (qMul M δ)) (qAdd (qMul M δ) (qMul M δ))) :=
    bt2m_v_qLe_add2 hB1 hB2
  have hsum : qLe (qAdd (qAdd (qMul (bt2m_qPos (qAdd x δ)) (qSub (bt2m_qPos (qAdd y δ)) (bt2m_qPos y)))
          (qMul (qSub (bt2m_qPos (qAdd x δ)) (bt2m_qPos x)) (bt2m_qPos y)))
        (qAdd (qMul (bt2m_qPos x) (qSub (bt2m_qNegPart y) (bt2m_qNegPart (qAdd y δ))))
          (qMul (bt2m_qPos y) (qSub (bt2m_qNegPart x) (bt2m_qNegPart (qAdd x δ))))))
      (qAdd (qAdd (qAdd (qMul M δ) (qMul M δ)) (qAdd (qMul M δ) (qMul M δ)))
        (qAdd (qAdd (qMul M δ) (qMul M δ)) (qAdd (qMul M δ) (qMul M δ)))) :=
    bt2m_v_qLe_add2 hAB hCD
  have hfold : qEq (qAdd (qAdd (qAdd (qMul M δ) (qMul M δ)) (qAdd (qMul M δ) (qMul M δ)))
        (qAdd (qAdd (qMul M δ) (qMul M δ)) (qAdd (qMul M δ) (qMul M δ))))
      (qMul (qOfInt (8 : Int)) (qMul M δ)) :=
    bt2_qEq_trans (bt2m_four_fold2 (qAdd (qMul M δ) (qMul M δ))) (z_four_double (X := qMul M δ))
  exact bt2m_qLe_of_sub (bt2m_qLe_congr (bt2_qEq_symm (bt2m_v_hi_decomp x y δ)) hfold hsum)


theorem cMul_near_ofRat (a b : Cut) (_ha : IsCut a) (_hb : IsCut b) (x y δ M : RatV3)
    (hx : cLe (ofRat x) a) (hax : cLe a (ofRat (qAdd x δ)))
    (hy : cLe (ofRat y) b) (hby : cLe b (ofRat (qAdd y δ)))
    (hδ : qLt qZero δ) (hδM : qLt δ M) (hM0 : qLt qZero M)
    (hxM : qLt x M) (hxM' : qLt (qNeg M) x) (hyM : qLt y M) (hyM' : qLt (qNeg M) y) :
    cLe (ofRat (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))) (cMul a b) ∧
    cLe (cMul a b) (ofRat (qAdd (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))) := by
  have hAin : cLe (ofRat (bt2m_qPos x)) (cPosPart a) :=
    bt2_cLe_of_cEq (bt2m_cPosPart_ofRat x) (bt2m_cPosPart_mono hx)
  have hAout : cLe (cPosPart a) (ofRat (bt2m_qPos (qAdd x δ))) :=
    bt2_cLe_of_cEq_right (bt2m_cPosPart_ofRat (qAdd x δ)) (bt2m_cPosPart_mono hax)
  have hBin : cLe (ofRat (bt2m_qPos y)) (cPosPart b) :=
    bt2_cLe_of_cEq (bt2m_cPosPart_ofRat y) (bt2m_cPosPart_mono hy)
  have hBout : cLe (cPosPart b) (ofRat (bt2m_qPos (qAdd y δ))) :=
    bt2_cLe_of_cEq_right (bt2m_cPosPart_ofRat (qAdd y δ)) (bt2m_cPosPart_mono hby)
  have hnA := cNeg_bracket hx hax
  have hnB := cNeg_bracket hy hby
  have hAneg_in : cLe (ofRat (bt2m_qNegPart (qAdd x δ))) (cPosPart (cNeg a)) :=
    bt2_cLe_of_cEq (bt2m_cPosPart_cNeg_ofRat (qAdd x δ))
      (bt2m_cPosPart_mono (bt2_cLe_of_cEq
        (T_BT_2_2_cEq_symm _ _ (bt2m_cNeg_ofRat (qAdd x δ))) hnA.1))
  have hAneg_out : cLe (cPosPart (cNeg a)) (ofRat (bt2m_qNegPart x)) :=
    bt2_cLe_of_cEq_right (bt2m_cPosPart_cNeg_ofRat x)
      (bt2m_cPosPart_mono (bt2_cLe_of_cEq_right
        (T_BT_2_2_cEq_symm _ _ (bt2m_cNeg_ofRat x)) hnA.2))
  have hBneg_in : cLe (ofRat (bt2m_qNegPart (qAdd y δ))) (cPosPart (cNeg b)) :=
    bt2_cLe_of_cEq (bt2m_cPosPart_cNeg_ofRat (qAdd y δ))
      (bt2m_cPosPart_mono (bt2_cLe_of_cEq
        (T_BT_2_2_cEq_symm _ _ (bt2m_cNeg_ofRat (qAdd y δ))) hnB.1))
  have hBneg_out : cLe (cPosPart (cNeg b)) (ofRat (bt2m_qNegPart y)) :=
    bt2_cLe_of_cEq_right (bt2m_cPosPart_cNeg_ofRat y)
      (bt2m_cPosPart_mono (bt2_cLe_of_cEq_right
        (T_BT_2_2_cEq_symm _ _ (bt2m_cNeg_ofRat y)) hnB.2))
  have hqOne0 : qLe qZero (bt2m_qNegPart y) := bt2m_qNegPart_nonneg y
  -- the four quadrant identities as cEq
  have hid1 : cEq (cMulNonneg (ofRat (bt2m_qPos x)) (ofRat (bt2m_qPos y)))
      (ofRat (qMul (bt2m_qPos x) (bt2m_qPos y))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qPos_nonneg x) (bt2m_qPos_nonneg y)
  have hid1u : cEq (cMulNonneg (ofRat (bt2m_qPos (qAdd x δ))) (ofRat (bt2m_qPos (qAdd y δ))))
      (ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ)))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qPos_nonneg (qAdd x δ)) (bt2m_qPos_nonneg (qAdd y δ))
  have hid2 : cEq (cMulNonneg (ofRat (bt2m_qPos x)) (ofRat (bt2m_qNegPart (qAdd y δ))))
      (ofRat (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ)))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qPos_nonneg x) (bt2m_qNegPart_nonneg (qAdd y δ))
  have hid2u : cEq (cMulNonneg (ofRat (bt2m_qPos (qAdd x δ))) (ofRat (bt2m_qNegPart y)))
      (ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qPos_nonneg (qAdd x δ)) (bt2m_qNegPart_nonneg y)
  have hid3 : cEq (cMulNonneg (ofRat (bt2m_qNegPart x)) (ofRat (bt2m_qPos (qAdd y δ))))
      (ofRat (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ)))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qNegPart_nonneg x) (bt2m_qPos_nonneg (qAdd y δ))
  have hid3u : cEq (cMulNonneg (ofRat (bt2m_qNegPart (qAdd x δ))) (ofRat (bt2m_qPos y)))
      (ofRat (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qNegPart_nonneg (qAdd x δ)) (bt2m_qPos_nonneg y)
  have hid4 : cEq (cMulNonneg (ofRat (bt2m_qNegPart (qAdd x δ))) (ofRat (bt2m_qNegPart (qAdd y δ))))
      (ofRat (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qNegPart (qAdd y δ)))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qNegPart_nonneg (qAdd x δ)) (bt2m_qNegPart_nonneg (qAdd y δ))
  have hid4u : cEq (cMulNonneg (ofRat (bt2m_qNegPart x)) (ofRat (bt2m_qNegPart y)))
      (ofRat (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))) :=
    bt2m_cMulNonneg_ofRat (bt2m_qNegPart_nonneg x) (bt2m_qNegPart_nonneg y)
  -- lower bounds of the four quadrants
  have hP1lo : cLe (ofRat (qMul (bt2m_qPos x) (bt2m_qPos y)))
      (cMulNonneg (cPosPart a) (cPosPart b)) :=
    bt2_cLe_of_cEq hid1 (bt2m_cMulNonneg_mono hAin hBin)
  have hP2lo : cLe (ofRat (qNeg (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y))))
      (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))) := by
    have hinner : cLe (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))
        (ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y))) :=
      bt2_cLe_of_cEq_right hid2u (bt2m_cMulNonneg_mono hAout hBneg_out)
    exact bt2_cLe_of_cEq (bt2m_cNeg_ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y)))
      (bt2m_cNeg_anti hinner)
  have hP3lo : cLe (ofRat (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ)))))
      (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))) := by
    have hinner : cLe (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))
        (ofRat (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ)))) :=
      bt2_cLe_of_cEq_right hid3 (bt2m_cMulNonneg_mono hAneg_out hBout)
    exact bt2_cLe_of_cEq (bt2m_cNeg_ofRat (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ))))
      (bt2m_cNeg_anti hinner)
  have hP4lo : cLe (ofRat (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qNegPart (qAdd y δ))))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) :=
    bt2_cLe_of_cEq hid4 (bt2m_cMulNonneg_mono hAneg_in hBneg_in)
  -- upper bounds
  have hP1up : cLe (cMulNonneg (cPosPart a) (cPosPart b))
      (ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ)))) :=
    bt2_cLe_of_cEq_right hid1u (bt2m_cMulNonneg_mono hAout hBout)
  have hP2up : cLe (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (ofRat (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ))))) := by
    have hinner : cLe (cMulNonneg (ofRat (bt2m_qPos x)) (ofRat (bt2m_qNegPart (qAdd y δ))))
        (cMulNonneg (cPosPart a) (cPosPart (cNeg b))) :=
      bt2m_cMulNonneg_mono hAin hBneg_in
    have hceq : cEq (cNeg (cMulNonneg (ofRat (bt2m_qPos x)) (ofRat (bt2m_qNegPart (qAdd y δ)))))
        (ofRat (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ))))) :=
      bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq hid2)
        (bt2m_cNeg_ofRat (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ))))
    exact bt2_cLe_of_cEq_right hceq (bt2m_cNeg_anti hinner)
  have hP3up : cLe (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
      (ofRat (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y)))) := by
    have hinner : cLe (cMulNonneg (ofRat (bt2m_qNegPart (qAdd x δ))) (ofRat (bt2m_qPos y)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)) :=
      bt2m_cMulNonneg_mono hAneg_in hBin
    have hceq : cEq (cNeg (cMulNonneg (ofRat (bt2m_qNegPart (qAdd x δ))) (ofRat (bt2m_qPos y))))
        (ofRat (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y)))) :=
      bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq hid3u)
        (bt2m_cNeg_ofRat (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y)))
    exact bt2_cLe_of_cEq_right hceq (bt2m_cNeg_anti hinner)
  have hP4up : cLe (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))
      (ofRat (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))) :=
    bt2_cLe_of_cEq_right hid4u (bt2m_cMulNonneg_mono hAneg_out hBneg_out)
  have hzrefl : cLe (ofRat qZero) (ofRat qZero) := bt2m_cLe_of_cEq (bt2_cEq_refl (ofRat qZero))
  have hloR : cLe (cAdd (ofRat (qMul (bt2m_qPos x) (bt2m_qPos y)))
      (cAdd (ofRat (qNeg (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y))))
        (cAdd (ofRat (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ)))))
          (ofRat (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qNegPart (qAdd y δ))))))) (cMul a b) :=
    bt2m_cAdd_mono hP1lo (bt2m_cAdd_mono hP2lo (bt2m_cAdd_mono hP3lo hP4lo))
  have hupR : cLe (cMul a b) (cAdd (ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ))))
      (cAdd (ofRat (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ)))))
        (cAdd (ofRat (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y))))
          (ofRat (qMul (bt2m_qNegPart x) (bt2m_qNegPart y)))))) :=
    bt2m_cAdd_mono hP1up (bt2m_cAdd_mono hP2up (bt2m_cAdd_mono hP3up hP4up))
  have hloEq : cEq (cAdd (ofRat (qMul (bt2m_qPos x) (bt2m_qPos y)))
      (cAdd (ofRat (qNeg (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y))))
        (cAdd (ofRat (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ)))))
          (ofRat (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qNegPart (qAdd y δ))))))) (ofRat (bt2m_lo x y δ)) :=
    bt2_cEq_trans _ _ _
      (T_BT_2_2_cEq_symm _ _ (bt2m_cAdd4_ofRat (qMul (bt2m_qPos x) (bt2m_qPos y))
        (qNeg (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qNegPart y)))
        (qNeg (qMul (bt2m_qNegPart x) (bt2m_qPos (qAdd y δ))))
        (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qNegPart (qAdd y δ)))))
      (bt2m_ofRat_congr (bt2_qEq_refl _))
  have hupEq : cEq (cAdd (ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ))))
      (cAdd (ofRat (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ)))))
        (cAdd (ofRat (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y))))
          (ofRat (qMul (bt2m_qNegPart x) (bt2m_qNegPart y)))))) (ofRat (bt2m_hi x y δ)) :=
    bt2_cEq_trans _ _ _
      (T_BT_2_2_cEq_symm _ _ (bt2m_cAdd4_ofRat (qMul (bt2m_qPos (qAdd x δ)) (bt2m_qPos (qAdd y δ)))
        (qNeg (qMul (bt2m_qPos x) (bt2m_qNegPart (qAdd y δ))))
        (qNeg (qMul (bt2m_qNegPart (qAdd x δ)) (bt2m_qPos y)))
        (qMul (bt2m_qNegPart x) (bt2m_qNegPart y))))
      (bt2m_ofRat_congr (bt2_qEq_refl _))
  have hlob : cLe (ofRat (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))))
      (ofRat (bt2m_lo x y δ)) :=
    T_BT_2_2_ofRat_le _ _ (bt2m_v_lo_bound x y δ M hδ hδM hM0 hxM hxM' hyM hyM')
  have hupb : cLe (ofRat (bt2m_hi x y δ))
      (ofRat (qAdd (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))) :=
    T_BT_2_2_ofRat_le _ _ (bt2m_hi_bound x y δ M hδ hδM hM0 hxM hxM' hyM hyM')
  exact ⟨T_BT_2_2_cLe_trans _ _ _ hlob (bt2_cLe_of_cEq hloEq hloR),
    T_BT_2_2_cLe_trans _ _ _ (bt2_cLe_of_cEq_right hupEq hupR) hupb⟩


-- ---------------------------------------------------------------------------
-- the small-delta choice and the absolute-value bounds
-- ---------------------------------------------------------------------------
set_option linter.unusedSimpArgs false in
theorem bt2m_shift_mul (C eps k : RatV3) :
    qEq (qMul C (qMul (qMul qHalf eps) k)) (qMul (qMul qHalf eps) (qMul C k)) := by
  simp only [qEq, qMul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem bt2m_small_delta {C eps : RatV3} (hC : qLt qZero C) (heps : qLt qZero eps) :
    ∃ δ : RatV3, qLt qZero δ ∧ qLt (qMul C δ) eps := by
  have hk0 : qLt qZero (qAdd C qOne) := bt2_qAdd_lt_add hC bt2m_qOne_pos
  have hne : (qAdd C qOne).num ≠ 0 := bt2m_qNe_of_pos hk0
  refine ⟨qMul (qMul qHalf eps) (qInv (qAdd C qOne) hne), ?_, ?_⟩
  · exact bt2_qLt_zero_mul ((bt2_qLt_zero_half eps).mpr heps)
      (bt2m_qInv_pos hk0 hne)
  · have hε : qLt qZero (qMul qHalf eps) := (bt2_qLt_zero_half eps).mpr heps
    have hCk : qLt C (qAdd C qOne) := by
      have h0 : qLt (qAdd C qZero) (qAdd C qOne) := bt2_qLt_add_left (c := C) bt2m_qOne_pos
      exact (bt2_qLt_congr_left (bt2_qAdd_zero C)).mp h0
    have hB : qLt (qMul C (qInv (qAdd C qOne) hne)) qOne := by
      have h1 : qLt (qMul C (qInv (qAdd C qOne) hne))
          (qMul (qAdd C qOne) (qInv (qAdd C qOne) hne)) :=
        bt2_qMul_lt_mul_right_pos hCk (bt2m_qInv_pos hk0 hne)
      exact (bt2_qLt_congr_right (bt2m_qMul_inv (qAdd C qOne) hne)).mp h1
    have h2 : qLt (qMul (qMul qHalf eps) (qMul C (qInv (qAdd C qOne) hne)))
        (qMul (qMul qHalf eps) qOne) :=
      bt2_qMul_lt_mul_left_pos hB hε
    have h5 : qLt (qMul (qMul qHalf eps) (qMul C (qInv (qAdd C qOne) hne))) eps :=
      bt2_qLt_trans ((bt2_qLt_congr_right (bt2_qMul_one (qMul qHalf eps))).mp h2)
        (bt2_qHalf_lt_self heps)
    have h6 : qEq (qMul C (qMul (qMul qHalf eps) (qInv (qAdd C qOne) hne)))
        (qMul (qMul qHalf eps) (qMul C (qInv (qAdd C qOne) hne))) :=
      bt2m_shift_mul C eps (qInv (qAdd C qOne) hne)
    exact (bt2_qLt_congr_left h6).mpr h5


theorem bt2m_le_qPos (z : RatV3) : qLe z (bt2m_qPos z) := by
  by_cases hz : qLt qZero z
  · rw [bt2m_qPos_pos hz]
    exact bt2_qLe_of_not_lt (bt2_qLt_irrefl z)
  · rw [bt2m_qPos_neg hz]
    exact bt2_qLe_of_not_lt hz

theorem bt2m_le_qNegPart (w : RatV3) : qLe (qNeg w) (bt2m_qNegPart w) := bt2m_le_qPos (qNeg w)

theorem bt2m_qLe_neg {a b : RatV3} (h : qLe a b) : qLe (qNeg b) (qNeg a) := by
  refine bt2_qLe_of_not_lt ?_
  intro hlt
  have h1 : qLt (qNeg (qNeg b)) (qNeg (qNeg a)) := bt2_qNeg_lt_neg hlt
  have h2 : qLt b a :=
    (bt2_qLt_congr_right (bt2_qNeg_neg a)).mp ((bt2_qLt_congr_left (bt2_qNeg_neg b)).mp h1)
  exact bt2m_not_qLt_of_qLe h h2

theorem bt2m_abs_ge (w : RatV3) : qLe (qNeg (qAdd (bt2m_qPos w) (bt2m_qNegPart w))) w := by
  have h1 : qLe (qNeg (bt2m_qPos w)) qZero := bt2m_qLe_neg (bt2m_qPos_nonneg w)
  have h2 : qLe qZero (qAdd w (bt2m_qNegPart w)) :=
    bt2m_qLe_congr (bt2_qAdd_neg w) (bt2_qEq_refl _)
      (bt2m_qLe_add_left (c := w) (bt2m_le_qNegPart w))
  have h3 : qLe (qNeg (bt2m_qPos w)) (qAdd w (bt2m_qNegPart w)) := bt2_qLe_trans h1 h2
  have h4 : qLe (qAdd (qNeg (bt2m_qPos w)) (qNeg (bt2m_qNegPart w)))
      (qAdd (qAdd w (bt2m_qNegPart w)) (qNeg (bt2m_qNegPart w))) := bt2m_qLe_add_right h3
  have h5 : qEq (qAdd (qAdd w (bt2m_qNegPart w)) (qNeg (bt2m_qNegPart w))) w :=
    bt2_qEq_trans (bt2_qAdd_assoc w (bt2m_qNegPart w) (qNeg (bt2m_qNegPart w)))
      (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qAdd_neg (bt2m_qNegPart w))) (bt2_qAdd_zero w))
  have h6 : qLe (qAdd (qNeg (bt2m_qPos w)) (qNeg (bt2m_qNegPart w))) w :=
    bt2m_qLe_congr (bt2_qEq_refl _) h5 h4
  exact bt2m_qLe_congr (bt2_qEq_symm (bt2m_qNeg_add (bt2m_qPos w) (bt2m_qNegPart w)))
    (bt2_qEq_refl w) h6

theorem bt2m_le_abs (w : RatV3) : qLe w (qAdd (bt2m_qPos w) (bt2m_qNegPart w)) :=
  bt2_qLe_trans (bt2m_qLe_self_add (bt2m_qNegPart_nonneg w)) (bt2m_qLe_add_right (bt2m_le_qPos w))


-- ---------------------------------------------------------------------------
-- absolute-value and summand-order helpers for the bracket bounds
-- ---------------------------------------------------------------------------
def bt2m_yabs (w : RatV3) : RatV3 := qAdd (bt2m_qPos w) (bt2m_qNegPart w)

theorem bt2m_yabs_nonneg (w : RatV3) : qLe qZero (bt2m_yabs w) :=
  bt2m_v_qLe_add2 (bt2m_qPos_nonneg w) (bt2m_qNegPart_nonneg w)

theorem bt2m_le_sum_1 {a b : RatV3} (hb : qLe qZero b) : qLe a (qAdd a b) := bt2m_qLe_self_add hb

theorem bt2m_le_sum_2 {a b : RatV3} (ha : qLe qZero a) : qLe b (qAdd a b) :=
  bt2m_qLe_congr (bt2_qEq_refl b) (bt2_qAdd_comm b a) (bt2m_qLe_self_add ha)

theorem bt2m_yabs_ge (w : RatV3) : qLe (qNeg (bt2m_yabs w)) w := bt2m_abs_ge w

theorem bt2m_le_yabs (w : RatV3) : qLe w (bt2m_yabs w) := bt2m_le_abs w


-- ---------------------------------------------------------------------------
-- bounding the bracket centre: the four S-bounds
-- ---------------------------------------------------------------------------
theorem bt2m_add_pos {A B : RatV3} (h1 : qLe qZero A) (h2 : qLt qZero B) : qLt qZero (qAdd A B) := by
  have h3 : qLe (qAdd qZero B) (qAdd A B) := bt2m_qLe_add_right h1
  have h4 : qEq (qAdd qZero B) B := bt2_qEq_trans (bt2_qAdd_comm qZero B) (bt2_qAdd_zero B)
  exact bt2_qLt_of_lt_le ((bt2_qLt_congr_right h4).mpr h2) h3

theorem bt2m_lt_add_pos {a c : RatV3} (h : qLt qZero c) : qLt a (qAdd a c) := by
  have h1 : qLt (qAdd a qZero) (qAdd a c) := bt2_qLt_add_left (c := a) h
  exact (bt2_qLt_congr_left (bt2_qAdd_zero a)).mp h1

theorem bt2m_S_pos (x0 M0 δ : RatV3) (hδ : qLt qZero δ) :
    qLt qZero (qAdd (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ) qOne) :=
  bt2m_add_pos
    (bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0) (bt2m_yabs_nonneg M0))
      (bt2m_qLe_of_lt hδ)) bt2m_qOne_pos

theorem bt2m_S_gt_delta (x0 M0 δ : RatV3) :
    qLt δ (qAdd (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ) qOne) :=
  bt2m_qLt_of_le_lt
    (bt2m_le_sum_2 (bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0) (bt2m_yabs_nonneg M0)))
    (bt2m_lt_add_pos bt2m_qOne_pos)

theorem bt2m_S_gt_x (x x0 M0 δ : RatV3) (hδ : qLt qZero δ) (hx : qLt x M0) :
    qLt x (qAdd (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ) qOne) :=
  bt2_qLt_trans
    (bt2_qLt_of_lt_le hx
      (bt2_qLe_trans (bt2m_le_yabs M0)
        (bt2_qLe_trans (bt2m_le_sum_2 (bt2m_yabs_nonneg x0))
          (bt2m_le_sum_1 (bt2m_qLe_of_lt hδ)))))
    (bt2m_lt_add_pos bt2m_qOne_pos)

theorem bt2m_S_lt_x (x x0 M0 δ : RatV3) (hδ : qLt qZero δ) (hx : qLe (qNeg (bt2m_yabs x0)) x) :
    qLt (qNeg (qAdd (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ) qOne)) x := by
  have h1 : qLt (qNeg (qAdd (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ) qOne))
      (qNeg (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ)) :=
    bt2_qNeg_lt_neg (bt2m_lt_add_pos bt2m_qOne_pos)
  have h2 : qLe (qNeg (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ))
      (qNeg (qAdd (bt2m_yabs x0) (bt2m_yabs M0))) :=
    bt2m_qLe_neg (bt2m_le_sum_1 (bt2m_qLe_of_lt hδ))
  have h3 : qLe (qNeg (qAdd (bt2m_yabs x0) (bt2m_yabs M0))) (qNeg (bt2m_yabs x0)) :=
    bt2m_qLe_neg (bt2m_le_sum_1 (bt2m_yabs_nonneg M0))
  exact bt2_qLt_of_lt_le h1 (bt2_qLe_trans h2 (bt2_qLe_trans h3 hx))

theorem bt2m_bracket_M (a : Cut) (ha : IsReal a) (x0 M0 δ : RatV3) (hx0 : a.L x0) (hM0 : upper a M0)
    (hδ : qLt qZero δ) :
    ∃ x M, qLt qZero M ∧ qLt δ M ∧ qLt (qNeg M) x ∧ qLt x M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) := by
  obtain ⟨x, hxlo, hxhi, hxx0, hxM0⟩ := locate_bracket_bdd a ha x0 M0 δ hx0 hM0 hδ
  exact ⟨x, qAdd (qAdd (qAdd (bt2m_yabs x0) (bt2m_yabs M0)) δ) qOne,
    bt2m_S_pos x0 M0 δ hδ, bt2m_S_gt_delta x0 M0 δ,
    bt2m_S_lt_x x x0 M0 δ hδ (bt2_qLe_trans (bt2m_yabs_ge x0) hxx0),
    bt2m_S_gt_x x x0 M0 δ hδ hxM0, hxlo, hxhi⟩

theorem bt2m_mul_lt_mul_neg {a b c : RatV3} (h : qLt a b) (hc : qLt c qZero) :
    qLt (qMul b c) (qMul a c) := by
  have hnc : qLt qZero (qNeg c) := bt2_qNeg_lt_zero hc
  have h1 : qLt (qMul a (qNeg c)) (qMul b (qNeg c)) := bt2_qMul_lt_mul_right_pos h hnc
  have h2 : qLt (qNeg (qMul a c)) (qNeg (qMul b c)) :=
    (bt2_qLt_congr_left (bt2_qEq_symm (bt2m_qMul_neg_right a c))).mpr
      ((bt2_qLt_congr_right (bt2m_qMul_neg_right b c)).mp h1)
  have h3 : qLt (qNeg (qNeg (qMul b c))) (qNeg (qNeg (qMul a c))) := bt2_qNeg_lt_neg h2
  exact (bt2_qLt_congr_left (bt2_qNeg_neg (qMul b c))).mp
    ((bt2_qLt_congr_right (bt2_qNeg_neg (qMul a c))).mp h3)

theorem bt2m_M_pos {x M : RatV3} (hx : qLt (qNeg M) x) (hx' : qLt x M) (_hM : qLe qZero M) :
    qLt qZero M := by
  by_cases h0 : qLt qZero M
  · exact h0
  · exfalso
    have h1 : qLe M qZero := bt2_qLe_of_not_lt h0
    have h2 : qLe qZero (qNeg M) := bt2m_qLe_neg h1
    have h3 : qLt qZero x := bt2m_qLt_of_le_lt h2 hx
    have h4 : qLt x qZero := bt2_qLt_of_lt_le hx' h1
    exact (bt2_qLt_irrefl qZero) (bt2_qLt_trans h3 h4)

-- ---------------------------------------------------------------------------
-- the asymmetric bracket squeeze
-- ---------------------------------------------------------------------------
theorem bt2m_lt_of_sub {U L eps : RatV3} (h : qLt (qSub U L) eps) : qLt U (qAdd L eps) := by
  have h1 : qLt (qAdd (qSub U L) L) (qAdd eps L) := bt2_qLt_add_right (c := L) h
  have h2 : qEq (qAdd (qSub U L) L) U :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub U L) L) (bt2_qAdd_sub_self L U)
  exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right (bt2_qAdd_comm eps L)).mp h1)

theorem bt2m_half_mid_lt {q q' : RatV3} (h : qLt q q') : qLt (qMul qHalf (qAdd q q')) q' := by
  have hq0 : qLt qZero qHalf := (bt2_qLt_zero_half qOne).mpr bt2m_qOne_pos
  have h1 : qLt (qMul qHalf (qAdd q q')) (qMul qHalf (qAdd q' q')) :=
    bt2_qMul_lt_mul_left_pos (bt2_qLt_add_right (c := q') h) hq0
  have h2 : qEq (qMul qHalf (qAdd q' q')) q' := by
    have h3 : qEq (qMul qHalf (qAdd q' q')) (qAdd (qMul qHalf q') (qMul qHalf q')) :=
      bt2_qMul_distrib qHalf q' q'
    exact bt2_qEq_trans h3 (bt2_qAdd_half_sum q')
  exact (bt2_qLt_congr_right h2).mp h1

theorem bt2m_qq_half (q : RatV3) : qEq (qMul qHalf (qAdd q q)) q :=
  bt2_qEq_trans (bt2_qMul_distrib qHalf q q) (bt2_qAdd_half_sum q)

theorem bt2m_add_half_gap (q q' : RatV3) :
    qEq (qAdd q (qMul qHalf (qSub q' q))) (qMul qHalf (qAdd q q')) := by
  have h1 : qEq (qAdd q (qMul qHalf (qSub q' q)))
      (qAdd (qMul qHalf (qAdd q q)) (qMul qHalf (qSub q' q))) :=
    bt2_qAdd_congr_left (bt2_qEq_symm (bt2m_qq_half q))
  have h2 : qEq (qAdd (qMul qHalf (qAdd q q)) (qMul qHalf (qSub q' q)))
      (qMul qHalf (qAdd (qAdd q q) (qSub q' q))) :=
    bt2_qEq_symm (bt2_qMul_distrib qHalf (qAdd q q) (qSub q' q))
  have h3 : qEq (qMul qHalf (qAdd (qAdd q q) (qSub q' q))) (qMul qHalf (qAdd q q')) :=
    bt2_qMul_congr_right (by
      have h4 : qEq (qAdd (qAdd q q) (qSub q' q)) (qAdd q q') := by
        have h5 : qEq (qAdd (qAdd q q) (qSub q' q)) (qAdd q (qAdd q (qSub q' q))) :=
          bt2_qAdd_assoc q q (qSub q' q)
        have h6 : qEq (qAdd q (qAdd q (qSub q' q))) (qAdd q q') := by
          have h7 : qEq (qAdd q (qSub q' q)) q' := bt2_qAdd_sub_self q q'
          exact bt2_qEq_trans (bt2_qAdd_congr_right h7)
            (bt2_qEq_trans (bt2_qAdd_comm q q') (bt2_qEq_refl (qAdd q' q))) |> fun _ =>
            bt2_qAdd_congr_right h7
        exact bt2_qEq_trans h5 h6
      exact h4)
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 h3)

theorem bt2m_cEq_of_bracket {A B : Cut} (hA : no_max A) (hB : no_max B)
    (h : ∀ eps, qLt qZero eps → ∃ L U : RatV3, qLt (qSub U L) eps ∧
      cLe (ofRat L) A ∧ cLe A (ofRat U) ∧ cLe (ofRat L) B ∧ cLe B (ofRat U)) :
    cEq A B := by
  have hAB : ∀ q, A.L q → B.L q := by
    intro q hq
    obtain ⟨q', hq', hqq'⟩ := hA q hq
    have heps : qLt qZero (qMul qHalf (qSub q' q)) :=
      (bt2_qLt_zero_half (qSub q' q)).mpr (bt2_qSub_pos hqq')
    obtain ⟨L, U, hLU, hLA, hAU, hLB, hBU⟩ := h (qMul qHalf (qSub q' q)) heps
    by_cases hqL : qLt q L
    · exact hLB q hqL
    · exfalso
      have hLq : qLe L q := bt2_qLe_of_not_lt hqL
      have h1 : qLt U (qAdd L (qMul qHalf (qSub q' q))) := bt2m_lt_of_sub hLU
      have h2 : qLe (qAdd L (qMul qHalf (qSub q' q))) (qAdd q (qMul qHalf (qSub q' q))) :=
        bt2m_qLe_add_right hLq
      have h3 : qLt (qMul qHalf (qAdd q q')) q' := bt2m_half_mid_lt hqq'
      have h4 : qLt U q' := bt2_qLt_trans (bt2_qLt_of_lt_le h1 h2)
        ((bt2_qLt_congr_left (bt2m_add_half_gap q q')).mpr h3)
      have h5 : qLt q' U := hAU q' hq'
      exact (bt2_qLt_irrefl q') (bt2_qLt_trans h5 h4)
  intro q
  constructor
  · exact hAB q
  · intro hq
    obtain ⟨q', hq', hqq'⟩ := hB q hq
    have heps : qLt qZero (qMul qHalf (qSub q' q)) :=
      (bt2_qLt_zero_half (qSub q' q)).mpr (bt2_qSub_pos hqq')
    obtain ⟨L, U, hLU, hLA, hAU, hLB, hBU⟩ := h (qMul qHalf (qSub q' q)) heps
    by_cases hqL : qLt q L
    · exact hLA q hqL
    · exfalso
      have hLq : qLe L q := bt2_qLe_of_not_lt hqL
      have h1 : qLt U (qAdd L (qMul qHalf (qSub q' q))) := bt2m_lt_of_sub hLU
      have h2 : qLe (qAdd L (qMul qHalf (qSub q' q))) (qAdd q (qMul qHalf (qSub q' q))) :=
        bt2m_qLe_add_right hLq
      have h3 : qLt (qMul qHalf (qAdd q q')) q' := bt2m_half_mid_lt hqq'
      have h4 : qLt U q' := bt2_qLt_trans (bt2_qLt_of_lt_le h1 h2)
        ((bt2_qLt_congr_left (bt2m_add_half_gap q q')).mpr h3)
      have h5 : qLt q' U := hBU q' hq'
      exact (bt2_qLt_irrefl q') (bt2_qLt_trans h5 h4)

theorem bt2m_mul_lt_mul_of_le {a b A B : RatV3} (ha : qLe qZero a) (hA : qLt a A)
    (hb : qLe qZero b) (hB : qLt b B) : qLt (qMul a b) (qMul A B) := by
  by_cases ha0 : qLt qZero a
  · have h1 : qLt (qMul a b) (qMul a B) := bt2_qMul_lt_mul_left_pos hB ha0
    have h2 : qLe (qMul a B) (qMul A B) :=
      bt2m_qLe_mul_right (bt2m_qLe_of_lt hA) (bt2m_qLe_of_lt (bt2m_qLt_of_le_lt hb hB))
    exact bt2_qLt_of_lt_le h1 h2
  · have hz : qEq a qZero := bt2_qEq_symm (bt2_qLt_trichotomy ha0 (fun h => bt2m_not_qLt_of_qLe ha h))
    have hAB0 : qLt qZero (qMul A B) :=
      bt2_qLt_zero_mul (bt2m_qLt_of_le_lt ha hA) (bt2m_qLt_of_le_lt hb hB)
    have h0 : qEq (qMul a b) qZero :=
      bt2_qEq_trans (bt2_qMul_congr_left hz) (bt2m_qMul_zero_left b)
    exact (bt2_qLt_congr_left h0).mpr hAB0

theorem bt2m_mul_abs_bound {x y M : RatV3} (hx : qLt (qNeg M) x) (hx' : qLt x M)
    (hy : qLt (qNeg M) y) (hy' : qLt y M) (hM : qLe qZero M) :
    qLt (qMul x y) (qMul M M) ∧ qLt (qNeg (qMul M M)) (qMul x y) := by
  have hMgt : qLt qZero M := bt2m_M_pos hx hx' hM
  have hMM0 : qLt qZero (qMul M M) := bt2_qLt_zero_mul hMgt hMgt
  have hnegMM : qLt (qNeg (qMul M M)) qZero :=
    (bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hMM0)
  have hnegM : qLt (qNeg M) qZero :=
    (bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hMgt)
  have hMM : qEq (qNeg (qMul M M)) (qMul M (qNeg M)) :=
    bt2_qEq_symm (bt2m_qMul_neg_right M M)
  by_cases hx0 : qLt qZero x
  · have hxn : qLe qZero x := bt2m_qLe_of_lt hx0
    by_cases hy0 : qLt qZero y
    · exact ⟨bt2_qMul_lt_mul_pos hx0 hx' hy0 hy',
        bt2_qLt_of_lt_le hnegMM (bt2m_qLe_mul_nonneg hxn (bt2m_qLe_of_lt hy0))⟩
    · have hyn : qLe y qZero := bt2_qLe_of_not_lt hy0
      have h1 : qLt (qMul x (qNeg M)) (qMul x y) := bt2_qMul_lt_mul_left_pos hy hx0
      have h2 : qLt (qMul M (qNeg M)) (qMul x (qNeg M)) := bt2m_mul_lt_mul_neg hx' hnegM
      have hxy0 : qLe (qMul x y) qZero :=
        bt2m_qLe_congr (bt2_qMul_comm y x) (bt2_qEq_refl qZero) (bt2m_qMul_nonpos_of_le hyn hxn)
      have hupper : qLt (qMul x y) (qMul M M) := by
        refine Decidable.byContradiction ?_
        intro hcon
        exact (bt2m_not_qLt_of_qLe hxy0) (bt2_qLt_of_lt_le hMM0 (bt2_qLe_of_not_lt hcon))
      exact ⟨hupper, (bt2_qLt_congr_left hMM).mpr (bt2_qLt_trans h2 h1)⟩
  · have hxn : qLe x qZero := bt2_qLe_of_not_lt hx0
    by_cases hy0 : qLt qZero y
    · have hyn : qLe qZero y := bt2m_qLe_of_lt hy0
      have h1 : qLt (qMul (qNeg M) y) (qMul x y) := bt2_qMul_lt_mul_right_pos hx hy0
      have h2 : qLt (qMul M (qNeg M)) (qMul (qNeg M) y) := by
        have h3 : qLt (qMul M y) (qMul M M) := bt2_qMul_lt_mul_left_pos hy' hMgt
        have h4 : qLt (qNeg (qMul M M)) (qNeg (qMul M y)) := bt2_qNeg_lt_neg h3
        have h5 : qEq (qNeg (qMul M y)) (qMul (qNeg M) y) :=
          bt2_qEq_symm (bt2m_qMul_neg_left M y)
        exact (bt2_qLt_congr_right h5).mp ((bt2_qLt_congr_left hMM).mp h4)
      have hxy0 : qLe (qMul x y) qZero := bt2m_qMul_nonpos_of_le hxn hyn
      have hupper : qLt (qMul x y) (qMul M M) := by
        refine Decidable.byContradiction ?_
        intro hcon
        exact (bt2m_not_qLt_of_qLe hxy0) (bt2_qLt_of_lt_le hMM0 (bt2_qLe_of_not_lt hcon))
      exact ⟨hupper, (bt2_qLt_congr_left hMM).mpr (bt2_qLt_trans h2 h1)⟩
    · have hyn : qLe y qZero := bt2_qLe_of_not_lt hy0
      have hnx0 : qLe qZero (qNeg x) :=
        bt2m_qLe_congr (bt2_qEq_symm bt2_qNeg_zero) (bt2_qEq_refl (qNeg x))
          (bt2m_qLe_neg hxn)
      have hny0 : qLe qZero (qNeg y) :=
        bt2m_qLe_congr (bt2_qEq_symm bt2_qNeg_zero) (bt2_qEq_refl (qNeg y))
          (bt2m_qLe_neg hyn)
      have h1 : qLt (qNeg x) M :=
        (bt2_qLt_congr_right (bt2_qNeg_neg M)).mp (bt2_qNeg_lt_neg hx)
      have h3 : qLt (qNeg y) M :=
        (bt2_qLt_congr_right (bt2_qNeg_neg M)).mp (bt2_qNeg_lt_neg hy)
      have h4 : qLt (qMul (qNeg x) (qNeg y)) (qMul M M) :=
        bt2m_mul_lt_mul_of_le hnx0 h1 hny0 h3
      have h5 : qEq (qMul (qNeg x) (qNeg y)) (qMul x y) := bt2m_qMul_neg_neg x y
      have h6 : qLe qZero (qMul x y) :=
        bt2m_qLe_congr (bt2_qEq_refl qZero) h5 (bt2m_qLe_mul_nonneg hnx0 hny0)
      exact ⟨(bt2_qLt_congr_left h5).mp h4,
        bt2_qLt_of_lt_le hnegMM h6⟩

theorem bt2m_sum6 (A B C D E F : RatV3) (hA : qLe qZero A) (hB : qLe qZero B)
    (hC : qLe qZero C) (hD : qLe qZero D) (hE : qLe qZero E) (hF : qLe qZero F) :
    qLe A (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) ∧
    qLe B (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) ∧
    qLe C (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) ∧
    qLe D (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) ∧
    qLe E (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) ∧
    qLe F (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) := by
  have hS1 : qLe qZero (qAdd A B) := bt2m_v_qLe_add2 hA hB
  have hS2 : qLe qZero (qAdd (qAdd A B) C) := bt2m_v_qLe_add2 hS1 hC
  have hS3 : qLe qZero (qAdd (qAdd (qAdd A B) C) D) := bt2m_v_qLe_add2 hS2 hD
  have hS4 : qLe qZero (qAdd (qAdd (qAdd (qAdd A B) C) D) E) := bt2m_v_qLe_add2 hS3 hE
  have h1 : qLe A (qAdd A B) := bt2m_le_sum_1 hB
  have h2 : qLe (qAdd A B) (qAdd (qAdd A B) C) := bt2m_le_sum_1 hC
  have h3 : qLe (qAdd (qAdd A B) C) (qAdd (qAdd (qAdd A B) C) D) := bt2m_le_sum_1 hD
  have h4 : qLe (qAdd (qAdd (qAdd A B) C) D) (qAdd (qAdd (qAdd (qAdd A B) C) D) E) :=
    bt2m_le_sum_1 hE
  have h5 : qLe (qAdd (qAdd (qAdd (qAdd A B) C) D) E)
      (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) := bt2m_le_sum_1 hF
  have hA5 : qLe A (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) :=
    bt2_qLe_trans (bt2_qLe_trans (bt2_qLe_trans (bt2_qLe_trans h1 h2) h3) h4) h5
  have hB5 : qLe B (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) :=
    bt2_qLe_trans (bt2_qLe_trans (bt2_qLe_trans (bt2_qLe_trans (bt2m_le_sum_2 hA) h2) h3) h4) h5
  have hC5 : qLe C (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) :=
    bt2_qLe_trans (bt2_qLe_trans (bt2_qLe_trans (bt2m_le_sum_2 hS1) h3) h4) h5
  have hD5 : qLe D (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) :=
    bt2_qLe_trans (bt2_qLe_trans (bt2m_le_sum_2 hS2) h4) h5
  have hE5 : qLe E (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) :=
    bt2_qLe_trans (bt2m_le_sum_2 hS3) h5
  have hF5 : qLe F (qAdd (qAdd (qAdd (qAdd (qAdd A B) C) D) E) F) := bt2m_le_sum_2 hS4
  exact ⟨hA5, hB5, hC5, hD5, hE5, hF5⟩

theorem bt2m_setup (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (δ : RatV3) (hδ : qLt qZero δ) :
    ∃ M x y z, qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) := by
  have hca : IsCut a := ha.1
  have hcb : IsCut b := hb.1
  have hcc : IsCut c := hc.1
  obtain ⟨x0a, hx0a⟩ := hca.2.1
  obtain ⟨M0a, hM0a⟩ := hca.2.2.1
  obtain ⟨x0b, hx0b⟩ := hcb.2.1
  obtain ⟨M0b, hM0b⟩ := hcb.2.2.1
  obtain ⟨x0c, hx0c⟩ := hcc.2.1
  obtain ⟨M0c, hM0c⟩ := hcc.2.2.1
  obtain ⟨x, hxlo, hxhi, hxx0, hxM0⟩ := locate_bracket_bdd a ha x0a M0a δ hx0a hM0a hδ
  obtain ⟨y, hylo, hyhi, hyy0, hyM0⟩ := locate_bracket_bdd b hb x0b M0b δ hx0b hM0b hδ
  obtain ⟨z, hzlo, hzhi, hzz0, hzM0⟩ := locate_bracket_bdd c hc x0c M0c δ hx0c hM0c hδ
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  let M : RatV3 := qAdd (qAdd Z δ) qOne
  have hsum := bt2m_sum6 (bt2m_yabs x0a) (bt2m_yabs M0a) (bt2m_yabs x0b) (bt2m_yabs M0b)
      (bt2m_yabs x0c) (bt2m_yabs M0c) (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
      (bt2m_yabs_nonneg x0b) (bt2m_yabs_nonneg M0b) (bt2m_yabs_nonneg x0c) (bt2m_yabs_nonneg M0c)
  have hWA : qLe (bt2m_yabs x0a) Z := hsum.1
  have hWB : qLe (bt2m_yabs M0a) Z := hsum.2.1
  have hWC : qLe (bt2m_yabs x0b) Z := hsum.2.2.1
  have hWD : qLe (bt2m_yabs M0b) Z := hsum.2.2.2.1
  have hWE : qLe (bt2m_yabs x0c) Z := hsum.2.2.2.2.1
  have hWF : qLe (bt2m_yabs M0c) Z := hsum.2.2.2.2.2
  have hs1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
    bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
  have hs2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
    bt2m_v_qLe_add2 hs1 (bt2m_yabs_nonneg x0b)
  have hs3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) := bt2m_v_qLe_add2 hs2 (bt2m_yabs_nonneg M0b)
  have hs4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 hs3 (bt2m_yabs_nonneg x0c)
  have hZ0 : qLe qZero Z := bt2m_v_qLe_add2 hs4 (bt2m_yabs_nonneg M0c)
  have hZpos : qLt qZero (qAdd Z δ) := bt2m_add_pos hZ0 hδ
  have hZM : qLt Z M := bt2_qLt_of_lt_le (bt2m_lt_add_pos hδ)
    (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos))
  have hge : ∀ {u : RatV3}, qLe u Z → qLt u M := fun hu => bt2m_qLt_of_le_lt hu hZM
  have hneg : ∀ {u : RatV3}, qLe u Z → qLt (qNeg M) (qNeg u) := fun hu =>
    bt2_qLt_of_lt_le (bt2_qNeg_lt_neg hZM) (bt2m_qLe_neg hu)
  have hM0 : qLt qZero M := bt2m_add_pos (bt2m_qLe_of_lt hZpos) bt2m_qOne_pos
  have hM1 : qLt qOne M := by
    have h1 : qLt (qAdd qOne qZero) (qAdd qOne (qAdd Z δ)) := bt2_qLt_add_left (c := qOne) hZpos
    have h2 : qEq (qAdd qOne qZero) qOne := bt2_qAdd_zero qOne
    have h3 : qEq (qAdd qOne (qAdd Z δ)) M := bt2_qAdd_comm qOne (qAdd Z δ)
    exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  have hδM : qLt δ M :=
    bt2m_qLt_of_le_lt (bt2m_le_sum_2 (b := δ) hZ0) (bt2m_lt_add_pos bt2m_qOne_pos)
  refine ⟨M, x, y, z, hM0, hM1, hδM, ?_, ?_, ?_, ?_, ?_, ?_,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWA) (bt2m_yabs_ge x0a)) hxx0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hxM0) (bt2_qLe_trans (bt2m_le_yabs M0a) hWB))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWC) (bt2m_yabs_ge x0b)) hyy0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hyM0) (bt2_qLe_trans (bt2m_le_yabs M0b) hWD))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWE) (bt2m_yabs_ge x0c)) hzz0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hzM0) (bt2_qLe_trans (bt2m_le_yabs M0c) hWF))

theorem bt2m_ofInt_16 : qEq (qOfInt (16 : Int)) (qAdd (qOfInt (8 : Int)) (qOfInt (8 : Int))) := by
  simp only [qEq, qOfInt, qAdd]
  decide

theorem bt2m_X_add_delta2 (x y M δ : RatV3) :
    qEq (qAdd (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))
        (qMul (qOfInt (16 : Int)) (qMul M δ)))
      (qAdd (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) := by
  have h1 : qEq (qMul (qOfInt (16 : Int)) (qMul M δ))
      (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ))) :=
    bt2_qEq_trans (bt2_qMul_congr_left bt2m_ofInt_16)
      (bt2m_qAdd_mul (qOfInt (8 : Int)) (qOfInt (8 : Int)) (qMul M δ))
  have h2 : qEq (qAdd (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ))))
      (qAdd (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) := by
    have h3 : qEq (qAdd (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ))))
        (qAdd (qMul x y) (qAdd (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
          (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ))))) :=
      bt2_qAdd_assoc (qMul x y) (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
        (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ)))
    have h4 : qEq (qAdd (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
          (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ))))
        (qMul (qOfInt (8 : Int)) (qMul M δ)) := by
      have h5 : qEq (qAdd (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
            (qAdd (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ))))
          (qAdd (qAdd (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
            (qMul (qOfInt (8 : Int)) (qMul M δ))) (qMul (qOfInt (8 : Int)) (qMul M δ))) :=
        bt2_qEq_symm (bt2_qAdd_assoc (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
          (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M δ)))
      have h6 : qEq (qAdd (qAdd (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
            (qMul (qOfInt (8 : Int)) (qMul M δ))) (qMul (qOfInt (8 : Int)) (qMul M δ)))
          (qAdd qZero (qMul (qOfInt (8 : Int)) (qMul M δ))) :=
        bt2_qAdd_congr_left
          (bt2_qEq_trans (bt2_qAdd_comm (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ)))
            (qMul (qOfInt (8 : Int)) (qMul M δ)))
            (bt2_qAdd_neg (qMul (qOfInt (8 : Int)) (qMul M δ))))
      exact bt2_qEq_trans h5 (bt2_qEq_trans h6
        (bt2_qEq_trans (bt2_qAdd_comm qZero (qMul (qOfInt (8 : Int)) (qMul M δ)))
          (bt2_qAdd_zero (qMul (qOfInt (8 : Int)) (qMul M δ)))))
    exact bt2_qEq_trans h3 (bt2_qAdd_congr_right h4)
  exact bt2_qEq_trans (bt2_qAdd_congr_right h1) h2

set_option linter.unusedSimpArgs false in
theorem bt2m_sub_sub_regroup (A1 B1 A2 B2 : RatV3) :
    qEq (qSub (qSub A1 B1) (qSub A2 B2)) (qSub (qAdd A1 B2) (qAdd A2 B1)) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_add]
  ac_rfl

theorem bt2m_centre_eq (x y z M δ : RatV3) :
    qEq (qSub (qMul (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) z)
        (qMul x (qSub (qMul y z) (qMul (qOfInt (8 : Int)) (qMul M δ)))))
      (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub x z)) := by
  have h1 : qEq (qMul (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) z)
      (qSub (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z)) :=
    bt2_qEq_symm (bt2m_v_mul_sub_right (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)) z)
  have h2 : qEq (qMul x (qSub (qMul y z) (qMul (qOfInt (8 : Int)) (qMul M δ))))
      (qSub (qMul x (qMul y z)) (qMul x (qMul (qOfInt (8 : Int)) (qMul M δ)))) :=
    bt2_qEq_symm (bt2m_v_mul_sub_left x (qMul y z) (qMul (qOfInt (8 : Int)) (qMul M δ)))
  have h3 : qEq (qSub (qMul (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) z)
        (qMul x (qSub (qMul y z) (qMul (qOfInt (8 : Int)) (qMul M δ)))))
      (qSub (qSub (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z))
        (qSub (qMul x (qMul y z)) (qMul x (qMul (qOfInt (8 : Int)) (qMul M δ))))) :=
    bt2_qEq_trans (bt2m_v_sub_congr_left h1) (bt2m_v_sub_congr_right h2)
  have h4 : qEq (qSub (qSub (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z))
        (qSub (qMul x (qMul y z)) (qMul x (qMul (qOfInt (8 : Int)) (qMul M δ)))))
      (qSub (qAdd (qMul (qMul x y) z) (qMul x (qMul (qOfInt (8 : Int)) (qMul M δ))))
        (qAdd (qMul x (qMul y z)) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z))) :=
    bt2m_sub_sub_regroup (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z)
      (qMul x (qMul y z)) (qMul x (qMul (qOfInt (8 : Int)) (qMul M δ)))
  have h5 : qEq (qSub (qAdd (qMul (qMul x y) z) (qMul x (qMul (qOfInt (8 : Int)) (qMul M δ))))
        (qAdd (qMul x (qMul y z)) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z)))
      (qSub (qAdd (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) x))
        (qAdd (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z))) :=
    bt2_qEq_trans
      (bt2m_v_sub_congr_left (bt2_qAdd_congr_right (bt2_qMul_comm x (qMul (qOfInt (8 : Int)) (qMul M δ)))))
      (bt2m_v_sub_congr_right (bt2_qAdd_congr_left (bt2_qEq_symm (bt2_qMul_assoc x y z))))
  have h6 : qEq (qSub (qAdd (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) x))
        (qAdd (qMul (qMul x y) z) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z)))
      (qSub (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) x)
        (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z)) :=
    bt2m_v_sub_cancel
  have h7 : qEq (qSub (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) x)
        (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) z))
      (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub x z)) :=
    bt2m_v_mul_sub_left (qMul (qOfInt (8 : Int)) (qMul M δ)) x z
  exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h3 h4) h5) h6) h7

theorem bt2m_setup_bd (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (δ : RatV3) (hδ : qLt qZero δ) (hδ1 : qLt δ qOne) :
    ∃ Z M x y z, qLe qZero Z ∧ qLe M (qAdd Z (qAdd qOne qOne)) ∧ qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) := by
  have hca : IsCut a := ha.1
  have hcb : IsCut b := hb.1
  have hcc : IsCut c := hc.1
  obtain ⟨x0a, hx0a⟩ := hca.2.1
  obtain ⟨M0a, hM0a⟩ := hca.2.2.1
  obtain ⟨x0b, hx0b⟩ := hcb.2.1
  obtain ⟨M0b, hM0b⟩ := hcb.2.2.1
  obtain ⟨x0c, hx0c⟩ := hcc.2.1
  obtain ⟨M0c, hM0c⟩ := hcc.2.2.1
  obtain ⟨x, hxlo, hxhi, hxx0, hxM0⟩ := locate_bracket_bdd a ha x0a M0a δ hx0a hM0a hδ
  obtain ⟨y, hylo, hyhi, hyy0, hyM0⟩ := locate_bracket_bdd b hb x0b M0b δ hx0b hM0b hδ
  obtain ⟨z, hzlo, hzhi, hzz0, hzM0⟩ := locate_bracket_bdd c hc x0c M0c δ hx0c hM0c hδ
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  let M : RatV3 := qAdd (qAdd Z δ) qOne
  have hsum := bt2m_sum6 (bt2m_yabs x0a) (bt2m_yabs M0a) (bt2m_yabs x0b) (bt2m_yabs M0b)
      (bt2m_yabs x0c) (bt2m_yabs M0c) (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
      (bt2m_yabs_nonneg x0b) (bt2m_yabs_nonneg M0b) (bt2m_yabs_nonneg x0c) (bt2m_yabs_nonneg M0c)
  have hWA : qLe (bt2m_yabs x0a) Z := hsum.1
  have hWB : qLe (bt2m_yabs M0a) Z := hsum.2.1
  have hWC : qLe (bt2m_yabs x0b) Z := hsum.2.2.1
  have hWD : qLe (bt2m_yabs M0b) Z := hsum.2.2.2.1
  have hWE : qLe (bt2m_yabs x0c) Z := hsum.2.2.2.2.1
  have hWF : qLe (bt2m_yabs M0c) Z := hsum.2.2.2.2.2
  have hs1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
    bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
  have hs2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
    bt2m_v_qLe_add2 hs1 (bt2m_yabs_nonneg x0b)
  have hs3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) := bt2m_v_qLe_add2 hs2 (bt2m_yabs_nonneg M0b)
  have hs4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 hs3 (bt2m_yabs_nonneg x0c)
  have hZ0 : qLe qZero Z := bt2m_v_qLe_add2 hs4 (bt2m_yabs_nonneg M0c)
  have hZpos : qLt qZero (qAdd Z δ) := bt2m_add_pos hZ0 hδ
  have hZM : qLt Z M := bt2_qLt_of_lt_le (bt2m_lt_add_pos hδ)
    (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos))
  have hge : ∀ {u : RatV3}, qLe u Z → qLt u M := fun hu => bt2m_qLt_of_le_lt hu hZM
  have hneg : ∀ {u : RatV3}, qLe u Z → qLt (qNeg M) (qNeg u) := fun hu =>
    bt2_qLt_of_lt_le (bt2_qNeg_lt_neg hZM) (bt2m_qLe_neg hu)
  have hM0 : qLt qZero M := bt2m_add_pos (bt2m_qLe_of_lt hZpos) bt2m_qOne_pos
  have hM1 : qLt qOne M := by
    have h1 : qLt (qAdd qOne qZero) (qAdd qOne (qAdd Z δ)) := bt2_qLt_add_left (c := qOne) hZpos
    have h2 : qEq (qAdd qOne qZero) qOne := bt2_qAdd_zero qOne
    have h3 : qEq (qAdd qOne (qAdd Z δ)) M := bt2_qAdd_comm qOne (qAdd Z δ)
    exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  have hδM : qLt δ M :=
    bt2m_qLt_of_le_lt (bt2m_le_sum_2 (b := δ) hZ0) (bt2m_lt_add_pos bt2m_qOne_pos)
  have hZ2 : qLe M (qAdd Z (qAdd qOne qOne)) := by
    have h1 : qLe (qAdd (qAdd Z δ) qOne) (qAdd (qAdd Z qOne) qOne) :=
      bt2m_qLe_add_right (bt2m_qLe_add_left (c := Z) (bt2m_qLe_of_lt hδ1))
    have h2 : qEq (qAdd (qAdd Z qOne) qOne) (qAdd Z (qAdd qOne qOne)) :=
      bt2_qAdd_assoc Z qOne qOne
    exact bt2m_qLe_congr (bt2_qEq_refl M) h2 h1
  refine ⟨Z, M, x, y, z, hZ0, hZ2, hM0, hM1, hδM, ?_, ?_, ?_, ?_, ?_, ?_,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWA) (bt2m_yabs_ge x0a)) hxx0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hxM0) (bt2_qLe_trans (bt2m_le_yabs M0a) hWB))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWC) (bt2m_yabs_ge x0b)) hyy0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hyM0) (bt2_qLe_trans (bt2m_le_yabs M0b) hWD))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWE) (bt2m_yabs_ge x0c)) hzz0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hzM0) (bt2_qLe_trans (bt2m_le_yabs M0c) hWF))

-- ------------------------------------------- the constant facts for cMul_assoc
theorem bt2m_k_Minf_ge_one {Z : RatV3} (hZ0 : qLe qZero Z) : qLe qOne (qAdd Z (qAdd qOne qOne)) :=
  bt2_qLe_trans (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos)) (bt2m_le_sum_2 hZ0)

theorem bt2m_k_Minf_nonneg {Z : RatV3} (hZ0 : qLe qZero Z) : qLe qZero (qAdd Z (qAdd qOne qOne)) :=
  bt2m_v_qLe_add2 hZ0 (bt2m_v_qLe_add2 (bt2m_qLe_of_lt bt2m_qOne_pos) (bt2m_qLe_of_lt bt2m_qOne_pos))

theorem bt2m_k_sq_le {M Z : RatV3} (hZ0 : qLe qZero Z) (hM0 : qLe qZero M)
    (hMU : qLe M (qAdd Z (qAdd qOne qOne))) :
    qLe (qMul M M) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
  bt2m_prod_bound (bt2m_k_Minf_nonneg hZ0) hMU hM0 hMU

theorem bt2m_k_one_le_sq {Y : RatV3} (h1 : qLe qOne Y) : qLe qOne (qMul Y Y) := by
  have hY0 : qLe qZero Y := bt2_qLe_trans (bt2m_qLe_of_lt bt2m_qOne_pos) h1
  exact bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_one qOne)) (bt2_qEq_refl _)
    (bt2m_prod_bound hY0 h1 (bt2m_qLe_of_lt bt2m_qOne_pos) h1)

theorem bt2m_k_mul_le_mul {a b c d : RatV3} (ha : qLe qZero a) (h1 : qLe a b)
    (hc : qLe qZero c) (h2 : qLe c d) : qLe (qMul a c) (qMul b d) :=
  bt2m_prod_bound (bt2_qLe_trans ha h1) h1 hc h2

theorem bt2m_k_pos64 : qLt qZero (qOfInt (64 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2m_k_pos128 : qLt qZero (qOfInt (128 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2m_k_pos8320 : qLt qZero (qOfInt (8320 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2m_k_K_fact2 {Z M M2 K : RatV3} (hZ0 : qLe qZero Z) (hM0 : qLe qZero M)
    (hMU : qLe M (qAdd Z (qAdd qOne qOne)))
    (hM2 : qEq M2 (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne))
    (hK : qEq K (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))) :
    qLe (qMul (qOfInt (128 : Int)) (qMul M M2)) K := by
  have hMinf1 : qLe qOne (qAdd Z (qAdd qOne qOne)) := bt2m_k_Minf_ge_one hZ0
  have hMinf0 : qLe qZero (qAdd Z (qAdd qOne qOne)) := bt2m_k_Minf_nonneg hZ0
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0 hM0
  have hX0 : qLe qZero (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
    bt2m_qLe_mul_nonneg hMinf0 hMinf0
  have hX1 : qLe qOne (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
    bt2m_k_one_le_sq hMinf1
  have hM2pos : qLe qZero M2 := bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm hM2)
    (bt2m_qLe_of_lt (bt2m_add_pos (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt bt2m_k_pos64) hMM0) bt2m_qOne_pos))
  have hM2le : qLe M2 (qMul (qOfInt (65 : Int))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) := by
    have h64 : qLe (qMul (qOfInt (64 : Int)) (qMul M M))
        (qMul (qOfInt (64 : Int)) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
      bt2m_qLe_mul_left (bt2m_k_sq_le hZ0 hM0 hMU) (bt2m_qLe_of_lt bt2m_k_pos64)
    have h65 : qLe (qAdd (qMul (qOfInt (64 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) qOne)
        (qMul (qOfInt (65 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) := by
      have ha : qLe (qAdd (qMul (qOfInt (64 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) qOne)
          (qAdd (qMul (qOfInt (64 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
        bt2m_qLe_add_left (c := qMul (qOfInt (64 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) hX1
      have hb : qEq (qMul (qOfInt (65 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
          (qAdd (qMul (qOfInt (64 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
        bt2_qEq_trans (bt2_qEq_trans (bt2_qMul_congr_left (by
            simp only [qEq, qOfInt, qAdd, qOne]
            decide))
          (bt2m_qAdd_mul (qOfInt (64 : Int)) qOne
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))
          (bt2_qAdd_congr_right
            (bt2m_v_one_mul (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))
      exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hb) ha
    exact bt2m_qLe_congr (bt2_qEq_symm hM2) (bt2_qEq_refl _)
      (bt2_qLe_trans (bt2m_qLe_add_right (c := qOne) h64) h65)
  have hA : qLe (qMul M M2) (qMul (qAdd Z (qAdd qOne qOne))
      (qMul (qOfInt (65 : Int)) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) :=
    bt2m_k_mul_le_mul hM0 hMU hM2pos hM2le
  have hB : qLe (qMul (qOfInt (128 : Int)) (qMul M M2))
      (qMul (qOfInt (128 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qOfInt (65 : Int)) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))) :=
    bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_k_pos128)
      (bt2_qLe_of_not_lt (bt2_qLt_irrefl (qOfInt (128 : Int))))
      (bt2m_qLe_mul_nonneg hM0 hM2pos) hA
  have hC : qEq (qMul (qOfInt (128 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qOfInt (65 : Int)) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))))
      (qMul (qOfInt (8320 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) := by
    have h4 : qEq (qMul (qOfInt (128 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
          (qMul (qOfInt (65 : Int)) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))))
        (qMul (qMul (qOfInt (128 : Int)) (qOfInt (65 : Int)))
          (qMul (qAdd Z (qAdd qOne qOne))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) := by
      simp only [qEq, qMul, Int.natCast_mul]
      ac_rfl
    exact bt2_qEq_trans h4 (bt2_qMul_congr_left (by
      simp only [qEq, qMul, qOfInt]
      decide))
  have hD : qLe (qMul (qOfInt (8320 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) K :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hK)
      (bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_k_pos8320)
        (by simp only [qLe, qOfInt]; decide)
        (bt2m_qLe_mul_nonneg hMinf0 (bt2m_qLe_mul_nonneg hMinf0 hMinf0))
        (bt2_qLe_of_not_lt (bt2_qLt_irrefl _)))
  exact bt2_qLe_trans hB (bt2m_qLe_congr (bt2_qEq_symm hC) (bt2_qEq_refl K) hD)


theorem bt2m_k_pos16 : qLt qZero (qOfInt (16 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2m_k_num16_le : qLe (qOfInt (16 : Int)) (qOfInt (1048576 : Int)) := by
  simp only [qLe, qOfInt]
  decide

theorem bt2m_k_K_fact1 {Z M K : RatV3} (hZ0 : qLe qZero Z) (hM0 : qLe qZero M)
    (hMU : qLe M (qAdd Z (qAdd qOne qOne)))
    (hK : qEq K (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))) :
    qLe (qMul (qOfInt (16 : Int)) (qMul M M)) K := by
  have hMinf1 : qLe qOne (qAdd Z (qAdd qOne qOne)) := bt2m_k_Minf_ge_one hZ0
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0 hM0
  have hA : qLe (qOfInt (16 : Int)) (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne))) := by
    have h1 : qLe (qMul (qOfInt (16 : Int)) qOne)
        (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne))) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_k_pos16) bt2m_k_num16_le (bt2m_qLe_of_lt bt2m_qOne_pos) hMinf1
    exact bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_one (qOfInt (16 : Int)))) (bt2_qEq_refl _) h1
  have hB : qLe (qMul M M) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
    bt2m_k_sq_le hZ0 hM0 hMU
  have h1 : qLe (qMul (qOfInt (16 : Int)) (qMul M M))
      (qMul (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne)))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
    bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_k_pos16) hA hMM0 hB
  have h2 : qEq (qMul (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne)))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) K :=
    bt2_qEq_trans
      (bt2_qMul_assoc (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
      (bt2_qEq_symm hK)
  exact bt2m_qLe_congr (bt2_qEq_refl _) h2 h1

theorem bt2m_setup_in (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (x0a M0a x0b M0b x0c M0c δ : RatV3)
    (hx0a : a.L x0a) (hM0a : upper a M0a) (hx0b : b.L x0b) (hM0b : upper b M0b)
    (hx0c : c.L x0c) (hM0c : upper c M0c) (hδ : qLt qZero δ) (hδ1 : qLt δ qOne) :
    ∃ M x y z,
      qLe M (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
        (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)) (qAdd qOne qOne)) ∧
      qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) := by
  have hca : IsCut a := ha.1
  obtain ⟨x, hxlo, hxhi, hxx0, hxM0⟩ := locate_bracket_bdd a ha x0a M0a δ hx0a hM0a hδ
  obtain ⟨y, hylo, hyhi, hyy0, hyM0⟩ := locate_bracket_bdd b hb x0b M0b δ hx0b hM0b hδ
  obtain ⟨z, hzlo, hzhi, hzz0, hzM0⟩ := locate_bracket_bdd c hc x0c M0c δ hx0c hM0c hδ
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  let M : RatV3 := qAdd (qAdd Z δ) qOne
  have hsum := bt2m_sum6 (bt2m_yabs x0a) (bt2m_yabs M0a) (bt2m_yabs x0b) (bt2m_yabs M0b)
      (bt2m_yabs x0c) (bt2m_yabs M0c) (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
      (bt2m_yabs_nonneg x0b) (bt2m_yabs_nonneg M0b) (bt2m_yabs_nonneg x0c) (bt2m_yabs_nonneg M0c)
  have hWA : qLe (bt2m_yabs x0a) Z := hsum.1
  have hWB : qLe (bt2m_yabs M0a) Z := hsum.2.1
  have hWC : qLe (bt2m_yabs x0b) Z := hsum.2.2.1
  have hWD : qLe (bt2m_yabs M0b) Z := hsum.2.2.2.1
  have hWE : qLe (bt2m_yabs x0c) Z := hsum.2.2.2.2.1
  have hWF : qLe (bt2m_yabs M0c) Z := hsum.2.2.2.2.2
  have hs1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
    bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
  have hs2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
    bt2m_v_qLe_add2 hs1 (bt2m_yabs_nonneg x0b)
  have hs3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) := bt2m_v_qLe_add2 hs2 (bt2m_yabs_nonneg M0b)
  have hs4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 hs3 (bt2m_yabs_nonneg x0c)
  have hZ0 : qLe qZero Z := bt2m_v_qLe_add2 hs4 (bt2m_yabs_nonneg M0c)
  have hZpos : qLt qZero (qAdd Z δ) := bt2m_add_pos hZ0 hδ
  have hZM : qLt Z M := bt2_qLt_of_lt_le (bt2m_lt_add_pos hδ)
    (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos))
  have hge : ∀ {u : RatV3}, qLe u Z → qLt u M := fun hu => bt2m_qLt_of_le_lt hu hZM
  have hneg : ∀ {u : RatV3}, qLe u Z → qLt (qNeg M) (qNeg u) := fun hu =>
    bt2_qLt_of_lt_le (bt2_qNeg_lt_neg hZM) (bt2m_qLe_neg hu)
  have hM0 : qLt qZero M := bt2m_add_pos (bt2m_qLe_of_lt hZpos) bt2m_qOne_pos
  have hM1 : qLt qOne M := by
    have h1 : qLt (qAdd qOne qZero) (qAdd qOne (qAdd Z δ)) := bt2_qLt_add_left (c := qOne) hZpos
    have h2 : qEq (qAdd qOne qZero) qOne := bt2_qAdd_zero qOne
    have h3 : qEq (qAdd qOne (qAdd Z δ)) M := bt2_qAdd_comm qOne (qAdd Z δ)
    exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  have hδM : qLt δ M :=
    bt2m_qLt_of_le_lt (bt2m_le_sum_2 (b := δ) hZ0) (bt2m_lt_add_pos bt2m_qOne_pos)
  have hZ2 : qLe M (qAdd Z (qAdd qOne qOne)) := by
    have h1 : qLe (qAdd (qAdd Z δ) qOne) (qAdd (qAdd Z qOne) qOne) :=
      bt2m_qLe_add_right (bt2m_qLe_add_left (c := Z) (bt2m_qLe_of_lt hδ1))
    have h2 : qEq (qAdd (qAdd Z qOne) qOne) (qAdd Z (qAdd qOne qOne)) :=
      bt2_qAdd_assoc Z qOne qOne
    exact bt2m_qLe_congr (bt2_qEq_refl M) h2 h1
  refine ⟨M, x, y, z, ?_, hM0, hM1, hδM, ?_, ?_, ?_, ?_, ?_, ?_,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  · show qLe M (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)) (qAdd qOne qOne))
    exact hZ2
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWA) (bt2m_yabs_ge x0a)) hxx0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hxM0) (bt2_qLe_trans (bt2m_le_yabs M0a) hWB))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWC) (bt2m_yabs_ge x0b)) hyy0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hyM0) (bt2_qLe_trans (bt2m_le_yabs M0b) hWD))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWE) (bt2m_yabs_ge x0c)) hzz0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hzM0) (bt2_qLe_trans (bt2m_le_yabs M0c) hWF))

theorem bt2m_setup_bd2 (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (x0a M0a x0b M0b x0c M0c δ : RatV3)
    (hx0a : a.L x0a) (hM0a : upper a M0a) (hx0b : b.L x0b) (hM0b : upper b M0b)
    (hx0c : c.L x0c) (hM0c : upper c M0c) (hδ : qLt qZero δ) (hδ1 : qLt δ qOne) :
    ∃ M x y z,
      qLe M (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
        (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)) δ) qOne) ∧
      qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) := by
  have hca : IsCut a := ha.1
  obtain ⟨x, hxlo, hxhi, hxx0, hxM0⟩ := locate_bracket_bdd a ha x0a M0a δ hx0a hM0a hδ
  obtain ⟨y, hylo, hyhi, hyy0, hyM0⟩ := locate_bracket_bdd b hb x0b M0b δ hx0b hM0b hδ
  obtain ⟨z, hzlo, hzhi, hzz0, hzM0⟩ := locate_bracket_bdd c hc x0c M0c δ hx0c hM0c hδ
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  let M : RatV3 := qAdd (qAdd Z δ) qOne
  have hsum := bt2m_sum6 (bt2m_yabs x0a) (bt2m_yabs M0a) (bt2m_yabs x0b) (bt2m_yabs M0b)
      (bt2m_yabs x0c) (bt2m_yabs M0c) (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
      (bt2m_yabs_nonneg x0b) (bt2m_yabs_nonneg M0b) (bt2m_yabs_nonneg x0c) (bt2m_yabs_nonneg M0c)
  have hWA : qLe (bt2m_yabs x0a) Z := hsum.1
  have hWB : qLe (bt2m_yabs M0a) Z := hsum.2.1
  have hWC : qLe (bt2m_yabs x0b) Z := hsum.2.2.1
  have hWD : qLe (bt2m_yabs M0b) Z := hsum.2.2.2.1
  have hWE : qLe (bt2m_yabs x0c) Z := hsum.2.2.2.2.1
  have hWF : qLe (bt2m_yabs M0c) Z := hsum.2.2.2.2.2
  have hs1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
    bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
  have hs2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
    bt2m_v_qLe_add2 hs1 (bt2m_yabs_nonneg x0b)
  have hs3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) := bt2m_v_qLe_add2 hs2 (bt2m_yabs_nonneg M0b)
  have hs4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 hs3 (bt2m_yabs_nonneg x0c)
  have hZ0 : qLe qZero Z := bt2m_v_qLe_add2 hs4 (bt2m_yabs_nonneg M0c)
  have hZpos : qLt qZero (qAdd Z δ) := bt2m_add_pos hZ0 hδ
  have hZM : qLt Z M := bt2_qLt_of_lt_le (bt2m_lt_add_pos hδ)
    (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos))
  have hge : ∀ {u : RatV3}, qLe u Z → qLt u M := fun hu => bt2m_qLt_of_le_lt hu hZM
  have hneg : ∀ {u : RatV3}, qLe u Z → qLt (qNeg M) (qNeg u) := fun hu =>
    bt2_qLt_of_lt_le (bt2_qNeg_lt_neg hZM) (bt2m_qLe_neg hu)
  have hM0 : qLt qZero M := bt2m_add_pos (bt2m_qLe_of_lt hZpos) bt2m_qOne_pos
  have hM1 : qLt qOne M := by
    have h1 : qLt (qAdd qOne qZero) (qAdd qOne (qAdd Z δ)) := bt2_qLt_add_left (c := qOne) hZpos
    have h2 : qEq (qAdd qOne qZero) qOne := bt2_qAdd_zero qOne
    have h3 : qEq (qAdd qOne (qAdd Z δ)) M := bt2_qAdd_comm qOne (qAdd Z δ)
    exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  have hδM : qLt δ M :=
    bt2m_qLt_of_le_lt (bt2m_le_sum_2 (b := δ) hZ0) (bt2m_lt_add_pos bt2m_qOne_pos)
  have hZ2 : qLe M (qAdd Z (qAdd qOne qOne)) := by
    have h1 : qLe (qAdd (qAdd Z δ) qOne) (qAdd (qAdd Z qOne) qOne) :=
      bt2m_qLe_add_right (bt2m_qLe_add_left (c := Z) (bt2m_qLe_of_lt hδ1))
    have h2 : qEq (qAdd (qAdd Z qOne) qOne) (qAdd Z (qAdd qOne qOne)) :=
      bt2_qAdd_assoc Z qOne qOne
    exact bt2m_qLe_congr (bt2_qEq_refl M) h2 h1
  refine ⟨M, x, y, z, ?_, hM0, hM1, hδM, ?_, ?_, ?_, ?_, ?_, ?_,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  · exact bt2_qLe_of_not_lt (bt2_qLt_irrefl M)
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWA) (bt2m_yabs_ge x0a)) hxx0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hxM0) (bt2_qLe_trans (bt2m_le_yabs M0a) hWB))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWC) (bt2m_yabs_ge x0b)) hyy0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hyM0) (bt2_qLe_trans (bt2m_le_yabs M0b) hWD))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWE) (bt2m_yabs_ge x0c)) hzz0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hzM0) (bt2_qLe_trans (bt2m_le_yabs M0c) hWF))

theorem z_sub_lt_self {a b : RatV3} (hb : qLt qZero b) : qLt (qSub a b) a := by
  have h1 : qLt (qSub a b) (qAdd (qSub a b) b) := bt2m_lt_add_pos hb
  have h2 : qEq (qAdd (qSub a b) b) a :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub a b) b) (bt2_qAdd_sub_self b a)
  exact (bt2_qLt_congr_right h2).mp h1

set_option linter.unusedSimpArgs false in
theorem z_pos64 : qLt qZero (qOfInt (64 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

set_option linter.unusedSimpArgs false in
theorem z_pos8 : qLt qZero (qOfInt (8 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

set_option linter.unusedSimpArgs false in
theorem z_pos16b : qLt qZero (qOfInt (16 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

set_option linter.unusedSimpArgs false in
theorem z_one_le_16M {M : RatV3} (hM1 : qLt qOne M) : qLe qOne (qMul (qOfInt (16 : Int)) M) :=
  bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) (by simp only [qLe, qOfInt]; decide)
    (bt2m_qLe_of_lt bt2m_qOne_pos) (bt2m_qLe_of_lt hM1)

set_option linter.unusedSimpArgs false in
theorem z_delta_le_d2 {M δ : RatV3} (hM1 : qLt qOne M) (hδ0 : qLe qZero δ) :
    qLe δ (qMul (qOfInt (16 : Int)) (qMul M δ)) := by
  have h1 : qLe (qMul qOne δ) (qMul (qMul (qOfInt (16 : Int)) M) δ) :=
    bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) (z_one_le_16M hM1) hδ0
      (bt2_qLe_of_not_lt (bt2_qLt_irrefl δ))
  have h2 : qEq (qMul (qMul (qOfInt (16 : Int)) M) δ)
      (qMul (qOfInt (16 : Int)) (qMul M δ)) := bt2_qMul_assoc _ _ _
  exact bt2m_qLe_congr (bt2m_v_one_mul δ) h2 h1


set_option linter.unusedSimpArgs false in
theorem bt2m_qLt_neg_of_le {A B c : RatV3} (h : qLt (qNeg A) c) (hle : qLe A B) : qLt (qNeg B) c :=
  bt2m_qLt_of_le_lt (bt2m_qLe_neg hle) h

set_option linter.unusedSimpArgs false in
theorem bt2m_XLneg {M x y M2 δ : RatV3} (hM0 : qLe qZero M) (hδ0 : qLt qZero δ) (hδM : qLt δ M)
    (hxyL : qLt (qNeg (qMul M M)) (qMul x y))
    (hM2 : qEq M2 (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne)) :
    qLt (qNeg M2) (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) := by
  have hM0pos : qLt qZero M := bt2_qLt_of_lt_le hδ0 (bt2m_qLe_of_lt hδM)
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0 hM0
  have h8pos : qLt qZero (qOfInt (8 : Int)) := by simp only [qLt, qOfInt, qZero]; decide
  have hE8 : qLe (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M M)) :=
    bt2m_qLe_of_lt (bt2_qMul_lt_mul_left_pos (bt2_qMul_lt_mul_left_pos hδM hM0pos) h8pos)
  have hS8 : qLe (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M δ)))
      (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M M))) :=
    bt2m_qLe_add_left (c := qMul M M) hE8
  have h9 : qLe (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M M)))
      (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) := by
    have h1 : qLe (qMul (qOfInt (9 : Int)) (qMul M M)) (qMul (qOfInt (64 : Int)) (qMul M M)) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt (by simp only [qLt, qOfInt, qZero]; decide))
        (by simp only [qLe, qOfInt]; decide) hMM0
        (bt2_qLe_of_not_lt (bt2_qLt_irrefl (qMul M M)))
    have h2 : qEq (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M M)))
        (qMul (qOfInt (9 : Int)) (qMul M M)) := by
      have h3 : qEq (qMul (qOfInt (9 : Int)) (qMul M M))
          (qAdd (qMul (qOfInt (8 : Int)) (qMul M M)) (qMul M M)) :=
        bt2_qEq_trans (bt2_qMul_congr_left (by
            simp only [qEq, qOfInt, qAdd, qOne]; decide))
          (bt2_qEq_trans (bt2m_qAdd_mul (qOfInt (8 : Int)) qOne (qMul M M))
            (bt2_qAdd_congr_right (bt2m_v_one_mul (qMul M M))))
      exact bt2_qEq_symm (bt2_qEq_trans h3
        (bt2_qAdd_comm (qMul (qOfInt (8 : Int)) (qMul M M)) (qMul M M)))
    exact bt2m_qLe_congr (bt2_qEq_symm h2) (bt2_qEq_refl _)
      (bt2_qLe_trans h1 (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos)))
  have hS : qLe (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M δ))) M2 :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hM2) (bt2_qLe_trans hS8 h9)
  have h1 : qLt (qAdd (qNeg (qMul M M)) (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ))))
      (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) :=
    bt2_qLt_add_right (c := qNeg (qMul (qOfInt (8 : Int)) (qMul M δ))) hxyL
  have h2 : qEq (qAdd (qNeg (qMul M M)) (qNeg (qMul (qOfInt (8 : Int)) (qMul M δ))))
      (qNeg (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M δ)))) :=
    bt2_qEq_symm (bt2m_qNeg_add (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M δ)))
  exact bt2m_qLt_neg_of_le ((bt2_qLt_congr_left h2).mp h1) hS

set_option linter.unusedSimpArgs false in
theorem bt2m_delta3 {K eps : RatV3} (hK1 : qLe qOne K) (heps : qLt qZero eps) :
    ∃ δ : RatV3, qLt qZero δ ∧ qLt (qMul (qMul (qOfInt (4 : Int)) K) δ) eps ∧ qLt δ qOne := by
  have hKpos : qLt qZero K := bt2_qLt_of_lt_le bt2m_qOne_pos hK1
  have h4K : qLt qZero (qMul (qOfInt (4 : Int)) K) :=
    bt2_qLt_zero_mul (by simp only [qLt, qOfInt, qZero]; decide) hKpos
  have h4K1 : qLe qOne (qMul (qOfInt (4 : Int)) K) :=
    bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) (by simp only [qLe, qOfInt]; decide)
      (bt2m_qLe_of_lt bt2m_qOne_pos) hK1
  have hδle : ∀ δ : RatV3, qLt qZero δ → qLe δ (qMul (qMul (qOfInt (4 : Int)) K) δ) := by
    intro δ hδ
    have h1 : qLe (qMul qOne δ) (qMul (qMul (qOfInt (4 : Int)) K) δ) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) h4K1 (bt2m_qLe_of_lt hδ)
        (bt2_qLe_of_not_lt (bt2_qLt_irrefl δ))
    exact bt2m_qLe_congr (bt2m_v_one_mul δ) (bt2_qEq_refl _) h1
  by_cases hs : qLt eps qOne
  · obtain ⟨δ, h0, hlt⟩ := bt2m_small_delta h4K heps
    exact ⟨δ, h0, hlt, bt2m_qLt_of_le_lt (hδle δ h0) (bt2_qLt_trans hlt hs)⟩
  · obtain ⟨δ, h0, hlt⟩ := bt2m_small_delta h4K bt2m_qOne_pos
    exact ⟨δ, h0, bt2_qLt_of_lt_le hlt (bt2_qLe_of_not_lt hs),
      bt2m_qLt_of_le_lt (hδle δ h0) hlt⟩

set_option linter.unusedSimpArgs false in
theorem bt2m_chain_setup (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ Z M x y z δ K : RatV3,
      qLe qZero Z ∧ qLe qOne K ∧
      qLt (qMul (qMul (qOfInt (4 : Int)) K) δ) eps ∧
      qLe M (qAdd Z (qAdd qOne qOne)) ∧
      qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) ∧
      qEq K (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) := by
  have hca : IsCut a := ha.1
  have hcb : IsCut b := hb.1
  have hcc : IsCut c := hc.1
  obtain ⟨x0a, hx0a⟩ := hca.2.1
  obtain ⟨M0a, hM0a⟩ := hca.2.2.1
  obtain ⟨x0b, hx0b⟩ := hcb.2.1
  obtain ⟨M0b, hM0b⟩ := hcb.2.2.1
  obtain ⟨x0c, hx0c⟩ := hcc.2.1
  obtain ⟨M0c, hM0c⟩ := hcc.2.2.1
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  have hZ0 : qLe qZero Z := by
    have h1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
      bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
    have h2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
      bt2m_v_qLe_add2 h1 (bt2m_yabs_nonneg x0b)
    have h3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
        (bt2m_yabs M0b)) := bt2m_v_qLe_add2 h2 (bt2m_yabs_nonneg M0b)
    have h4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
        (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 h3 (bt2m_yabs_nonneg x0c)
    exact bt2m_v_qLe_add2 h4 (bt2m_yabs_nonneg M0c)
  let Minf : RatV3 := qAdd Z (qAdd qOne qOne)
  have hMinf1 : qLe qOne Minf := bt2m_k_Minf_ge_one hZ0
  let K : RatV3 := qMul (qOfInt (1048576 : Int)) (qMul Minf (qMul Minf Minf))
  have hK1 : qLe qOne K := by
    have h1 : qLe (qMul qOne qOne) (qMul Minf (qMul Minf Minf)) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) hMinf1 (bt2m_qLe_of_lt bt2m_qOne_pos)
        (bt2m_k_one_le_sq hMinf1)
    have h2 : qLe (qMul qOne qOne)
        (qMul (qOfInt (1048576 : Int)) (qMul Minf (qMul Minf Minf))) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) (by simp only [qLe, qOfInt]; decide)
        (bt2m_qLe_of_lt bt2m_qOne_pos) h1
    exact bt2m_qLe_congr (bt2m_v_one_mul qOne) (bt2_qEq_refl _) h2
  obtain ⟨δ, hδ0, hδlt, hδ1⟩ := bt2m_delta3 hK1 heps
  obtain ⟨M, x, y, z, hMZ, hM0, hM1, hδM, hxneg, hxpos, hyneg, hypos, hzneg, hzpos,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩ :=
    bt2m_setup_bd2 a b c ha hb hc x0a M0a x0b M0b x0c M0c δ hx0a hM0a hx0b hM0b hx0c hM0c hδ0 hδ1
  have hMZ2 : qLe M (qAdd Z (qAdd qOne qOne)) := by
    have h1 : qLe (qAdd (qAdd Z δ) qOne) (qAdd (qAdd Z qOne) qOne) :=
      bt2m_qLe_add_right (bt2m_qLe_add_left (c := Z) (bt2m_qLe_of_lt hδ1))
    have h2 : qEq (qAdd (qAdd Z qOne) qOne) (qAdd Z (qAdd qOne qOne)) :=
      bt2_qAdd_assoc Z qOne qOne
    exact bt2m_qLe_congr (bt2_qEq_refl M) h2 (bt2_qLe_trans hMZ h1)
  exact ⟨Z, M, x, y, z, δ, K, hZ0, hK1, hδlt, hMZ2, hM0, hM1, hδM,
    hxneg, hxpos, hyneg, hypos, hzneg, hzpos, hxlo, hxhi, hylo, hyhi, hzlo, hzhi,
    bt2_qEq_refl K⟩

set_option linter.unusedSimpArgs false in
theorem bt2m_chain_facts (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ Z M x y z δ K : RatV3,
      qLe qZero Z ∧ qLe qOne K ∧
      qLt (qMul (qMul (qOfInt (4 : Int)) K) δ) eps ∧
      qLe M (qAdd Z (qAdd qOne qOne)) ∧
      qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) ∧
      qEq K (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) ∧
      qLe (qMul (qOfInt (16 : Int)) (qMul M M)) K ∧
      (∃ M2 : RatV3, qEq M2 (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) ∧
        qLe (qMul (qOfInt (128 : Int)) (qMul M M2)) K) := by
  have hca : IsCut a := ha.1
  have hcb : IsCut b := hb.1
  have hcc : IsCut c := hc.1
  obtain ⟨x0a, hx0a⟩ := hca.2.1
  obtain ⟨M0a, hM0a⟩ := hca.2.2.1
  obtain ⟨x0b, hx0b⟩ := hcb.2.1
  obtain ⟨M0b, hM0b⟩ := hcb.2.2.1
  obtain ⟨x0c, hx0c⟩ := hcc.2.1
  obtain ⟨M0c, hM0c⟩ := hcc.2.2.1
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  have hZ0 : qLe qZero Z := by
    have h1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
      bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
    have h2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
      bt2m_v_qLe_add2 h1 (bt2m_yabs_nonneg x0b)
    have h3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
        (bt2m_yabs M0b)) := bt2m_v_qLe_add2 h2 (bt2m_yabs_nonneg M0b)
    have h4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
        (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 h3 (bt2m_yabs_nonneg x0c)
    exact bt2m_v_qLe_add2 h4 (bt2m_yabs_nonneg M0c)
  let Minf : RatV3 := qAdd Z (qAdd qOne qOne)
  have hMinf1 : qLe qOne Minf := bt2m_k_Minf_ge_one hZ0
  let K : RatV3 := qMul (qOfInt (1048576 : Int)) (qMul Minf (qMul Minf Minf))
  have hK1 : qLe qOne K := by
    have h1 : qLe (qMul qOne qOne) (qMul Minf (qMul Minf Minf)) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) hMinf1 (bt2m_qLe_of_lt bt2m_qOne_pos)
        (bt2m_k_one_le_sq hMinf1)
    have h2 : qLe (qMul qOne qOne)
        (qMul (qOfInt (1048576 : Int)) (qMul Minf (qMul Minf Minf))) :=
      bt2m_k_mul_le_mul (bt2m_qLe_of_lt bt2m_qOne_pos) (by simp only [qLe, qOfInt]; decide)
        (bt2m_qLe_of_lt bt2m_qOne_pos) h1
    exact bt2m_qLe_congr (bt2m_v_one_mul qOne) (bt2_qEq_refl _) h2
  obtain ⟨δ, hδ0, hδlt, hδ1⟩ := bt2m_delta3 hK1 heps
  obtain ⟨M, x, y, z, hMZ, hM0, hM1, hδM, hxneg, hxpos, hyneg, hypos, hzneg, hzpos,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩ :=
    bt2m_setup_bd2 a b c ha hb hc x0a M0a x0b M0b x0c M0c δ hx0a hM0a hx0b hM0b hx0c hM0c hδ0 hδ1
  have hMZ2 : qLe M (qAdd Z (qAdd qOne qOne)) := by
    have h1 : qLe (qAdd (qAdd Z δ) qOne) (qAdd (qAdd Z qOne) qOne) :=
      bt2m_qLe_add_right (bt2m_qLe_add_left (c := Z) (bt2m_qLe_of_lt hδ1))
    have h2 : qEq (qAdd (qAdd Z qOne) qOne) (qAdd Z (qAdd qOne qOne)) :=
      bt2_qAdd_assoc Z qOne qOne
    exact bt2m_qLe_congr (bt2_qEq_refl M) h2 (bt2_qLe_trans hMZ h1)
  have hM0le : qLe qZero M := bt2m_qLe_of_lt hM0
  have hF1 : qLe (qMul (qOfInt (16 : Int)) (qMul M M)) K :=
    bt2m_k_K_fact1 hZ0 hM0le hMZ2 (bt2_qEq_refl K)
  refine ⟨Z, M, x, y, z, δ, K, hZ0, hK1, hδlt, hMZ2, hM0, hM1, hδM,
    hxneg, hxpos, hyneg, hypos, hzneg, hzpos, hxlo, hxhi, hylo, hyhi, hzlo, hzhi,
    bt2_qEq_refl K, hF1, ?_⟩
  refine ⟨qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne, bt2_qEq_refl _, ?_⟩
  exact bt2m_k_K_fact2 hZ0 hM0le hMZ2 (bt2_qEq_refl _) (bt2_qEq_refl K)


-- ---------------------------------------------------------------------------
-- T.BT.2.2 cMul_assoc: ordered-field small moves and the bracket ends
-- ---------------------------------------------------------------------------

theorem bt2n_self_lt_add_one (p : RatV3) : qLt p (qAdd p qOne) :=
  (bt2_qLt_congr_left (bt2_qAdd_zero p)).mp (bt2_qLt_add_left (c := p) bt2m_qOne_pos)

theorem bt2n_one_lt_add_one {p : RatV3} (hp : qLt qZero p) : qLt qOne (qAdd p qOne) :=
  (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero qOne) (bt2_qAdd_zero qOne))).mp
    (bt2_qLt_add_right (c := qOne) hp)

theorem bt2n_inv_add_one_lt_one {p : RatV3} (hp : qLt qZero p) (hne : (qAdd p qOne).num ≠ 0) :
    qLt (qInv (qAdd p qOne) hne) qOne := by
  have hk0 : qLt qZero (qAdd p qOne) := bt2_qAdd_lt_add hp bt2m_qOne_pos
  have h1 : qLt (qMul qOne (qInv (qAdd p qOne) hne)) (qMul (qAdd p qOne) (qInv (qAdd p qOne) hne)) :=
    bt2_qMul_lt_mul_right_pos (bt2n_one_lt_add_one hp) (bt2m_qInv_pos hk0 hne)
  have h2 : qLt (qMul qOne (qInv (qAdd p qOne) hne)) qOne :=
    (bt2_qLt_congr_right (bt2m_qMul_inv (qAdd p qOne) hne)).mp h1
  exact (bt2_qLt_congr_left (bt2m_v_one_mul (qInv (qAdd p qOne) hne))).mp h2

set_option linter.unusedSimpArgs false in
theorem bt2n_mul_assoc3 (A B X : RatV3) : qEq (qMul A (qMul B X)) (qMul (qMul A B) X) := by
  simp only [qEq, qMul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

-- a small delta that is simultaneously positive, below one, and C-scaled below eps
theorem bt2n_small_delta_lt_one {C eps : RatV3} (hC : qLt qZero C) (heps : qLt qZero eps) :
    ∃ δ : RatV3, qLt qZero δ ∧ qLt δ qOne ∧ qLt (qMul C δ) eps := by
  obtain ⟨d, hd0, hCd⟩ := bt2m_small_delta hC heps
  have hk0 : qLt qZero (qAdd d qOne) := bt2_qAdd_lt_add hd0 bt2m_qOne_pos
  have hne : (qAdd d qOne).num ≠ 0 := bt2m_qNe_of_pos hk0
  refine ⟨qMul d (qInv (qAdd d qOne) hne), bt2_qLt_zero_mul hd0 (bt2m_qInv_pos hk0 hne), ?_, ?_⟩
  · have h1 : qLt (qMul d (qInv (qAdd d qOne) hne))
        (qMul (qAdd d qOne) (qInv (qAdd d qOne) hne)) :=
      bt2_qMul_lt_mul_right_pos (bt2n_self_lt_add_one d) (bt2m_qInv_pos hk0 hne)
    exact (bt2_qLt_congr_right (bt2m_qMul_inv (qAdd d qOne) hne)).mp h1
  · have hCd0 : qLt qZero (qMul C d) := bt2_qLt_zero_mul hC hd0
    have hI : qLt (qInv (qAdd d qOne) hne) qOne := bt2n_inv_add_one_lt_one hd0 hne
    have h1 : qLt (qMul (qMul C d) (qInv (qAdd d qOne) hne)) (qMul (qMul C d) qOne) :=
      bt2_qMul_lt_mul_left_pos hI hCd0
    have h2 : qLt (qMul (qMul C d) (qInv (qAdd d qOne) hne)) (qMul C d) :=
      (bt2_qLt_congr_right (bt2_qMul_one (qMul C d))).mp h1
    have h3 : qLt (qMul C (qMul d (qInv (qAdd d qOne) hne))) (qMul C d) :=
      (bt2_qLt_congr_left (bt2_qEq_symm (bt2n_mul_assoc3 C d (qInv (qAdd d qOne) hne)))).mp h2
    exact bt2_qLt_trans h3 hCd

theorem bt2n_pos4 : qLt qZero (qOfInt (4 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_pos8 : qLt qZero (qOfInt (8 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_pos16 : qLt qZero (qOfInt (16 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_pos_big : qLt qZero (qOfInt (1048576 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_pos64 : qLt qZero (qOfInt (64 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_pos128 : qLt qZero (qOfInt (128 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_pos8320 : qLt qZero (qOfInt (8320 : Int)) := by
  simp only [qLt, qOfInt, qZero]
  decide

theorem bt2n_one_le_16 : qLe qOne (qOfInt (16 : Int)) := by
  simp only [qLe, qOfInt, qOne]
  decide

theorem bt2n_num16_le_big : qLe (qOfInt (16 : Int)) (qOfInt (1048576 : Int)) := by
  simp only [qLe, qOfInt]
  decide

theorem bt2n_num8320_le_big : qLe (qOfInt (8320 : Int)) (qOfInt (1048576 : Int)) := by
  simp only [qLe, qOfInt]
  decide

theorem bt2n_num_one_le_64 : qLe (qOfInt (1 : Int)) (qOfInt (64 : Int)) := by
  simp only [qLe, qOfInt]
  decide

theorem bt2n_num_nine_le_64 : qLe (qOfInt (9 : Int)) (qOfInt (64 : Int)) := by
  simp only [qLe, qOfInt]
  decide

theorem bt2n_num16_le_64 : qLe (qOfInt (16 : Int)) (qOfInt (64 : Int)) := by
  simp only [qLe, qOfInt]
  decide

set_option linter.unusedSimpArgs false in
theorem bt2n_ofInt_add (m n : Int) : qEq (qOfInt (m + n)) (qAdd (qOfInt m) (qOfInt n)) := by
  simp only [qEq, qAdd, qOfInt, Int.natCast_one, Int.natCast_mul, Int.mul_one, Int.one_mul]

set_option linter.unusedSimpArgs false in
theorem bt2n_ofInt_mul (m n : Int) : qEq (qOfInt (m * n)) (qMul (qOfInt m) (qOfInt n)) := by
  simp only [qEq, qMul, qOfInt, Int.natCast_one, Int.natCast_mul, Int.mul_one, Int.one_mul]

theorem bt2n_ofInt_nine : qEq (qOfInt (9 : Int)) (qAdd (qOfInt (1 : Int)) (qOfInt (8 : Int))) :=
  bt2n_ofInt_add 1 8

theorem bt2n_ofInt_sixteen : qEq (qOfInt (16 : Int))
    (qMul (qOfInt (8 : Int)) (qOfInt (2 : Int))) := bt2n_ofInt_mul 8 2

theorem bt2n_ofInt_128 : qEq (qOfInt (128 : Int))
    (qMul (qOfInt (8 : Int)) (qOfInt (16 : Int))) := bt2n_ofInt_mul 8 16

theorem bt2n_add_self (X : RatV3) : qEq (qAdd X X) (qMul (qOfInt (2 : Int)) X) := by
  have h2 : qEq (qOfInt (2 : Int)) (qAdd qOne qOne) := by
    simp only [qEq, qOfInt, qAdd, qOne]
    decide
  exact bt2_qEq_symm (bt2_qEq_trans (bt2_qMul_congr_left h2)
    (bt2_qEq_trans (bt2m_qAdd_mul qOne qOne X)
      (bt2_qEq_trans (bt2_qAdd_congr_left (bt2m_v_one_mul X))
        (bt2_qAdd_congr_right (bt2m_v_one_mul X)))))

set_option linter.unusedSimpArgs false in
theorem bt2n_add_neg_add (w v : RatV3) : qEq (qAdd (qAdd (qNeg w) v) w) v := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

set_option linter.unusedSimpArgs false in
theorem bt2n_W_gap (M δ : RatV3) :
    qEq (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (2 : Int)) M))
      (qMul (qMul (qOfInt (16 : Int)) (qMul M M)) δ) := by
  have h1 : qEq (qMul (qMul (qOfInt (16 : Int)) (qMul M M)) δ)
      (qMul (qMul (qMul (qOfInt (8 : Int)) (qOfInt (2 : Int))) (qMul M M)) δ) :=
    bt2_qMul_congr_left (bt2_qMul_congr_left bt2n_ofInt_sixteen)
  have h2 : qEq (qMul (qMul (qMul (qOfInt (8 : Int)) (qOfInt (2 : Int))) (qMul M M)) δ)
      (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (2 : Int)) M)) := by
    simp only [qEq, qMul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  exact bt2_qEq_symm (bt2_qEq_trans h1 h2)

set_option linter.unusedSimpArgs false in
theorem bt2n_W8_eq (M M2 δ : RatV3) :
    qEq (qMul (qOfInt (8 : Int)) (qMul M2 (qMul (qOfInt (16 : Int)) (qMul M δ))))
      (qMul (qMul (qOfInt (128 : Int)) (qMul M M2)) δ) := by
  have h128 : qEq (qMul (qMul (qOfInt (128 : Int)) (qMul M M2)) δ)
      (qMul (qMul (qMul (qOfInt (8 : Int)) (qOfInt (16 : Int))) (qMul M M2)) δ) :=
    bt2_qMul_congr_left (bt2_qMul_congr_left bt2n_ofInt_128)
  have h2 : qEq (qMul (qMul (qMul (qOfInt (8 : Int)) (qOfInt (16 : Int))) (qMul M M2)) δ)
      (qMul (qOfInt (8 : Int)) (qMul M2 (qMul (qOfInt (16 : Int)) (qMul M δ)))) := by
    simp only [qEq, qMul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  exact bt2_qEq_symm (bt2_qEq_trans h128 h2)

set_option linter.unusedSimpArgs false in
theorem bt2n_width_eq (P Bk W8 : RatV3) :
    qEq (qSub (qAdd (qAdd P Bk) W8) (qSub (qSub P Bk) W8)) (qAdd (qAdd Bk Bk) (qAdd W8 W8)) := by
  simp only [qEq, qSub, qAdd, qMul, qNeg, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem bt2n_four_mul (X : RatV3) : qEq (qAdd (qAdd X X) (qAdd X X)) (qMul (qOfInt (4 : Int)) X) :=
  bt2_qEq_trans (bt2_qAdd_assoc X X (qAdd X X)) (bt2m_v_four_fold X)

theorem bt2n_sub_lt_two {x z M : RatV3} (hx : qLt x M) (hz : qLt (qNeg M) z) :
    qLt (qSub x z) (qAdd M M) := by
  have h1 : qLt (qNeg z) (qNeg (qNeg M)) := bt2_qNeg_lt_neg hz
  have h2 : qLt (qNeg z) M := (bt2_qLt_congr_right (bt2_qNeg_neg M)).mp h1
  exact bt2_qAdd_lt_add hx h2

theorem bt2n_sub_lt_of_neg_lt {u v w : RatV3} (h : qLt (qNeg w) (qSub u v)) :
    qLt (qSub v u) w := by
  have h1 : qLt (qAdd (qNeg w) v) u := (bt2_qLt_sub_right_iff (a := qNeg w) (b := u) (c := v)).mp h
  have h2 : qLt v (qAdd u w) :=
    (bt2_qLt_congr_left (bt2n_add_neg_add w v)).mp (bt2_qLt_add_right (c := w) h1)
  exact (bt2_qAdd_lt_iff (a := u) (x := qSub v u) (y := w)).mp
    ((bt2_qLt_congr_left (bt2_qAdd_sub_self u v)).mpr h2)

-- 9 * M^2 < 64 * M^2 + 1 and M < 64 * M^2 + 1, for the level-two radius
theorem bt2n_nine_lt_M2 {M : RatV3} (hM0 : qLe qZero M) :
    qLt (qMul (qOfInt (9 : Int)) (qMul M M))
      (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) :=
  bt2m_qLt_of_le_lt (bt2m_qLe_mul_right bt2n_num_nine_le_64 (bt2m_qLe_mul_nonneg hM0 hM0))
    (bt2m_lt_add_pos bt2m_qOne_pos)

theorem bt2n_M_lt_M2 {M : RatV3} (hM0 : qLt qZero M) (hM1 : qLt qOne M) :
    qLt M (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) := by
  have hM0le : qLe qZero M := bt2m_qLe_of_lt hM0
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0le hM0le
  have h1 : qLt M (qMul M M) :=
    (bt2_qLt_congr_left (bt2m_v_one_mul M)).mp (bt2_qMul_lt_mul_right_pos hM1 hM0)
  have h2 : qLe (qMul M M) (qMul (qOfInt (64 : Int)) (qMul M M)) :=
    bt2m_qLe_congr (bt2m_v_one_mul (qMul M M)) (bt2_qEq_refl _)
      (bt2m_qLe_mul_right bt2n_num_one_le_64 hMM0)
  exact bt2m_qLt_of_le_lt (bt2_qLe_trans (bt2m_qLe_of_lt h1) h2) (bt2m_lt_add_pos bt2m_qOne_pos)

theorem bt2n_d2_lt_M2 {M δ : RatV3} (hM0 : qLt qZero M) (hδM : qLt δ M) :
    qLt (qMul (qOfInt (16 : Int)) (qMul M δ))
      (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) := by
  have hM0le : qLe qZero M := bt2m_qLe_of_lt hM0
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0le hM0le
  have h1 : qLt (qMul M δ) (qMul M M) := bt2_qMul_lt_mul_left_pos hδM hM0
  have h2 : qLt (qMul (qOfInt (16 : Int)) (qMul M δ)) (qMul (qOfInt (16 : Int)) (qMul M M)) :=
    bt2_qMul_lt_mul_left_pos h1 bt2n_pos16
  exact bt2_qLt_trans h2 (bt2m_qLt_of_le_lt
    (bt2m_qLe_mul_right bt2n_num16_le_64 hMM0) (bt2m_lt_add_pos bt2m_qOne_pos))

theorem bt2n_M2_pos {M : RatV3} (hM0 : qLt qZero M) :
    qLt qZero (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) :=
  bt2m_add_pos (bt2m_qLe_of_lt (bt2_qLt_zero_mul bt2n_pos64
    (bt2_qLt_zero_mul hM0 hM0))) bt2m_qOne_pos

theorem bt2n_lt_M2_of_bracket {u M : RatV3} (hM0 : qLt qZero M) (hM1 : qLt qOne M)
    (hu : qLt (qNeg M) u) (hu' : qLt u M) :
    qLt (qNeg (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne)) u ∧
    qLt u (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) :=
  ⟨bt2_qLt_trans (bt2_qNeg_lt_neg (bt2n_M_lt_M2 hM0 hM1)) hu,
   bt2_qLt_trans hu' (bt2n_M_lt_M2 hM0 hM1)⟩

-- |x*y - 8*M*delta| < 64*M^2 + 1
theorem bt2n_prod_sub_bracket {x y M δ : RatV3} (hM0 : qLt qZero M) (hδ0 : qLt qZero δ)
    (hδM : qLt δ M) (hx : qLt (qNeg M) x) (hx' : qLt x M)
    (hy : qLt (qNeg M) y) (hy' : qLt y M) :
    qLt (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ)))
      (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) ∧
    qLt (qNeg (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne))
      (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) := by
  have hM0le : qLe qZero M := bt2m_qLe_of_lt hM0
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0le hM0le
  have habs := bt2m_mul_abs_bound hx hx' hy hy' hM0le
  have hδM' : qLt (qMul M δ) (qMul M M) := bt2_qMul_lt_mul_left_pos hδM hM0
  have hW8 : qLt (qMul (qOfInt (8 : Int)) (qMul M δ)) (qMul (qOfInt (8 : Int)) (qMul M M)) :=
    bt2_qMul_lt_mul_left_pos hδM' bt2n_pos8
  have hW0 : qLt qZero (qMul (qOfInt (8 : Int)) (qMul M δ)) :=
    bt2_qLt_zero_mul bt2n_pos8 (bt2_qLt_zero_mul hM0 hδ0)
  have h64 : qLe (qMul M M) (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne) :=
    bt2_qLe_trans (bt2m_qLe_congr (bt2m_v_one_mul (qMul M M)) (bt2_qEq_refl _)
        (bt2m_qLe_mul_right bt2n_num_one_le_64 hMM0))
      (bt2m_qLe_self_add (bt2m_qLe_of_lt bt2m_qOne_pos))
  have h9eq : qEq (qAdd (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M M)))
      (qMul (qOfInt (9 : Int)) (qMul M M)) :=
    bt2_qEq_symm (bt2_qEq_trans
      (bt2_qEq_trans (bt2_qMul_congr_left bt2n_ofInt_nine)
        (bt2m_qAdd_mul (qOfInt (1 : Int)) (qOfInt (8 : Int)) (qMul M M)))
      (bt2_qAdd_congr_left (bt2m_v_one_mul (qMul M M))))
  have hnegeq : qEq (qAdd (qNeg (qMul M M)) (qNeg (qMul (qOfInt (8 : Int)) (qMul M M))))
      (qNeg (qMul (qOfInt (9 : Int)) (qMul M M))) :=
    bt2_qEq_trans
      (bt2_qEq_symm (bt2m_qNeg_add (qMul M M) (qMul (qOfInt (8 : Int)) (qMul M M))))
      (bt2m_qNeg_congr h9eq)
  refine ⟨bt2_qLt_of_lt_le (bt2_qSub_lt_self hW0) (bt2_qLe_trans (bt2m_qLe_of_lt habs.1) h64), ?_⟩
  have hlow : qLt (qAdd (qNeg (qMul M M)) (qNeg (qMul (qOfInt (8 : Int)) (qMul M M))))
      (qSub (qMul x y) (qMul (qOfInt (8 : Int)) (qMul M δ))) :=
    bt2_qAdd_lt_add habs.2 (bt2_qNeg_lt_neg hW8)
  exact bt2_qLt_trans (bt2_qNeg_lt_neg (bt2n_nine_lt_M2 hM0le))
    ((bt2_qLt_congr_left hnegeq).mp hlow)

-- the centre gap sits inside +-K*delta
theorem bt2n_gap_bounds {x z M δ K : RatV3} (hM0 : qLt qZero M) (hδ0 : qLt qZero δ)
    (hK1 : qLe (qMul (qOfInt (16 : Int)) (qMul M M)) K)
    (hxz : qLt (qSub x z) (qAdd M M)) (hzx : qLt (qSub z x) (qAdd M M)) :
    qLt (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub x z)) (qMul K δ) ∧
    qLt (qNeg (qMul K δ)) (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub x z)) := by
  have hW0 : qLt qZero (qMul (qOfInt (8 : Int)) (qMul M δ)) :=
    bt2_qLt_zero_mul bt2n_pos8 (bt2_qLt_zero_mul hM0 hδ0)
  have hδ0le : qLe qZero δ := bt2m_qLe_of_lt hδ0
  have h16 : qLe (qMul (qMul (qOfInt (16 : Int)) (qMul M M)) δ) (qMul K δ) :=
    bt2m_qLe_mul_right hK1 hδ0le
  have hmm : qEq (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qAdd M M))
      (qMul (qMul (qOfInt (16 : Int)) (qMul M M)) δ) :=
    bt2_qEq_trans (bt2_qMul_congr_right (bt2n_add_self M)) (bt2n_W_gap M δ)
  have hu : qLt (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub x z)) (qMul K δ) :=
    bt2_qLt_of_lt_le
      ((bt2_qLt_congr_right hmm).mp (bt2_qMul_lt_mul_left_pos hxz hW0)) h16
  have hl : qLt (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub z x)) (qMul K δ) :=
    bt2_qLt_of_lt_le
      ((bt2_qLt_congr_right hmm).mp (bt2_qMul_lt_mul_left_pos hzx hW0)) h16
  have hl4 : qEq (qNeg (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub z x)))
      (qMul (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub x z)) :=
    bt2_qEq_trans
      (bt2_qEq_symm (bt2m_qMul_neg_right (qMul (qOfInt (8 : Int)) (qMul M δ)) (qSub z x)))
      (bt2_qMul_congr_right (bt2_qEq_symm (bt2_qSub_neg z x)))
  exact ⟨hu, (bt2_qLt_congr_right hl4).mp (bt2_qNeg_lt_neg hl)⟩
-- ---------------------------------------------------------------------------
-- T.BT.2.2 cMul_assoc: local copies of the six comparison facts
-- (depends only on module content committed before e1cb64d)
-- ---------------------------------------------------------------------------

theorem bt2n_local_Minf_ge_one {Z : RatV3} (hZ0 : qLe qZero Z) :
    qLe qOne (qAdd Z (qAdd qOne qOne)) :=
  bt2_qLe_trans (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos)) (bt2m_le_sum_2 hZ0)

theorem bt2n_local_Minf_nonneg {Z : RatV3} (hZ0 : qLe qZero Z) :
    qLe qZero (qAdd Z (qAdd qOne qOne)) :=
  bt2m_v_qLe_add2 hZ0 (bt2m_v_qLe_add2 (bt2m_qLe_of_lt bt2m_qOne_pos)
    (bt2m_qLe_of_lt bt2m_qOne_pos))

theorem bt2n_local_sq_le_Minf {M Z : RatV3} (hZ0 : qLe qZero Z) (hM0 : qLe qZero M)
    (hMU : qLe M (qAdd Z (qAdd qOne qOne))) :
    qLe (qMul M M) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
  bt2m_prod_bound (bt2n_local_Minf_nonneg hZ0) hMU hM0 hMU

theorem bt2n_local_one_le_sq_Mz {Z : RatV3} (hZ0 : qLe qZero Z) :
    qLe qOne (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
  bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_one qOne)) (bt2_qEq_refl _)
    (bt2m_prod_bound (bt2n_local_Minf_nonneg hZ0) (bt2n_local_Minf_ge_one hZ0)
      (bt2m_qLe_of_lt bt2m_qOne_pos) (bt2n_local_Minf_ge_one hZ0))

theorem bt2n_local_num16_le_Kz {Z : RatV3} (hZ0 : qLe qZero Z) :
    qLe (qOfInt (16 : Int)) (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne))) :=
  bt2m_qLe_congr (bt2_qEq_symm (bt2_qMul_one (qOfInt (16 : Int)))) (bt2_qEq_refl _)
    (bt2_qLe_trans
      (bt2m_qLe_mul_right bt2n_num16_le_big (bt2m_qLe_of_lt bt2m_qOne_pos))
      (bt2m_qLe_mul_left (bt2n_local_Minf_ge_one hZ0) (bt2m_qLe_of_lt bt2n_pos_big)))

-- 16 * M^2 <= K  for  K = 1048576 * (Z+2)^3
theorem bt2n_local_K_fact1 {Z M K : RatV3} (hZ0 : qLe qZero Z) (hM0 : qLe qZero M)
    (hMU : qLe M (qAdd Z (qAdd qOne qOne)))
    (hK : qEq K (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))) :
    qLe (qMul (qOfInt (16 : Int)) (qMul M M)) K := by
  have hMz0 : qLe qZero (qAdd Z (qAdd qOne qOne)) := bt2n_local_Minf_nonneg hZ0
  have hMM : qLe (qMul M M) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
    bt2n_local_sq_le_Minf hZ0 hM0 hMU
  have h1 : qLe (qMul (qOfInt (16 : Int)) (qMul M M))
      (qMul (qOfInt (16 : Int)) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
    bt2m_qLe_mul_left hMM (bt2m_qLe_of_lt bt2n_pos16)
  have h2 : qLe (qMul (qOfInt (16 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qAdd Z (qAdd qOne qOne))))
      (qMul (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne)))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
    bt2m_qLe_mul_right (bt2n_local_num16_le_Kz hZ0) (bt2m_qLe_mul_nonneg hMz0 hMz0)
  have h3 : qEq (qMul (qMul (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne)))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
      (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) :=
    bt2_qMul_assoc (qOfInt (1048576 : Int)) (qAdd Z (qAdd qOne qOne))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hK)
    (bt2_qLe_trans h1 (bt2m_qLe_congr (bt2_qEq_refl _) h3 h2))

-- 128 * M * M2 <= K  for  M2 = 64 * M^2 + 1
theorem bt2n_local_K_fact2 {Z M M2 K : RatV3} (hZ0 : qLe qZero Z) (hM0 : qLe qZero M)
    (hMU : qLe M (qAdd Z (qAdd qOne qOne)))
    (hM2 : qEq M2 (qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne))
    (hK : qEq K (qMul (qOfInt (1048576 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))) :
    qLe (qMul (qOfInt (128 : Int)) (qMul M M2)) K := by
  have hMz0 : qLe qZero (qAdd Z (qAdd qOne qOne)) := bt2n_local_Minf_nonneg hZ0
  have hMM0 : qLe qZero (qMul M M) := bt2m_qLe_mul_nonneg hM0 hM0
  have hsq1 : qLe qOne (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
    bt2n_local_one_le_sq_Mz hZ0
  have hMM : qLe (qMul M M) (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))) :=
    bt2n_local_sq_le_Minf hZ0 hM0 hMU
  have hM2pos : qLe qZero M2 :=
    bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qEq_symm hM2)
      (bt2m_qLe_of_lt (bt2m_add_pos
        (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt bt2n_pos64) hMM0) bt2m_qOne_pos))
  have hM2le : qLe M2 (qMul (qOfInt (65 : Int))
      (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) := by
    have h64 : qLe (qMul (qOfInt (64 : Int)) (qMul M M))
        (qMul (qOfInt (64 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
      bt2m_qLe_mul_left hMM (bt2m_qLe_of_lt bt2n_pos64)
    have h65 : qLe (qAdd (qMul (qOfInt (64 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) qOne)
        (qMul (qOfInt (65 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) := by
      have ha : qLe (qAdd (qMul (qOfInt (64 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) qOne)
          (qAdd (qMul (qOfInt (64 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
        bt2m_qLe_add_left (c := qMul (qOfInt (64 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) hsq1
      have hb : qEq (qMul (qOfInt (65 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
          (qAdd (qMul (qOfInt (64 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))) :=
        bt2_qEq_trans (bt2_qEq_trans (bt2_qMul_congr_left (by
            simp only [qEq, qOfInt, qAdd, qOne]
            decide))
          (bt2m_qAdd_mul (qOfInt (64 : Int)) qOne
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))
          (bt2_qAdd_congr_right
            (bt2m_v_one_mul (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))
      exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hb) ha
    exact bt2m_qLe_congr (bt2_qEq_symm hM2) (bt2_qEq_refl _)
      (bt2_qLe_trans (bt2m_qLe_add_right (c := qOne) h64) h65)
  have h1 : qLe (qMul M M2)
      (qMul (qAdd Z (qAdd qOne qOne)) (qMul (qOfInt (65 : Int))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) :=
    bt2m_prod_bound (bt2_qLe_trans hM0 hMU) hMU hM2pos hM2le
  have h2 : qLe (qMul (qOfInt (128 : Int)) (qMul M M2))
      (qMul (qOfInt (128 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qOfInt (65 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne)))))) :=
    bt2m_qLe_mul_left h1 (bt2m_qLe_of_lt bt2n_pos128)
  have h3 : qLe (qMul (qOfInt (128 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qOfInt (65 : Int))
          (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))))
      (qMul (qOfInt (8320 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) := by
    have h4 : qEq (qMul (qOfInt (128 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
          (qMul (qOfInt (65 : Int))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))))
        (qMul (qMul (qOfInt (128 : Int)) (qOfInt (65 : Int)))
          (qMul (qAdd Z (qAdd qOne qOne))
            (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) := by
      simp only [qEq, qMul, Int.natCast_mul]
      ac_rfl
    exact bt2m_qLe_congr (bt2_qEq_symm h4) (bt2_qEq_refl _)
      (bt2m_qLe_of_qEq (bt2_qMul_congr_left (bt2_qEq_symm (bt2n_ofInt_mul 128 65))))
  have h4 : qLe (qMul (qOfInt (8320 : Int)) (qMul (qAdd Z (qAdd qOne qOne))
        (qMul (qAdd Z (qAdd qOne qOne)) (qAdd Z (qAdd qOne qOne))))) K :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm hK)
      (bt2m_qLe_mul_right bt2n_num8320_le_big
        (bt2m_qLe_mul_nonneg hMz0 (bt2m_qLe_mul_nonneg hMz0 hMz0)))
  exact bt2_qLe_trans h2 (bt2_qLe_trans h3 h4)

theorem bt2n_local_delta_le_d2 {M δ : RatV3} (hM1 : qLt qOne M) (hδ0 : qLe qZero δ) :
    qLe δ (qMul (qOfInt (16 : Int)) (qMul M δ)) := by
  have hM0le : qLe qZero M := bt2_qLe_trans (bt2m_qLe_of_lt bt2m_qOne_pos) (bt2m_qLe_of_lt hM1)
  have h16M : qLe qZero (qMul (qOfInt (16 : Int)) M) :=
    bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt bt2n_pos16) hM0le
  have hfg : qLe qOne (qMul (qOfInt (16 : Int)) M) :=
    bt2_qLe_trans
      (bt2m_qLe_congr (bt2_qEq_refl qOne) (bt2_qEq_symm (bt2_qMul_one (qOfInt (16 : Int))))
        bt2n_one_le_16)
      (bt2m_qLe_mul_left (bt2m_qLe_of_lt hM1) (bt2m_qLe_of_lt bt2n_pos16))
  have h1 : qLe (qMul qOne δ) (qMul (qMul (qOfInt (16 : Int)) M) δ) :=
    bt2m_prod_bound h16M hfg hδ0 (bt2_qLe_of_not_lt (bt2_qLt_irrefl δ))
  have h2 : qEq (qMul (qMul (qOfInt (16 : Int)) M) δ)
      (qMul (qOfInt (16 : Int)) (qMul M δ)) := bt2_qMul_assoc _ _ _
  exact bt2m_qLe_congr (bt2m_v_one_mul δ) h2 h1

theorem bt2n_local_setup_in (a b c : Cut) (ha : IsReal a) (hb : IsReal b) (hc : IsReal c)
    (x0a M0a x0b M0b x0c M0c δ : RatV3)
    (hx0a : a.L x0a) (hM0a : upper a M0a) (hx0b : b.L x0b) (hM0b : upper b M0b)
    (hx0c : c.L x0c) (hM0c : upper c M0c) (hδ : qLt qZero δ) (hδ1 : qLt δ qOne) :
    ∃ M x y z,
      qLe M (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
        (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)) (qAdd qOne qOne)) ∧
      qLt qZero M ∧ qLt qOne M ∧ qLt δ M ∧
      qLt (qNeg M) x ∧ qLt x M ∧ qLt (qNeg M) y ∧ qLt y M ∧ qLt (qNeg M) z ∧ qLt z M ∧
      cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      cLe (ofRat y) b ∧ cLe b (ofRat (qAdd y δ)) ∧
      cLe (ofRat z) c ∧ cLe c (ofRat (qAdd z δ)) := by
  have hca : IsCut a := ha.1
  obtain ⟨x, hxlo, hxhi, hxx0, hxM0⟩ := locate_bracket_bdd a ha x0a M0a δ hx0a hM0a hδ
  obtain ⟨y, hylo, hyhi, hyy0, hyM0⟩ := locate_bracket_bdd b hb x0b M0b δ hx0b hM0b hδ
  obtain ⟨z, hzlo, hzhi, hzz0, hzM0⟩ := locate_bracket_bdd c hc x0c M0c δ hx0c hM0c hδ
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  let M : RatV3 := qAdd (qAdd Z δ) qOne
  have hsum := bt2m_sum6 (bt2m_yabs x0a) (bt2m_yabs M0a) (bt2m_yabs x0b) (bt2m_yabs M0b)
      (bt2m_yabs x0c) (bt2m_yabs M0c) (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
      (bt2m_yabs_nonneg x0b) (bt2m_yabs_nonneg M0b) (bt2m_yabs_nonneg x0c) (bt2m_yabs_nonneg M0c)
  have hWA : qLe (bt2m_yabs x0a) Z := hsum.1
  have hWB : qLe (bt2m_yabs M0a) Z := hsum.2.1
  have hWC : qLe (bt2m_yabs x0b) Z := hsum.2.2.1
  have hWD : qLe (bt2m_yabs M0b) Z := hsum.2.2.2.1
  have hWE : qLe (bt2m_yabs x0c) Z := hsum.2.2.2.2.1
  have hWF : qLe (bt2m_yabs M0c) Z := hsum.2.2.2.2.2
  have hs1 : qLe qZero (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) :=
    bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a)
  have hs2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b)) :=
    bt2m_v_qLe_add2 hs1 (bt2m_yabs_nonneg x0b)
  have hs3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) := bt2m_v_qLe_add2 hs2 (bt2m_yabs_nonneg M0b)
  have hs4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a)) (bt2m_yabs x0b))
      (bt2m_yabs M0b)) (bt2m_yabs x0c)) := bt2m_v_qLe_add2 hs3 (bt2m_yabs_nonneg x0c)
  have hZ0 : qLe qZero Z := bt2m_v_qLe_add2 hs4 (bt2m_yabs_nonneg M0c)
  have hZpos : qLt qZero (qAdd Z δ) := bt2m_add_pos hZ0 hδ
  have hZM : qLt Z M := bt2_qLt_of_lt_le (bt2m_lt_add_pos hδ)
    (bt2m_le_sum_1 (bt2m_qLe_of_lt bt2m_qOne_pos))
  have hge : ∀ {u : RatV3}, qLe u Z → qLt u M := fun hu => bt2m_qLt_of_le_lt hu hZM
  have hneg : ∀ {u : RatV3}, qLe u Z → qLt (qNeg M) (qNeg u) := fun hu =>
    bt2_qLt_of_lt_le (bt2_qNeg_lt_neg hZM) (bt2m_qLe_neg hu)
  have hM0 : qLt qZero M := bt2m_add_pos (bt2m_qLe_of_lt hZpos) bt2m_qOne_pos
  have hM1 : qLt qOne M := by
    have h1 : qLt (qAdd qOne qZero) (qAdd qOne (qAdd Z δ)) := bt2_qLt_add_left (c := qOne) hZpos
    have h2 : qEq (qAdd qOne qZero) qOne := bt2_qAdd_zero qOne
    have h3 : qEq (qAdd qOne (qAdd Z δ)) M := bt2_qAdd_comm qOne (qAdd Z δ)
    exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  have hδM : qLt δ M :=
    bt2m_qLt_of_le_lt (bt2m_le_sum_2 (b := δ) hZ0) (bt2m_lt_add_pos bt2m_qOne_pos)
  have hZ2 : qLe M (qAdd Z (qAdd qOne qOne)) := by
    have h1 : qLe (qAdd (qAdd Z δ) qOne) (qAdd (qAdd Z qOne) qOne) :=
      bt2m_qLe_add_right (bt2m_qLe_add_left (c := Z) (bt2m_qLe_of_lt hδ1))
    have h2 : qEq (qAdd (qAdd Z qOne) qOne) (qAdd Z (qAdd qOne qOne)) :=
      bt2_qAdd_assoc Z qOne qOne
    exact bt2m_qLe_congr (bt2_qEq_refl M) h2 h1
  refine ⟨M, x, y, z, ?_, hM0, hM1, hδM, ?_, ?_, ?_, ?_, ?_, ?_,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  · show qLe M (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)) (qAdd qOne qOne))
    exact hZ2
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWA) (bt2m_yabs_ge x0a)) hxx0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hxM0) (bt2_qLe_trans (bt2m_le_yabs M0a) hWB))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWC) (bt2m_yabs_ge x0b)) hyy0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hyM0) (bt2_qLe_trans (bt2m_le_yabs M0b) hWD))
  · exact bt2_qLt_of_lt_le (bt2_qLt_of_lt_le (hneg hWE) (bt2m_yabs_ge x0c)) hzz0
  · exact hge (bt2_qLe_trans (bt2m_qLe_of_lt hzM0) (bt2_qLe_trans (bt2m_le_yabs M0c) hWF))

-- ---------------------------------------------------------------------------
-- T.BT.2.2 — cMul is associative (the 88/90 milestone)
-- ---------------------------------------------------------------------------

theorem T_BT_2_2_cMul_assoc (a b c : Cut) : T_BT_2_2_cMul_assoc_stmt a b c := by
  intro ha hb hc
  have hca : IsCut a := ha.1
  have hcb : IsCut b := hb.1
  have hcc : IsCut c := hc.1
  have hnmL : no_max (cMul (cMul a b) c) :=
    T_BT_2_2_cMul_no_max (cMul a b) c (T_BT_2_2_cMul_isCut a b ha.1 hb.1) hc.1
  have hnmR : no_max (cMul a (cMul b c)) :=
    T_BT_2_2_cMul_no_max a (cMul b c) ha.1 (T_BT_2_2_cMul_isCut b c hb.1 hc.1)
  refine bt2m_cEq_of_bracket hnmL hnmR ?_
  intro eps heps
  -- the witness data of the three cuts, eliminated once
  obtain ⟨x0a, hx0a⟩ := hca.2.1
  obtain ⟨M0a, hM0a⟩ := hca.2.2.1
  obtain ⟨x0b, hx0b⟩ := hcb.2.1
  obtain ⟨M0b, hM0b⟩ := hcb.2.2.1
  obtain ⟨x0c, hx0c⟩ := hcc.2.1
  obtain ⟨M0c, hM0c⟩ := hcc.2.2.1
  let Z : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0a) (bt2m_yabs M0a))
      (bt2m_yabs x0b)) (bt2m_yabs M0b)) (bt2m_yabs x0c)) (bt2m_yabs M0c)
  have hZ0 : qLe qZero Z :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2m_v_qLe_add2
      (bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0a) (bt2m_yabs_nonneg M0a))
      (bt2m_yabs_nonneg x0b)) (bt2m_yabs_nonneg M0b)) (bt2m_yabs_nonneg x0c))
      (bt2m_yabs_nonneg M0c)
  let Mz : RatV3 := qAdd Z (qAdd qOne qOne)
  let K : RatV3 := qMul (qOfInt (1048576 : Int)) (qMul Mz (qMul Mz Mz))
  let C4 : RatV3 := qMul (qOfInt (4 : Int)) K
  have hMz0 : qLe qZero Mz := bt2n_local_Minf_nonneg hZ0
  have hMz1 : qLe qOne Mz := bt2n_local_Minf_ge_one hZ0
  have hMzpos : qLt qZero Mz := bt2_qLt_of_lt_le bt2m_qOne_pos hMz1
  have hKpos : qLt qZero K :=
    bt2_qLt_zero_mul bt2n_pos_big (bt2_qLt_zero_mul hMzpos (bt2_qLt_zero_mul hMzpos hMzpos))
  have hC4pos : qLt qZero C4 := bt2_qLt_zero_mul bt2n_pos4 hKpos
  obtain ⟨δ, hδ0, hδ1, hC4δ⟩ := bt2n_small_delta_lt_one hC4pos heps
  obtain ⟨M, x, y, z, hMle, hM0, hM1, hδM, hxn, hxM, hyn, hyM, hzn, hzM,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩ :=
    bt2n_local_setup_in a b c ha hb hc x0a M0a x0b M0b x0c M0c δ hx0a hM0a hx0b hM0b hx0c hM0c
      hδ0 hδ1
  have hM0le : qLe qZero M := bt2m_qLe_of_lt hM0
  have hδ0le : qLe qZero δ := bt2m_qLe_of_lt hδ0
  let W : RatV3 := qMul (qOfInt (8 : Int)) (qMul M δ)
  let d2 : RatV3 := qMul (qOfInt (16 : Int)) (qMul M δ)
  let M2 : RatV3 := qAdd (qMul (qOfInt (64 : Int)) (qMul M M)) qOne
  let X1 : RatV3 := qSub (qMul x y) W
  let Y1 : RatV3 := qSub (qMul y z) W
  -- the two coarse K facts and the level-two hypotheses
  have hKfac1 : qLe (qMul (qOfInt (16 : Int)) (qMul M M)) K :=
    bt2n_local_K_fact1 hZ0 hM0le hMle (bt2_qEq_refl K)
  have hKfac2 : qLe (qMul (qOfInt (128 : Int)) (qMul M M2)) K :=
    bt2n_local_K_fact2 hZ0 hM0le hMle (bt2_qEq_refl M2) (bt2_qEq_refl K)
  have hd20 : qLt qZero d2 := bt2_qLt_zero_mul bt2n_pos16 (bt2_qLt_zero_mul hM0 hδ0)
  have hd2M2 : qLt d2 M2 := bt2n_d2_lt_M2 hM0 hδM
  have hM20 : qLt qZero M2 := bt2n_M2_pos hM0
  have hδd2 : qLe δ d2 := bt2n_local_delta_le_d2 hM1 hδ0le
  have hxhi2 : cLe a (ofRat (qAdd x d2)) :=
    T_BT_2_2_cLe_trans _ _ _ hxhi
      (T_BT_2_2_ofRat_le _ _ (bt2m_qLe_add_left (c := x) hδd2))
  have hX1M2 := bt2n_prod_sub_bracket hM0 hδ0 hδM hxn hxM hyn hyM
  have hY1M2 := bt2n_prod_sub_bracket hM0 hδ0 hδM hyn hyM hzn hzM
  have hxM2 := bt2n_lt_M2_of_bracket hM0 hM1 hxn hxM
  have hzM2 := bt2n_lt_M2_of_bracket hM0 hM1 hzn hzM
  -- level one: the two products and the third factor, all at radius delta2
  have hAB := cMul_near_ofRat a b ha.1 hb.1 x y δ M hxlo hxhi hylo hyhi
    hδ0 hδM hM0 hxM hxn hyM hyn
  have hBC := cMul_near_ofRat b c hb.1 hc.1 y z δ M hylo hyhi hzlo hzhi
    hδ0 hδM hM0 hyM hyn hzM hzn
  have hABhi : cLe (cMul a b) (ofRat (qAdd X1 d2)) :=
    T_BT_2_2_cLe_trans _ _ _ hAB.2
      (T_BT_2_2_ofRat_le _ _ (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2m_X_add_delta2 x y M δ))))
  have hBChi : cLe (cMul b c) (ofRat (qAdd Y1 d2)) :=
    T_BT_2_2_cLe_trans _ _ _ hBC.2
      (T_BT_2_2_ofRat_le _ _ (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2m_X_add_delta2 y z M δ))))
  have hChi : cLe c (ofRat (qAdd z d2)) :=
    T_BT_2_2_cLe_trans _ _ _ hzhi
      (T_BT_2_2_ofRat_le _ _ (bt2m_qLe_add_left (c := z) hδd2))
  -- level two: bracket both sides of the associativity at radius delta2 and M2
  have hcutab : IsCut (cMul a b) := T_BT_2_2_cMul_isCut a b ha.1 hb.1
  have hcutbc : IsCut (cMul b c) := T_BT_2_2_cMul_isCut b c hb.1 hc.1
  have hL := cMul_near_ofRat (cMul a b) c hcutab hc.1 X1 z d2 M2 hAB.1 hABhi hzlo hChi
    hd20 hd2M2 hM20 hX1M2.1 hX1M2.2 hzM2.2 hzM2.1
  have hR := cMul_near_ofRat a (cMul b c) ha.1 hcutbc x Y1 d2 M2 hxlo hxhi2 hBC.1 hBChi
    hd20 hd2M2 hM20 hxM2.2 hxM2.1 hY1M2.1 hY1M2.2
  let P : RatV3 := qMul X1 z
  let Q : RatV3 := qMul x Y1
  let Bk : RatV3 := qMul K δ
  let W8 : RatV3 := qMul (qOfInt (8 : Int)) (qMul M2 d2)
  have hBk0 : qLe qZero Bk := bt2m_qLe_of_lt (bt2_qLt_zero_mul hKpos hδ0)
  have hW80 : qLe qZero W8 :=
    bt2m_qLe_of_lt (bt2_qLt_zero_mul bt2n_pos8 (bt2_qLt_zero_mul hM20 hd20))
  -- the centre gap, in both directions
  have hPQ : qEq (qMul W (qSub x z)) (qSub P Q) := bt2_qEq_symm (bt2m_centre_eq x y z M δ)
  have hgap := bt2n_gap_bounds hM0 hδ0 hKfac1 (bt2n_sub_lt_two hxM hzn) (bt2n_sub_lt_two hzM hxn)
  have hgapup : qLt (qSub P Q) Bk := (bt2_qLt_congr_left hPQ).mp hgap.1
  have hgaplo : qLt (qNeg Bk) (qSub P Q) := (bt2_qLt_congr_right hPQ).mp hgap.2
  -- the two ends of the common bracket
  let L : RatV3 := qSub (qSub P Bk) W8
  let U : RatV3 := qAdd (qAdd P Bk) W8
  have hW8le : qLe W8 Bk :=
    bt2m_qLe_congr (bt2_qEq_symm (bt2n_W8_eq M M2 δ)) (bt2_qEq_refl _)
      (bt2m_qLe_mul_right hKfac2 hδ0le)
  have hLlo : qLe L (qSub P W8) :=
    bt2m_qLe_add_right (c := qNeg W8)
      (bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qAdd_zero P) (bt2m_qLe_add_left (c := P) (bt2m_qLe_neg hBk0)))
  have hUhi : qLe (qAdd P W8) U := bt2m_qLe_add_right (c := W8) (bt2m_le_sum_1 hBk0)
  have hQleP : qLe (qSub P Bk) Q := bt2m_v_qLe_sub_swap (bt2m_qLe_of_lt hgapup)
  have hLloB : qLe L (qSub Q W8) := bt2m_qLe_add_right (c := qNeg W8) hQleP
  have hQle : qLe Q (qAdd P Bk) :=
    bt2m_qLe_of_sub (bt2m_qLe_of_lt (bt2n_sub_lt_of_neg_lt hgaplo))
  have hUhiB : qLe (qAdd Q W8) U := bt2m_qLe_add_right (c := W8) hQle
  have hA1 : cLe (ofRat L) (cMul (cMul a b) c) :=
    T_BT_2_2_cLe_trans _ _ _ (T_BT_2_2_ofRat_le _ _ hLlo) hL.1
  have hA2 : cLe (cMul (cMul a b) c) (ofRat U) :=
    T_BT_2_2_cLe_trans _ _ _ hL.2 (T_BT_2_2_ofRat_le _ _ hUhi)
  have hB1 : cLe (ofRat L) (cMul a (cMul b c)) :=
    T_BT_2_2_cLe_trans _ _ _ (T_BT_2_2_ofRat_le _ _ hLloB) hR.1
  have hB2 : cLe (cMul a (cMul b c)) (ofRat U) :=
    T_BT_2_2_cLe_trans _ _ _ hR.2 (T_BT_2_2_ofRat_le _ _ hUhiB)
  -- the width is at most 4*K*delta < eps
  have hC4δ' : qLt (qMul (qOfInt (4 : Int)) Bk) eps :=
    (bt2_qLt_congr_left (bt2_qEq_symm (bt2_qMul_assoc (qOfInt (4 : Int)) K δ))).mpr hC4δ
  have hwd1 : qLe (qAdd (qAdd Bk Bk) (qAdd W8 W8)) (qAdd (qAdd Bk Bk) (qAdd Bk Bk)) :=
    bt2m_qLe_add_left (bt2m_v_qLe_add2 hW8le hW8le)
  have hwd3 : qLe (qAdd (qAdd Bk Bk) (qAdd W8 W8)) (qMul (qOfInt (4 : Int)) Bk) :=
    bt2m_qLe_congr (bt2_qEq_refl _) (bt2n_four_mul Bk) hwd1
  have hwd : qLt (qSub U L) eps :=
    (bt2_qLt_congr_left (bt2n_width_eq P Bk W8)).mpr (bt2m_qLt_of_le_lt hwd3 hC4δ')
  exact ⟨L, U, hwd, hA1, hA2, hB1, hB2⟩
end Qubiticks
