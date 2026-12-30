import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_LipUncond_Proofs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
T.BT.3.2 — the exact (constant one) Lipschitz bound for the rational SINE, both halves.

btl6_cos_lip (in BT3a_Trig_Lip_Proofs) proves the cosine half of btl_lip_cos from the cut-level
addition identity.  With btl6_expRat_add a theorem of the library the identity is free, so the
sine halves are the same midpoint argument with the roles of the two middle-angle cuts
exchanged:

  sin y = sin m cos d + cos m sin d      sin x = sin m cos d - cos m sin d

At the pair (m, d) the imaginary part of the identity is the cut
  cAdd (cMul (cosRatCut m) (sinRatCut d)) (cMul (sinRatCut m) (cosRatCut d)),
and at (m, -d) it is the same two factors with the sine sign flipped, because
cosRatCut (-d) = cosRatCut d and sinRatCut (-d) = -sinRatCut d.  Bracketing the two products
gives a one-sided width, and the spread between the two centres is 2 (cos m)(sin d) plus at most
two steps, so the shift budget is the cosine one: fourteen steps for the spread, two for the
residual step, four product errors, all inside 8192 delta.

Nothing here selects a truncation index, and no step uses classical choice: every inequality is
a rational inequality between explicit shares.
-/

namespace Qubiticks

/-- The negated product, distributed: the bracket centre identity for the sine. -/
theorem btl7s_mul_neg_add (a b d : RatV3) :
    qEq (qMul a (qNeg (qAdd b d))) (qNeg (qAdd (qMul a b) (qMul a d))) :=
  bt2_qEq_trans (bt2m_qMul_neg_right a (qAdd b d))
    (bt2m_qNeg_congr (bt2_qMul_distrib a b d))

/-- **The residual step is at most two steps**, on the side the upward half needs. -/
theorem btl7s_neg_mul_le (x δ : RatV3) (hxlo : qLe (qNeg (qAdd qOne δ)) x)
    (hδ0 : qLe qZero δ) (hδ1 : qLe δ qOne) :
    qLe (qNeg (qMul x δ)) (qMul (qOfInt (2 : Int)) δ) := by
  have h2le : qLe (qAdd qOne δ) qTwo := by
    have h' : qLe (qAdd qOne δ) (qAdd qOne qOne) := bt2m_qLe_add_left hδ1
    exact bt2_qLe_trans h' (bt2m_qLe_of_qEq btl6_one_add_one)
  have hneg : qLe (qNeg x) (qAdd qOne δ) :=
    bt2_qLe_trans (bt2_qLe_neg hxlo) (bt2m_qLe_of_qEq (bt2_qNeg_neg (qAdd qOne δ)))
  have htwo : qLe (qNeg x) qTwo := bt2_qLe_trans hneg h2le
  have h3 : qLe (qMul (qNeg x) δ) (qMul (qOfInt (2 : Int)) δ) :=
    bt2m_qLe_mul_right htwo hδ0
  exact bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ (bt2m_qMul_neg_left x δ))) h3


/-- **The exact one-Lipschitz bound for the rational sine, downward half.** -/
theorem btl7_sin_lip : btl_lip_sin := by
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
  have hnm : no_max (sinRatCut y) := by
    by_cases hy : qLe qZero y
    · exact bspx_no_max_sinRatCut_pos y hy hy16
    · exact bspx_no_max_sinRatCut_neg y hy hy16
  obtain ⟨r', hr', hrr'⟩ := hnm r hmem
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
  have hbSd1 : cLe (sinRatCut d) (ofRat qOne) := btl4_sin_le_one btl6_expRat_add d h16d
  have hbSd2 : cLe (ofRat (qNeg qOne)) (sinRatCut d) :=
    btl4_sin_ge_neg_one btl6_expRat_add d h16d
  have hbCm1 : cLe (cosRatCut m) (ofRat qOne) := btl2_cos_le_one btl6_expRat_add m h16m
  have hbCm2 : cLe (ofRat (qNeg qOne)) (cosRatCut m) :=
    btl4_cos_ge_neg_one btl6_expRat_add m h16m
  have hbSm1 : cLe (sinRatCut m) (ofRat qOne) := btl4_sin_le_one btl6_expRat_add m h16m
  have hbSm2 : cLe (ofRat (qNeg qOne)) (sinRatCut m) :=
    btl4_sin_ge_neg_one btl6_expRat_add m h16m
  have hbCd1 : cLe (cosRatCut d) (ofRat qOne) := btl2_cos_le_one btl6_expRat_add d h16d
  have hbCd2 : cLe (ofRat (qNeg qOne)) (cosRatCut d) :=
    btl4_cos_ge_neg_one btl6_expRat_add d h16d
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
  have hx1le : qLe x1 qOne := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hCmL hbCm1)
  have hx1mid : qLe (qNeg qOne) (qAdd x1 δ) :=
    cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hbCm2 hCmU)
  have hx1lo : qLe (qNeg (qAdd qOne δ)) x1 := by
    have hA : qLe (qAdd (qNeg qOne) (qNeg δ)) x1 := by
      refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hx1mid)
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
    refine bt2m_qLe_congr ?_ (bt2n_qEq_refl _) hA
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hx1M : qLe x1 (qAdd qOne δ) := bt2m_qLe_of_le_of_add hx1le hδ0le
  have hx4le : qLe x4 d := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSdL hSdL1)
  have hx4mid : qLe (qNeg d) (qAdd x4 δ) := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSdU1 hSdU)
  have hx4lo : qLe (qNeg (qAdd d δ)) x4 := by
    have hA : qLe (qAdd (qNeg d) (qNeg δ)) x4 := by
      refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hx4mid)
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
    refine bt2m_qLe_congr ?_ (bt2n_qEq_refl _) hA
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hx4M : qLe x4 (qAdd d δ) := bt2m_qLe_of_le_of_add hx4le hδ0le
  have hM1 : qLe qZero (qAdd qOne δ) := bt2n_qLe_add_nonneg qOne δ bt2m_qOne_nonneg hδ0le
  have hM2 : qLe qZero (qAdd d δ) := bt2n_qLe_add_nonneg d δ hd0le hδ0le
  have hspread := btl6_mul_abs_two hM1 hM2 hx1lo hx1M hx4lo hx4M
  have hPc := btl6_prod_bracket (cosRatCut m) (sinRatCut d) hCm.1 hSd.1 x1 x4 δ
    hCmL hCmU hSdL hSdU hδ0 hδ1 hc1.1 hc1.2 hc4.1 hc4.2
  have hPs := btl6_prod_bracket (sinRatCut m) (cosRatCut d) hSm.1 hCd.1 x2 x3 δ
    hSmL hSmU hCdL hCdU hδ0 hδ1 hc2.1 hc2.2 hc3.1 hc3.2
  have h1y := btl6_expRat_add m d h16m h16d h16md
  have hSy : cEq (sinRatCut y)
      (cAdd (cMul (cosRatCut m) (sinRatCut d)) (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cEq_trans _ _ _ (btlr_sinRatCut_respects (bt2n_qEq_symm _ _ hmdy)) h1y.2
  have hsumY := cAdd_bracket hPc.1 hPc.2 hPs.1 hPs.2
  have hUyraw : cLe (sinRatCut y)
      (ofRat (qAdd (qAdd (qMul x1 x4) (bt6Eta δ)) (qAdd (qMul x2 x3) (bt6Eta δ)))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hSy) hsumY.2
  have hUyeq : qEq (qAdd (qAdd (qMul x1 x4) (bt6Eta δ)) (qAdd (qMul x2 x3) (bt6Eta δ)))
      (qAdd (qAdd (qMul x2 x3) (qMul x1 x4)) (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have hUy : cLe (sinRatCut y)
      (ofRat (qAdd (qAdd (qMul x2 x3) (qMul x1 x4)) (qAdd (bt6Eta δ) (bt6Eta δ)))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_ofRat_of_qEq _ _ hUyeq) hUyraw
  have hSnde : cEq (sinRatCut (qNeg d)) (cNeg (sinRatCut d)) := btl_sinRatCut_neg d h16d
  have hCdneg : cEq (cMul (sinRatCut m) (cosRatCut (qNeg d)))
      (cMul (sinRatCut m) (cosRatCut d)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_cosRatCut_neg d)
  have hQceq : cEq (cMul (cosRatCut m) (sinRatCut (qNeg d)))
      (cMul (cosRatCut m) (cNeg (sinRatCut d))) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) hSnde
  have hSdneg := btl6_neg_bracket (sinRatCut d) x4 δ hSdL hSdU
  have h1x := btl6_expRat_add m (qNeg d) h16m h16nd h16mnd
  have h2step : cEq
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut (qNeg d))))
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hCdneg
  have hSxraw : cEq (sinRatCut (qAdd m (qNeg d)))
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cEq_trans _ _ _ h1x.2 h2step
  have hSx : cEq (sinRatCut x)
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cEq_trans _ _ _ (btlr_sinRatCut_respects (bt2n_qEq_symm _ _ hmx)) hSxraw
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
  have hQ2 := btl6_prod_bracket (cosRatCut m) (cNeg (sinRatCut d)) hCm.1
    (T_BT_2_2_cNeg_isCut (sinRatCut d) hSd.1) x1 (qNeg (qAdd x4 δ)) δ hCmL hCmU
    hSdneg.1 hSdneg.2 hδ0 hδ1 hc1.1 hc1.2 hy4lt hy4gt
  have hQ2a : cLe (ofRat (qSub (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ)))
      (cMul (cosRatCut m) (sinRatCut (qNeg d))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hQceq) hQ2.1
  have hQ2b : cLe (cMul (cosRatCut m) (sinRatCut (qNeg d)))
      (ofRat (qAdd (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hQceq) hQ2.2
  have hsumX := cAdd_bracket hQ2a hQ2b hPs.1 hPs.2
  have hLxraw : cLe (ofRat (qAdd (qSub (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ))
      (qSub (qMul x2 x3) (bt6Eta δ)))) (sinRatCut x) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hSx) hsumX.1
  have hLxeq : qEq (qAdd (qSub (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ))
        (qSub (qMul x2 x3) (bt6Eta δ)))
      (qSub (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have hLx : cLe (ofRat (qSub (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
      (qAdd (bt6Eta δ) (bt6Eta δ)))) (sinRatCut x) :=
    bt2_cLe_of_cEq (bt2n_cEq_ofRat_of_qEq _ _ hLxeq) hLxraw
  have hspup := btl6_spread_plus x y d δ (qMul x1 x4) hd0le hd4 hδ0le hδ1le hmid hspread.1
  have hx1δ : qLe (qMul x1 δ) (qMul (qOfInt (2 : Int)) δ) := by
    have hx1two : qLe x1 qTwo := bt2_qLe_trans hx1le (by decide)
    exact bt2m_qLe_mul_right hx1two hδ0le
  have hneg2 : qLe (qAdd (qAdd (qMul x1 x4) (qMul x1 x4)) (qMul x1 δ))
      (qAdd yx (qMul (qOfInt (20 : Int)) δ)) := by
    have h1 : qLe (qAdd (qAdd (qMul x1 x4) (qMul x1 x4)) (qMul x1 δ))
        (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ)) :=
      bt2m_v_qLe_add2 hspup hx1δ
    have hB : qEq (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ))
        (qAdd yx (qMul (qOfInt (16 : Int)) δ)) := by
      have e1 : qEq (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ))
          (qAdd yx (qAdd (qMul (qOfInt (14 : Int)) δ) (qMul (qOfInt (2 : Int)) δ))) := by
        simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
          Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
      exact bt2_qEq_trans e1 (bt2_qAdd_congr_right (btl6_mul_add 14 2 δ))
    have hC : qLe (qAdd yx (qMul (qOfInt (16 : Int)) δ))
        (qAdd yx (qMul (qOfInt (20 : Int)) δ)) :=
      bt2m_qLe_add_left (btl6_mul_mono 16 20 δ hδ0le (by decide))
    exact bt2_qLe_trans (bt2m_qLe_congr (bt2n_qEq_refl _) hB h1) hC
  have hAyAx : qEq (qSub (qAdd (qMul x2 x3) (qMul x1 x4))
        (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ)))))
      (qAdd (qAdd (qMul x1 x4) (qMul x1 x4)) (qMul x1 δ)) := by
    refine bt2_qEq_trans (btl2_qSub_congr_right
      (bt2_qAdd_congr_right (btl7s_mul_neg_add x1 x4 δ))) ?_
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have he : qLe (qAdd (qSub (qAdd (qMul x2 x3) (qMul x1 x4))
        (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ)))))
        (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))
      (qAdd yx (qAdd (qMul (qOfInt (20 : Int)) δ)
        (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))) := by
    refine bt2_qLe_trans (bt2m_qLe_add_right (bt2m_qLe_of_qEq hAyAx)) ?_
    refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hneg2)
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have hsmall : qLe (qAdd (qMul (qOfInt (20 : Int)) δ)
      (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))) (qSub r' r) :=
    btl6_small δ (qSub r' r) hδ0le hδeps
  exact btl6_shift hr' hUy hLx (btl6_shift_of (qAdd (qMul x2 x3) (qMul x1 x4))
    (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
    (qAdd (bt6Eta δ) (bt6Eta δ)) (qSub r' r) yx (qMul (qOfInt (20 : Int)) δ) he hsmall)


/-- **The symmetric half for the sine: the upward shift.** -/
theorem btl7_sin_lip_up : btl_sin_lip_up := by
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
  have hnm : no_max (sinRatCut x) := by
    by_cases hx : qLe qZero x
    · exact bspx_no_max_sinRatCut_pos x hx hx16
    · exact bspx_no_max_sinRatCut_neg x hx hx16
  obtain ⟨r', hr', hrr'⟩ := hnm r hmem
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
  have hbSd1 : cLe (sinRatCut d) (ofRat qOne) := btl4_sin_le_one btl6_expRat_add d h16d
  have hbSd2 : cLe (ofRat (qNeg qOne)) (sinRatCut d) :=
    btl4_sin_ge_neg_one btl6_expRat_add d h16d
  have hbCm1 : cLe (cosRatCut m) (ofRat qOne) := btl2_cos_le_one btl6_expRat_add m h16m
  have hbCm2 : cLe (ofRat (qNeg qOne)) (cosRatCut m) :=
    btl4_cos_ge_neg_one btl6_expRat_add m h16m
  have hbSm1 : cLe (sinRatCut m) (ofRat qOne) := btl4_sin_le_one btl6_expRat_add m h16m
  have hbSm2 : cLe (ofRat (qNeg qOne)) (sinRatCut m) :=
    btl4_sin_ge_neg_one btl6_expRat_add m h16m
  have hbCd1 : cLe (cosRatCut d) (ofRat qOne) := btl2_cos_le_one btl6_expRat_add d h16d
  have hbCd2 : cLe (ofRat (qNeg qOne)) (cosRatCut d) :=
    btl4_cos_ge_neg_one btl6_expRat_add d h16d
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
  have hx1le : qLe x1 qOne := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hCmL hbCm1)
  have hx1mid : qLe (qNeg qOne) (qAdd x1 δ) :=
    cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hbCm2 hCmU)
  have hx1lo : qLe (qNeg (qAdd qOne δ)) x1 := by
    have hA : qLe (qAdd (qNeg qOne) (qNeg δ)) x1 := by
      refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hx1mid)
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
    refine bt2m_qLe_congr ?_ (bt2n_qEq_refl _) hA
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hx1M : qLe x1 (qAdd qOne δ) := bt2m_qLe_of_le_of_add hx1le hδ0le
  have hx4le : qLe x4 d := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSdL hSdL1)
  have hx4mid : qLe (qNeg d) (qAdd x4 δ) := cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSdU1 hSdU)
  have hx4lo : qLe (qNeg (qAdd d δ)) x4 := by
    have hA : qLe (qAdd (qNeg d) (qNeg δ)) x4 := by
      refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hx4mid)
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
    refine bt2m_qLe_congr ?_ (bt2n_qEq_refl _) hA
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hx4M : qLe x4 (qAdd d δ) := bt2m_qLe_of_le_of_add hx4le hδ0le
  have hM1 : qLe qZero (qAdd qOne δ) := bt2n_qLe_add_nonneg qOne δ bt2m_qOne_nonneg hδ0le
  have hM2 : qLe qZero (qAdd d δ) := bt2n_qLe_add_nonneg d δ hd0le hδ0le
  have hspread := btl6_mul_abs_two hM1 hM2 hx1lo hx1M hx4lo hx4M
  have hPc := btl6_prod_bracket (cosRatCut m) (sinRatCut d) hCm.1 hSd.1 x1 x4 δ
    hCmL hCmU hSdL hSdU hδ0 hδ1 hc1.1 hc1.2 hc4.1 hc4.2
  have hPs := btl6_prod_bracket (sinRatCut m) (cosRatCut d) hSm.1 hCd.1 x2 x3 δ
    hSmL hSmU hCdL hCdU hδ0 hδ1 hc2.1 hc2.2 hc3.1 hc3.2
  have hSnde : cEq (sinRatCut (qNeg d)) (cNeg (sinRatCut d)) := btl_sinRatCut_neg d h16d
  have hCdneg : cEq (cMul (sinRatCut m) (cosRatCut (qNeg d)))
      (cMul (sinRatCut m) (cosRatCut d)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_cosRatCut_neg d)
  have hQceq : cEq (cMul (cosRatCut m) (sinRatCut (qNeg d)))
      (cMul (cosRatCut m) (cNeg (sinRatCut d))) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) hSnde
  have hSdneg := btl6_neg_bracket (sinRatCut d) x4 δ hSdL hSdU
  have h1x := btl6_expRat_add m (qNeg d) h16m h16nd h16mnd
  have h2step : cEq
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut (qNeg d))))
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hCdneg
  have hSxraw : cEq (sinRatCut (qAdd m (qNeg d)))
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cEq_trans _ _ _ h1x.2 h2step
  have hSx : cEq (sinRatCut x)
      (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg d)))
        (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cEq_trans _ _ _ (btlr_sinRatCut_respects (bt2n_qEq_symm _ _ hmx)) hSxraw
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
  have hQ2 := btl6_prod_bracket (cosRatCut m) (cNeg (sinRatCut d)) hCm.1
    (T_BT_2_2_cNeg_isCut (sinRatCut d) hSd.1) x1 (qNeg (qAdd x4 δ)) δ hCmL hCmU
    hSdneg.1 hSdneg.2 hδ0 hδ1 hc1.1 hc1.2 hy4lt hy4gt
  have hQ2a : cLe (ofRat (qSub (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ)))
      (cMul (cosRatCut m) (sinRatCut (qNeg d))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hQceq) hQ2.1
  have hQ2b : cLe (cMul (cosRatCut m) (sinRatCut (qNeg d)))
      (ofRat (qAdd (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hQceq) hQ2.2
  have hsumX := cAdd_bracket hQ2a hQ2b hPs.1 hPs.2
  have hUxraw : cLe (sinRatCut x)
      (ofRat (qAdd (qAdd (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ))
        (qAdd (qMul x2 x3) (bt6Eta δ)))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hSx) hsumX.2
  have hUxeq : qEq (qAdd (qAdd (qMul x1 (qNeg (qAdd x4 δ))) (bt6Eta δ))
        (qAdd (qMul x2 x3) (bt6Eta δ)))
      (qAdd (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have hUx : cLe (sinRatCut x)
      (ofRat (qAdd (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ)))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_ofRat_of_qEq _ _ hUxeq) hUxraw
  have h1y := btl6_expRat_add m d h16m h16d h16md
  have hSy : cEq (sinRatCut y)
      (cAdd (cMul (cosRatCut m) (sinRatCut d)) (cMul (sinRatCut m) (cosRatCut d))) :=
    bt2n_cEq_trans _ _ _ (btlr_sinRatCut_respects (bt2n_qEq_symm _ _ hmdy)) h1y.2
  have hsumY := cAdd_bracket hPc.1 hPc.2 hPs.1 hPs.2
  have hLyraw : cLe (ofRat (qAdd (qSub (qMul x1 x4) (bt6Eta δ))
      (qSub (qMul x2 x3) (bt6Eta δ)))) (sinRatCut y) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hSy) hsumY.1
  have hLyeq : qEq (qAdd (qSub (qMul x1 x4) (bt6Eta δ)) (qSub (qMul x2 x3) (bt6Eta δ)))
      (qSub (qAdd (qMul x2 x3) (qMul x1 x4)) (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have hLy : cLe (ofRat (qSub (qAdd (qMul x2 x3) (qMul x1 x4))
      (qAdd (bt6Eta δ) (bt6Eta δ)))) (sinRatCut y) :=
    bt2_cLe_of_cEq (bt2n_cEq_ofRat_of_qEq _ _ hLyeq) hLyraw
  have hspmin := btl6_spread_minus x y d δ (qMul x1 x4) hd0le hd4 hδ0le hδ1le hmid hspread.2
  have hspneg : qLe (qNeg (qAdd (qMul x1 x4) (qMul x1 x4))) (qAdd yx (qMul (qOfInt (14 : Int)) δ)) :=
    bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qNeg_neg (qAdd yx (qMul (qOfInt (14 : Int)) δ)))
      (bt2_qLe_neg hspmin)
  have hx1δneg : qLe (qNeg (qMul x1 δ)) (qMul (qOfInt (2 : Int)) δ) :=
    btl7s_neg_mul_le x1 δ hx1lo hδ0le hδ1le
  have hneg2 : qLe (qNeg (qAdd (qAdd (qMul x1 x4) (qMul x1 x4)) (qMul x1 δ)))
      (qAdd yx (qMul (qOfInt (20 : Int)) δ)) := by
    have h1 : qLe (qAdd (qNeg (qAdd (qMul x1 x4) (qMul x1 x4))) (qNeg (qMul x1 δ)))
        (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ)) :=
      bt2m_v_qLe_add2 hspneg hx1δneg
    have hA : qEq (qAdd (qNeg (qAdd (qMul x1 x4) (qMul x1 x4))) (qNeg (qMul x1 δ)))
        (qNeg (qAdd (qAdd (qMul x1 x4) (qMul x1 x4)) (qMul x1 δ))) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hB : qEq (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ))
        (qAdd yx (qMul (qOfInt (16 : Int)) δ)) := by
      have e1 : qEq (qAdd (qAdd yx (qMul (qOfInt (14 : Int)) δ)) (qMul (qOfInt (2 : Int)) δ))
          (qAdd yx (qAdd (qMul (qOfInt (14 : Int)) δ) (qMul (qOfInt (2 : Int)) δ))) := by
        simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
          Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
      exact bt2_qEq_trans e1 (bt2_qAdd_congr_right (btl6_mul_add 14 2 δ))
    have hC : qLe (qAdd yx (qMul (qOfInt (16 : Int)) δ))
        (qAdd yx (qMul (qOfInt (20 : Int)) δ)) :=
      bt2m_qLe_add_left (btl6_mul_mono 16 20 δ hδ0le (by decide))
    exact bt2_qLe_trans (bt2m_qLe_congr hA hB h1) hC
  have hAyAx : qEq (qSub (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
        (qAdd (qMul x2 x3) (qMul x1 x4)))
      (qNeg (qAdd (qAdd (qMul x1 x4) (qMul x1 x4)) (qMul x1 δ))) := by
    refine bt2_qEq_trans (btl2_qSub_congr_left
      (bt2_qAdd_congr_right (btl7s_mul_neg_add x1 x4 δ))) ?_
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have he : qLe (qAdd (qSub (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
        (qAdd (qMul x2 x3) (qMul x1 x4)))
        (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))
      (qAdd yx (qAdd (qMul (qOfInt (20 : Int)) δ)
        (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))))) := by
    refine bt2_qLe_trans (bt2m_qLe_add_right (bt2m_qLe_of_qEq hAyAx)) ?_
    refine bt2m_qLe_congr (bt2n_qEq_refl _) ?_ (bt2m_qLe_add_right hneg2)
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  have hsmall : qLe (qAdd (qMul (qOfInt (20 : Int)) δ)
      (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ)))) (qSub r' r) :=
    btl6_small δ (qSub r' r) hδ0le hδeps
  exact btl6_shift hr' hUx hLy (btl6_shift_of (qAdd (qMul x2 x3) (qMul x1 (qNeg (qAdd x4 δ))))
    (qAdd (qMul x2 x3) (qMul x1 x4))
    (qAdd (bt6Eta δ) (bt6Eta δ)) (qSub r' r) yx (qMul (qOfInt (20 : Int)) δ) he hsmall)

end Qubiticks
