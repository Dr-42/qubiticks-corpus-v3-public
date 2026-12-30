import Qubiticks.Era0.Strata1_Qubitic.QB2_Seal_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

set_option maxHeartbeats 8000000

namespace Qubiticks
namespace QB2

open Qubiticks.RingKit

@[reducible] def seal2V (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i
@[reducible] def seal2C (k : Int) : RingKit.RExpr := RingKit.RExpr.const k
@[reducible] def seal2A (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b
@[reducible] def seal2M (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b

theorem seal2_qOfNat_num_ne_zero (n : Nat) (h : 0 < n) :
    (qOfInt (n : Int)).num ≠ 0 := by
  intro hz
  have hn : n = 0 := Int.ofNat_eq_zero.mp hz
  omega

theorem seal2_cancel_mul_left (c a b : RatV3) (hc : c.num ≠ 0)
    (h : qEq (qMul c a) (qMul c b)) : qEq a b := by
  have hinv : qEq (qMul c (qInv c hc)) qOne := qMul_inv c hc
  have hinv' : qEq (qMul (qInv c hc) c) qOne :=
    qEq_trans (qMul_comm (qInv c hc) c) hinv
  have hstepA : qEq (qMul (qMul (qInv c hc) c) a) (qMul qOne a) :=
    qEq_congr_mul hinv' (qEq_refl a)
  have hstepA2 : qEq (qMul qOne a) a :=
    qEq_trans (qMul_comm qOne a) (qMul_one a)
  have h1 : qEq (qMul (qInv c hc) (qMul c a)) a :=
    qEq_trans (qEq_symm (qMul_assoc (qInv c hc) c a))
      (qEq_trans hstepA hstepA2)
  have hstepB : qEq (qMul (qMul (qInv c hc) c) b) (qMul qOne b) :=
    qEq_congr_mul hinv' (qEq_refl b)
  have hstepB2 : qEq (qMul qOne b) b :=
    qEq_trans (qMul_comm qOne b) (qMul_one b)
  have h2 : qEq (qMul (qInv c hc) (qMul c b)) b :=
    qEq_trans (qEq_symm (qMul_assoc (qInv c hc) c b))
      (qEq_trans hstepB hstepB2)
  have h3 : qEq (qMul (qInv c hc) (qMul c a)) (qMul (qInv c hc) (qMul c b)) :=
    qEq_congr_mul (qEq_refl (qInv c hc)) h
  exact qEq_trans (qEq_symm h1) (qEq_trans h3 h2)

theorem T_QB_2_3_newton_bridge : T_QB_2_3_newton_bridge_stmt := by
  unfold T_QB_2_3_newton_bridge_stmt
  intro C M
  have hnz : (qOfInt (C.boundaryEdges : Int)).num ≠ 0 :=
    seal2_qOfNat_num_ne_zero C.boundaryEdges C.boundaryEdges_pos
  -- matching and tiling give: (nR * bit) * (4 G_N) = nR * (h0 * h0)
  have hMT : qEq (qMul (qMul (qOfInt (C.boundaryEdges : Int)) C.bitValue)
      (qMul qFour M.G_N)) (qMul (qOfInt (C.boundaryEdges : Int)) (qMul C.h0 C.h0)) :=
    qEq_trans M.matching (qEq_symm C.tiling)
  have hAssoc : qEq (qMul (qMul (qOfInt (C.boundaryEdges : Int)) C.bitValue)
      (qMul qFour M.G_N))
      (qMul (qOfInt (C.boundaryEdges : Int)) (qMul C.bitValue (qMul qFour M.G_N))) :=
    qMul_assoc _ _ _
  have h1 : qEq (qMul (qOfInt (C.boundaryEdges : Int)) (qMul C.bitValue (qMul qFour M.G_N)))
      (qMul (qOfInt (C.boundaryEdges : Int)) (qMul C.h0 C.h0)) :=
    qEq_trans (qEq_symm hAssoc) hMT
  have h2 : qEq (qMul C.bitValue (qMul qFour M.G_N)) (qMul C.h0 C.h0) :=
    seal2_cancel_mul_left (qOfInt (C.boundaryEdges : Int)) _ _ hnz h1
  have h2c : qEq (qMul (qMul qFour M.G_N) C.bitValue) (qMul C.h0 C.h0) :=
    qEq_trans (qEq_symm (qMul_comm C.bitValue (qMul qFour M.G_N))) h2
  refine ⟨h2c, ?_⟩
  -- kappa from kappa_norm and the reordered matching relation
  have hK : qEq (qMul M.kappaSq C.bitValue)
      (qMul (qMul (qOfInt 8) (qMul C.circleValue M.G_N)) C.bitValue) :=
    qEq_congr_mul M.kappa_norm (qEq_refl C.bitValue)
  have hReorder : qEq
      (qMul (qMul (qOfInt 8) (qMul C.circleValue M.G_N)) C.bitValue)
      (qMul (qOfInt 2) (qMul C.circleValue (qMul (qMul qFour M.G_N) C.bitValue))) := by
    refine RingKit.qRing_eq
      (fun i => if i = 0 then C.circleValue else if i = 1 then M.G_N else C.bitValue)
      (seal2M (seal2M (seal2C 8) (seal2M (seal2V 0) (seal2V 1))) (seal2V 2))
      (seal2M (seal2C 2)
        (seal2M (seal2V 0) (seal2M (seal2M (seal2C 4) (seal2V 1)) (seal2V 2))))
      ?_
    decide
  have hSub : qEq
      (qMul (qOfInt 2) (qMul C.circleValue (qMul (qMul qFour M.G_N) C.bitValue)))
      (qMul (qOfInt 2) (qMul C.circleValue (qMul C.h0 C.h0))) :=
    qEq_congr_mul (qEq_refl _) (qEq_congr_mul (qEq_refl _) h2c)
  exact qEq_trans hK (qEq_trans hReorder hSub)


theorem seal_cMul_isReal (a b : Cut) (ha : IsReal a) (hb : IsReal b) :
    IsReal (cMul a b) := by
  have hcut : IsCut (cMul a b) := T_BT_2_2_cMul_isCut a b ha.1 hb.1
  refine ⟨hcut, ?_⟩
  refine btl9_near_located (cMul a b) ?_
  intro eps heps
  obtain ⟨x0a, hx0a⟩ := ha.1.2.1
  obtain ⟨Mba, hMba⟩ := ha.1.2.2.1
  obtain ⟨x0b, hx0b⟩ := hb.1.2.1
  obtain ⟨Mbb, hMbb⟩ := hb.1.2.2.1
  let Ca : RatV3 := qAdd (qAdd qOne (bt2m_yabs x0a)) (bt2m_yabs Mba)
  let Cb : RatV3 := qAdd (qAdd qOne (bt2m_yabs x0b)) (bt2m_yabs Mbb)
  let P : RatV3 := qAdd qOne Ca
  let Q : RatV3 := qAdd qOne Cb
  let K : RatV3 := qAdd P (qAdd Q qOne)
  have hCa_nonneg : qLe qZero Ca := by
    have h1 : qLe qZero (qAdd qOne (bt2m_yabs x0a)) :=
      bt2n_qLe_add_nonneg qOne (bt2m_yabs x0a) (bt2_qLe_of_lt (by decide : qLt qZero qOne))
        (bt2m_yabs_nonneg x0a)
    exact bt2n_qLe_add_nonneg (qAdd qOne (bt2m_yabs x0a)) (bt2m_yabs Mba) h1 (bt2m_yabs_nonneg Mba)
  have hCb_nonneg : qLe qZero Cb := by
    have h1 : qLe qZero (qAdd qOne (bt2m_yabs x0b)) :=
      bt2n_qLe_add_nonneg qOne (bt2m_yabs x0b) (bt2_qLe_of_lt (by decide : qLt qZero qOne))
        (bt2m_yabs_nonneg x0b)
    exact bt2n_qLe_add_nonneg (qAdd qOne (bt2m_yabs x0b)) (bt2m_yabs Mbb) h1 (bt2m_yabs_nonneg Mbb)
  have hOne_pos : qLt qZero qOne := by decide
  have hPpos : qLt qZero P := by
    have h : qLt qZero (qAdd Ca qOne) := bt2m_add_pos hCa_nonneg hOne_pos
    exact (bt2_qLt_congr_right (bt2_qAdd_comm Ca qOne)).mp h
  have hCb1pos : qLt qZero (qAdd Cb qOne) := bt2m_add_pos hCb_nonneg hOne_pos
  have hQpos : qLt qZero Q := by
    have h : qLt qZero (qAdd Cb qOne) := hCb1pos
    exact (bt2_qLt_congr_right (bt2_qAdd_comm Cb qOne)).mp h
  have hQ1pos : qLt qZero (qAdd Q qOne) := bt2m_add_pos (bt2_qLe_of_lt hQpos) hOne_pos
  have hKpos : qLt qZero K := bt2m_add_pos (bt2_qLe_of_lt hPpos) hQ1pos
  let D : RatV3 := qAdd (qMul (qOfInt (8 : Int)) K) eps
  have hEight_pos : qLt qZero (qOfInt (8 : Int)) := by decide
  have h8Kpos : qLt qZero (qMul (qOfInt (8 : Int)) K) :=
    bt2n_qMul_pos _ _ hEight_pos hKpos
  have hDpos : qLt qZero D := bt2m_add_pos (bt2_qLe_of_lt h8Kpos) heps
  have hDne : D.num ≠ 0 := by
    have h := (bt2_qLt_zero_iff D).mp hDpos
    omega
  let d : RatV3 := qMul eps (qInv D hDne)
  have hdpos : qLt qZero d :=
    bt2n_qMul_pos eps (qInv D hDne) heps (bt2m_qInv_pos hDpos hDne)
  have hdlt1 : qLt d qOne := by
    have h8K_lt_D : qLt (qMul (qOfInt (8 : Int)) K) D :=
      bt2n_qAdd_self_lt _ eps heps
    have hEps_lt_D : qLt eps (qAdd eps (qMul (qOfInt (8 : Int)) K)) :=
      bt2n_qAdd_self_lt eps _ h8Kpos
    have hEps_lt_D' : qLt eps D := by
      have hcomm : qEq (qAdd eps (qMul (qOfInt (8 : Int)) K)) D := by
        unfold D
        exact bt2_qAdd_comm eps (qMul (qOfInt (8 : Int)) K)
      exact (bt2_qLt_congr_right hcomm).mp hEps_lt_D
    have hOneD : qEq (qMul qOne D) D := by
      exact bt2_qEq_trans (bt2_qMul_comm qOne D) (bt2_qMul_one D)
    have heps_lt_oneD : qLt eps (qMul qOne D) :=
      (bt2_qLt_congr_right hOneD).mpr hEps_lt_D'
    exact (bt2m_qLt_div_left_iff hDpos hDne).mpr heps_lt_oneD
  let Ma : RatV3 := bt2n_bracket_M d x0a Mba
  let Mb : RatV3 := bt2n_bracket_M d x0b Mbb
  let M : RatV3 := qAdd Ma (qAdd Mb qOne)
  have hMa_lin : qEq Ma (qAdd d Ca) := bt2n_bracket_M_lin d x0a Mba
  have hMb_lin : qEq Mb (qAdd d Cb) := bt2n_bracket_M_lin d x0b Mbb
  have hMa_lt_P : qLt Ma P := by
    have h : qLt (qAdd d Ca) (qAdd qOne Ca) := bt2_qLt_add_right hdlt1
    show qLt Ma (qAdd qOne Ca)
    exact (bt2_qLt_congr_left hMa_lin).mpr h
  have hMb_lt_Q : qLt Mb Q := by
    have h : qLt (qAdd d Cb) (qAdd qOne Cb) := bt2_qLt_add_right hdlt1
    show qLt Mb (qAdd qOne Cb)
    exact (bt2_qLt_congr_left hMb_lin).mpr h
  have hMb1_lt_Q1 : qLt (qAdd Mb qOne) (qAdd Q qOne) :=
    bt2_qLt_add_right hMb_lt_Q
  have hM_lt_K : qLt M K := by
    have h := bt2_qAdd_lt_add hMa_lt_P hMb1_lt_Q1
    exact h
  have hMd_lt_Kd : qLt (qMul M d) (qMul K d) :=
    bt2_qMul_lt_mul_right_pos hM_lt_K hdpos
  have h8Md_lt_8Kd : qLt (qMul (qOfInt (8 : Int)) (qMul M d)) (qMul (qOfInt (8 : Int)) (qMul K d)) :=
    bt2_qMul_lt_mul_left_pos hMd_lt_Kd hEight_pos
  have h8Kd_lt_eps : qLt (qMul (qOfInt (8 : Int)) (qMul K d)) eps := by
    let B : RatV3 := qMul (qMul (qOfInt (8 : Int)) K) eps
    have hEq : qEq (qMul (qOfInt (8 : Int)) (qMul K d))
        (qMul B (qInv D hDne)) := by
      unfold d B
      have h1 : qEq (qMul (qOfInt (8 : Int)) (qMul K (qMul eps (qInv D hDne))))
          (qMul (qOfInt (8 : Int)) (qMul (qMul K eps) (qInv D hDne))) :=
        qEq_congr_mul (qEq_refl _) (qEq_symm (qMul_assoc K eps (qInv D hDne)))
      have h2 : qEq (qMul (qOfInt (8 : Int)) (qMul (qMul K eps) (qInv D hDne)))
          (qMul (qMul (qOfInt (8 : Int)) (qMul K eps)) (qInv D hDne)) :=
        qEq_symm (qMul_assoc (qOfInt (8 : Int)) (qMul K eps) (qInv D hDne))
      have h3 : qEq (qMul (qMul (qOfInt (8 : Int)) (qMul K eps)) (qInv D hDne))
          (qMul (qMul (qMul (qOfInt (8 : Int)) K) eps) (qInv D hDne)) :=
        qEq_congr_mul (qEq_symm (qMul_assoc (qOfInt (8 : Int)) K eps)) (qEq_refl _)
      exact qEq_trans h1 (qEq_trans h2 h3)
    have hDiv : qLt (qMul B (qInv D hDne)) eps := by
      have h8K_lt_D : qLt (qMul (qOfInt (8 : Int)) K) D := bt2n_qAdd_self_lt _ eps heps
      have hB_lt_BD : qLt (qMul (qMul (qOfInt (8 : Int)) K) eps) (qMul D eps) :=
        bt2_qMul_lt_mul_right_pos h8K_lt_D heps
      have hB_lt_BepsD : qLt B (qMul eps D) :=
        (bt2_qLt_congr_right (bt2_qMul_comm D eps)).mp hB_lt_BD
      exact (bt2m_qLt_div_left_iff hDpos hDne).mpr hB_lt_BepsD
    exact (bt2_qLt_congr_left hEq).mpr hDiv
  have hWidth_lt' := bt2_qLt_trans h8Md_lt_8Kd h8Kd_lt_eps
  obtain ⟨x, hMa0, hdMa, hxMa, hxMaLo, hxa, hax⟩ :=
    bt2n_bracket_data_at a ha d x0a Mba hx0a hMba hdpos
  obtain ⟨y, hMb0, hdMb, hyMb, hyMbLo, hyb, hby⟩ :=
    bt2n_bracket_data_at b hb d x0b Mbb hx0b hMbb hdpos
  have hMa0' : qLe qZero Ma := bt2m_qLe_of_lt hMa0
  have hMb0' : qLe qZero Mb := bt2m_qLe_of_lt hMb0
  have hMb1_lt : qLt Mb (qAdd Mb qOne) := bt2n_qAdd_self_lt Mb qOne hOne_pos
  have hMb1pos : qLt qZero (qAdd Mb qOne) := bt2m_qLt_of_le_lt hMb0' hMb1_lt
  have hstep : qLe (qAdd Mb qOne) M := bt2n_qLe_add_nonneg_left Ma (qAdd Mb qOne) hMa0'
  have hMa_lt_M : qLt Ma M := bt2n_qAdd_self_lt Ma (qAdd Mb qOne) hMb1pos
  have hMb_lt_M : qLt Mb M := bt2_qLt_of_lt_le hMb1_lt hstep
  have hMpos : qLt qZero M := bt2_qLt_of_lt_le hMb1pos hstep
  have hdM : qLt d M := bt2_qLt_of_lt_le hdMa (bt2_qLe_of_lt hMa_lt_M)
  have hxM : qLt x M := bt2_qLt_of_lt_le hxMa (bt2_qLe_of_lt hMa_lt_M)
  have hxM' : qLt (qNeg M) x := by
    have h1 : qLt (qNeg M) (qNeg Ma) := bt2_qNeg_lt_neg hMa_lt_M
    exact bt2_qLt_trans h1 hxMaLo
  have hyM : qLt y M := bt2_qLt_of_lt_le hyMb (bt2_qLe_of_lt hMb_lt_M)
  have hyM' : qLt (qNeg M) y := by
    have h1 : qLt (qNeg M) (qNeg Mb) := bt2_qNeg_lt_neg hMb_lt_M
    exact bt2_qLt_trans h1 hyMbLo
  have hres := cMul_near_ofRat a b ha.1 hb.1 x y d M hxa hax hyb hby hdpos hdM hMpos hxM hxM' hyM hyM'
  let z : RatV3 := qMul x y
  let br : RatV3 := qMul (qOfInt (8 : Int)) (qMul M d)
  have hzlow : cLe (ofRat (qSub z eps)) (cMul a b) := by
    have hNeg : qLt (qNeg eps) (qNeg br) := bt2_qNeg_lt_neg hWidth_lt'
    have hlt : qLt (qSub z eps) (qSub z br) := bt2_qLt_add_left (c := z) hNeg
    have hle : cLe (ofRat (qSub z eps)) (ofRat (qSub z br)) :=
      T_BT_2_2_ofRat_le _ _ (bt2_qLe_of_lt hlt)
    have hres1 : cLe (ofRat (qSub z br)) (cMul a b) := hres.1
    exact T_BT_2_2_cLe_trans _ _ _ hle hres1
  have hzup : cLe (cMul a b) (ofRat (qAdd z eps)) := by
    have hlt : qLt (qAdd z br) (qAdd z eps) := bt2_qLt_add_left (c := z) hWidth_lt'
    have hle : cLe (ofRat (qAdd z br)) (ofRat (qAdd z eps)) :=
      T_BT_2_2_ofRat_le _ _ (bt2_qLe_of_lt hlt)
    exact T_BT_2_2_cLe_trans _ _ _ hres.2 hle
  exact ⟨z, hzlow, hzup⟩


theorem seal_ofRat_scale_cancel {r : RatV3} (hne : r.num ≠ 0)
    {A B : Cut} (hA : IsReal A) (hB : IsReal B)
    (h : cEq (cMul (ofRat r) A) (cMul (ofRat r) B)) : cEq A B := by
  let ri : Cut := ofRat (qInv r hne)
  have hri : IsReal ri := QB1.qb1_ofRat_isReal (qInv r hne)
  have hrR : IsReal (ofRat r) := QB1.qb1_ofRat_isReal r
  have hri_mul : cEq (cMul ri (ofRat r)) (ofRat qOne) := by
    have hOf : cEq (ofRat (qMul (qInv r hne) r)) (cMul ri (ofRat r)) :=
      T_BT_2_2_ofRat_mul (qInv r hne) r
    have hq : qEq (qMul (qInv r hne) r) qOne :=
      qEq_trans (qMul_comm (qInv r hne) r) (qMul_inv r hne)
    have hQ : cEq (ofRat (qMul (qInv r hne) r)) (ofRat qOne) :=
      bt2n_cEq_ofRat_of_qEq _ _ hq
    exact bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hOf) hQ
  have hOneA : cEq (cMul (ofRat qOne) A) A := by
    have hOfOne : cEq (ofRat qOne) one := T_BT_2_2_ofRat_one
    have hcongr : cEq (cMul (ofRat qOne) A) (cMul one A) :=
      bt2n_cMul_congr _ _ _ _ hOfOne (bt2n_cEq_refl A)
    have hcomm : cEq (cMul one A) (cMul A one) := T_BT_2_2_cMul_comm one A
    have hone : cEq (cMul A one) A := T_BT_2_2_cMul_one A hA
    exact bt2_cEq_trans _ _ _ hcongr (bt2_cEq_trans _ _ _ hcomm hone)
  have hOneB : cEq (cMul (ofRat qOne) B) B := by
    have hOfOne : cEq (ofRat qOne) one := T_BT_2_2_ofRat_one
    have hcongr : cEq (cMul (ofRat qOne) B) (cMul one B) :=
      bt2n_cMul_congr _ _ _ _ hOfOne (bt2n_cEq_refl B)
    have hcomm : cEq (cMul one B) (cMul B one) := T_BT_2_2_cMul_comm one B
    have hone : cEq (cMul B one) B := T_BT_2_2_cMul_one B hB
    exact bt2_cEq_trans _ _ _ hcongr (bt2_cEq_trans _ _ _ hcomm hone)
  have h1A : cEq (cMul ri (cMul (ofRat r) A)) A := by
    have hassoc : cEq (cMul ri (cMul (ofRat r) A)) (cMul (cMul ri (ofRat r)) A) :=
      bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc ri (ofRat r) A hri hrR hA)
    have hcongr : cEq (cMul (cMul ri (ofRat r)) A) (cMul (ofRat qOne) A) :=
      bt2n_cMul_congr _ _ _ _ hri_mul (bt2n_cEq_refl A)
    exact bt2_cEq_trans _ _ _ hassoc (bt2_cEq_trans _ _ _ hcongr hOneA)
  have h1B : cEq (cMul ri (cMul (ofRat r) B)) B := by
    have hassoc : cEq (cMul ri (cMul (ofRat r) B)) (cMul (cMul ri (ofRat r)) B) :=
      bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc ri (ofRat r) B hri hrR hB)
    have hcongr : cEq (cMul (cMul ri (ofRat r)) B) (cMul (ofRat qOne) B) :=
      bt2n_cMul_congr _ _ _ _ hri_mul (bt2n_cEq_refl B)
    exact bt2_cEq_trans _ _ _ hassoc (bt2_cEq_trans _ _ _ hcongr hOneB)
  have hcongr : cEq (cMul ri (cMul (ofRat r) A)) (cMul ri (cMul (ofRat r) B)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl ri) h
  exact bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ h1A)
    (bt2_cEq_trans _ _ _ hcongr h1B)

theorem seal_cut_rewire (B C P G L A : Cut)
    (hA : cEq A (cMul B C))
    (hB : IsReal B) (hC : IsReal C) (hP : IsReal P) (hG : IsReal G) (hL : IsReal L) :
    cEq (cMul (cMul A (cMul P G)) L) (cMul B (cMul P (cMul (cMul C G) L))) := by
  let X : Cut := cMul C G
  let Y : Cut := cMul P G
  let Z : Cut := cMul X L
  have hX : IsReal X := seal_cMul_isReal C G hC hG
  have hY : IsReal Y := seal_cMul_isReal P G hP hG
  have hLZ : IsReal Z := seal_cMul_isReal X L hX hL
  have hCY : IsReal (cMul C Y) := seal_cMul_isReal C Y hC hY
  have hPX : IsReal (cMul P X) := seal_cMul_isReal P X hP hX
  have hPZ : IsReal (cMul P Z) := seal_cMul_isReal P Z hP hLZ
  have hStart : cEq (cMul (cMul A Y) L) (cMul (cMul (cMul B C) Y) L) :=
    bt2n_cMul_congr _ _ _ _
      (bt2n_cMul_congr _ _ _ _ hA (bt2n_cEq_refl Y)) (bt2n_cEq_refl L)
  have h1 : cEq (cMul (cMul (cMul B C) Y) L) (cMul (cMul B (cMul C Y)) L) :=
    bt2n_cMul_congr _ _ _ _ (T_BT_2_2_cMul_assoc B C Y hB hC hY) (bt2n_cEq_refl L)
  have h2 : cEq (cMul (cMul B (cMul C Y)) L) (cMul B (cMul (cMul C Y) L)) :=
    T_BT_2_2_cMul_assoc B (cMul C Y) L hB hCY hL
  have hCY_eq : cEq (cMul C Y) (cMul P X) := by
    have hcy : cEq (cMul C Y) (cMul (cMul C P) G) :=
      bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc C P G hC hP hG)
    have hcp : cEq (cMul (cMul C P) G) (cMul (cMul P C) G) :=
      bt2n_cMul_congr _ _ _ _ (T_BT_2_2_cMul_comm C P) (bt2n_cEq_refl G)
    have hpx : cEq (cMul (cMul P C) G) (cMul P X) :=
      T_BT_2_2_cMul_assoc P C G hP hC hG
    exact bt2_cEq_trans _ _ _ hcy (bt2_cEq_trans _ _ _ hcp hpx)
  have h3 : cEq (cMul (cMul C Y) L) (cMul (cMul P X) L) :=
    bt2n_cMul_congr _ _ _ _ hCY_eq (bt2n_cEq_refl L)
  have h4 : cEq (cMul (cMul P X) L) (cMul P Z) :=
    T_BT_2_2_cMul_assoc P X L hP hX hL
  have h34 : cEq (cMul (cMul C Y) L) (cMul P Z) := bt2_cEq_trans _ _ _ h3 h4
  have h5 : cEq (cMul B (cMul (cMul C Y) L)) (cMul B (cMul P Z)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl B) h34
  have h6 : cEq (cMul B (cMul (cMul C Y) L)) (cMul B (cMul P Z)) := h5
  exact bt2_cEq_trans _ _ _ hStart (bt2_cEq_trans _ _ _ h1 (bt2_cEq_trans _ _ _ h2 h6))

theorem T_QB_2_3_newton_bridge_cut : T_QB_2_3_newton_bridge_cut_stmt := by
  unfold T_QB_2_3_newton_bridge_cut_stmt
  intro C M
  let e : Cut := ofRat (qOfInt (C.boundaryEdges : Int))
  let fourG : Cut := cMul (ofRat qFour) M.G_N
  have hne : (qOfInt (C.boundaryEdges : Int)).num ≠ 0 := by
    have hpos : (0 : Int) < (C.boundaryEdges : Int) := by
      exact_mod_cast C.boundaryEdges_pos
    have hr : qLt qZero (qOfInt (C.boundaryEdges : Int)) := by
      simp only [qLt, qOfInt, qZero]
      omega
    have h := (bt2_qLt_zero_iff (qOfInt (C.boundaryEdges : Int))).mp hr
    omega
  have hr : qLt qZero (qOfInt (C.boundaryEdges : Int)) := by
    have hpos : (0 : Int) < (C.boundaryEdges : Int) := by
      exact_mod_cast C.boundaryEdges_pos
    simp only [qLt, qOfInt, qZero]
    omega
  have hE_real : IsReal e := QB1.qb1_ofRat_isReal _
  have hLn2_real : IsReal ln2Cut := bt3a_ln2_isReal
  have hPi_real : IsReal piCut := btl11_piCut_isReal
  have h4G : IsReal fourG := seal_cMul_isReal (ofRat qFour) M.G_N
    (QB1.qb1_ofRat_isReal qFour) M.G_N_real
  have hLn2G : IsReal (cMul ln2Cut fourG) := seal_cMul_isReal ln2Cut fourG hLn2_real h4G
  have hH0Sq : IsReal (cMul C.h0 C.h0) := seal_cMul_isReal C.h0 C.h0 C.h0_real C.h0_real
  have hMT : cEq (cMul (cMul e ln2Cut) fourG) (cMul e (cMul C.h0 C.h0)) :=
    bt2_cEq_trans _ _ _ M.matching (bt2n_cEq_symm _ _ C.tiling)
  have hAssoc : cEq (cMul (cMul e ln2Cut) fourG) (cMul e (cMul ln2Cut fourG)) :=
    T_BT_2_2_cMul_assoc e ln2Cut fourG hE_real hLn2_real h4G
  have hFactor : cEq (cMul e (cMul ln2Cut fourG)) (cMul e (cMul C.h0 C.h0)) :=
    bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hAssoc) hMT
  have hCancel : cEq (cMul ln2Cut fourG) (cMul C.h0 C.h0) :=
    seal_ofRat_scale_cancel hne hLn2G hH0Sq hFactor
  have hGoal1 : cEq (cMul fourG ln2Cut) (cMul C.h0 C.h0) :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cMul_comm fourG ln2Cut) hCancel
  have hGoal2 : cEq (cMul M.kappaSq ln2Cut)
      (cMul (ofRat qTwo) (cMul piCut (cMul C.h0 C.h0))) := by
    have h8q : qEq (qOfInt (8 : Int)) (qMul qTwo qFour) := by decide
    have h8 : cEq (ofRat (qOfInt (8 : Int))) (cMul (ofRat qTwo) (ofRat qFour)) :=
      bt2_cEq_trans _ _ _ (bt2n_cEq_ofRat_of_qEq _ _ h8q) (T_BT_2_2_ofRat_mul qTwo qFour)
    have hE2R : IsReal (ofRat qTwo) := QB1.qb1_ofRat_isReal qTwo
    have hE4R : IsReal (ofRat qFour) := QB1.qb1_ofRat_isReal qFour
    have hRewire := seal_cut_rewire (ofRat qTwo) (ofRat qFour) piCut M.G_N ln2Cut
      (ofRat (qOfInt (8 : Int))) h8 hE2R hE4R hPi_real M.G_N_real hLn2_real
    have hSub : cEq (cMul M.kappaSq ln2Cut)
        (cMul (cMul (ofRat (qOfInt (8 : Int))) (cMul piCut M.G_N)) ln2Cut) :=
      bt2n_cMul_congr _ _ _ _ M.kappa_norm (bt2n_cEq_refl ln2Cut)
    have hSubst : cEq
        (cMul (ofRat qTwo) (cMul piCut (cMul (cMul (ofRat qFour) M.G_N) ln2Cut)))
        (cMul (ofRat qTwo) (cMul piCut (cMul C.h0 C.h0))) := by
      have hInner : cEq (cMul piCut (cMul (cMul (ofRat qFour) M.G_N) ln2Cut))
          (cMul piCut (cMul C.h0 C.h0)) :=
        bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl piCut) hGoal1
      exact bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl (ofRat qTwo)) hInner
    exact bt2_cEq_trans _ _ _ hSub (bt2_cEq_trans _ _ _ hRewire hSubst)
  exact ⟨hGoal1, hGoal2⟩

end QB2
end Qubiticks
