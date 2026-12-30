import Qubiticks.Era0.Strata1_Qubitic.QB1_TickField_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB1_CutSqrt_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_CutOrder_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_Complex_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_Stone_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 extension — continuous tick field, PROOFS.

The order and equality laws are derived from the constructive cut square root and
the constructive cut-order lemmas.  Every construction is explicit.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Qubiticks
namespace QB1Tick
open Qubiticks
open Qubiticks.QB1
open Qubiticks.QB1CutSqrt
open Qubiticks.QB1CutOrder

-- ---------------------------------------------------------------------------
-- varpi = 1 - 4 eps: locatedness, positivity, order and injectivity
-- ---------------------------------------------------------------------------

theorem varpi_respects {e1 e2 : Cut} (h : cEq e1 e2) :
    cEq (varpi e1) (varpi e2) := by
  unfold varpi
  exact cSub_congr_cEq (bt2_cEq_refl (ofRat qOne))
    (cMul_congr_cEq (bt2_cEq_refl (ofRat qFour)) h)

theorem varpi_isReal (eps : Cut) (heps : IsReal eps) : IsReal (varpi eps) := by
  unfold varpi
  have h4 : IsReal (cMul (ofRat qFour) eps) :=
    cut_cMul_isReal (ofRat qFour) eps (qb1_ofRat_isReal qFour) heps
  have hneg : IsReal (cNeg (cMul (ofRat qFour) eps)) := IsReal_cNeg h4
  exact IsReal_cAdd (qb1_ofRat_isReal qOne) hneg

theorem varpi_le_one {eps : Cut} (heps : IsReal eps) (he0 : cLe zero eps) :
    cLe (varpi eps) (ofRat qOne) := by
  have h40 : cLe zero (ofRat qFour) := T_BT_2_2_ofRat_le qZero qFour (by decide : qLe qZero qFour)
  have h4Eq : cEq (cMul (ofRat qFour) eps) (cMulNonneg (ofRat qFour) eps) :=
    cMul_nonneg_eq (ofRat qFour) eps (T_BT_2_2_ofRat_isCut qFour) heps.1 h40 he0
  have h4nonneg0 : cLe zero (cMulNonneg (ofRat qFour) eps) :=
    fun _ hq => Or.inl hq
  have h4nonneg : cLe zero (cMul (ofRat qFour) eps) :=
    bt2_cLe_of_cEq_right (T_BT_2_2_cEq_symm _ _ h4Eq) h4nonneg0
  have hnegle : cLe (cNeg (cMul (ofRat qFour) eps)) zero :=
    bt2_cLe_of_cEq_right (V := cNeg zero) (V' := zero) bt2n_cNeg_zero
      (bt2_cNeg_anti_le (U := zero) (V := cMul (ofRat qFour) eps) h4nonneg)
  have hmono : cLe (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) eps)))
      (cAdd (ofRat qOne) zero) :=
    bt2_cAdd_mono_le (T_BT_2_2_cLe_refl (ofRat qOne)) hnegle
  have hzero : cEq (cAdd (ofRat qOne) zero) (ofRat qOne) :=
    qb1_cAdd_zero_right (ofRat qOne)
      ((T_BT_2_2_ofRat_isCut qOne).2.2.2.1)
      ((T_BT_2_2_ofRat_isCut qOne).2.2.2.2)
  exact bt2_cLe_of_cEq_right hzero hmono

theorem varpi_pos {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cLt zero (varpi eps) := by
  have heps : IsReal eps := hzone.1
  have he0 : cLe zero eps := hzone.2.1
  have hlt : cLt eps (ofRat qQuarter) := hzone.2.2
  rcases hlt with ⟨r0, hr0q, hr0not⟩
  have hr0nn : qLe qZero r0 := by
    have hn : ¬ qLt r0 qZero := fun hneg => hr0not (he0 r0 hneg)
    exact bt2n_qLe_of_not_qLt r0 qZero hn
  obtain ⟨u, hr0u, huq⟩ := bt2n_qLt_dense r0 qQuarter hr0q
  have heps_u : cLt eps (ofRat u) := ⟨r0, hr0u, hr0not⟩
  have hu_pos : qLt qZero u := qLt_of_qLe_of_qLt qZero r0 u hr0nn hr0u
  have h4u : qLt (qMul qFour u) qOne := by
    have h4pos : qLt qZero qFour := by decide
    have h1 : qLt (qMul u qFour) (qMul qQuarter qFour) :=
      bt2_qMul_lt_mul_right_pos huq h4pos
    have hq : qEq (qMul qQuarter qFour) qOne := by decide
    have h1' : qLt (qMul u qFour) qOne :=
      (qLt_congr (qEq_refl (qMul u qFour)) hq).mp h1
    exact (qLt_congr (qMul_comm qFour u) (qEq_refl qOne)).mpr h1'
  have h4pos : qLt qZero qFour := by decide
  have hnonneg : cLt (cMulNonneg (ofRat qFour) eps) (ofRat qOne) :=
    qb1_cMulNonneg_upper qFour u qOne h4pos hu_pos eps heps.1 heps_u h4u
  have h40 : cLe zero (ofRat qFour) := T_BT_2_2_ofRat_le qZero qFour (by decide : qLe qZero qFour)
  have h4Eq : cEq (cMul (ofRat qFour) eps) (cMulNonneg (ofRat qFour) eps) :=
    cMul_nonneg_eq (ofRat qFour) eps (T_BT_2_2_ofRat_isCut qFour) heps.1 h40 he0
  have h4lt1 : cLt (cMul (ofRat qFour) eps) (ofRat qOne) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ h4Eq) hnonneg
  have h4real : IsReal (cMul (ofRat qFour) eps) :=
    cut_cMul_isReal (ofRat qFour) eps (qb1_ofRat_isReal qFour) heps
  exact cLt_sub_of_lt h4real (T_BT_2_2_ofRat_isCut qOne) h4lt1

theorem varpi_strict_anti {e1 e2 : Cut} (h1 : InZone TickZone.matter e1)
    (h2 : InZone TickZone.matter e2) (hlt : cLt e1 e2) :
    cLt (varpi e2) (varpi e1) := by
  have he1 : IsReal e1 := h1.1
  have he2 : IsReal e2 := h2.1
  have h10 : cLe zero e1 := h1.2.1
  have h20 : cLe zero e2 := h2.2.1
  have h4pos : cLt zero (ofRat qFour) :=
    T_BT_2_2_ofRat_lt qZero qFour (by decide : qLt qZero qFour)
  have h4lt0 : cLt (cMul e1 (ofRat qFour)) (cMul e2 (ofRat qFour)) :=
    cLt_cMul_right_pos he1 he2 (qb1_ofRat_isReal qFour) h10 h20 h4pos hlt
  have h4lt : cLt (cMul (ofRat qFour) e1) (cMul (ofRat qFour) e2) := by
    have hL : cEq (cMul e1 (ofRat qFour)) (cMul (ofRat qFour) e1) :=
      T_BT_2_2_cMul_comm e1 (ofRat qFour)
    have hR : cEq (cMul e2 (ofRat qFour)) (cMul (ofRat qFour) e2) :=
      T_BT_2_2_cMul_comm e2 (ofRat qFour)
    exact qb1_cLt_congr_right hR (qb1_cLt_congr_left hL h4lt0)
  have h4e1real : IsReal (cMul (ofRat qFour) e1) :=
    cut_cMul_isReal (ofRat qFour) e1 (qb1_ofRat_isReal qFour) he1
  have h4e2real : IsReal (cMul (ofRat qFour) e2) :=
    cut_cMul_isReal (ofRat qFour) e2 (qb1_ofRat_isReal qFour) he2
  have h4neg : cLt (cNeg (cMul (ofRat qFour) e2)) (cNeg (cMul (ofRat qFour) e1)) :=
    cLt_cNeg h4e1real.1 h4e2real.1 h4lt
  have hneg2real : IsReal (cNeg (cMul (ofRat qFour) e2)) := IsReal_cNeg h4e2real
  have hneg1real : IsReal (cNeg (cMul (ofRat qFour) e1)) := IsReal_cNeg h4e1real
  have hAdd : cLt (cAdd (cNeg (cMul (ofRat qFour) e2)) (ofRat qOne))
      (cAdd (cNeg (cMul (ofRat qFour) e1)) (ofRat qOne)) :=
    cLt_cAdd_right hneg2real.1 hneg1real.1 (qb1_ofRat_isReal qOne) h4neg
  have hcommL : cEq (cAdd (cNeg (cMul (ofRat qFour) e2)) (ofRat qOne))
      (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e2))) :=
    T_BT_2_2_cAdd_comm _ _
  have hcommR : cEq (cAdd (cNeg (cMul (ofRat qFour) e1)) (ofRat qOne))
      (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e1))) :=
    T_BT_2_2_cAdd_comm _ _
  have h1' : cLt (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e2)))
      (cAdd (cNeg (cMul (ofRat qFour) e1)) (ofRat qOne)) :=
    qb1_cLt_congr_left hcommL hAdd
  exact qb1_cLt_congr_right hcommR h1'

theorem varpi_inj {e1 e2 : Cut} (he1 : IsReal e1) (he2 : IsReal e2)
    (h : cEq (varpi e1) (varpi e2)) : cEq e1 e2 := by
  have hA1real : IsReal (cMul (ofRat qFour) e1) :=
    cut_cMul_isReal (ofRat qFour) e1 (qb1_ofRat_isReal qFour) he1
  have hA2real : IsReal (cMul (ofRat qFour) e2) :=
    cut_cMul_isReal (ofRat qFour) e2 (qb1_ofRat_isReal qFour) he2
  have h1 : cEq (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e1)))
      (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e2))) := h
  have hcommA : cEq (cAdd (cNeg (cMul (ofRat qFour) e1)) (ofRat qOne))
      (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e1))) :=
    T_BT_2_2_cAdd_comm _ _
  have hcommB : cEq (cAdd (cNeg (cMul (ofRat qFour) e2)) (ofRat qOne))
      (cAdd (ofRat qOne) (cNeg (cMul (ofRat qFour) e2))) :=
    T_BT_2_2_cAdd_comm _ _
  have hcomm : cEq (cAdd (cNeg (cMul (ofRat qFour) e1)) (ofRat qOne))
      (cAdd (cNeg (cMul (ofRat qFour) e2)) (ofRat qOne)) :=
    bt2_cEq_trans _ _ _ hcommA
      (bt2_cEq_trans _ _ _ h1 (bt2n_cEq_symm _ _ hcommB))
  have hneg1real : IsReal (cNeg (cMul (ofRat qFour) e1)) := IsReal_cNeg hA1real
  have hneg2real : IsReal (cNeg (cMul (ofRat qFour) e2)) := IsReal_cNeg hA2real
  have hnegEq : cEq (cNeg (cMul (ofRat qFour) e1)) (cNeg (cMul (ofRat qFour) e2)) :=
    cAdd_cancel_right hneg1real hneg2real (qb1_ofRat_isReal qOne) hcomm
  have hprodEq : cEq (cMul (ofRat qFour) e1) (cMul (ofRat qFour) e2) :=
    cNeg_inj hA1real hA2real hnegEq
  exact cMul_ofRat_cancel (by decide : qLt qZero qFour) he1 he2 hprodEq

-- ---------------------------------------------------------------------------
-- omega, h and their order/equality laws
-- ---------------------------------------------------------------------------

theorem omega_isReal (eps : Cut) (heps : IsReal eps) : IsReal (omega eps) :=
  sqrtCut_isReal (varpi eps) (varpi_isReal eps heps)

theorem omega_respects {e1 e2 : Cut} (h : cEq e1 e2) :
    cEq (omega e1) (omega e2) :=
  sqrtCut_congr (varpi_respects h)

theorem omega_sq_matter {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cEq (cMul (omega eps) (omega eps)) (varpi eps) := by
  have heps : IsReal eps := hzone.1
  have hvar : IsReal (varpi eps) := varpi_isReal eps heps
  have hpos : cLt zero (varpi eps) := varpi_pos hzone
  have hle : cLe zero (varpi eps) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hvar.1 hpos
  exact sqrtCut_sq (varpi eps) hvar hle

theorem omega_pos_matter {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cLt zero (omega eps) :=
  sqrtCut_pos (varpi_isReal eps hzone.1) (varpi_pos hzone)

theorem omega_le_one_matter {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cLe (omega eps) (ofRat qOne) :=
  sqrtCut_le_one (varpi_le_one hzone.1 hzone.2.1)

theorem omega_strict_anti_matter {e1 e2 : Cut} (h1 : InZone TickZone.matter e1)
    (h2 : InZone TickZone.matter e2) (hlt : cLt e1 e2) :
    cLt (omega e2) (omega e1) := by
  have hvar2 : IsReal (varpi e2) := varpi_isReal e2 h2.1
  have hvar1 : IsReal (varpi e1) := varpi_isReal e1 h1.1
  have hpos2 : cLt zero (varpi e2) := varpi_pos h2
  have hpos1 : cLt zero (varpi e1) := varpi_pos h1
  have hle2 : cLe zero (varpi e2) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hvar2.1 hpos2
  have hle1 : cLe zero (varpi e1) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hvar1.1 hpos1
  exact sqrtCut_strict_mono hvar2 hvar1 hle2 hle1 (varpi_strict_anti h1 h2 hlt)

theorem h_respects (F : TickField) {e1 e2 : Cut} (heq : cEq e1 e2) :
    cEq (h F e1) (h F e2) :=
  cMul_congr_cEq (omega_respects heq) (bt2_cEq_refl F.h0)

theorem h_sq_matter (F : TickField) {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cEq (cMul (h F eps) (h F eps)) (cMul (varpi eps) (cMul F.h0 F.h0)) := by
  let O : Cut := omega eps
  let H0 : Cut := F.h0
  have hO : IsReal O := omega_isReal eps hzone.1
  have hH0 : IsReal H0 := F.h0_real
  have hOH0 : IsReal (cMul O H0) := cut_cMul_isReal O H0 hO hH0
  have hH0H0 : IsReal (cMul H0 H0) := cut_cMul_isReal H0 H0 hH0 hH0
  have hOsq : cEq (cMul O O) (varpi eps) := omega_sq_matter hzone
  have h1 : cEq (cMul (cMul O H0) (cMul O H0)) (cMul O (cMul H0 (cMul O H0))) :=
    T_BT_2_2_cMul_assoc O H0 (cMul O H0) hO hH0 hOH0
  have h2 : cEq (cMul O (cMul H0 (cMul O H0))) (cMul O (cMul (cMul H0 O) H0)) :=
    cMul_congr_cEq (bt2_cEq_refl O)
      (bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc H0 O H0 hH0 hO hH0))
  have h3 : cEq (cMul O (cMul (cMul H0 O) H0)) (cMul O (cMul (cMul O H0) H0)) :=
    cMul_congr_cEq (bt2_cEq_refl O)
      (cMul_congr_cEq (T_BT_2_2_cMul_comm H0 O) (bt2_cEq_refl H0))
  have h4 : cEq (cMul O (cMul (cMul O H0) H0)) (cMul O (cMul O (cMul H0 H0))) :=
    cMul_congr_cEq (bt2_cEq_refl O)
      (T_BT_2_2_cMul_assoc O H0 H0 hO hH0 hH0)
  have h5 : cEq (cMul O (cMul O (cMul H0 H0))) (cMul (cMul O O) (cMul H0 H0)) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc O O (cMul H0 H0) hO hO hH0H0)
  have h6 : cEq (cMul (cMul O O) (cMul H0 H0)) (cMul (varpi eps) (cMul H0 H0)) :=
    cMul_congr_cEq hOsq (bt2_cEq_refl (cMul H0 H0))
  exact bt2_cEq_trans _ _ _ h1
    (bt2_cEq_trans _ _ _ h2
      (bt2_cEq_trans _ _ _ h3
        (bt2_cEq_trans _ _ _ h4 (bt2_cEq_trans _ _ _ h5 h6))))

theorem h_pos_matter (F : TickField) {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cLt zero (h F eps) := by
  have hO : IsReal (omega eps) := omega_isReal eps hzone.1
  exact cLt_zero_cMul hO F.h0_real (omega_pos_matter hzone) F.h0_pos

theorem h_le_h0_matter (F : TickField) {eps : Cut} (hzone : InZone TickZone.matter eps) :
    cLe (h F eps) F.h0 := by
  let O : Cut := omega eps
  let H0 : Cut := F.h0
  have hO : IsReal O := omega_isReal eps hzone.1
  have hH0 : IsReal H0 := F.h0_real
  have hOpos : cLt zero O := omega_pos_matter hzone
  have hO0 : cLe zero O := cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hO.1 hOpos
  have hO1 : cLe O (ofRat qOne) := omega_le_one_matter hzone
  have hH00 : cLe zero H0 :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hH0.1 F.h0_pos
  have hEqO : cEq (cMul O H0) (cMulNonneg O H0) :=
    cMul_nonneg_eq O H0 hO.1 hH0.1 hO0 hH00
  have hmono : cLe (cMulNonneg O H0) (cMulNonneg (ofRat qOne) H0) :=
    bt2m_cMulNonneg_mono hO1 (T_BT_2_2_cLe_refl H0)
  have hEqOne : cEq (cMul (ofRat qOne) H0) (cMulNonneg (ofRat qOne) H0) :=
    cMul_nonneg_eq (ofRat qOne) H0 (T_BT_2_2_ofRat_isCut qOne) hH0.1
      (T_BT_2_2_ofRat_le qZero qOne (by decide : qLe qZero qOne)) hH00
  have hOne : cEq (cMul (ofRat qOne) H0) H0 :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cMul_comm (ofRat qOne) H0)
      (T_BT_2_2_cMul_one H0 hH0)
  have hOneNonneg : cEq (cMulNonneg (ofRat qOne) H0) H0 :=
    bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hEqOne) hOne
  have hle1 : cLe (cMul O H0) (cMulNonneg O H0) := bt2m_cLe_of_cEq hEqO
  have hle2 : cLe (cMulNonneg O H0) (cMulNonneg (ofRat qOne) H0) := hmono
  have hle3 : cLe (cMulNonneg (ofRat qOne) H0) H0 := bt2m_cLe_of_cEq hOneNonneg
  exact T_BT_2_2_cLe_trans _ _ _ hle1 (T_BT_2_2_cLe_trans _ _ _ hle2 hle3)

theorem h_anti_matter (F : TickField) {e1 e2 : Cut} (h1 : InZone TickZone.matter e1)
    (h2 : InZone TickZone.matter e2) (hlt : cLt e1 e2) :
    cLt (h F e2) (h F e1) := by
  have hO1 : IsReal (omega e1) := omega_isReal e1 h1.1
  have hO2 : IsReal (omega e2) := omega_isReal e2 h2.1
  have hO10 : cLe zero (omega e1) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hO1.1 (omega_pos_matter h1)
  have hO20 : cLe zero (omega e2) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hO2.1 (omega_pos_matter h2)
  exact cLt_cMul_right_pos hO2 hO1 F.h0_real hO20 hO10 F.h0_pos
    (omega_strict_anti_matter h1 h2 hlt)

theorem h_inj_matter (F : TickField) {e1 e2 : Cut} (h1 : InZone TickZone.matter e1)
    (h2 : InZone TickZone.matter e2) (hEq : cEq (h F e1) (h F e2)) :
    cEq e1 e2 := by
  have hO1 : IsReal (omega e1) := omega_isReal e1 h1.1
  have hO2 : IsReal (omega e2) := omega_isReal e2 h2.1
  have hO10 : cLe zero (omega e1) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hO1.1 (omega_pos_matter h1)
  have hO20 : cLe zero (omega e2) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) hO2.1 (omega_pos_matter h2)
  have hOeq : cEq (omega e1) (omega e2) :=
    cMul_cancel_right_pos_of_nonneg hO1 hO2 F.h0_real hO10 hO20 F.h0_pos
      hEq
  -- omega injectivity
  have hOsq1 : cEq (cMul (omega e1) (omega e1)) (varpi e1) := omega_sq_matter h1
  have hOsq2 : cEq (cMul (omega e2) (omega e2)) (varpi e2) := omega_sq_matter h2
  have hvarEq : cEq (varpi e1) (varpi e2) :=
    bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hOsq1)
      (bt2_cEq_trans _ _ _ (cMul_congr_cEq hOeq hOeq) hOsq2)
  exact varpi_inj h1.1 h2.1 hvarEq

theorem omega_inj_matter {e1 e2 : Cut} (h1 : InZone TickZone.matter e1)
    (h2 : InZone TickZone.matter e2) (hEq : cEq (omega e1) (omega e2)) :
    cEq e1 e2 := by
  have hOsq1 : cEq (cMul (omega e1) (omega e1)) (varpi e1) := omega_sq_matter h1
  have hOsq2 : cEq (cMul (omega e2) (omega e2)) (varpi e2) := omega_sq_matter h2
  have hvarEq : cEq (varpi e1) (varpi e2) :=
    bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hOsq1)
      (bt2_cEq_trans _ _ _ (cMul_congr_cEq hEq hEq) hOsq2)
  exact varpi_inj h1.1 h2.1 hvarEq

-- ---------------------------------------------------------------------------
-- the tested statements, discovered here as definitions of TickField
-- ---------------------------------------------------------------------------

theorem vacZone : InZone TickZone.matter vacEps :=
  ⟨qb1_ofRat_isReal qZero, (fun _ hq => hq),
    T_BT_2_2_ofRat_lt qZero qQuarter (by decide : qLt qZero qQuarter)⟩

def vac : TickLocus :=
  matterLocus vacEps (qb1_ofRat_isReal qZero) vacZone

theorem T_QB1Tick_rung_bounds (r : RungShare) : T_QB1Tick_rung_bounds_stmt r :=
  ⟨r.s_nonneg, r.s_le_one⟩

theorem T_QB1Tick_omega_sq (_F : TickField) (eps : Cut) :
    T_QB1Tick_omega_sq_stmt _F eps :=
  fun hzone => omega_sq_matter hzone

theorem T_QB1Tick_h_sq (F : TickField) (eps : Cut) :
    T_QB1Tick_h_sq_stmt F eps :=
  fun hzone => h_sq_matter F hzone

theorem T_QB1Tick_omega_inj_iff (_F : TickField) (e1 e2 : Cut) :
    T_QB1Tick_omega_inj_iff_stmt _F e1 e2 := by
  intro h1 h2
  constructor
  · exact omega_inj_matter h1 h2
  · exact omega_respects

theorem T_QB1Tick_omega_strict_anti (_F : TickField) (e1 e2 : Cut) :
    T_QB1Tick_omega_strict_anti_stmt _F e1 e2 :=
  fun h1 h2 hlt => omega_strict_anti_matter h1 h2 hlt

theorem T_QB1Tick_strict_monotone (F : TickField) (e1 e2 : Cut) :
    T_QB1Tick_strict_monotone_stmt F e1 e2 := by
  intro h1 h2 hlt
  exact ⟨⟨omega_pos_matter h2, omega_strict_anti_matter h1 h2 hlt,
      omega_le_one_matter h1⟩,
    ⟨h_pos_matter F h2, h_anti_matter F h1 h2 hlt, h_le_h0_matter F h1⟩⟩

theorem h_transport_inner (F : TickField) {e1 e2 : Cut} (h1 : InZone TickZone.matter e1)
    (h2 : InZone TickZone.matter e2) :
    cEq (cMul (h F e1) (omega e2)) (cMul (omega e1) (h F e2)) := by
  have hO1 : IsReal (omega e1) := omega_isReal e1 h1.1
  have hO2 : IsReal (omega e2) := omega_isReal e2 h2.1
  have hH0 : IsReal F.h0 := F.h0_real
  have h1' : cEq (cMul (h F e1) (omega e2))
      (cMul (omega e1) (cMul F.h0 (omega e2))) := by
    unfold h
    exact T_BT_2_2_cMul_assoc (omega e1) F.h0 (omega e2) hO1 hH0 hO2
  exact bt2_cEq_trans _ _ _ h1'
    (cMul_congr_cEq (bt2_cEq_refl (omega e1)) (T_BT_2_2_cMul_comm F.h0 (omega e2)))

theorem T_QB1Tick_transport (F : TickField) (e1 e2 X : Cut) :
    T_QB1Tick_transport_stmt F e1 e2 X := by
  intro h1 h2
  exact cMul_congr_cEq (bt2_cEq_refl X) (h_transport_inner F h1 h2)

theorem T_QB1Tick_nucleon_single_iff (F : TickField) (e1 e2 : Cut) :
    T_QB1Tick_nucleon_single_iff_stmt F e1 e2 := by
  intro h1 h2
  constructor
  · exact h_inj_matter F h1 h2
  · exact h_respects F

theorem T_QB1Tick_nucleon_reduce (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_EM e1 e2 : Cut) : T_QB1Tick_nucleon_reduce_stmt F poleWeightP poleWeightN eps_EM e1 e2 := by
  intro _h1 _h2 heq
  refine cSub_congr_cEq (bt2_cEq_refl _) ?_
  exact cMul_congr_cEq (bt2_cEq_refl eps_EM) (h_respects F (bt2n_cEq_symm _ _ heq))

theorem eff_transport_helper (F : TickField) {eps_eff eps_EM eps_pole eps_e : Cut}
    (hpole : InZone TickZone.matter eps_pole) (he : InZone TickZone.matter eps_e)
    (heff : IsReal eps_eff) (hEM : IsReal eps_EM)
    (hratio : CutQuotEq eps_eff eps_EM (omega eps_pole) (omega eps_e)) :
    cEq (cMul eps_eff (h F eps_e)) (cMul eps_EM (h F eps_pole)) := by
  have hOe : IsReal (omega eps_e) := omega_isReal eps_e he.1
  have hOp : IsReal (omega eps_pole) := omega_isReal eps_pole hpole.1
  have hH0 : IsReal F.h0 := F.h0_real
  have hratio' : cEq (cMul eps_eff (omega eps_e)) (cMul eps_EM (omega eps_pole)) := hratio
  have hA : cEq (cMul eps_eff (h F eps_e)) (cMul (cMul eps_eff (omega eps_e)) F.h0) := by
    unfold h
    exact bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc eps_eff (omega eps_e) F.h0 heff hOe hH0)
  have hB : cEq (cMul (cMul eps_eff (omega eps_e)) F.h0)
      (cMul (cMul eps_EM (omega eps_pole)) F.h0) :=
    cMul_congr_cEq hratio' (bt2_cEq_refl F.h0)
  have hC : cEq (cMul (cMul eps_EM (omega eps_pole)) F.h0)
      (cMul eps_EM (h F eps_pole)) := by
    unfold h
    exact T_BT_2_2_cMul_assoc eps_EM (omega eps_pole) F.h0 hEM hOp hH0
  exact bt2_cEq_trans _ _ _ hA (bt2_cEq_trans _ _ _ hB hC)

theorem T_QB1Tick_eff_transport (F : TickField)
    (eps_eff eps_EM eps_pole eps_e : Cut) :
    T_QB1Tick_eff_transport_stmt F eps_eff eps_EM eps_pole eps_e := by
  intro hpole he hEff hEM hratio
  exact eff_transport_helper F hpole he hEff hEM hratio

theorem T_QB1Tick_window_shift (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_EM eps_eff eps_pole eps_e : Cut) :
    T_QB1Tick_window_shift_stmt F poleWeightP poleWeightN eps_EM eps_eff eps_pole eps_e := by
  intro hpole he hEff hEM hratio
  have heff := eff_transport_helper F hpole he hEff hEM hratio
  unfold nucleonWindowShifted nucleonWindowSingle
  exact cSub_congr_cEq (bt2_cEq_refl _) heff

-- ---------------------------------------------------------------------------
-- ADM records
-- ---------------------------------------------------------------------------

theorem ADMNsq_isReal (A : ADMRecord) : IsReal (ADMNsq A) := by
  unfold ADMNsq
  exact IsReal_cAdd (varpi_isReal A.eps A.eps_real) A.Q_real

theorem ADMNsq_nonneg (A : ADMRecord) : cLe zero (ADMNsq A) := by
  unfold ADMNsq
  have hvpos : cLt zero (varpi A.eps) := varpi_pos A.eps_zone
  have hv0 : cLe zero (varpi A.eps) :=
    cLe_of_cLt (T_BT_2_2_ofRat_isCut qZero) (varpi_isReal A.eps A.eps_real).1 hvpos
  have hmono : cLe (cAdd zero zero) (cAdd (varpi A.eps) A.Q) :=
    bt2_cAdd_mono_le hv0 A.Q_nonneg
  exact bt2_cLe_of_cEq bt2_cAdd_zero_self hmono

theorem ADMN_isReal (A : ADMRecord) : IsReal (ADMN A) :=
  sqrtCut_isReal (ADMNsq A) (ADMNsq_isReal A)

theorem ADMN_sq (A : ADMRecord) :
    cEq (cMul (ADMN A) (ADMN A)) (ADMNsq A) :=
  sqrtCut_sq (ADMNsq A) (ADMNsq_isReal A) (ADMNsq_nonneg A)

theorem ADMOmega_sq (A : ADMRecord) :
    cEq (cMul (ADMOmega A) (ADMOmega A)) (varpi A.eps) :=
  omega_sq_matter A.eps_zone

theorem ADM_eq_iff (A : ADMRecord) :
    (cEq (cMul (ADMN A) (ADMN A)) (cMul (ADMOmega A) (ADMOmega A))) ↔ cEq A.Q zero := by
  constructor
  · intro h
    have hN : cEq (cMul (ADMN A) (ADMN A)) (ADMNsq A) := ADMN_sq A
    have hO : cEq (cMul (ADMOmega A) (ADMOmega A)) (varpi A.eps) := ADMOmega_sq A
    have hvarEq : cEq (ADMNsq A) (varpi A.eps) :=
      bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hN) (bt2_cEq_trans _ _ _ h hO)
    have h0var : cEq (cAdd (varpi A.eps) zero) (varpi A.eps) :=
      T_BT_2_2_cAdd_zero (varpi A.eps) (varpi_isReal A.eps A.eps_real).1
    have hEq0 : cEq (cAdd (varpi A.eps) A.Q) (cAdd (varpi A.eps) zero) :=
      bt2_cEq_trans _ _ _ hvarEq (bt2n_cEq_symm _ _ h0var)
    have hcommL : cEq (cAdd (varpi A.eps) A.Q) (cAdd A.Q (varpi A.eps)) :=
      T_BT_2_2_cAdd_comm (varpi A.eps) A.Q
    have hcommR : cEq (cAdd (varpi A.eps) zero) (cAdd zero (varpi A.eps)) :=
      T_BT_2_2_cAdd_comm (varpi A.eps) zero
    have hcomm : cEq (cAdd A.Q (varpi A.eps)) (cAdd zero (varpi A.eps)) :=
      bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hcommL)
        (bt2_cEq_trans _ _ _ hEq0 hcommR)
    exact cAdd_cancel_right A.Q_real (qb1_ofRat_isReal qZero)
      (varpi_isReal A.eps A.eps_real) hcomm
  · intro hQ
    have hN : cEq (cMul (ADMN A) (ADMN A)) (ADMNsq A) := ADMN_sq A
    have hO : cEq (cMul (ADMOmega A) (ADMOmega A)) (varpi A.eps) := ADMOmega_sq A
    have hsum : cEq (ADMNsq A) (cAdd (varpi A.eps) A.Q) := bt2_cEq_refl (ADMNsq A)
    have hsum0 : cEq (cAdd (varpi A.eps) A.Q) (varpi A.eps) := by
      have h := bt2_cAdd_congr_cEq (bt2_cEq_refl (varpi A.eps)) hQ
      have h0 : cEq (cAdd (varpi A.eps) zero) (varpi A.eps) :=
        T_BT_2_2_cAdd_zero (varpi A.eps) (varpi_isReal A.eps A.eps_real).1
      exact bt2_cEq_trans _ _ _ h h0
    exact bt2_cEq_trans _ _ _ hN
      (bt2_cEq_trans _ _ _ hsum0 (bt2n_cEq_symm _ _ hO))

theorem T_QB1Tick_adm_Q_nonneg (A : ADMRecord) : T_QB1Tick_adm_Q_nonneg_stmt A :=
  A.Q_nonneg

theorem T_QB1Tick_adm_lapse_split (A : ADMRecord) : T_QB1Tick_adm_lapse_split_stmt A := by
  have hN : cEq (cMul (ADMN A) (ADMN A)) (ADMNsq A) := ADMN_sq A
  have hO : cEq (cMul (ADMOmega A) (ADMOmega A)) (varpi A.eps) := ADMOmega_sq A
  have h1 : cEq (ADMNsq A) (cAdd (cMul (ADMOmega A) (ADMOmega A)) A.Q) := by
    unfold ADMNsq
    exact bt2_cAdd_congr_cEq (bt2n_cEq_symm _ _ hO) (bt2_cEq_refl A.Q)
  exact bt2_cEq_trans _ _ _ hN h1

theorem T_QB1Tick_adm_lapse_ge (A : ADMRecord) : T_QB1Tick_adm_lapse_ge_stmt A := by
  have hN : cEq (cMul (ADMN A) (ADMN A)) (cAdd (varpi A.eps) A.Q) := by
    exact bt2_cEq_trans _ _ _ (ADMN_sq A) (bt2_cEq_refl (ADMNsq A))
  have hO : cEq (cMul (ADMOmega A) (ADMOmega A)) (varpi A.eps) := ADMOmega_sq A
  have h0var : cEq (cAdd (varpi A.eps) zero) (varpi A.eps) :=
    T_BT_2_2_cAdd_zero (varpi A.eps) (varpi_isReal A.eps A.eps_real).1
  have hle : cLe (varpi A.eps) (cAdd (varpi A.eps) A.Q) := by
    have hmono : cLe (cAdd (varpi A.eps) zero) (cAdd (varpi A.eps) A.Q) :=
      bt2_cAdd_mono_le (T_BT_2_2_cLe_refl (varpi A.eps)) A.Q_nonneg
    exact bt2_cLe_of_cEq h0var hmono
  have hle1 : cLe (cMul (ADMOmega A) (ADMOmega A)) (cAdd (varpi A.eps) A.Q) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hO) hle
  exact bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hN) hle1

theorem T_QB1Tick_adm_lapse_eq_iff (A : ADMRecord) : T_QB1Tick_adm_lapse_eq_iff_stmt A :=
  ADM_eq_iff A

theorem T_QB1Tick_adm_shift_nonzero (A : ADMRecord) : T_QB1Tick_adm_shift_nonzero_stmt A := by
  intro hshift heq
  have hQ0 : cEq A.Q zero := (ADM_eq_iff A).mp heq
  rcases hshift with ⟨q, hqQ, hqnotzero⟩
  exact hqnotzero ((hQ0 q).mp hqQ)

end QB1Tick
end Qubiticks
