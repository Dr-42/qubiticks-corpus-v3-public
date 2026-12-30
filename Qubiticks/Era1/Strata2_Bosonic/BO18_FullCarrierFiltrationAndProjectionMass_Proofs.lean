import Qubiticks.Era1.Strata2_Bosonic.BO18_FullCarrierFiltrationAndProjectionMass_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB16_DedekindCutPrecisionClosure_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

/-!
# BO.18 — Full 52x52 Rank-2 Universality, 4-Rung Nested Filtration & Rung-3 Projection Mass: PROOFS

Every polynomial identity is proved via Init-only `Qubiticks.Core.RingKit.qRing_eq`
reflection (zero `Classical.choice`, zero `omega` on nonlinear terms), every finite
check is closed by `decide` on minimal 26-element lemmas, and the `piCut` enclosure
wires directly to `QB16.T_QB_16_2_piCut_15digit_bracket`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks

namespace BO18

open Qubiticks
open Qubiticks.RingKit

/-! ## Helpers: constant-denominator clearing & RingKit bridge -/

private theorem qEq_of_mul_const_left {c : Int} (hc : c ≠ 0) {a b : RatV3}
    (h : qEq (qMul (qOfInt c) a) (qMul (qOfInt c) b)) : qEq a b := by
  have h1 : (c * a.num) * ((1 * b.den : Nat) : Int) = (c * b.num) * ((1 * a.den : Nat) : Int) := h
  have h2 : c * (a.num * (b.den : Int)) = c * (b.num * (a.den : Int)) := by
    simp only [Nat.one_mul] at h1
    rw [Int.mul_assoc, Int.mul_assoc] at h1
    exact h1
  exact Int.eq_of_mul_eq_mul_left hc h2

private theorem qAdd_congr2 {a a' b b' : RatV3} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') :=
  bt2_qEq_trans (bt2_qAdd_congr_left ha) (bt2_qAdd_congr_right hb)

private theorem qSub_congr2 {a a' b b' : RatV3} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by
  have hneg : qEq (qNeg b) (qNeg b') := by
    dsimp only [qEq, qNeg] at hb ⊢
    rw [Int.neg_mul, Int.neg_mul, hb]
  exact qAdd_congr2 ha hneg

private theorem qMul_const_add (c a b : RatV3) :
    qEq (qMul c (qAdd a b)) (qAdd (qMul c a) (qMul c b)) :=
  bt2_qMul_distrib c a b

private theorem qMul_const_sub (c a b : RatV3) :
    qEq (qMul c (qSub a b)) (qSub (qMul c a) (qMul c b)) := by
  have h1 : qEq (qMul c (qAdd a (qNeg b))) (qAdd (qMul c a) (qMul c (qNeg b))) :=
    bt2_qMul_distrib c a (qNeg b)
  have h2 : qEq (qMul c (qNeg b)) (qNeg (qMul c b)) := by
    dsimp only [qEq, qMul, qNeg]
    rw [Int.mul_neg, Int.neg_mul]
  exact bt2_qEq_trans h1 (bt2_qAdd_congr_right h2)

private theorem qMul_const_coeff {c k a : RatV3} {r : Int}
    (hc : qEq (qMul c k) (qOfInt r)) :
    qEq (qMul c (qMul k a)) (qMul (qOfInt r) a) :=
  bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_assoc c k a)) (bt2_qMul_congr_left hc)

/-- Evaluate a `RExpr` over `RatV3` with a single variable `e`. -/
private abbrev ev (e : RatV3) (x : RExpr) : RatV3 := evalR ratRing (fun _ => e) x

/-! ## T.BO.18.1 — Complete 52x52 Rank-2 Universality -/

private def p1E : RExpr := .add (.var 0) (.const 1)
private def p2E : RExpr := .add (.var 0) (.const 625)
private def p3E : RExpr := .add (.var 0) (.const 676)
private def lE  : RExpr := .sub (.const 701) (.var 0)
private def pE  : RExpr := .mul (.const 51) p1E
private def mE  : RExpr := .mul (.const (-27)) p2E
private def ppE : RExpr := .mul p1E (.sub (.var 0) (.const 599))
private def pmE : RExpr := .neg (.mul p1E p2E)
private def mmE : RExpr := .mul p2E (.add (.var 0) (.const 649))
private def d1E : RExpr := .mul (.mul p1E p2E) p3E

private theorem fcore_norm :
    normR (.sub (.add (.mul (.const 1) (.mul p2E p3E))
                      (.add (.mul (.const 14375) (.mul p1E p3E))
                            (.mul (.const 24) (.mul p1E p2E))))
                (.mul (.const 14400) (.mul p1E p3E)))
    = normR (.mul (.const 600) lE) := rfl

private theorem em_norm :
    normR (.sub (.add (.mul (.const 3) (.mul p2E p3E))
                      (.add (.mul (.const 3125) (.mul p1E p3E))
                            (.mul (.const 72) (.mul p1E p2E))))
                (.mul (.const 3200) (.mul p1E p3E)))
    = normR (.mul (.const 1800) lE) := rfl

private theorem octet_norm :
    normR (.add (.mul (.const 1) (.mul p2E p3E))
                (.add (.mul (.const (-25)) (.mul p1E p3E))
                      (.mul (.const 24) (.mul p1E p2E))))
    = normR (.mul (.const 600) lE) := rfl

private theorem dp_norm :
    normR (.sub (.mul (.const 25) p2E) (.mul (.const 24) p3E))
    = normR (.sub (.var 0) (.const 599)) := rfl

private theorem dm_norm :
    normR (.add (.mul (.const 24) p3E) (.mul (.const 1) p1E))
    = normR (.mul (.const 25) (.add (.var 0) (.const 649))) := rfl

private theorem row0_norm :
    normR (.add (.add (.mul (.const 24) lE) pE) mE) = normR (.const 0) := rfl

private theorem row1_norm :
    normR (.add (.add (.mul (.const 24) pE) ppE) pmE) = normR (.const 0) := rfl

private theorem row2_norm :
    normR (.add (.add (.mul (.const 24) mE) pmE) mmE) = normR (.const 0) := rfl

private theorem det_norm :
    normR (.mul (.const 24)
      (.add (.sub (.mul lE (.sub (.mul ppE mmE) (.mul pmE pmE)))
                  (.mul pE (.sub (.mul pE mmE) (.mul pmE mE))))
            (.mul mE (.sub (.mul pE pmE) (.mul ppE mE)))))
    = normR (.const 0) := rfl

private theorem tr_norm :
    normR (.add (.add (.mul (.const 24) lE) ppE) mmE)
    = normR (.mul (.const 2) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.const 326) (.var 0))) (.const 210925))) := rfl

private theorem m2_norm :
    normR (.add (.add (.sub (.mul (.const 24) (.mul lE ppE)) (.mul (.const 24) (.mul pE pE)))
                      (.sub (.mul (.const 24) (.mul lE mmE)) (.mul (.const 24) (.mul mE mE))))
                (.sub (.mul ppE mmE) (.mul pmE pmE)))
    = normR (.mul (.const (-624)) d1E) := rfl

/-- **`T.BO.18.1`** Complete 52x52 rank-2 universality of Delta G_{26-25}(e). -/
theorem T_BO_18_1_rank2_universality : T_BO_18_1_rank2_universality_stmt := by
  unfold T_BO_18_1_rank2_universality_stmt
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Luminous universality (all 24*24 = 576 pairs)
  · intro e a b ha hb
    unfold dGClassNum nLL
    simp only [ha, hb, decide_true, ↓reduceIte]
  -- 2. F_core chiral resolvent difference (clear by 600)
  · intro e
    dsimp only
    apply qEq_of_mul_const_left (c := 600) (by decide)
    have h1 : qEq (qMul (qOfInt 600) (qMul ⟨1, 600, by decide⟩ qOne)) (qOfInt 1) := by decide
    have h2 : qEq (qMul (qOfInt 600) (qMul ⟨575, 600, by decide⟩ (qOfInt 25))) (qOfInt 14375) := by decide
    have h3 : qEq (qMul (qOfInt 600) (qMul ⟨1, 650, by decide⟩ (qOfInt 26))) (qOfInt 24) := by decide
    have h4 : qEq (qMul (qOfInt 600) (qMul ⟨24, 25, by decide⟩ (qOfInt 25))) (qOfInt 14400) := by decide
    refine bt2_qEq_trans ?_ (qRing_eq (fun _ => e) _ _ fcore_norm)
    exact bt2_qEq_trans (qMul_const_sub _ _ _)
      (qSub_congr2
        (bt2_qEq_trans (qMul_const_add _ _ _)
          (qAdd_congr2
            (qMul_const_coeff h1)
            (bt2_qEq_trans (qMul_const_add _ _ _)
              (qAdd_congr2 (qMul_const_coeff h2) (qMul_const_coeff h3)))))
        (qMul_const_coeff h4))
  -- 3. EM chiral resolvent difference (clear by 1800)
  · intro e
    dsimp only
    apply qEq_of_mul_const_left (c := 1800) (by decide)
    have h1 : qEq (qMul (qOfInt 1800) (qMul ⟨1, 600, by decide⟩ qOne)) (qOfInt 3) := by decide
    have h2 : qEq (qMul (qOfInt 1800) (qMul ⟨5, 72, by decide⟩ (qOfInt 25))) (qOfInt 3125) := by decide
    have h3 : qEq (qMul (qOfInt 1800) (qMul ⟨1, 650, by decide⟩ (qOfInt 26))) (qOfInt 72) := by decide
    have h4 : qEq (qMul (qOfInt 1800) (qMul ⟨16, 225, by decide⟩ (qOfInt 25))) (qOfInt 3200) := by decide
    refine bt2_qEq_trans ?_ (qRing_eq (fun _ => e) _ _ em_norm)
    exact bt2_qEq_trans (qMul_const_sub _ _ _)
      (qSub_congr2
        (bt2_qEq_trans (qMul_const_add _ _ _)
          (qAdd_congr2
            (qMul_const_coeff h1)
            (bt2_qEq_trans (qMul_const_add _ _ _)
              (qAdd_congr2 (qMul_const_coeff h2) (qMul_const_coeff h3)))))
        (qMul_const_coeff h4))
  -- 4. S_octet chiral resolvent difference (clear by 600)
  · intro e
    dsimp only
    apply qEq_of_mul_const_left (c := 600) (by decide)
    have h1 : qEq (qMul (qOfInt 600) ⟨1, 600, by decide⟩) (qOfInt 1) := by decide
    have h2 : qEq (qMul (qOfInt 600) (qMul (qSub ⟨5, 72, by decide⟩ ⟨16, 225, by decide⟩) (qOfInt 25))) (qOfInt (-25)) := by decide
    have h3 : qEq (qMul (qOfInt 600) (qMul ⟨1, 650, by decide⟩ (qOfInt 26))) (qOfInt 24) := by decide
    refine bt2_qEq_trans ?_ (qRing_eq (fun _ => e) _ _ octet_norm)
    exact bt2_qEq_trans (qMul_const_add _ _ _)
      (qAdd_congr2
        (qMul_const_coeff h1)
        (bt2_qEq_trans (qMul_const_add _ _ _)
          (qAdd_congr2 (qMul_const_coeff h2) (qMul_const_coeff h3))))
  -- 5. D+ resolvent difference
  · intro e
    dsimp only
    have c1 : qEq (qMul ⟨25, 26, by decide⟩ (qOfInt 26)) (qOfInt 25) := by decide
    have c2 : qEq (qMul ⟨24, 25, by decide⟩ (qOfInt 25)) (qOfInt 24) := by decide
    exact bt2_qEq_trans
      (qSub_congr2 (bt2_qMul_congr_left c1) (bt2_qMul_congr_left c2))
      (qRing_eq (fun _ => e) _ _ dp_norm)
  -- 6. D- resolvent difference (clear by 25)
  · intro e
    dsimp only
    apply qEq_of_mul_const_left (c := 25) (by decide)
    have h1 : qEq (qMul (qOfInt 25) ⟨24, 25, by decide⟩) (qOfInt 24) := by decide
    have h2 : qEq (qMul (qOfInt 25) ⟨1, 25, by decide⟩) (qOfInt 1) := by decide
    refine bt2_qEq_trans ?_ (qRing_eq (fun _ => e) _ _ dm_norm)
    exact bt2_qEq_trans (qMul_const_add _ _ _)
      (qAdd_congr2 (qMul_const_coeff h1) (qMul_const_coeff h2))
  -- 7. Zero weighted row sums
  · intro e
    exact ⟨qRing_eq (fun _ => e) _ _ row0_norm,
           qRing_eq (fun _ => e) _ _ row1_norm,
           qRing_eq (fun _ => e) _ _ row2_norm⟩
  -- 8. Rank-2 spectrum (det = 0, trace, sum of 2x2 principal minors)
  · intro e
    exact ⟨qRing_eq (fun _ => e) _ _ det_norm,
           qRing_eq (fun _ => e) _ _ tr_norm,
           qRing_eq (fun _ => e) _ _ m2_norm⟩

/-! ## T.BO.18.2 — 4-Rung Nested Filtration & Fractional-Rung Seats -/

private theorem degStage4_eq (i : Fin 26) : degStage 4 i = BO7.cdeg i := by
  revert i; decide

private theorem degStage3_eq (i : Fin 26) : degStage 3 i = BO17.cdeg25 i := by
  revert i; decide

private theorem cls_le_4 (i : Fin 26) : BO7.cls i ≤ 4 := by
  revert i; decide

private theorem lap26_eq (i j : Fin 26) : lap26 i j = BO17.lap26 i j := by
  unfold lap26 lapStage inStage BO17.lap26
  simp only [cls_le_4 i, cls_le_4 j, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, degStage4_eq]

private theorem lap25_eq (i j : Fin 26) : lap25 i j = BO17.lap25Pad i j := by
  unfold lap25 lapStage inStage BO17.lap25Pad
  have hci := cls_le_4 i
  have hcj := cls_le_4 j
  by_cases hi4 : BO7.cls i = 4
  · simp [hi4]
  · by_cases hj4 : BO7.cls j = 4
    · simp [hi4, hj4]
    · have hi3 : BO7.cls i ≤ 3 := by omega
      have hj3 : BO7.cls j ≤ 3 := by omega
      simp [hi4, hj4, hi3, hj3, degStage3_eq]

private def q256E : RExpr := .add (.var 0) (.const 256)
private def q289E : RExpr := .add (.var 0) (.const 289)
private def q625E : RExpr := .add (.var 0) (.const 625)

private theorem filt0_norm :
    normR (.sub (.mul (.const 16) q256E) (.mul (.const 15) q289E))
    = normR (.sub (.var 0) (.const 239)) := rfl

private theorem filt1_norm :
    normR (.sub (.mul (.const 24) q289E) (.mul (.const 16) q625E))
    = normR (.mul (.const 8) (.sub (.var 0) (.const 383))) := rfl

private theorem filt2_norm :
    normR (.sub (.add (.mul (.const 128) (.mul q289E q625E))
                      (.mul (.const 16) (.mul q256E q289E)))
                (.mul (.const 144) (.mul q256E q625E)))
    = normR (.mul (.const 9) (.mul (.const 128) (.sub (.const 1097) (.var 0)))) := rfl

/-- **`T.BO.18.2`** Complete 4-rung nested filtration and fractional-rung seats. -/
theorem T_BO_18_2_nested_filtration_and_seats : T_BO_18_2_nested_filtration_and_seats_stmt := by
  unfold T_BO_18_2_nested_filtration_and_seats_stmt
  refine ⟨lap26_eq, lap25_eq,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ?_,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  intro e
  refine ⟨qRing_eq (fun _ => e) _ _ filt0_norm,
          qRing_eq (fun _ => e) _ _ filt1_norm, ?_⟩
  apply qEq_of_mul_const_left (c := 9) (by decide)
  have h1 : qEq (qMul (qOfInt 9) ⟨128, 9, by decide⟩) (qOfInt 128) := by decide
  have h2 : qEq (qMul (qOfInt 9) ⟨16, 9, by decide⟩) (qOfInt 16) := by decide
  have h3 : qEq (qMul (qOfInt 9) (qOfInt 16)) (qOfInt 144) := by decide
  refine bt2_qEq_trans ?_ (qRing_eq (fun _ => e) _ _ filt2_norm)
  exact bt2_qEq_trans (qMul_const_sub _ _ _)
    (qSub_congr2
      (bt2_qEq_trans (qMul_const_add _ _ _)
        (qAdd_congr2 (qMul_const_coeff h1) (qMul_const_coeff h2)))
      (qMul_const_coeff h3))

/-! ## T.BO.18.3 — Rung-3 Up-Quark Lapse Projection & Top-Quark Mass Contraction -/

private theorem thULo_sq_le : qLe (qMul thULo thULo) (qOfInt (16 : Int)) := by decide

/-- **`T.BO.18.3`** Rung-3 up-quark lapse projection and top-quark mass contraction. -/
theorem T_BO_18_3_rung3_lapse_and_top_mass : T_BO_18_3_rung3_lapse_and_top_mass_stmt := by
  have ⟨⟨hpiLo, hpiHi⟩, _⟩ := QB16.T_QB_16_2_piCut_15digit_bracket
  have hpi6Lo : cLt (ofRat pi6Lo) piCut :=
    QB1.qb1_cLt_trans (T_BT_2_2_ofRat_isCut pi6Lo) (T_BT_2_2_ofRat_isCut QB14.piLoT)
      (T_BT_2_2_ofRat_lt pi6Lo QB14.piLoT (by decide)) hpiLo
  have hpi6Hi : cLt piCut (ofRat pi6Hi) :=
    QB1.qb1_cLt_trans btl11_piCut_isReal.1 (T_BT_2_2_ofRat_isCut QB14.piHiT)
      hpiHi (T_BT_2_2_ofRat_lt QB14.piHiT pi6Hi (by decide))
  refine ⟨⟨hpi6Lo, hpi6Hi⟩,
    ⟨btsr_cos_low 2 thUHi, btsr_cos_high 2 thULo thULo_sq_le⟩,
    ?_,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩
  intro m eps
  constructor
  · exact qRing_eq (fun k => if k = 0 then m else eps)
      (.add (.mul (.sub (.const 1) (.mul (.const 4) (.var 1))) (.mul (.var 0) (.var 0)))
            (.mul (.mul (.const 4) (.var 1)) (.mul (.var 0) (.var 0))))
      (.mul (.var 0) (.var 0)) rfl
  · exact qRing_eq (fun _ => m)
      (.mul (.sub (.const 1) (.mul (.const 4) (.const 0))) (.mul (.var 0) (.var 0)))
      (.mul (.var 0) (.var 0)) rfl

end BO18

end Qubiticks
