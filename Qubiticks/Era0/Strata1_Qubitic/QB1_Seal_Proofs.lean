import Qubiticks.Era0.Strata1_Qubitic.QB1_Seal_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_Brackets_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

namespace Qubiticks
namespace QB1

open Qubiticks.QB0
open Qubiticks.RingKit

@[reducible] def sealV (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i
@[reducible] def sealC (k : Int) : RingKit.RExpr := RingKit.RExpr.const k
@[reducible] def sealA (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b
@[reducible] def sealS (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.sub a b
@[reducible] def sealM (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b
@[reducible] def sealN (a : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.neg a

/-- The three-by-three rational matrix with the given entries wrapped for ring
reflection. -/
def sealDet3E (a00 a01 a02 a10 a11 a12 a20 a21 a22 : RingKit.RExpr) : RingKit.RExpr :=
  sealA (sealM a00 (sealS (sealM a11 a22) (sealM a12 a21)))
    (sealA (sealN (sealM a01 (sealS (sealM a10 a22) (sealM a12 a20))))
      (sealM a02 (sealS (sealM a10 a21) (sealM a11 a20))))

/-! ## The traceless shear ansatz -/

/-! ## Metric determinant reflection -/

/-- The environment assigning the ten metric parameters to the ten reflection
variables. -/
def sealParamEnv (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3) : Nat → RatV3
  | 0 => a00
  | 1 => q 0
  | 2 => q 1
  | 3 => q 2
  | 4 => q 3
  | 5 => q 4
  | 6 => q 5
  | 7 => w 0
  | 8 => w 1
  | 9 => w 2
  | _ => qZero

def sealSpR (i j : Fin 3) : RingKit.RExpr :=
  sealA (if i = j then sealV 0 else sealC 0) (sealV (1 + (qComp i j).val))

def sealGbarR (i j : Fin 4) : RingKit.RExpr :=
  if h0 : i.val = 0 then
    if hj : j.val = 0 then sealN (sealV 0)
    else sealV (7 + (j.val - 1))
  else
    if hj : j.val = 0 then sealV (7 + (i.val - 1))
    else sealSpR ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

def sealMinorR (M : Fin 4 → Fin 4 → RingKit.RExpr) (j : Fin 4) :
    Fin 3 → Fin 3 → RingKit.RExpr :=
  fun i k =>
    let row : Fin 4 := ⟨i.val + 1, by omega⟩
    let col : Fin 4 := if h : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
    M row col

def sealDet4R (M : Fin 4 → Fin 4 → RingKit.RExpr) : RingKit.RExpr :=
  sealA (sealM (M 0 0) (sealDet3E (sealMinorR M 0 0 0) (sealMinorR M 0 0 1) (sealMinorR M 0 0 2)
    (sealMinorR M 0 1 0) (sealMinorR M 0 1 1) (sealMinorR M 0 1 2)
    (sealMinorR M 0 2 0) (sealMinorR M 0 2 1) (sealMinorR M 0 2 2)))
    (sealA (sealN (sealM (M 0 1) (sealDet3E (sealMinorR M 1 0 0) (sealMinorR M 1 0 1) (sealMinorR M 1 0 2)
      (sealMinorR M 1 1 0) (sealMinorR M 1 1 1) (sealMinorR M 1 1 2)
      (sealMinorR M 1 2 0) (sealMinorR M 1 2 1) (sealMinorR M 1 2 2))))
      (sealA (sealM (M 0 2) (sealDet3E (sealMinorR M 2 0 0) (sealMinorR M 2 0 1) (sealMinorR M 2 0 2)
        (sealMinorR M 2 1 0) (sealMinorR M 2 1 1) (sealMinorR M 2 1 2)
        (sealMinorR M 2 2 0) (sealMinorR M 2 2 1) (sealMinorR M 2 2 2)))
        (sealN (sealM (M 0 3) (sealDet3E (sealMinorR M 3 0 0) (sealMinorR M 3 0 1) (sealMinorR M 3 0 2)
          (sealMinorR M 3 1 0) (sealMinorR M 3 1 1) (sealMinorR M 3 1 2)
          (sealMinorR M 3 2 0) (sealMinorR M 3 2 1) (sealMinorR M 3 2 2))))))

def sealSum3R (f : Fin 3 → RingKit.RExpr) : RingKit.RExpr :=
  sealA (f 0) (sealA (f 1) (f 2))

def sealAdjR (A : Fin 3 → Fin 3 → RingKit.RExpr) (i j : Fin 3) : RingKit.RExpr :=
  if i.val = 0 ∧ j.val = 0 then sealS (sealM (A 1 1) (A 2 2)) (sealM (A 1 2) (A 2 1))
  else if i.val = 0 ∧ j.val = 1 then sealN (sealS (sealM (A 0 1) (A 2 2)) (sealM (A 0 2) (A 2 1)))
  else if i.val = 0 ∧ j.val = 2 then sealS (sealM (A 0 1) (A 1 2)) (sealM (A 0 2) (A 1 1))
  else if i.val = 1 ∧ j.val = 0 then sealN (sealS (sealM (A 1 0) (A 2 2)) (sealM (A 1 2) (A 2 0)))
  else if i.val = 1 ∧ j.val = 1 then sealS (sealM (A 0 0) (A 2 2)) (sealM (A 0 2) (A 2 0))
  else if i.val = 1 ∧ j.val = 2 then sealN (sealS (sealM (A 0 0) (A 1 2)) (sealM (A 0 2) (A 1 0)))
  else if i.val = 2 ∧ j.val = 0 then sealS (sealM (A 1 0) (A 2 1)) (sealM (A 1 1) (A 2 0))
  else if i.val = 2 ∧ j.val = 1 then sealN (sealS (sealM (A 0 0) (A 2 1)) (sealM (A 0 1) (A 2 0)))
  else sealS (sealM (A 0 0) (A 1 1)) (sealM (A 0 1) (A 1 0))

def sealDetGExpr : RingKit.RExpr :=
  sealDet3E (sealSpR 0 0) (sealSpR 0 1) (sealSpR 0 2)
    (sealSpR 1 0) (sealSpR 1 1) (sealSpR 1 2)
    (sealSpR 2 0) (sealSpR 2 1) (sealSpR 2 2)

def sealQuadR : RingKit.RExpr :=
  sealSum3R (fun i => sealM (sealV (7 + i.val))
    (sealSum3R (fun j => sealM (sealAdjR sealSpR i j) (sealV (7 + j.val)))))

def sealRhsExpr : RingKit.RExpr :=
  sealS (sealM (sealN (sealV 0)) sealDetGExpr) sealQuadR

theorem seal_detBar_adjugate (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3) :
    qEq (detBar a00 q w)
      (qSub (qMul (qNeg a00) (det3 (spatialBlock a00 q)))
        (quad3 (adj3 (spatialBlock a00 q)) w)) := by
  have hEvalL : qEq (detBar a00 q w)
      (evalR ratRing (sealParamEnv a00 q w) (sealDet4R sealGbarR)) := by
    rfl
  have hEvalR : qEq (evalR ratRing (sealParamEnv a00 q w) sealRhsExpr)
      (qSub (qMul (qNeg a00) (det3 (spatialBlock a00 q)))
        (quad3 (adj3 (spatialBlock a00 q)) w)) := by
    rfl
  have hPoly : normR (sealDet4R sealGbarR) = normR sealRhsExpr := by
    decide
  have hRing := RingKit.qRing_eq (sealParamEnv a00 q w)
    (sealDet4R sealGbarR) sealRhsExpr hPoly
  exact qEq_trans hEvalL (qEq_trans hRing hEvalR)

theorem T_QB_1_1_hhatTrace (q : Fin 6 → RatV3) : qEq (hhatTrace q) qZero := by
  unfold hhatTrace hhat0 hhat1 hhat2 spatialTrace
  have hring : qEq
      (qAdd (qSub (q 0) (qMul qThird (qAdd (q 0) (qAdd (q 1) (q 2)))))
        (qAdd (qSub (q 1) (qMul qThird (qAdd (q 0) (qAdd (q 1) (q 2)))))
          (qSub (q 2) (qMul qThird (qAdd (q 0) (qAdd (q 1) (q 2)))))))
      (qSub (qAdd (q 0) (qAdd (q 1) (q 2)))
        (qMul (qMul qThree qThird) (qAdd (q 0) (qAdd (q 1) (q 2))))) := by
    refine RingKit.qRing_eq
      (fun i => if i = 0 then q 0 else if i = 1 then q 1 else if i = 2 then q 2 else qThird)
      (sealA
        (sealS (sealV 0) (sealM (sealV 3) (sealA (sealV 0) (sealA (sealV 1) (sealV 2)))))
        (sealA
          (sealS (sealV 1) (sealM (sealV 3) (sealA (sealV 0) (sealA (sealV 1) (sealV 2)))))
          (sealS (sealV 2) (sealM (sealV 3) (sealA (sealV 0) (sealA (sealV 1) (sealV 2)))))))
      (sealS (sealA (sealV 0) (sealA (sealV 1) (sealV 2)))
        (sealM (sealM (sealC 3) (sealV 3)) (sealA (sealV 0) (sealA (sealV 1) (sealV 2)))))
      ?_
    decide
  have hmul : qEq (qMul (qMul qThree qThird) (qAdd (q 0) (qAdd (q 1) (q 2))))
      (qAdd (q 0) (qAdd (q 1) (q 2))) :=
    qEq_trans (qEq_congr_mul (by decide : qEq (qMul qThree qThird) qOne) (qEq_refl _))
      (qEq_trans (qMul_comm qOne (qAdd (q 0) (qAdd (q 1) (q 2))))
        (qMul_one (qAdd (q 0) (qAdd (q 1) (q 2)))))
  have hsub : qEq
      (qSub (qAdd (q 0) (qAdd (q 1) (q 2)))
        (qMul (qMul qThree qThird) (qAdd (q 0) (qAdd (q 1) (q 2)))))
      (qSub (qAdd (q 0) (qAdd (q 1) (q 2))) (qAdd (q 0) (qAdd (q 1) (q 2)))) :=
    qEq_congr_sub (qEq_refl _) hmul
  exact qEq_trans hring (qEq_trans hsub (qSub_self _))

/-! ## Inverse form and the diagonal reduction -/

theorem seal_sum3_congr (f g : Fin 3 → RatV3) (h : ∀ i, qEq (f i) (g i)) :
    qEq (sum3 f) (sum3 g) := by
  unfold sum3
  exact qEq_congr_add (h 0) (qEq_congr_add (h 1) (h 2))

theorem seal_sum3_mul_left (c : RatV3) (f : Fin 3 → RatV3) :
    qEq (sum3 (fun i => qMul c (f i))) (qMul c (sum3 f)) := by
  refine RingKit.qRing_eq
    (fun i => if i = 0 then c else if i = 1 then f 0 else if i = 2 then f 1 else f 2)
    (sealA (sealM (sealV 0) (sealV 1))
      (sealA (sealM (sealV 0) (sealV 2)) (sealM (sealV 0) (sealV 3))))
    (sealM (sealV 0) (sealA (sealV 1) (sealA (sealV 2) (sealV 3))))
    ?_
  decide

theorem seal_quad_inv (G : RMat3) (h : (det3 G).num ≠ 0) (w : Fin 3 → RatV3) :
    qEq (quad3 (inv3 G h) w) (qMul (qInv (det3 G) h) (quad3 (adj3 G) w)) := by
  unfold quad3 dot3 matVec3 inv3
  let c := qInv (det3 G) h
  have hinner : ∀ i : Fin 3,
      qEq (sum3 (fun j => qMul (qMul c (adj3 G i j)) (w j)))
          (qMul c (sum3 (fun j => qMul (adj3 G i j) (w j)))) := by
    intro i
    refine qEq_trans ?_ (seal_sum3_mul_left c (fun j => qMul (adj3 G i j) (w j)))
    exact seal_sum3_congr _ _ (fun j => qMul_assoc c (adj3 G i j) (w j))
  have houter : qEq
      (sum3 (fun i => qMul (w i) (sum3 (fun j => qMul (qMul c (adj3 G i j)) (w j)))))
      (sum3 (fun i => qMul (w i) (qMul c (sum3 (fun j => qMul (adj3 G i j) (w j)))))) :=
    seal_sum3_congr _ _ (fun i => qEq_congr_mul (qEq_refl (w i)) (hinner i))
  have hmulr : ∀ i : Fin 3,
      qEq (qMul (w i) (qMul c (sum3 (fun j => qMul (adj3 G i j) (w j)))))
          (qMul c (qMul (w i) (sum3 (fun j => qMul (adj3 G i j) (w j))))) := by
    intro i
    refine RingKit.qRing_eq
      (fun k => if k = 0 then w i else if k = 1 then c else sum3 (fun j => qMul (adj3 G i j) (w j)))
      (sealM (sealV 0) (sealM (sealV 1) (sealV 2)))
      (sealM (sealV 1) (sealM (sealV 0) (sealV 2))) ?_
    decide
  have houter2 : qEq
      (sum3 (fun i => qMul (w i) (qMul c (sum3 (fun j => qMul (adj3 G i j) (w j))))))
      (qMul c (sum3 (fun i => qMul (w i) (sum3 (fun j => qMul (adj3 G i j) (w j)))))) := by
    refine qEq_trans (seal_sum3_congr _ _ hmulr) ?_
    exact seal_sum3_mul_left c (fun i => qMul (w i) (sum3 (fun j => qMul (adj3 G i j) (w j))))
  exact qEq_trans houter houter2

theorem seal_detBar_inv_formula (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3)
    (h : (det3 (spatialBlock a00 q)).num ≠ 0) :
    qEq (detBar a00 q w)
      (qMul (det3 (spatialBlock a00 q))
        (qSub (qNeg a00) (quad3 (inv3 (spatialBlock a00 q) h) w))) := by
  let G := spatialBlock a00 q
  let X := quad3 (adj3 G) w
  let c := qInv (det3 G) h
  have hadj : qEq (detBar a00 q w) (qSub (qMul (qNeg a00) (det3 G)) X) :=
    seal_detBar_adjugate a00 q w
  have hquad : qEq (quad3 (inv3 G h) w) (qMul c X) :=
    seal_quad_inv G h w
  have hR : qEq (qMul (det3 G) (qSub (qNeg a00) (quad3 (inv3 G h) w)))
      (qMul (det3 G) (qSub (qNeg a00) (qMul c X))) :=
    qEq_congr_mul (qEq_refl _) (qEq_congr_sub (qEq_refl _) hquad)
  have hRing : qEq (qMul (det3 G) (qSub (qNeg a00) (qMul c X)))
      (qSub (qMul (qNeg a00) (det3 G)) (qMul (qMul (det3 G) c) X)) := by
    refine RingKit.qRing_eq
      (fun i => if i = 0 then a00 else if i = 1 then det3 G else if i = 2 then c else X)
      (sealM (sealV 1) (sealS (sealN (sealV 0)) (sealM (sealV 2) (sealV 3))))
      (sealS (sealM (sealN (sealV 0)) (sealV 1))
        (sealM (sealM (sealV 1) (sealV 2)) (sealV 3))) ?_
    decide
  have hdetc : qEq (qMul (det3 G) c) qOne := qMul_inv (det3 G) h
  have hcancel : qEq (qMul (qMul (det3 G) c) X) X :=
    qEq_trans (qEq_congr_mul hdetc (qEq_refl X))
      (qEq_trans (qMul_comm qOne X) (qMul_one X))
  have hRing2 : qEq (qSub (qMul (qNeg a00) (det3 G)) (qMul (qMul (det3 G) c) X))
      (qSub (qMul (qNeg a00) (det3 G)) X) :=
    qEq_congr_sub (qEq_refl _) hcancel
  exact qEq_trans hadj (qEq_trans (qEq_symm hRing2) (qEq_trans (qEq_symm hRing) (qEq_symm hR)))

theorem seal_qneg_mul_left (a b : RatV3) :
    qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  refine RingKit.qRing_eq (fun i => if i = 0 then a else b)
    (sealM (sealN (sealV 0)) (sealV 1))
    (sealN (sealM (sealV 0) (sealV 1))) ?_
  decide

theorem seal_neg_lt_zero (X : RatV3) (h : qLt qZero X) : qLt (qNeg X) qZero := by
  simp only [qLt, qNeg, qZero, Int.zero_mul] at h ⊢
  omega

theorem seal_neg_sub_nonneg (A Q : RatV3) (hA : qLt qZero A) (hQ : qLe qZero Q) :
    qLt (qSub (qNeg A) Q) qZero := by
  have hA0 : qLe qZero A := qLe_of_qLt qZero A hA
  have hq0 : qLe (qAdd qZero A) (qAdd Q A) := qAdd_qLe qZero Q A hQ
  have hleA : qLe A (qAdd Q A) :=
    (qLe_congr (qZero_add A) (qEq_refl _)).mp hq0
  have hleA2 : qLe A (qAdd A Q) := qLe_congr_left (qAdd_comm Q A) hleA
  have hAQ : qLt qZero (qAdd A Q) := qLt_of_qLt_of_qLe qZero A (qAdd A Q) hA hleA2
  have hneg : qLt (qNeg (qAdd A Q)) qZero := seal_neg_lt_zero (qAdd A Q) hAQ
  have hEq : qEq (qSub (qNeg A) Q) (qNeg (qAdd A Q)) :=
    qEq_symm (qNeg_add A Q)
  exact (qLt_congr hEq (qEq_refl qZero)).mpr hneg

theorem seal_gbar_qEqB_all :
    (List.finRange 4).all (fun i => (List.finRange 4).all (fun j =>
      qEqB (gBar qOne (fun _ => qZero) (fun _ => qZero) i j)
        (if i = j then etaDiag i else qZero))) = true := by
  decide

theorem seal_gbar_one (i j : Fin 4) :
    qEq (gBar qOne (fun _ => qZero) (fun _ => qZero) i j)
      (if i = j then etaDiag i else qZero) := by
  have hall := (List.all_eq_true.mp seal_gbar_qEqB_all) i (List.mem_finRange i)
  have hrow := (List.all_eq_true.mp hall) j (List.mem_finRange j)
  exact (qEqB_iff _ _).mp hrow

theorem seal_gbar_diag_one (i : Fin 4) :
    qEq (gBar qOne (fun _ => qZero) (fun _ => qZero) i i) (etaDiag i) := by
  have h := seal_gbar_one i i
  simpa using h

theorem seal_gbar_offdiag_one (i j : Fin 4) (h : i ≠ j) :
    qEq (gBar qOne (fun _ => qZero) (fun _ => qZero) i j) qZero := by
  by_cases hij : i = j
  · exact (h hij).elim
  · have hg := seal_gbar_one i j
    have hif : qEq (if i = j then etaDiag i else qZero) qZero := by
      simp [hij]
    exact qEq_trans hg hif

theorem seal_metricDiag_reduction (eps : RatV3) (mu : Fin 4) :
    qEq (gMetric eps qOne (fun _ => qZero) (fun _ => qZero) mu mu) (metricDiag eps mu) ∧
    (∀ nu : Fin 4, nu ≠ mu →
      qEq (gMetric eps qOne (fun _ => qZero) (fun _ => qZero) mu nu) qZero) := by
  constructor
  · unfold gMetric rmScale metricDiag
    exact qEq_congr_mul (qEq_refl (omegaSq eps)) (seal_gbar_diag_one mu)
  · intro nu hne
    unfold gMetric rmScale
    exact qEq_trans
      (qEq_congr_mul (qEq_refl (omegaSq eps)) (seal_gbar_offdiag_one mu nu (fun hmu => hne hmu.symm)))
      (qMul_zero (omegaSq eps))

/-! ## Full signature assembly -/

theorem seal_detBar_posdef_neg (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3)
    (ha : qLt qZero a00) (hpos : PositiveDefinite3 (spatialBlock a00 q)) :
    qLt (detBar a00 q w) qZero := by
  let G := spatialBlock a00 q
  let A := qMul a00 (det3 G)
  let Q := quad3 (adj3 G) w
  have hstep := qb1_qMul_lt_mul_right qZero (det3 G) a00 hpos.det_pos ha
  have hzero : qEq (qMul qZero a00) qZero :=
    qEq_trans (qMul_comm qZero a00) (qMul_zero a00)
  have hApos : qLt qZero A :=
    (qLt_congr hzero (qMul_comm (det3 G) a00)).mp hstep
  have hnegA : qEq (qMul (qNeg a00) (det3 G)) (qNeg A) :=
    seal_qneg_mul_left a00 (det3 G)
  have hsubEq : qEq (qSub (qMul (qNeg a00) (det3 G)) Q) (qSub (qNeg A) Q) :=
    qEq_congr_sub hnegA (qEq_refl Q)
  have hNeg : qLt (qSub (qNeg A) Q) qZero :=
    seal_neg_sub_nonneg A Q hApos (hpos.adj_quad_nonneg w)
  have hdetEq : qEq (detBar a00 q w) (qSub (qNeg A) Q) :=
    qEq_trans (seal_detBar_adjugate a00 q w) hsubEq
  exact qLt_congr_right (qEq_symm hdetEq) hNeg

theorem T_QB_1_1_full_signature : T_QB_1_1_full_signature_stmt := by
  unfold T_QB_1_1_full_signature_stmt
  refine ⟨T_QB_1_1_hhatTrace, ?_, ?_, ?_, ?_⟩
  · intro a00 q w
    exact seal_detBar_adjugate a00 q w
  · intro a00 q w h
    exact seal_detBar_inv_formula a00 q w h
  · intro a00 q w ha hpos
    exact seal_detBar_posdef_neg a00 q w ha hpos
  · intro eps mu
    exact seal_metricDiag_reduction eps mu

/-! ## Linearized Einstein gauge reflection -/

/-- The packed index of a four-tuple of indices. -/
def sealIdxH (a b c d : Fin 4) : Nat :=
  64 * a.val + 16 * b.val + 4 * c.val + d.val

/-- Decode a packed index into a tensor entry. -/
def sealDecode (x : Tensor4) (n : Nat) : RatV3 :=
  x ⟨(n / 64) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨(n / 16) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨(n / 4) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨n % 4, Nat.mod_lt _ (by decide)⟩

/-- The joint environment for the metric perturbation jet and the gauge jet. -/
def sealHTEnv (h T : Tensor4) : Nat → RatV3 :=
  fun n => if n < 256 then sealDecode h n else sealDecode T (n - 256)

/-- The diagonal Minkowski entry wrapped as a reflection expression. -/
def sealEtaR (a : Fin 4) : RingKit.RExpr :=
  if a = 0 then sealN (sealC 1) else sealC 1

def sealEtaMatR (mu nu : Fin 4) : RingKit.RExpr :=
  if mu = nu then sealEtaR mu else sealC 0

def sealSym3E (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (a b c d : Fin 4) : RingKit.RExpr :=
  sealA (T a b c d)
    (sealA (T a c b d)
      (sealA (T b a c d)
        (sealA (T b c a d)
          (sealA (T c a b d) (T c b a d)))))

def sealGaugeE (hE tE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (a b mu nu : Fin 4) : RingKit.RExpr :=
  sealA (hE a b mu nu)
    (sealA (sealSym3E tE a b mu nu) (sealSym3E tE a b nu mu))

def sealSum4E (f : Fin 4 → RingKit.RExpr) : RingKit.RExpr :=
  sealA (f 0) (sealA (f 1) (sealA (f 2) (f 3)))

def sealBoxHE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (mu nu : Fin 4) : RingKit.RExpr :=
  sealSum4E (fun a => sealSum4E (fun b =>
    sealM (sealEtaMatR a b) (hE a b mu nu)))

def sealDDTraceE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (mu nu : Fin 4) : RingKit.RExpr :=
  sealSum4E (fun l => sealM (sealEtaR l) (hE mu nu l l))

def sealDmuDivE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (mu nu : Fin 4) : RingKit.RExpr :=
  sealSum4E (fun l => sealM (sealEtaR l) (hE mu l nu l))

def sealDnuDivE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (mu nu : Fin 4) : RingKit.RExpr :=
  sealSum4E (fun l => sealM (sealEtaR l) (hE nu l mu l))

def sealTraceFieldE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (a b : Fin 4) : RingKit.RExpr :=
  sealSum4E (fun l => sealM (sealEtaR l) (hE a b l l))

def sealBoxTraceE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr) : RingKit.RExpr :=
  sealSum4E (fun a => sealSum4E (fun b =>
    sealM (sealEtaMatR a b) (sealTraceFieldE hE a b)))

def sealDivDivE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr) : RingKit.RExpr :=
  sealSum4E (fun l => sealSum4E (fun s =>
    sealM (sealEtaR l) (sealM (sealEtaR s) (hE l s l s))))

def sealLinCoreE (hE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr)
    (mu nu : Fin 4) : RingKit.RExpr :=
  sealA (sealN (sealBoxHE hE mu nu))
    (sealA (sealN (sealDDTraceE hE mu nu))
      (sealA (sealDmuDivE hE mu nu)
        (sealA (sealDnuDivE hE mu nu)
          (sealM (sealEtaMatR mu nu)
            (sealS (sealBoxTraceE hE) (sealDivDivE hE))))))

def sealHExpr : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr :=
  fun a b c d => sealV (sealIdxH a b c d)

def sealTExpr : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RingKit.RExpr :=
  fun a b c d => sealV (256 + sealIdxH a b c d)


theorem seal_lin_gauge_00 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (0 : Fin 4))
      (linEinsteinCore h (0 : Fin 4) (0 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (0 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (0 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (0 : Fin 4))
      = normR (sealLinCoreE sealHExpr (0 : Fin 4) (0 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (0 : Fin 4))
    (sealLinCoreE sealHExpr (0 : Fin 4) (0 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_01 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (1 : Fin 4))
      (linEinsteinCore h (0 : Fin 4) (1 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (0 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (0 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (1 : Fin 4))
      = normR (sealLinCoreE sealHExpr (0 : Fin 4) (1 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (1 : Fin 4))
    (sealLinCoreE sealHExpr (0 : Fin 4) (1 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_02 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (2 : Fin 4))
      (linEinsteinCore h (0 : Fin 4) (2 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (0 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (0 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (2 : Fin 4))
      = normR (sealLinCoreE sealHExpr (0 : Fin 4) (2 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (2 : Fin 4))
    (sealLinCoreE sealHExpr (0 : Fin 4) (2 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_03 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (3 : Fin 4))
      (linEinsteinCore h (0 : Fin 4) (3 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (0 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (0 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (0 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (3 : Fin 4))
      = normR (sealLinCoreE sealHExpr (0 : Fin 4) (3 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (0 : Fin 4) (3 : Fin 4))
    (sealLinCoreE sealHExpr (0 : Fin 4) (3 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_10 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (0 : Fin 4))
      (linEinsteinCore h (1 : Fin 4) (0 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (1 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (1 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (0 : Fin 4))
      = normR (sealLinCoreE sealHExpr (1 : Fin 4) (0 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (0 : Fin 4))
    (sealLinCoreE sealHExpr (1 : Fin 4) (0 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_11 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (1 : Fin 4))
      (linEinsteinCore h (1 : Fin 4) (1 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (1 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (1 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (1 : Fin 4))
      = normR (sealLinCoreE sealHExpr (1 : Fin 4) (1 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (1 : Fin 4))
    (sealLinCoreE sealHExpr (1 : Fin 4) (1 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_12 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (2 : Fin 4))
      (linEinsteinCore h (1 : Fin 4) (2 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (1 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (1 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (2 : Fin 4))
      = normR (sealLinCoreE sealHExpr (1 : Fin 4) (2 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (2 : Fin 4))
    (sealLinCoreE sealHExpr (1 : Fin 4) (2 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_13 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (3 : Fin 4))
      (linEinsteinCore h (1 : Fin 4) (3 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (1 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (1 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (1 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (3 : Fin 4))
      = normR (sealLinCoreE sealHExpr (1 : Fin 4) (3 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (1 : Fin 4) (3 : Fin 4))
    (sealLinCoreE sealHExpr (1 : Fin 4) (3 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_20 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (0 : Fin 4))
      (linEinsteinCore h (2 : Fin 4) (0 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (2 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (2 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (0 : Fin 4))
      = normR (sealLinCoreE sealHExpr (2 : Fin 4) (0 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (0 : Fin 4))
    (sealLinCoreE sealHExpr (2 : Fin 4) (0 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_21 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (1 : Fin 4))
      (linEinsteinCore h (2 : Fin 4) (1 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (2 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (2 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (1 : Fin 4))
      = normR (sealLinCoreE sealHExpr (2 : Fin 4) (1 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (1 : Fin 4))
    (sealLinCoreE sealHExpr (2 : Fin 4) (1 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_22 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (2 : Fin 4))
      (linEinsteinCore h (2 : Fin 4) (2 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (2 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (2 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (2 : Fin 4))
      = normR (sealLinCoreE sealHExpr (2 : Fin 4) (2 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (2 : Fin 4))
    (sealLinCoreE sealHExpr (2 : Fin 4) (2 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_23 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (3 : Fin 4))
      (linEinsteinCore h (2 : Fin 4) (3 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (2 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (2 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (2 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (3 : Fin 4))
      = normR (sealLinCoreE sealHExpr (2 : Fin 4) (3 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (2 : Fin 4) (3 : Fin 4))
    (sealLinCoreE sealHExpr (2 : Fin 4) (3 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_30 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (0 : Fin 4))
      (linEinsteinCore h (3 : Fin 4) (0 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (3 : Fin 4) (0 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (3 : Fin 4) (0 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (0 : Fin 4))
      = normR (sealLinCoreE sealHExpr (3 : Fin 4) (0 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (0 : Fin 4))
    (sealLinCoreE sealHExpr (3 : Fin 4) (0 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_31 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (1 : Fin 4))
      (linEinsteinCore h (3 : Fin 4) (1 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (3 : Fin 4) (1 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (3 : Fin 4) (1 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (1 : Fin 4))
      = normR (sealLinCoreE sealHExpr (3 : Fin 4) (1 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (1 : Fin 4))
    (sealLinCoreE sealHExpr (3 : Fin 4) (1 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_32 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (2 : Fin 4))
      (linEinsteinCore h (3 : Fin 4) (2 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (3 : Fin 4) (2 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (3 : Fin 4) (2 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (2 : Fin 4))
      = normR (sealLinCoreE sealHExpr (3 : Fin 4) (2 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (2 : Fin 4))
    (sealLinCoreE sealHExpr (3 : Fin 4) (2 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem seal_lin_gauge_33 (h T : Tensor4) :
    qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (3 : Fin 4))
      (linEinsteinCore h (3 : Fin 4) (3 : Fin 4)) := by
  have hEvalL : qEq (linEinsteinCore (gaugeShift h T) (3 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hEvalR : qEq (linEinsteinCore h (3 : Fin 4) (3 : Fin 4))
      (evalR ratRing (sealHTEnv h T)
        (sealLinCoreE sealHExpr (3 : Fin 4) (3 : Fin 4))) := by
    rfl
  have hPoly : normR (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (3 : Fin 4))
      = normR (sealLinCoreE sealHExpr (3 : Fin 4) (3 : Fin 4)) := by
    decide
  have hRing := RingKit.qRing_eq (sealHTEnv h T)
    (sealLinCoreE (sealGaugeE sealHExpr sealTExpr) (3 : Fin 4) (3 : Fin 4))
    (sealLinCoreE sealHExpr (3 : Fin 4) (3 : Fin 4)) hPoly
  exact qEq_trans hEvalL (qEq_trans hRing (qEq_symm hEvalR))

theorem T_QB_1_1_lin_einstein_gauge : T_QB_1_1_lin_einstein_gauge_stmt := by
  unfold T_QB_1_1_lin_einstein_gauge_stmt
  intro h T mu nu
  have hCore : qEq (linEinsteinCore (gaugeShift h T) mu nu)
      (linEinsteinCore h mu nu) := by
    revert mu nu
    intro mu nu
    refine Fin.cases ?_ (fun m1 => Fin.cases ?_ (fun m2 => Fin.cases ?_ (fun m3 => Fin.cases ?_ (fun m4 => Fin.elim0 m4) m3) m2) m1) mu <;>
      refine Fin.cases ?_ (fun n1 => Fin.cases ?_ (fun n2 => Fin.cases ?_ (fun n3 => Fin.cases ?_ (fun n4 => Fin.elim0 n4) n3) n2) n1) nu <;>
        first
        | exact seal_lin_gauge_00 h T
        | exact seal_lin_gauge_01 h T
        | exact seal_lin_gauge_02 h T
        | exact seal_lin_gauge_03 h T
        | exact seal_lin_gauge_10 h T
        | exact seal_lin_gauge_11 h T
        | exact seal_lin_gauge_12 h T
        | exact seal_lin_gauge_13 h T
        | exact seal_lin_gauge_20 h T
        | exact seal_lin_gauge_21 h T
        | exact seal_lin_gauge_22 h T
        | exact seal_lin_gauge_23 h T
        | exact seal_lin_gauge_30 h T
        | exact seal_lin_gauge_31 h T
        | exact seal_lin_gauge_32 h T
        | exact seal_lin_gauge_33 h T
  unfold linEinstein
  exact qEq_congr_mul (qEq_refl qHalf) hCore
/-! ## The off-pole theorem and the calibration lock -/

theorem T_QB_1_1_offpole : T_QB_1_1_offpole_stmt := by
  unfold T_QB_1_1_offpole_stmt
  have hsig := QB0.T_QB_0_2_Sigma_alg
  have hlog := T_BT_3_1_log2_irrational
  have hbr := T_QB_1_1_bracket
  refine ⟨?_, ?_, ?_, hlog, hbr⟩
  · intro i
    refine ⟨?_, ?_, hsig.1 i, hsig.2.1 i⟩
    · intro hm
      have hb : mEqB (QB0.u4Bracket QB0.Sigma_op (QB0.J i)) (mZero 4) = true :=
        (mEqB_iff _ _).mpr hm
      have hf : mEqB (QB0.u4Bracket QB0.Sigma_op (QB0.J i)) (mZero 4) = false := by
        refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2) i1) i <;>
          decide
      rw [hf] at hb
      exact Bool.noConfusion hb
    · intro hm
      have hb : mEqB (QB0.u4Bracket QB0.Sigma_op (QB0.K i)) (mZero 4) = true :=
        (mEqB_iff _ _).mpr hm
      have hf : mEqB (QB0.u4Bracket QB0.Sigma_op (QB0.K i)) (mZero 4) = false := by
        refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2) i1) i <;>
          decide
      rw [hf] at hb
      exact Bool.noConfusion hb
  · exact (mEqB_iff _ _).mp (by decide)
  · intro hm
    have hb : mEqB (mScale (gOfRat qTwo) QB0.Sigma_op) (mZero 4) = true :=
      (mEqB_iff _ _).mpr hm
    have hf : mEqB (mScale (gOfRat qTwo) QB0.Sigma_op) (mZero 4) = false := by decide
    rw [hf] at hb
    exact Bool.noConfusion hb

theorem T_QB_1_1_action_lock : T_QB_1_1_action_lock_stmt := by
  unfold T_QB_1_1_action_lock_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact T_BT_2_2_cEq_refl hActionCut
  · intro u hu
    exact T_QB_1_1_minunc u hu
  · exact (T_QB_1_1_bracket).2.2.1
  · exact (T_QB_1_1_bracket).2.2.2



theorem p_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  cases h with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h12 =>
    cases h12 with
    | inl h1 => exact Or.inr (Or.inl (Fin.ext h1))
    | inr h2 => exact Or.inr (Or.inr (Fin.ext h2))

theorem p_fin5_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  have h' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := h
  cases h' with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h1 =>
    cases h1 with
    | inl h1 => exact Or.inr (Or.inl (Fin.ext h1))
    | inr h2 =>
      cases h2 with
      | inl h2 => exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
      | inr h3 =>
        cases h3 with
        | inl h3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3))))
        | inr h4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h4))))

theorem p_fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  have h' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := h
  cases h' with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h1 =>
    cases h1 with
    | inl h1 => exact Or.inr (Or.inl (Fin.ext h1))
    | inr h2 =>
      cases h2 with
      | inl h2 => exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
      | inr h3 =>
        cases h3 with
        | inl h3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3))))
        | inr h4 =>
          cases h4 with
          | inl h4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4)))))
          | inr h5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h5)))))

theorem p_qEq_neg_of_add {a b : RatV3} (h : qEq (qAdd a b) qZero) : qEq b (qNeg a) := by
  have h1 : qEq (qAdd (qNeg a) (qAdd a b)) (qAdd (qNeg a) qZero) :=
    qEq_congr_add (qEq_refl (qNeg a)) h
  have hR : qEq (qAdd (qNeg a) qZero) (qNeg a) := qAdd_zero (qNeg a)
  have hL : qEq (qAdd (qNeg a) (qAdd a b)) b := by
    refine qEq_trans (qEq_symm (qAdd_assoc (qNeg a) a b)) ?_
    have hn : qEq (qAdd (qNeg a) a) qZero :=
      qEq_trans (qAdd_comm (qNeg a) a) (qAdd_neg a)
    exact qEq_trans (qEq_congr_add hn (qEq_refl b)) (qZero_add b)
  exact qEq_trans (qEq_symm hL) (qEq_trans h1 hR)

theorem p_cancel_mul_left_zero (c a : RatV3) (hc : c.num ≠ 0)
    (h : qEq (qMul c a) qZero) : qEq a qZero := by
  have hinv : qEq (qMul c (qInv c hc)) qOne := qMul_inv c hc
  have hinv' : qEq (qMul (qInv c hc) c) qOne :=
    qEq_trans (qMul_comm (qInv c hc) c) hinv
  have h1 : qEq (qMul (qInv c hc) (qMul c a)) a := by
    refine qEq_trans (qEq_symm (qMul_assoc (qInv c hc) c a)) ?_
    exact qEq_trans (qEq_congr_mul hinv' (qEq_refl a))
      (qEq_trans (qMul_comm qOne a) (qMul_one a))
  have h2 : qEq (qMul (qInv c hc) (qMul c a)) (qMul (qInv c hc) qZero) :=
    qEq_congr_mul (qEq_refl (qInv c hc)) h
  have h3 : qEq (qMul (qInv c hc) qZero) qZero := qMul_zero (qInv c hc)
  exact qEq_trans (qEq_symm h1) (qEq_trans h2 h3)

theorem p_qEq_of_qNeg_qEq_zero {a : RatV3} (h : qEq (qNeg a) qZero) : qEq a qZero := by
  have h1 : qEq (qNeg (qNeg a)) (qNeg qZero) := qEq_congr_neg h
  have h2 : qEq (qNeg (qNeg a)) a := qNeg_neg a
  have h3 : qEq (qNeg qZero) qZero := by decide
  exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)

theorem C1 : ∀ s : Shear5, qEq (spatialTrace (shear5ToQ s)) qZero := by
  intro s
  unfold spatialTrace shear5ToQ
  refine RingKit.qRing_eq
    (fun i => if i = 0 then s 0 else if i = 1 then s 1 else qZero)
    (sealA (sealV 0) (sealA (sealV 1) (sealN (sealA (sealV 0) (sealV 1)))))
    (sealC 0) ?_
  decide

def pD : RingKit.RExpr :=
  sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealC 1) (sealV 2)))

theorem C2 : ∀ ξ : Fin 3 → RatV3,
    qEq (spatialTrace (spatialGaugeShear spin2Wavevector ξ)) qZero := by
  intro ξ
  unfold spatialTrace spatialGaugeShear spatialGaugeDiag spin2Wavevector
  simp
  let env : Nat → RatV3 :=
    fun i => if i = 0 then ξ 0 else if i = 1 then ξ 1 else if i = 2 then ξ 2 else qSpin2TwoThirds
  let e1 : RingKit.RExpr :=
    sealA
      (sealS (sealM (sealC 2) (sealM (sealC 0) (sealV 0))) (sealM (sealV 3) pD))
      (sealA
        (sealS (sealM (sealC 2) (sealM (sealC 0) (sealV 1))) (sealM (sealV 3) pD))
        (sealS (sealM (sealC 2) (sealM (sealC 1) (sealV 2))) (sealM (sealV 3) pD)))
  let e2 : RingKit.RExpr :=
    sealM (sealS (sealC 2) (sealM (sealC 3) (sealV 3))) (sealV 2)
  have hEval : qEq
      (qAdd
        (qSub (qMul qTwo (qMul qZero (ξ 0)))
          (qMul qSpin2TwoThirds (qAdd (qMul qZero (ξ 0)) (qAdd (qMul qZero (ξ 1)) (qMul qOne (ξ 2))))))
        (qAdd
          (qSub (qMul qTwo (qMul qZero (ξ 1)))
            (qMul qSpin2TwoThirds (qAdd (qMul qZero (ξ 0)) (qAdd (qMul qZero (ξ 1)) (qMul qOne (ξ 2))))))
          (qSub (qMul qTwo (qMul qOne (ξ 2)))
            (qMul qSpin2TwoThirds (qAdd (qMul qZero (ξ 0)) (qAdd (qMul qZero (ξ 1)) (qMul qOne (ξ 2))))))))
      (evalR ratRing env e1) := by
    rfl
  have hRing : qEq (evalR ratRing env e1) (evalR ratRing env e2) :=
    RingKit.qRing_eq env e1 e2 (by decide)
  have hEval2 : qEq (evalR ratRing env e2)
      (qMul (qSub qTwo (qMul qThree qSpin2TwoThirds)) (ξ 2)) := by
    rfl
  have hcoef : qEq (qSub qTwo (qMul qThree qSpin2TwoThirds)) qZero := by decide
  have hZero : qEq (qMul (qSub qTwo (qMul qThree qSpin2TwoThirds)) (ξ 2)) qZero := by
    refine qEq_trans (qEq_congr_mul hcoef (qEq_refl (ξ 2))) ?_
    exact qEq_trans (qMul_comm qZero (ξ 2)) (qMul_zero (ξ 2))
  exact qEq_trans hEval (qEq_trans hRing (qEq_trans hEval2 hZero))

def pEnv (ξ : Fin 3 → RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then ξ 0 else if i = 1 then ξ 1 else if i = 2 then ξ 2 else qSpin2TwoThirds
def pSum : RingKit.RExpr :=
  sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealC 1) (sealV 2)))
def pGN : RingKit.RExpr :=
  sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealN (sealV 3)) (sealV 2)))
theorem C3 : ∀ (ξ : Fin 3 → RatV3) (i : Fin 6),
    qEq (shear5ToQ (spin2Gauge5 ξ) i) (spatialGaugeShear spin2Wavevector ξ i) := by
  intro ξ i
  have hi := p_fin6_cases i
  cases hi with
  | inl h0 =>
    subst h0
    unfold shear5ToQ spin2Gauge5 spin2GaugeMatrix spatialGaugeShear spatialGaugeDiag spin2Wavevector sum3
    simp
    let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealN (sealV 3)) (sealV 2)))
    let eR := sealS (sealM (sealC 2) (sealM (sealC 0) (sealV 0))) (sealM (sealV 3) pSum)
    change qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eR)
    exact RingKit.qRing_eq (pEnv ξ) eL eR (by decide)
  | inr h1 =>
    cases h1 with
    | inl h1 =>
      subst h1
      unfold shear5ToQ spin2Gauge5 spin2GaugeMatrix spatialGaugeShear spatialGaugeDiag spin2Wavevector sum3
      simp
      let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealN (sealV 3)) (sealV 2)))
      let eR := sealS (sealM (sealC 2) (sealM (sealC 0) (sealV 1))) (sealM (sealV 3) pSum)
      change qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eR)
      exact RingKit.qRing_eq (pEnv ξ) eL eR (by decide)
    | inr h2 =>
      cases h2 with
      | inl h2 =>
        subst h2
        unfold shear5ToQ spin2Gauge5 spin2GaugeMatrix spatialGaugeShear spatialGaugeDiag spin2Wavevector sum3
        simp
        let eL := sealN (sealA pGN pGN)
        let eM : RingKit.RExpr := sealM (sealM (sealC 2) (sealV 3)) (sealV 2)
        let eR := sealS (sealM (sealC 2) (sealM (sealC 1) (sealV 2))) (sealM (sealV 3) pSum)
        let eT : RingKit.RExpr := sealM (sealS (sealC 2) (sealV 3)) (sealV 2)
        change qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eR)
        have hL : qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eM) :=
          RingKit.qRing_eq (pEnv ξ) eL eM (by decide)
        have hR : qEq (evalR ratRing (pEnv ξ) eR) (evalR ratRing (pEnv ξ) eT) :=
          RingKit.qRing_eq (pEnv ξ) eR eT (by decide)
        have hCoef : qEq (qMul qTwo qSpin2TwoThirds) (qSub qTwo qSpin2TwoThirds) := by decide
        have hM : qEq (evalR ratRing (pEnv ξ) eM) (evalR ratRing (pEnv ξ) eT) := by
          rfl
        have hM' : qEq (evalR ratRing (pEnv ξ) eM) (evalR ratRing (pEnv ξ) eT) := by
          change qEq (qMul (qMul qTwo qSpin2TwoThirds) (ξ 2)) (qMul (qSub qTwo qSpin2TwoThirds) (ξ 2))
          exact qEq_congr_mul hCoef (qEq_refl (ξ 2))
        exact qEq_trans hL (qEq_trans hM' (qEq_symm hR))
      | inr h3 =>
        cases h3 with
        | inl h3 =>
          subst h3
          unfold shear5ToQ spin2Gauge5 spin2GaugeMatrix spatialGaugeShear spatialGaugeDiag spin2Wavevector sum3
          have hval : ((3 : Fin 6).val = 3) := by decide
          simp [hval]
          let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealC 0) (sealV 2)))
          let eR := sealA (sealM (sealC 0) (sealV 1)) (sealM (sealC 0) (sealV 0))
          change qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eR)
          exact RingKit.qRing_eq (pEnv ξ) eL eR (by decide)
        | inr h4 =>
          cases h4 with
          | inl h4 =>
            subst h4
            unfold shear5ToQ spin2Gauge5 spin2GaugeMatrix spatialGaugeShear spatialGaugeDiag spin2Wavevector sum3
            have hval : ((4 : Fin 6).val = 4) := by decide
            have hval3 : ((3 : Fin 5).val = 3) := by decide
            simp [hval, hval3]
            let eL := sealA (sealM (sealC 1) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealC 0) (sealV 2)))
            let eR := sealA (sealM (sealC 0) (sealV 2)) (sealM (sealC 1) (sealV 0))
            change qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eR)
            exact RingKit.qRing_eq (pEnv ξ) eL eR (by decide)
          | inr h5 =>
            subst h5
            unfold shear5ToQ spin2Gauge5 spin2GaugeMatrix spatialGaugeShear spatialGaugeDiag spin2Wavevector sum3
            have hval : ((5 : Fin 6).val = 5) := by decide
            have hval4 : ((4 : Fin 5).val = 4) := by decide
            simp [hval, hval4]
            let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 1) (sealV 1)) (sealM (sealC 0) (sealV 2)))
            let eR := sealA (sealM (sealC 0) (sealV 2)) (sealM (sealC 1) (sealV 1))
            change qEq (evalR ratRing (pEnv ξ) eL) (evalR ratRing (pEnv ξ) eR)
            exact RingKit.qRing_eq (pEnv ξ) eL eR (by decide)

theorem C4 : ¬ qEq (det3 spin2Minor) qZero := by
  unfold spin2Minor spin2MinorRow spin2GaugeMatrix det3 qSpin2TwoThirds
  decide

def pEnv3 (ξ : Fin 3 → RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then ξ 0 else if i = 1 then ξ 1 else if i = 2 then ξ 2 else qSpin2TwoThirds

theorem p_gauge5_0 (ξ : Fin 3 → RatV3) :
    qEq (spin2Gauge5 ξ 0) (qNeg (qMul qSpin2TwoThirds (ξ 2))) := by
  unfold spin2Gauge5 spin2GaugeMatrix sum3
  simp
  let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealN (sealV 3)) (sealV 2)))
  let eR := sealN (sealM (sealV 3) (sealV 2))
  change qEq (evalR ratRing (pEnv3 ξ) eL) (evalR ratRing (pEnv3 ξ) eR)
  exact RingKit.qRing_eq (pEnv3 ξ) eL eR (by decide)

theorem p_gauge5_1 (ξ : Fin 3 → RatV3) :
    qEq (spin2Gauge5 ξ 1) (qNeg (qMul qSpin2TwoThirds (ξ 2))) := by
  unfold spin2Gauge5 spin2GaugeMatrix sum3
  simp
  let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealN (sealV 3)) (sealV 2)))
  let eR := sealN (sealM (sealV 3) (sealV 2))
  change qEq (evalR ratRing (pEnv3 ξ) eL) (evalR ratRing (pEnv3 ξ) eR)
  exact RingKit.qRing_eq (pEnv3 ξ) eL eR (by decide)

theorem p_gauge5_3 (ξ : Fin 3 → RatV3) : qEq (spin2Gauge5 ξ 3) (ξ 0) := by
  unfold spin2Gauge5 spin2GaugeMatrix sum3
  simp
  let env : Nat → RatV3 := fun i => if i = 0 then ξ 0 else if i = 1 then ξ 1 else if i = 2 then ξ 2 else qSpin2TwoThirds
  let eL := sealA (sealM (sealC 1) (sealV 0)) (sealA (sealM (sealC 0) (sealV 1)) (sealM (sealC 0) (sealV 2)))
  change qEq (evalR ratRing env eL) (evalR ratRing env (sealV 0))
  exact RingKit.qRing_eq env eL (sealV 0) (by decide)

theorem p_gauge5_4 (ξ : Fin 3 → RatV3) : qEq (spin2Gauge5 ξ 4) (ξ 1) := by
  unfold spin2Gauge5 spin2GaugeMatrix sum3
  simp
  let env : Nat → RatV3 := fun i => if i = 0 then ξ 0 else if i = 1 then ξ 1 else if i = 2 then ξ 2 else qSpin2TwoThirds
  let eL := sealA (sealM (sealC 0) (sealV 0)) (sealA (sealM (sealC 1) (sealV 1)) (sealM (sealC 0) (sealV 2)))
  change qEq (evalR ratRing env eL) (evalR ratRing env (sealV 1))
  exact RingKit.qRing_eq env eL (sealV 1) (by decide)

def pXi (s : Shear5) : Fin 3 → RatV3 :=
  fun i => if i.val = 0 then s 3 else if i.val = 1 then s 4
           else qNeg (qMul (qMul qThree qQuarter) (qAdd (s 0) (s 1)))

def pT (s : Shear5) : Shear5 :=
  fun r => qSub (s r) (spin2Gauge5 (pXi s) r)

theorem p_decomp_shift (s : Shear5) (r : Fin 5) :
    qEq (s r) (qAdd (spin2Gauge5 (pXi s) r) (pT s r)) := by
  let g := spin2Gauge5 (pXi s) r
  change qEq (s r) (qAdd g (qSub (s r) g))
  let env : Nat → RatV3 := fun i => if i = 1 then s r else g
  change qEq (evalR ratRing env (sealV 1)) (evalR ratRing env (sealA (sealV 0) (sealS (sealV 1) (sealV 0))))
  exact RingKit.qRing_eq env (sealV 1) (sealA (sealV 0) (sealS (sealV 1) (sealV 0))) (by decide)

theorem p_tt_0_1 (s : Shear5) : qEq (qAdd (pT s 0) (pT s 1)) qZero := by
  let k := qMul qThree qQuarter
  let u := qAdd (s 0) (s 1)
  have hxi2 : qEq (pXi s 2) (qNeg (qMul k u)) := by
    unfold pXi k u
    simp
  have hg0 : qEq (spin2Gauge5 (pXi s) 0) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u)))) := by
    refine qEq_trans (p_gauge5_0 (pXi s)) ?_
    exact qEq_congr_neg (qEq_congr_mul (qEq_refl qSpin2TwoThirds) hxi2)
  have hg1 : qEq (spin2Gauge5 (pXi s) 1) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u)))) := by
    refine qEq_trans (p_gauge5_1 (pXi s)) ?_
    exact qEq_congr_neg (qEq_congr_mul (qEq_refl qSpin2TwoThirds) hxi2)
  have hT0 : qEq (pT s 0) (qSub (s 0) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u))))) :=
    qEq_congr_sub (qEq_refl (s 0)) hg0
  have hT1 : qEq (pT s 1) (qSub (s 1) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u))))) :=
    qEq_congr_sub (qEq_refl (s 1)) hg1
  have hSum : qEq (qAdd (pT s 0) (pT s 1))
      (qAdd (qSub (s 0) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u)))))
            (qSub (s 1) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u)))))) :=
    qEq_congr_add hT0 hT1
  -- Environment [s0,s1,c,k].
  let env : Nat → RatV3 := fun i => if i = 0 then s 0 else if i = 1 then s 1 else if i = 2 then qSpin2TwoThirds else k
  let eG := sealN (sealM (sealV 2) (sealN (sealM (sealV 3) (sealA (sealV 0) (sealV 1)))))
  let eL := sealA (sealS (sealV 0) eG) (sealS (sealV 1) eG)
  let eR := sealM (sealS (sealC 1) (sealM (sealC 2) (sealM (sealV 2) (sealV 3)))) (sealA (sealV 0) (sealV 1))
  have hEval : qEq
      (qAdd (qSub (s 0) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u)))))
            (qSub (s 1) (qNeg (qMul qSpin2TwoThirds (qNeg (qMul k u))))))
      (evalR ratRing env eL) := by
    unfold u k env
    rfl
  have hRing : qEq (evalR ratRing env eL) (evalR ratRing env eR) :=
    RingKit.qRing_eq env eL eR (by decide)
  have hCoef : qEq (qSub qOne (qMul qTwo (qMul qSpin2TwoThirds k))) qZero := by
    unfold k
    decide
  have hZero : qEq (evalR ratRing env eR) qZero := by
    change qEq (qMul (qSub qOne (qMul qTwo (qMul qSpin2TwoThirds k))) (qAdd (s 0) (s 1))) qZero
    have h1 : qEq (qMul (qSub qOne (qMul qTwo (qMul qSpin2TwoThirds k))) (qAdd (s 0) (s 1)))
        (qMul qZero (qAdd (s 0) (s 1))) :=
      qEq_congr_mul hCoef (qEq_refl (qAdd (s 0) (s 1)))
    exact qEq_trans h1 (qEq_trans (qMul_comm qZero (qAdd (s 0) (s 1))) (qMul_zero (qAdd (s 0) (s 1))))
  exact qEq_trans hSum (qEq_trans hEval (qEq_trans hRing hZero))

theorem p_tt_3 (s : Shear5) : qEq (pT s 3) qZero := by
  have hg3 : qEq (spin2Gauge5 (pXi s) 3) (s 3) := by
    refine qEq_trans (p_gauge5_3 (pXi s)) ?_
    unfold pXi
    simp
  have h : qEq (pT s 3) (qSub (s 3) (s 3)) := qEq_congr_sub (qEq_refl (s 3)) hg3
  exact qEq_trans h (qSub_self (s 3))

theorem p_tt_4 (s : Shear5) : qEq (pT s 4) qZero := by
  have hg4 : qEq (spin2Gauge5 (pXi s) 4) (s 4) := by
    refine qEq_trans (p_gauge5_4 (pXi s)) ?_
    unfold pXi
    simp
  have h : qEq (pT s 4) (qSub (s 4) (s 4)) := qEq_congr_sub (qEq_refl (s 4)) hg4
  exact qEq_trans h (qSub_self (s 4))

theorem C6 : ∀ s : Shear5,
    ∃ (ξ : Fin 3 → RatV3) (t : Shear5),
      (∀ r : Fin 5, qEq (s r) (qAdd (spin2Gauge5 ξ r) (t r))) ∧ spin2TT t := by
  intro s
  refine ⟨pXi s, pT s, ?_, ?_⟩
  · intro r
    exact p_decomp_shift s r
  · exact ⟨p_tt_0_1 s, p_tt_3 s, p_tt_4 s⟩

theorem C5 : ∀ ξ : Fin 3 → RatV3,
    (∀ r : Fin 5, qEq (spin2Gauge5 ξ r) qZero) → ∀ i : Fin 3, qEq (ξ i) qZero := by
  intro ξ h i
  cases p_fin3_cases i with
  | inl h0 =>
    subst h0
    exact qEq_trans (qEq_symm (p_gauge5_3 ξ)) (h 3)
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      subst h1
      exact qEq_trans (qEq_symm (p_gauge5_4 ξ)) (h 4)
    | inr h2 =>
      subst h2
      have hneg : qEq (qNeg (qMul qSpin2TwoThirds (ξ 2))) qZero :=
        qEq_trans (qEq_symm (p_gauge5_0 ξ)) (h 0)
      have hmul : qEq (qMul qSpin2TwoThirds (ξ 2)) qZero := p_qEq_of_qNeg_qEq_zero hneg
      exact p_cancel_mul_left_zero qSpin2TwoThirds (ξ 2) (by decide) hmul

theorem C7 : ∀ t : Shear5,
    spin2TT t ↔
      ∃ (a b : RatV3), ∀ r : Fin 5,
        qEq (t r) (qAdd (qMul a (ttPlus5 r)) (qMul b (ttCross5 r))) := by
  intro t
  constructor
  · intro h
    refine ⟨t 0, t 2, ?_⟩
    intro r
    cases p_fin5_cases r with
    | inl h0 =>
      subst h0
      unfold ttPlus5 ttCross5
      simp
      let env : Nat → RatV3 := fun i => if i = 0 then t 0 else t 2
      let eR := sealA (sealM (sealV 0) (sealC 1)) (sealM (sealV 1) (sealC 0))
      change qEq (evalR ratRing env (sealV 0)) (evalR ratRing env eR)
      exact RingKit.qRing_eq env (sealV 0) eR (by decide)
    | inr h1 =>
      cases h1 with
      | inl h1 =>
        subst h1
        unfold ttPlus5 ttCross5
        simp
        let env : Nat → RatV3 := fun i => if i = 0 then t 0 else t 2
        let eR := sealA (sealM (sealV 0) (sealC (-1))) (sealM (sealV 1) (sealC 0))
        have hEq : qEq (t 1) (qNeg (t 0)) := p_qEq_neg_of_add h.1
        refine qEq_trans hEq ?_
        change qEq (qNeg (t 0)) (evalR ratRing env eR)
        have hR : qEq (evalR ratRing env (sealN (sealV 0))) (evalR ratRing env eR) :=
          RingKit.qRing_eq env (sealN (sealV 0)) eR (by decide)
        exact hR
      | inr h2 =>
        cases h2 with
        | inl h2 =>
          subst h2
          unfold ttPlus5 ttCross5
          simp
          let env : Nat → RatV3 := fun i => if i = 0 then t 0 else t 2
          let eR := sealA (sealM (sealV 0) (sealC 0)) (sealM (sealV 1) (sealC 1))
          change qEq (t 2) (evalR ratRing env eR)
          have hR : qEq (evalR ratRing env (sealV 1)) (evalR ratRing env eR) :=
            RingKit.qRing_eq env (sealV 1) eR (by decide)
          exact hR
        | inr h3 =>
          cases h3 with
          | inl h3 =>
            subst h3
            unfold ttPlus5 ttCross5
            simp
            let env : Nat → RatV3 := fun i => if i = 0 then t 0 else t 2
            have hR : qEq (t 3) qZero := h.2.1
            refine qEq_trans hR ?_
            let eR := sealA (sealM (sealV 0) (sealC 0)) (sealM (sealV 1) (sealC 0))
            have hZero : qEq (evalR ratRing env eR) qZero :=
              RingKit.qRing_eq env eR (sealC 0) (by decide)
            exact qEq_symm hZero
          | inr h4 =>
            subst h4
            unfold ttPlus5 ttCross5
            simp
            let env : Nat → RatV3 := fun i => if i = 0 then t 0 else t 2
            have hR : qEq (t 4) qZero := h.2.2
            refine qEq_trans hR ?_
            let eR := sealA (sealM (sealV 0) (sealC 0)) (sealM (sealV 1) (sealC 0))
            have hZero : qEq (evalR ratRing env eR) qZero :=
              RingKit.qRing_eq env eR (sealC 0) (by decide)
            exact qEq_symm hZero
  · rintro ⟨a, b, h⟩
    refine ⟨?_, ?_, ?_⟩
    · have hSum := qEq_congr_add (h 0) (h 1)
      unfold ttPlus5 ttCross5 at hSum
      simp at hSum
      let env : Nat → RatV3 := fun i => if i = 0 then a else b
      let eL := sealA (sealA (sealM (sealV 0) (sealC 1)) (sealM (sealV 1) (sealC 0)))
        (sealA (sealM (sealV 0) (sealC (-1))) (sealM (sealV 1) (sealC 0)))
      have hZero : qEq (evalR ratRing env eL) qZero :=
        RingKit.qRing_eq env eL (sealC 0) (by decide)
      change qEq (qAdd (t 0) (t 1)) (evalR ratRing env eL) at hSum
      exact qEq_trans hSum hZero
    · have h3 := h 3
      unfold ttPlus5 ttCross5 at h3
      simp at h3
      let env : Nat → RatV3 := fun i => if i = 0 then a else b
      let eL := sealA (sealM (sealV 0) (sealC 0)) (sealM (sealV 1) (sealC 0))
      have hZero : qEq (evalR ratRing env eL) qZero :=
        RingKit.qRing_eq env eL (sealC 0) (by decide)
      change qEq (t 3) (evalR ratRing env eL) at h3
      exact qEq_trans h3 hZero
    · have h4 := h 4
      unfold ttPlus5 ttCross5 at h4
      simp at h4
      let env : Nat → RatV3 := fun i => if i = 0 then a else b
      let eL := sealA (sealM (sealV 0) (sealC 0)) (sealM (sealV 1) (sealC 0))
      have hZero : qEq (evalR ratRing env eL) qZero :=
        RingKit.qRing_eq env eL (sealC 0) (by decide)
      change qEq (t 4) (evalR ratRing env eL) at h4
      exact qEq_trans h4 hZero

theorem T_QB_1_1_spin2_polarization : T_QB_1_1_spin2_polarization_stmt := by
  unfold T_QB_1_1_spin2_polarization_stmt
  exact ⟨C1, C2, C3, C4, C5, C6, C7⟩

end QB1
end Qubiticks
