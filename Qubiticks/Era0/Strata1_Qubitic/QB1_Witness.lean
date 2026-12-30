import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — WITNESS.

Concrete finite checks for the metric tier: every one of them is an exact share
identity or an exact integer identity, evaluated by the kernel.  Nothing here is a
proof of a statement of the tier; the checks pin the definitions to numbers a
reader can verify by hand.
-/

namespace Qubiticks

namespace QB1

open Qubiticks.QB0

set_option maxHeartbeats 1000000

/-! ### The three regimes of the conformal factor -/

example : qEq (omegaSq qZero) qOne := by decide
example : qLt qZero (omegaSq qZero) := by decide
example : qLt qZero qQuarter := by decide
example : qEq (omegaSq qQuarter) qZero := by decide
example : qLt (omegaSq qHalf) qZero := by decide
example : qLt qQuarter qHalf := by decide
example : qLt (omegaSq (qAdd qQuarter qQuarter)) (omegaSq qQuarter) := by decide

/-! ### The projection band is four times the interval -/

example : qEq (projBandWidth qZero qQuarter) (qMul qFour qQuarter) := by decide
example : qEq (projBandWidth qZero qQuarter) qOne := by decide
example : qLt qZero (projBandWidth (qAdd qOne qTwo) qHalf) := by decide

/-! ### The local density, the action field and the tick rate -/

def qEighth : RatV3 := ⟨1, 8, by decide⟩

def tblA : EpsTable := fun r _ => if r.val = 1 then ⟨1, 25, by decide⟩ else qZero

def edge0 : EdgeConfig := fun _ => []

def edge1 : EdgeConfig := fun e => if e = 0 then [(⟨1, by decide⟩, ⟨0, by decide⟩)] else []

example : qEq (edgeEps tblA edge0 0) qZero := by decide
example : qEq (edgeEps tblA edge1 0) ⟨1, 25, by decide⟩ := by decide
example : qEq (edgeEps tblA edge1 3) qZero := by decide
example : qEq (omegaSq (edgeEps tblA edge1 0)) ⟨21, 25, by decide⟩ := by decide
example : qEq (hSqField qOne tblA edge0 0) qOne := by decide
example : qEq (hSqField qOne tblA edge1 0) ⟨21, 25, by decide⟩ := by decide
example : qEq (poissonRateSq qOne tblA edge1 0) ⟨21, 25, by decide⟩ := by decide
example : qLt (hSqField qOne tblA edge1 0) (hSqField qOne tblA edge0 0) := by decide
example : qLt (poissonRateSq qOne tblA edge1 0) (poissonRateSq qOne tblA edge0 0) := by decide
example : qEq (edgeEps tblA (appendExc edge0 0 (⟨1, by decide⟩, ⟨0, by decide⟩)) 0)
    ⟨1, 25, by decide⟩ := by decide
example : qLt (edgeEps tblA edge0 0) (edgeEps tblA edge1 0) := by decide

/-! ### The emergent signature -/

example : qLt (metricDiag qZero 0) qZero := by decide
example : qLt qZero (metricDiag qZero (⟨1, by decide⟩ : Fin 4)) := by decide
example : qEq (metricInterval qZero (fun _ => qZero)) qZero := by decide
example : qEq (metricInterval qEighth (fun m => if m.val = 1 then qHalf else qZero))
    (qMul (omegaSq qEighth) qQuarter) := by decide
example : qLt (metricInterval qEighth (fun m => if m.val = 0 then qHalf else qZero)) qZero := by decide
example : qLt (metricInterval qZero (fun m => if m.val = 0 then qHalf else qZero)) qZero := by decide

/-! ### The carrier ladder and the register closure -/

example : dimAntisym = 6 := by decide
example : dimPair = 16 := by decide
example : dimVacExt = 17 := by decide
example : dimColorExt = 25 := by decide
example : dimCarrier = 26 := by decide
example : nMajorana + nLepton + nQuark + nDminus + nVac = 44 := by decide
example : nRegister = 44 := by decide
example : nRegister - dimCarrier = 18 := by decide
example : E_int = 6 := by decide
example : nRegister - dimCarrier = 3 * E_int := by decide
example : nCrystal = 144 := by decide
example : nClosureBase + nRegister = 126 := by decide
example : nClosureTotal = 126 := by decide
example : interfaceDim (⟨0, by decide⟩ : Fin 9) = 18 := by decide
example : interfaceDim (⟨7, by decide⟩ : Fin 9) = dimColorExt := by decide
example : interfaceDim (⟨8, by decide⟩ : Fin 9) = 26 := by decide
example : interfaceDim (⟨2, by decide⟩ : Fin 9) < interfaceDim (⟨3, by decide⟩ : Fin 9) := by decide

/-! ### Rung saturation -/

example : cumInfo 1 = 4 := by decide
example : cumInfo 2 = 16 := by decide
example : cumInfo 3 = 48 := by decide
example : cumInfo 4 = 128 := by decide
example : chanInfo 3 = 16 := by decide
example : chanInfo 3 = C_q := by decide
example : C_q < D_tau 4 := by decide
example : C_q < D_tau 5 := by decide

/-! ### The signed real-pole charge -/

example : qEq (poleEps qOne) qZero := by decide
example : qEq (poleEps (qNeg qOne)) qHalf := by decide
example : qEq (omegaSq (poleEps ⟨3, 5, by decide⟩)) ⟨3, 5, by decide⟩ := by decide
example : qEq (omegaSq (poleEps (qNeg qOne))) (qNeg qOne) := by decide
example : qLt (poleEps ⟨3, 5, by decide⟩) qQuarter := by decide
example : qLt qQuarter (poleEps (qNeg qOne)) := by decide

/-! ### The circle and the pole crossing -/

def zA : GaussianRat := (⟨3, 5, by decide⟩, ⟨4, 5, by decide⟩)

example : OnUnitCircle zA := by decide
example : IsMatter zA := by decide
example : IsLeftHanded zA := by decide
example : qEq (gMul zA zA).1 ⟨-7, 25, by decide⟩ := by decide
example : qEq (gMul zA zA).2 ⟨24, 25, by decide⟩ := by decide
example : IsAntimatter (gMul zA zA) := by decide
example : IsLeftHanded (gMul zA zA) := by decide
example : OnUnitCircle (gMul zA zA) := by decide

/-! ### The reflections -/

example : gEq (reflLR (reflLR zA)) zA := by decide
example : gEq (reflCPT (reflCPT zA)) zA := by decide
example : gEq (reflUD (reflUD zA)) zA := by decide
example : gEq (reflLR (reflUD zA)) (reflUD (reflLR zA)) := by decide
example : qEq (qAdd (poleEps zA.1) (poleEps (reflLR zA).1)) qHalf := by decide
example : qEq (qAdd (poleEps zA.1) (poleEps (reflCPT zA).1)) qHalf := by decide
example : qEq (qSub (poleEps zA.1) (poleEps (reflUD zA).1)) qZero := by decide
example : OnUnitCircle (reflLR zA) := by decide
example : OnUnitCircle (reflCPT zA) := by decide
example : OnBlochSphere (⟨3, 5, by decide⟩, ⟨4, 5, by decide⟩, qZero) := by decide
example : OnBlochSphere (qOne, qZero, qZero) := by decide
example : ¬ OnBlochSphere (qOne, qOne, qZero) := by decide
example : IsAntimatter (qNeg zA.1, qNeg zA.2) ∧ IsRightHanded (qNeg zA.1, qNeg zA.2) := by decide
example : IsMatter (reflCPT (qNeg zA.1, qNeg zA.2)) ∧
    IsLeftHanded (reflCPT (qNeg zA.1, qNeg zA.2)) := by decide
example : IsAntimatter (reflLR zA) ∧ IsLeftHanded (reflLR zA) := by decide

/-! ### The non-abelian plaquette -/

example : (mEqB (plaquette (kronSq U_c) (P 0 1) (kronSq U_c) (P 0 1)) I4) = false := by
  decide

example : (mEqB (plaquette I4 I4 I4 I4) I4) = true := by decide

example : (mEqB (mMul (dagger (kronSq U_c)) (kronSq U_c)) I4) = true := by decide
example : (mEqB (mMul (kronSq U_c) (dagger (kronSq U_c))) I4) = true := by decide
example : (mEqB (mMul (dagger (P 0 1)) (P 0 1)) I4) = true := by decide
example : (mEqB (mMul (P 0 1) (dagger (P 0 1))) I4) = true := by decide
example : (mEqB (holonomy4 []) I4) = true := by decide
example : (mEqB (holonomy4 [dagger (P 0 1), P 0 1]) I4) = true := by decide
example : (mEqB (holonomy4 ([I4, I4] ++ [I4])) (mMul (holonomy4 [I4, I4]) (holonomy4 [I4]))) = true := by
  decide
end QB1

end Qubiticks