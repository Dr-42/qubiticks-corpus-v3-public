import Qubiticks.Era1.Strata3_Leptonic.LP1_Chirality_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.1 — WITNESS.

Concrete checks for the chirality draft: the Pauli triplet, the chiral
projectors and basis transform, the spin-half carrier, the external field and
its interaction strength on a concrete carrier, the nilpotent weak vertex, the
alternating and reversed words, the Catalan and Dyck counts, the four lepton
leg rows and the observation reversal.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace LP1

open Qubiticks.QB0

/-! ### The Pauli triplet and chiral projectors -/

example : mEqB (mMul hatOmega hatOmega) I2 = true := by decide
example : mEqB (mMul hatChi hatChi) I2 = true := by decide
example : mEqB (mMul hatKappa hatKappa) I2 = true := by decide
example : mEqB (mAdd (mMul hatOmega hatChi) (mMul hatChi hatOmega)) (mZero 2) = true := by
  decide
example : mEqB (mMul hatOmega hatChi) (mScale (gNeg gI) hatKappa) = true := by decide
example : mEqB (mMul projL projL) projL = true := by decide
example : mEqB (mMul projR projR) projR = true := by decide
example : mEqB (mMul projL projR) (mZero 2) = true := by decide
example : mEqB (mAdd projL projR) I2 = true := by decide
example : gEqB (mTr projL) gOne = true := by decide
example : gEqB (mTr projR) gOne = true := by decide
example : mEqB (mMul (mMul hatOmega projL) hatOmega) projR = true := by decide
example : mEqB (mMul (mMul hatKappa projL) hatKappa) projR = true := by decide
example : mEqB (mScale gHalf (mMul (dagger matSChi) matSChi)) I2 = true := by decide
example : mEqB (mScale gHalf (mMul (mMul (dagger matSChi) hatChi) matSChi)) sigma3 = true := by
  decide
example : mEqB (mScale gHalf (mMul (mMul (dagger matSChi) hatKappa) matSChi)) sigma1 = true := by
  decide
example : gEqB (BO0.mat2Vec projL vecL (0 : Fin 2)) (vecL (0 : Fin 2)) = true := by decide
example : gEqB (BO0.mat2Vec projL vecL (1 : Fin 2)) (vecL (1 : Fin 2)) = true := by decide
example : gEqB (BO0.mat2Vec projR vecL (0 : Fin 2)) gZero = true := by decide
example : gEqB (BO0.mat2Vec projR vecR (1 : Fin 2)) (vecR (1 : Fin 2)) = true := by decide
example : gEqB (BO0.mat2Vec hatKappa vecL (0 : Fin 2)) (vecR (0 : Fin 2)) = true := by decide
example : gEqB (BO0.mat2Vec hatKappa vecL (1 : Fin 2)) (vecR (1 : Fin 2)) = true := by decide

/-! ### The spin-half carrier and the external field -/

example : mEqB (comm4 (spinExt 0) projLExt) (mZero 4) = true := by decide
example : mEqB (comm4 (spinExt 1) projRExt) (mZero 4) = true := by decide
example : mEqB (comm4 (spinExt 2) projLExt) (mZero 4) = true := by decide
example : mEqB (mAdd (mMul (spinExt 0) (spinExt 0))
      (mAdd (mMul (spinExt 1) (spinExt 1)) (mMul (spinExt 2) (spinExt 2))))
      (mScale (gOfRat QB2.qThreeQuarters) I4) = true := by decide
example : mEqB (mScale (gOfRat QB2.qThreeQuarters) I4)
      (mScale (gOfRat qTwo) PiR) = false := by decide

/-- A concrete four-direction external vector. -/
def wC : Fin 4 → RatV3 := fun a =>
  if a.val = 0 then qOne else if a.val = 1 then qHalf else qZero

/-- A concrete charge for the external field. -/
def wQ : RatV3 := qOne

example : mEqB (mScale gHalf (mMul (mMul (dagger matUChi) (extField wC wQ)) matUChi))
      (mAdd (kron (vacField2 wC) I2) (mScale (gOfRat wQ) (kron I2 sigma1))) = true := by
  decide
example : mEqB (extFieldLR wC qZero) (mZero 4) = true := by decide
example : gEqB (tr4 (extField wC wQ)) (gOfRat (qMul qTwo (wC 0))) = true := by decide
example : gEqB (extInteractionStrength wC wQ)
      (gOfRat (qMul qFour (qMul wQ wQ))) = true := by decide

/-! ### The nilpotent vertex and the jump words -/

example : mEqB (mComm ladderPlus ladderMinus) sigma3 = true := by decide
example : mEqB (mMul weakVertex weakVertex) (mZero 4) = true := by decide
example : mEqB (mMul weakVertex projRExt) (mZero 4) = true := by decide
example : mEqB (mMul projLExt weakVertex) weakVertex = true := by decide
example : mEqB (comm4 (spinExt 2) weakVertex) weakVertex = true := by decide
example : mEqB (mMul (mMul omegaExt weakVertex) omegaExt) weakVertexR = true := by decide
example : mEqB (mMul (mMul kappaExt weakVertex) kappaExt) weakVertexR = true := by decide

example : altWord 1 = [.Jp, .Jm] := rfl
example : altWord 2 = [.Jp, .Jm, .Jp, .Jm] := rfl
example : altWord 3 = [.Jp, .Jm, .Jp, .Jm, .Jp, .Jm] := rfl
example : revAltWord 1 = [.Jm, .Jp] := rfl
example : revAltWord 2 = [.Jm, .Jp, .Jm, .Jp] := rfl
example : revAltWord 3 = [.Jm, .Jp, .Jm, .Jp, .Jm, .Jp] := rfl
example : wordRev (altWord 1) = revAltWord 1 := by decide
example : wordRev (altWord 2) = revAltWord 2 := by decide
example : wordRev (altWord 3) = revAltWord 3 := by decide
example : thetaLWord (altWord 1) = altWord 1 := by decide
example : thetaLWord (altWord 2) = altWord 2 := by decide
example : thetaLWord (altWord 3) = altWord 3 := by decide
example : isAdmissibleWord (altWord 2) = true := by decide
example : isDyckWord (altWord 2) = true := by decide
example : isAdmissibleWord (wordRev (altWord 2)) = false := by decide
example : isDyckWord (wordRev (altWord 2)) = false := by decide
example : catalan 0 = 1 := by decide
example : catalan 1 = 1 := by decide
example : catalan 2 = 2 := by decide
example : catalan 3 = 5 := by decide
example : catalan 4 = 14 := by decide
example : catalan 5 = 42 := by decide
example : countDyck 0 = 1 := by decide
example : countDyck 1 = 1 := by decide
example : countDyck 2 = 2 := by decide
example : countDyck 3 = 5 := by decide
example : countDyck 4 = 14 := by decide

/-! ### The lepton legs and the observation reversal -/

example : allLeptonLegs.length = 4 := by decide
example : legIsLeft .nuL = true := by decide
example : legIsLeft .nuBarR = false := by decide
example : qEqB (qAdd (legT3 .nuL) (legY .nuL)) (legQ .nuL) = true := by decide
example : qEqB (qAdd (legT3 .lL) (legY .lL)) (legQ .lL) = true := by decide
example : qEqB (qAdd (legT3 .nuBarR) (legY .nuBarR)) (legQ .nuBarR) = true := by decide
example : qEqB (qAdd (legT3 .lBarR) (legY .lBarR)) (legQ .lBarR) = true := by decide
example : revLeg (revLeg .nuL) = .nuL := by decide
example : revLeg (revLeg .lL) = .lL := by decide
example : revLeg (revLeg .nuBarR) = .nuBarR := by decide
example : revLeg (revLeg .lBarR) = .lBarR := by decide
example : qEqB (legT3 (revLeg .nuL)) (qNeg (legT3 .nuL)) = true := by decide
example : qEqB (legQ (revLeg .lL)) (qNeg (legQ .lL)) = true := by decide
example : legIsLeft (revLeg .lL) = !(legIsLeft .lL) := by decide
example : legIsLeft .nuBarR = false ∧ qEqB (legQ .nuBarR) qZero = true := by decide

/-- A concrete observation triple. -/
def wObs : ObsTriple := ⟨qOne, qHalf, qTwo⟩

example : qEqB (revObs wObs).qEM (qNeg wObs.qEM) = true := by decide
example : qEqB (revObs (revObs wObs)).qEM wObs.qEM = true := by decide
example : qEqB (revObs wObs).spin wObs.spin = true := by decide
example : qEqB (revObs wObs).mHid wObs.mHid = true := by decide

end LP1

end Qubiticks
