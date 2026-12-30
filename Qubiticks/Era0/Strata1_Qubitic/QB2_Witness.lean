import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.2 — WITNESS.

Concrete finite checks for the capstone tier: every one of them is an exact share
identity, an exact integer identity or a decision of a Boolean test, evaluated by
the kernel.  Nothing here is a proof of a statement of the tier; the checks pin the
definitions to numbers a reader can verify by hand.
-/

namespace Qubiticks

namespace QB2

open Qubiticks.QB0
open Qubiticks.QB1

set_option maxHeartbeats 1000000

/-! ### The second-order entropy of the reference states -/

example : mEqB (deltaRho rho_circ) (mZero 4) = true := by decide
example : qEq (deltaS2 rho_circ) qZero := by decide
example : qEq (varK2 rho_circ) qZero := by decide
example : qEq (hsNormSq (deltaRho PiV)) qThreeQuarters := by decide
example : qEq (deltaS2 PiV) qThreeHalves := by decide
example : qEq (hsNormSq (deltaRho (mScale gThird PiR))) qTwelfth := by decide
example : qEq (deltaS2 (mScale gThird PiR)) qSixth := by decide
example : qEq (varK2 PiV) (qMul qEight (deltaS2 PiV)) := by decide

/-! ### The Pauli-15 trace law on a sparse probe vector -/

def rProbe : Fin 15 -> RatV3 := fun k =>
  if k.val = 0 then ⟨3, 5, by decide⟩ else if k.val = 5 then ⟨4, 5, by decide⟩ else qZero

example : qEq (vecNormSq15 rProbe) qOne := by decide
example : qEq (hsNormSq (pauliVec15 rProbe)) qQuarter := by decide
example : qEq (deltaS2 (mAdd rho_circ (pauliVec15 rProbe))) qHalf := by decide

/-! ### The thermal contraction at the critical and half-critical factors -/

example : qEq (thermC qOne) qThreeQuarters := by decide
example : qEq (thermD qOne) qSevenEighths := by decide
example : qEq (thermContract qOne) qNineSixteenths := by decide
example : qEq (qSub qOne (thermContract qOne)) qSevenSixteenths := by decide
example : qEq (thermC qHalf) ⟨7, 8, by decide⟩ := by decide
example : qEq (thermD qHalf) ⟨15, 32, by decide⟩ := by decide
example : qEq (thermContract qHalf) ⟨49, 64, by decide⟩ := by decide
example : qEq (qSub qOne (qMul qHalf (thermD qHalf))) (thermContract qHalf) := by decide
example : qEq (qPow (thermContract qOne) 2) ⟨81, 256, by decide⟩ := by decide
example : qLt (qPow (thermContract qOne) 1) (qPow (thermContract qOne) 0) := by decide

/-! ### The traceless quadratic correction on the sector generators -/

example : gEqB (tr4 (quadTraceless (W 0))) gZero = true := by decide
example : gEqB (tr4 (quadTraceless (J 0))) gZero = true := by decide
example : gEqB (tr4 (quadTraceless (K 0))) gZero = true := by decide
example : hermB (quadTraceless (W 0)) = true := by decide
example : hermB (quadTraceless (K 0)) = true := by decide
example : mEqB (S_op (quadTraceless (W 0))) (mScale (gOfRat sPlus) (quadTraceless (W 0))) = true := by decide
example : mEqB (T_op (quadTraceless (W 0))) (mScale (gOfRat sPlus) (quadTraceless (W 0))) = true := by decide
example : mEqB (S_op (quadTraceless (J 0))) (mScale (gOfRat sPlus) (quadTraceless (J 0))) = true := by decide
example : mEqB (S_op (quadTraceless (K 0))) (mScale (gOfRat sPlus) (quadTraceless (K 0))) = true := by decide

/-! ### The second-order thermal step on a sector generator -/

example : hermB (thermStep2 qOne (W 0)) = true := by decide
example : gEqB (tr4 (thermStep2 qOne (W 0))) gZero = true := by decide
example : hermB (thermStep2 qHalf (K 1)) = true := by decide
example : gEqB (tr4 (thermStep2 qHalf (K 1))) gZero = true := by decide
example : mEqB (thermStep2 qZero (W 0)) (W 0) = true := by decide
example : qEq (thermC qZero) qOne := by decide
example : gEqB (tr4 (thermStep2 qZero (E0))) (tr4 E0) = true := by decide

/-! ### The Born duality at six internal ranks -/

def wH0 : RatV3 := qOne
def wH0inv : RatV3 := qOne
def wL2 : RatV3 := ⟨7, 10, by decide⟩
def wL2inv : RatV3 := ⟨10, 7, by decide⟩
def wEinv : RatV3 := ⟨1, 6, by decide⟩

example : qEq (muHid wH0inv wL2 6) ⟨42, 10, by decide⟩ := by decide
example : qEq (bornWidth wH0 wL2inv wEinv) ⟨5, 21, by decide⟩ := by decide
example : qEq (qMul (muHid wH0inv wL2 6) (bornWidth wH0 wL2inv wEinv)) qOne := by decide
example : qEq (rSchw wH0 6) qThree := by decide
example : qEq (gNewton wH0 wL2inv) ⟨5, 14, by decide⟩ := by decide
example : qEq (rSchw wH0 6) (qMul qTwo (qMul (gNewton wH0 wL2inv) (muHid wH0inv wL2 6))) := by decide
example : qEq (qMul (bornWidth wH0 wL2inv wEinv) (rSchw wH0 6)) (qMul qTwo (gNewton wH0 wL2inv)) := by decide
example : qEq (kCrit wL2 6) ⟨126, 10, by decide⟩ := by decide
example : qEq (rSchw wH0 6) (qMul (kCrit wL2 6) (bornWidth wH0 wL2inv wEinv)) := by decide

/-! ### The admissible split at the ground Born width -/

def wM : RatV3 := qTwo

example : qEq (bornMinPSq wM) ⟨12, 4, by decide⟩ := by decide
example : qEq (bornMinESq wM) ⟨28, 4, by decide⟩ := by decide
example : qEq (admEnergySq qZero wM (bornMinPSq wM)) (bornMinESq wM) := by decide
example : qEq (admEnergySq qZero wM qZero) (qMul wM wM) := by decide
example : qLt (admEnergySq qZero wM qZero) (admEnergySq qZero wM (bornMinPSq wM)) := by decide
example : qEq (gLocal qZero wH0 wL2inv) (gNewton wH0 wL2inv) := by decide

/-! ### The local coupling strict bounds over the first band -/

def wEps8 : RatV3 := ⟨1, 8, by decide⟩

example : qLt qZero (gLocal wEps8 wH0 wL2inv) := by
  dsimp only [gLocal, gNewton, omegaSq, qLt, qZero, qMul, qSub, qAdd, qNeg, qFour,
    wEps8, wH0, wL2inv]
  decide
example : qLt (gLocal wEps8 wH0 wL2inv) (gNewton wH0 wL2inv) := by
  dsimp only [gLocal, gNewton, omegaSq, qLt, qZero, qMul, qSub, qAdd, qNeg, qFour,
    wEps8, wH0, wL2inv]
  decide

/-! ### The four reads at the horizon crossing -/

def wEps : RatV3 := ⟨1, 3, by decide⟩

example : seatDomain ReadSeat.floor qZero := by dsimp only [seatDomain]; decide
example : seatDomain ReadSeat.pole qZero := by dsimp only [seatDomain]; decide
example : seatDomain ReadSeat.reality qZero := by dsimp only [seatDomain]; decide
example : seatDomain ReadSeat.family wEps := by dsimp only [seatDomain]; decide
example : ¬ seatDomain ReadSeat.reality wEps := by dsimp only [seatDomain]; decide
example : qLt (omegaSq wEps) qZero := by decide
example : qEq (omegaSq qZero) qOne := by decide

/-! ### The Koide channel step index -/

example : koideStep 0 = deltaQ := rfl
example : koideStep 1 = deltaNu := rfl
example : koideStep 2 = deltaL := rfl
example : qLt deltaQ deltaNu := by decide
example : qLt deltaNu deltaL := by decide
example : qEq (qMul (qOfInt 27) deltaQ) qTwo := by decide

end QB2

end Qubiticks