import Qubiticks.Era1.Strata3_Leptonic.LP2_Koide_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.2 — WITNESS.

Concrete checks for the leptonic capstone draft: the threefold rotation and the
boost bracket sum, the circulant field, its characteristic polynomial and
discriminant, the cyclotomic polynomial positivity, the exact square root of two
and the regular Koide witness, the channel cubics, the grid ratios, the vacuum
split value and hadronic band, the threefold rotation step and the capacity
product, and the small angle witness.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace LP2

open Qubiticks.QB0

/-! ### The threefold rotation, the boost brackets and the circulant field -/

example : mEqB (mMul permC3 (mMul permC3 permC3)) BO0.I3 = true := by decide
example : gEqB (BO0.det3 permC3) gOne = true := by decide
example : qEqB (BO0.permSign3 (4 : Fin 6)) qOne = true := by decide
example : mEqB jkBracketSum (mScale (gOfRat qTwo) QB0.Sigma_op) = true := by decide
example : mEqB (circH qOne gOne) (dagger (circH qOne gOne)) = true := by decide
example : mEqB (BO0.comm3 (circH qOne gOne) permC3) (mZero 3) = true := by decide
example : mEqB (BO0.comm3 (circH qZero gI) permC3) (mZero 3) = true := by decide
example : gEqB (circCharPoly qZero gZero gOne) gOne = true := by decide
example : gEqB (circCharPoly qOne gI gOne)
    (gSub (gSub (gCube (gSub gOne (gOfRat qOne)))
        (gMul (gOfRat (qMul qThree (BO0.gNormSq gI))) (gSub gOne (gOfRat qOne))))
      (gOfRat (qMul qTwo (gCube gI).1))) = true := by decide
example : qEqB (circDisc gI) (qOfInt 108) = true := by decide
example : qLtB qZero (cycloPoly3 (qNeg qHalf)) = true := by decide

/-! ### The exact Q(sqrt 2) Koide algebra and the regular witness -/

def s2EqB (x y : RatSqrt2) : Bool :=
  qEqB x.1 y.1 && qEqB x.2 y.2

example : s2EqB (s2Mul sqrt2 sqrt2) (s2OfRat qTwo) = true := by decide

/-- The regular rational Koide witness: c0 = 1, c1 = -1/2, c2 = -1/2. -/
def wC0 : RatSqrt2 := (qOne, qZero)
def wC1 : RatSqrt2 := (qNeg qHalf, qZero)
def wC2 : RatSqrt2 := (qNeg qHalf, qZero)

example : s2EqB (defectC1 wC0 wC1 wC2) s2Zero = true := by decide
example : s2EqB (defectC2 wC0 wC1 wC2) s2Zero = true := by decide
example : s2EqB (koideSumR wC0 wC1 wC2) (s2OfRat qThree) = true := by decide
example : s2EqB (koideSumSq wC0 wC1 wC2) (s2OfRat (qOfInt 6)) = true := by decide
example : s2EqB (s2Mul (s2OfRat qThree) (koideSumSq wC0 wC1 wC2))
    (s2Mul (s2OfRat qTwo)
      (s2Mul (koideSumR wC0 wC1 wC2) (koideSumR wC0 wC1 wC2))) = true := by decide

/-! ### The channel cubics, the grid ratios and the vacuum split -/

example : qEqB (koideRadCubic qOne qZero) qZero = true := by decide
example : qEqB (koideSqCubic (qMul qOne qOne) qZero) qZero = true := by decide
example : qEqB (gridRatio 8 qZero) qTwoThirds = true := by decide
example : qEqB (gridRatio 7 qZero) qSevenTwelfths = true := by decide
example : qEqB (qMul qThree (qMul qHalf qTwoThirds)) qOne = true := by decide
example : qEqB (qMul qThree (qMul qFourSevenths qSevenTwelfths)) qOne = true := by decide
example : qEqB (qAdd qOne QB2.qThreeQuarters) (qMul qSevenTwelfths qThree) = true := by
  decide
example : qEqB epsVacSplit qQuarter = true := by decide
example : qEqB (QB1.omegaSq epsVacSplit) qZero = true := by decide
example : qLeB (qMul (QB1.omegaSq epsVacSplit) (QB1.omegaSq epsVacSplit)) qHalf = true := by
  decide

/-! ### The seal angle, the rotation step and the capacity product -/

example : rotStep3 (0 : Fin 3) = 1 := by decide
example : rotStep3 (1 : Fin 3) = 2 := by decide
example : rotStep3 (2 : Fin 3) = 0 := by decide
example : rotStep3 (rotStep3 (rotStep3 (0 : Fin 3))) = 0 := by decide
example : qEqB (qMul (qOfInt (2 * C_q)) QB2.deltaNu) qFour = true := by decide
example : qEqB (qMul (qOfInt C_q) QB2.deltaNu) qTwo = true := by decide
example : nCPNuCells + 1 = nCPCells := by decide
example : qEqB (qMul (qOfInt (BO2.ifaceRank .S)) QB2.qTwelfth) qTwoThirds = true := by
  decide
example : qEqB (qMul (qOfInt (BO2.ifaceRank .W + BO2.ifaceRank .Jm + BO2.ifaceRank .Dm))
    QB2.qTwelfth) qSevenTwelfths = true := by decide
end LP2

end Qubiticks
