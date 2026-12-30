import Qubiticks.Era1.Strata2_Bosonic.BO2_Carrier_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.2 — WITNESS.

Concrete checks for the bosonic capstone: the nine interface ranks, the five rung
carrier dimensions, the signed coset dimensions, the carrier trace, the explicit
two-by-two routed values, the Pi24 split, the propagation exhaustion, the sealed
rung cumulative overflow, the Ihara polynomial at its pole, the zeta finite part
and sign, and concrete four-by-four witnesses of unitary conjugation, the
commutator vertex and the additive obstruction.  Nothing here proves a tier
statement; each check is a decision or a closed reduction.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO2

open Qubiticks.QB0

/-! ### The nine interfaces and the rung carrier dimensions -/

example : allInterfaces.length = 9 := by decide
example : natSum (allInterfaces.map ifaceRank) = 26 := by decide
example : rungCarrierDim 0 = 6 := by decide
example : rungCarrierDim 1 = 16 := by decide
example : rungCarrierDim 2 = 17 := by decide
example : rungCarrierDim 3 = 25 := by decide
example : rungCarrierDim 4 = 26 := by decide
example : rungCarrierDim 5 = 26 := by decide
example : dimPlus = 19 := by decide
example : dimMinus = 7 := by decide
example : dimPlus + dimMinus = 26 := by decide
example : cosetHalfDim = 133 := by decide
example : cosetRealDim = 266 := by decide
example : qEqB (carrierTrace qOne) (qOfInt 12) = true := by decide

example : isReachableEM .W = true := by decide
example : isReachableEM .Jm = true := by decide
example : isReachableEM .Dm = true := by decide
example : isReachableEM .EM = false := by decide
example : isReachableEM .S = false := by decide

/-! ### The routed two-by-two values and the Pi24 split -/

example : qEqB (routedDisc qOne (qNeg qOne) qOne) (qOfInt 8) = true := by decide
example : qEqB (routedDisc qOne qOne qHalf) qOne = true := by decide
example : qEqB (routedDisc qOne (qNeg qOne) qOne)
    (qSub (qMul (qAdd qOne (qNeg qOne)) (qAdd qOne (qNeg qOne)))
      (qMul qFour (qSub (qMul qOne (qNeg qOne)) (qMul qOne qOne)))) = true := by
  decide
example : qEqB (routedDisc qHalf (qNeg qHalf) qHalf)
    (qSub (qMul (qAdd qHalf (qNeg qHalf)) (qAdd qHalf (qNeg qHalf)))
      (qMul qFour (qSub (qMul qHalf (qNeg qHalf)) (qMul qHalf qHalf)))) = true := by
  decide
example : qEqB (routedDisc qOne (qNeg qOne) ⟨3, 10, by decide⟩)
    ⟨109, 25, by decide⟩ = true := by decide
example : qEqB (routedDisc qOne (qNeg qOne) ⟨1, 10, by decide⟩)
    ⟨101, 25, by decide⟩ = true := by decide
example : qEqB (routedCharPoly qOne qOne qHalf QB0.qThreeHalves) qZero = true := by decide
example : qEqB (routedCharPoly qOne qOne qHalf qHalf) qZero = true := by decide
example : dimPi24 = 24 := by decide
example : dimPi24 = 6 * 4 := by decide
example : QB1.dimCarrier % 4 = 2 := by decide
example : dimPi24 % 4 = 0 := by decide

/-! ### The propagation exhaustion -/

example : propInf .EM = true := by decide
example : propInf .S = false := by decide
example : propInf .Jp = false := by decide
example : propInf .Jm = false := by decide
example : propInf .G = false := by decide
example : propInf .W = false := by decide
example : propInf .H = false := by decide
example : propInf .Dp = false := by decide
example : propInf .Dm = false := by decide
example : sectorPol .EM = 2 := by decide
example : sectorPol .S = 2 := by decide
example : sectorPol .W = 3 := by decide
example : sectorPol .H = 3 := by decide
example : emTransverseStates = 2 := by decide

/-! ### The sealed rung tower and the Ihara zeta values -/

example : cumOverflow 4 = 16 := by decide
example : cumOverflow 5 = 64 := by decide
example : cumOverflow 6 = 176 := by decide
example : qEqB (iharaTopPoly 3 qHalf) qZero = true := by decide
example : qEqB (zetaFinitePart) (qOfInt (-32)) = true := by decide
example : qEqB fStarSign (qNeg qOne) = true := by decide

/-! ### Concrete four-by-four witnesses -/

/-- The diagonal grading involution of the four-by-four algebra. -/
def wF : Mat4 := fun i j =>
  if i = j then (if i.val < 2 then gOne else gNeg gOne) else gZero

/-- A non-diagonal Hermitian matrix connecting the two blocks. -/
def wW : Mat4 := fun i j =>
  if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then gOne else gZero

/-- A real antisymmetric matrix, hence anti-Hermitian. -/
def wK : Mat4 := fun i j =>
  if i.val = 0 ∧ j.val = 2 then gOne
  else if i.val = 2 ∧ j.val = 0 then gNeg gOne else gZero

example : mEqB (mMul wF wF) I4 = true := by decide
example : hermB wW = true := by decide
example : mEqB (mAdd (mMul wF wW) (mMul wW wF)) (mZero 4) = true := by decide
example : mEqB wW (mZero 4) = false := by decide
example : mEqB (mMul (mAdd wF wW) (mAdd wF wW)) I4 = false := by decide
example : mEqB (conjMat wF wF) wF = true := by decide
example : hermB (conjMat wF wW) = true := by decide
example : gEqB (tr4 (conjMat wF wW)) (tr4 wW) = true := by decide
example : mEqB (dagger wK) (mNeg wK) = true := by decide
example : hermB (linVertex qOne wK wF) = true := by decide

end BO2

end Qubiticks
