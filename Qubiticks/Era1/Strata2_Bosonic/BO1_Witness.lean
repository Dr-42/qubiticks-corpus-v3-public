import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.1 — WITNESS.

Concrete exact checks for the vacuum tier: the overflow values beyond the third
rung, the admissible fraction and the dark overflow at small counts, the
admissible step, the five Platonic dark densities at the two recorded shares, the
two-fluid equipartition, the dimension ledger equalities, the sector ranks and
the supertrace on concrete even and odd matrices.  Nothing here proves a
statement of the tier; each check pins a definition to a number or a table entry
that a reader can verify by hand.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO1

open Qubiticks.QB0

/-! ### The overflow onset values -/

example : O 4 = 16 := by decide
example : O 6 = 112 := by decide
example : O 8 = 496 := by decide
example : O 10 = 2032 := by decide
example : O 12 = 8176 := by decide
example : O 4 = C_q := by decide

/-! ### The admissible fraction and the dark overflow at n = 0..4 -/

example : qEqB (fAdm 0 qHalf) qOne = true := by decide
example : qEqB (pDMinus 0 qHalf) qZero = true := by decide
example : qEqB (fAdm 1 qHalf) qOne = true := by decide
example : qEqB (pDMinus 1 qHalf) qZero = true := by decide
example : qEqB (fAdm 2 qHalf) qOne = true := by decide
example : qEqB (pDMinus 2 qHalf) qZero = true := by decide
example : qEqB (fAdm 3 qHalf) qOne = true := by decide
example : qEqB (pDMinus 3 qHalf) qZero = true := by decide
example : qEqB (fAdm 4 qHalf) ⟨15, 16, by decide⟩ = true := by decide
example : qEqB (pDMinus 4 qHalf) ⟨1, 16, by decide⟩ = true := by decide
example : qEqB (fAdm 4 qOne) qZero = true := by decide
example : qEqB (pDMinus 4 qOne) qOne = true := by decide
example : qEqB (fAdm 5 qHalf) ⟨13, 16, by decide⟩ = true := by decide

/-! ### The admissible step identity at n = 3 and n = 4 -/

example :
    qEqB (fAdm (3 + 1) qHalf)
      (qSub (fAdm 3 qHalf)
        (qMul (qOfInt (chooseNat 3 3))
          (qMul (QB2.qPow qHalf 4) (QB2.qPow (qSub qOne qHalf) (3 - 3))))) = true := by
  decide
example :
    qEqB (fAdm (4 + 1) qHalf)
      (qSub (fAdm 4 qHalf)
        (qMul (qOfInt (chooseNat 4 3))
          (qMul (QB2.qPow qHalf 4) (QB2.qPow (qSub qOne qHalf) (4 - 3))))) = true := by
  decide

/-! ### The five Platonic dark densities at p = 1 and p = 1/2 -/

example : qEqB (regDarkDensity 4 6 qOne) (qOfInt 448) = true := by decide
example : qEqB (regDarkDensity 8 6 qOne) (qOfInt 896) = true := by decide
example : qEqB (regDarkDensity 6 8 qOne) (qOfInt 2976) = true := by decide
example : qEqB (regDarkDensity 20 6 qOne) (qOfInt 2240) = true := by decide
example : qEqB (regDarkDensity 12 10 qOne) (qOfInt 24384) = true := by decide
example : qEqB (regDarkDensity 4 6 qHalf) (qOfInt 154) = true := by decide
example : qEqB (regDarkDensity 8 6 qHalf) (qOfInt 308) = true := by decide
example : qEqB (regDarkDensity 6 8 qHalf) ⟨15159, 8, by decide⟩ = true := by decide
example : qEqB (regDarkDensity 20 6 qHalf) (qOfInt 770) = true := by decide
example : qEqB (regDarkDensity 12 10 qHalf) (qOfInt 20193) = true := by decide
example : qEqB (regDarkDensity 4 6 qZero) qZero = true := by decide
example : qEqB (polyDarkDensity 1 qHalf) qOne = true := by decide
example : qEqB (polyDarkDensity 3 qHalf) (qOfInt 3) = true := by decide

/-! ### The two-fluid equipartition and the ambient pole -/

example : qEqB (rhoVac (qOfInt 2) (qOfInt 2)) (qOfInt 4) = true := by decide
example : qEqB (xDPlus (qOfInt 2) qQuarter) qHalf = true := by decide
example : qEqB (xDMinus (qOfInt 2) qQuarter) qHalf = true := by decide
example : qEqB (wVac (qOfInt 2) qQuarter) (qNeg qHalf) = true := by decide
example : qEqB (qMul (pVac (qOfInt 2) (qOfInt 2)) qQuarter) (wVac (qOfInt 2) qQuarter) = true := by
  decide
example : qEqB (wVac (qOfInt 2) qHalf) (qNeg qOne) = true := by decide
example : qEqB (wDPlus) (qNeg qOne) = true := by decide
example : qEqB (wDMinus) qZero = true := by decide
example : ¬ qLt wDPlus (qNeg qOne) := by decide
example : ¬ qEq wDPlus wDMinus := by decide
example : qEqB (thetaStar qZero qOne) qOne = true := by decide
example : qEqB (thetaStar qQuarter qOne) qZero = true := by decide
example : qEqB (thetaStar ⟨1, 8, by decide⟩ qOne) qHalf = true := by decide

/-! ### The dimension ledger equalities and the sector ranks -/

example : qEqB dimGN (qMul qTwo dimH) = true := by decide
example : qEqB dimArea (qMul qTwo dimL) = true := by decide
example : qEqB dimThetaStar (qAdd dimTheta (qMul qTwo dimH)) = true := by decide
example : qEqB dimStress (qSub dimTheta dimKappaSq) = true := by decide
example : qEqB dimStress (qMul (qNeg qFour) dimH) = true := by decide
example : qEqB dimE (qNeg dimH) = true := by decide
example : qEqB dimAction qZero = true := by decide
example : qEqB dimFfull qZero = true := by decide
example : qEqB dimCurv dimTheta = true := by decide
example : qEqB dimCurv (qAdd dimKappaSq dimStress) = true := by decide
example : suDim 3 = 8 := by decide
example : suDim 4 = 15 := by decide
example : maxSectorRank = 8 := by decide
example : suDim 3 = maxSectorRank := by decide

/-! ### The supertrace on concrete even and odd matrices -/

/-- A concrete even matrix: block diagonal with rational entries. -/
def evX : Mat4 := fun i j =>
  if i.val = 0 ∧ j.val = 1 then gOne
  else if i.val = 2 ∧ j.val = 3 then gOfRat qHalf
  else if i = j then gOne else gZero

/-- A second concrete even matrix: block diagonal with rational entries. -/
def evY : Mat4 := fun i j =>
  if i.val = 1 ∧ j.val = 0 then gOfRat qTwo
  else if i.val = 3 ∧ j.val = 2 then gNeg gOne
  else if i = j then gHalf else gZero

/-- A concrete odd matrix: block off-diagonal with rational entries. -/
def odX : Mat4 := fun i j =>
  if i.val = 0 ∧ j.val = 2 then gOne
  else if i.val = 1 ∧ j.val = 3 then gOfRat qHalf
  else gZero

/-- A second concrete odd matrix: block off-diagonal with rational entries. -/
def odY : Mat4 := fun i j =>
  if i.val = 2 ∧ j.val = 0 then gOfRat qTwo
  else if i.val = 3 ∧ j.val = 1 then gNeg gOne
  else gZero

def evenB (M : Mat4) : Bool :=
  (List.finRange 4).all (fun i => (List.finRange 4).all (fun j =>
    if ((i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2))
    then gEqB (M i j) gZero else true))

def oddB (M : Mat4) : Bool :=
  (List.finRange 4).all (fun i => (List.finRange 4).all (fun j =>
    if ((i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val))
    then gEqB (M i j) gZero else true))

example : evenB evX = true := by decide
example : evenB evY = true := by decide
example : oddB odX = true := by decide
example : oddB odY = true := by decide
example : gEqB (str4 I4) gZero = true := by decide
example : gEqB (str4 gradingMat4) (gOfRat qFour) = true := by decide
example : gEqB (str4 evX) (tr4 (mMul gradingMat4 evX)) = true := by decide
example : gEqB (str4 odX) (tr4 (mMul gradingMat4 odX)) = true := by decide
example : gEqB (str4 (mMul evX evY)) (str4 (mMul evY evX)) = true := by decide
example : gEqB (str4 (superComm4 false false evX evY)) gZero = true := by decide
example : gEqB (str4 (mMul evX odX)) gZero = true := by decide
example : gEqB (str4 (mMul odX evX)) gZero = true := by decide
example : gEqB (str4 (superComm4 false true evX odX)) gZero = true := by decide
example : gEqB (str4 (mMul odX odY)) (gNeg (str4 (mMul odY odX))) = true := by decide
example : gEqB (str4 (superComm4 true true odX odY)) gZero = true := by decide

end BO1

end Qubiticks
