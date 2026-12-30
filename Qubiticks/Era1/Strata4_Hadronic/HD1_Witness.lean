import Qubiticks.Era1.Strata4_Hadronic.HD1_Shell_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs

/-!
Era 1 • Strata 4 (Hadronic) — HD.1 — WITNESS.

Concrete checks for the hadronic shell draft: the lattice commutator and the
discrete Leibniz law on two integer sequences, the ADM lapse and the dressed
action field at one eighth and one quarter, the pair weight at its five
distinguished shares, all eight C3 adjoint moves of the colour octet, the two
circulant combinations, the Cartan trace, determinant and characteristic
polynomial, and the concrete twelve-boson Gram action on the photon, the neutral
vector and the eight gluons at the share triple four, two, one.
-/

set_option maxHeartbeats 8000000

namespace Qubiticks

namespace HD1

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.QB2

/-! ### Lattice sequences, the commutator and the Leibniz law -/

/-- A first integer sequence of rational three-vectors. -/
def wf : Nat → RatV3 := fun k => qOfInt ((k : Int) + 1)

/-- A second integer sequence of rational three-vectors. -/
def wg : Nat → RatV3 := fun k => qOfInt ((k : Int) * (k : Int) + 2)

example : qEqB (latCommXD wf 2) (qNeg (latShift wf 2)) = true := by decide
example : qEqB (latCommXT wf 2) (qNeg (latShift wf 2)) = true := by decide
example : qEqB (latCommXD wg 3) (qNeg (latShift wg 3)) = true := by decide
example : qEqB (latCommXT wg 3) (qNeg (latShift wg 3)) = true := by decide
example : qEqB (latDiff (latPointMul wf wg) 2)
    (qAdd (qMul (latDiff wf 2) (latShift wg 2)) (qMul (wf 2) (latDiff wg 2))) = true := by decide
example : qEqB (latPointMul wf wg 3) (qMul (wf 3) (wg 3)) = true := by decide

/-! ### ADM lapse, dressed action field and mass shell -/

example : qEqB (admLapseSq qOne qHalf) (QB1.omegaSq qEighth) = true := by decide
example : qEqB (admLapseSq qOne qHalf) qHalf = true := by decide
example : qEqB (admLapseSq qOne qOne) (QB1.omegaSq qQuarter) = true := by decide
example : qEqB (admLapseSq qOne qOne) qZero = true := by decide
example : qEqB (admShellRHS (admLapseSq qOne qHalf) qTwo qFour)
    (QB2.admEnergySq qEighth qTwo qFour) = true := by decide
example : qEqB (admShellRHS (QB1.omegaSq qEighth) qTwo (QB2.bornMinPSq qTwo))
    (qMul (QB1.omegaSq qEighth) (QB2.bornMinESq qTwo)) = true := by decide
example : qEqB (localHSq qEighth (qMul qTwo qTwo)) qTwo = true := by decide
example : qEqB (localHSq qQuarter (qMul qTwo qTwo)) qZero = true := by decide
example : qEqB (qMul (localHSq qEighth (qMul qTwo qTwo)) (qMul qQuarter qFour))
    (QB2.gLocal qEighth qTwo qFour) = true := by decide

/-! ### Conformal cone partition and pair-weight response -/

example : qEqB (wPair qZero) qZero = true := by decide
example : qEqB (wPair (⟨1, 16, by decide⟩ : RatV3)) (⟨3, 16, by decide⟩ : RatV3) = true := by decide
example : qEqB (wPair qEighth) qQuarter = true := by decide
example : qEqB (wPair (⟨3, 16, by decide⟩ : RatV3)) (⟨3, 16, by decide⟩ : RatV3) = true := by decide
example : qEqB (wPair qQuarter) qZero = true := by decide
example : qEqB (qAdd (coneCos qEighth) (coneSolidFrac qEighth)) qOne = true := by decide
example : qEqB (wPair (qSub qQuarter (⟨1, 16, by decide⟩ : RatV3)))
    (wPair (⟨1, 16, by decide⟩ : RatV3)) = true := by decide
example : qEqB (qSub qQuarter (wPair qEighth))
    qZero = true := by decide

/-! ### The eight C3 adjoint moves and the circulant combinations -/

example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 0)) (BO0.gm8 5) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 5)) (BO0.gm8 3) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 3)) (BO0.gm8 0) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 1)) (BO0.gm8 6) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 6)) (mNeg (BO0.gm8 4)) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (mNeg (BO0.gm8 4))) (BO0.gm8 1) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 2))
    (mAdd (mScale (gOfRat (qNeg qHalf)) (BO0.gm8 2))
      (mScale gHalf (BO0.gm8 7))) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 (BO0.gm8 7))
    (mSub (mScale (gOfRat (qNeg QB0.qThreeHalves)) (BO0.gm8 2))
      (mScale gHalf (BO0.gm8 7))) = true := by decide
example : mEqB sym3Col (LP2.circH qZero gOne) = true := by decide
example : mEqB skew3Col (LP2.circH qZero gI) = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 sym3Col) sym3Col = true := by decide
example : mEqB (BO0.ad3 LP2.permC3 skew3Col) skew3Col = true := by decide

/-! ### The Cartan matrix trace, determinant and characteristic polynomial -/

example : gEqB (mTr cartanC3Mat) (gNeg gOne) = true := by decide
example : gEqB (BO2.det2 cartanC3Mat) gOne = true := by decide
example : gEqB (BO2.det2 (mSub (mScale (gOfRat qTwo) I2) cartanC3Mat))
    (gOfRat (LP2.cycloPoly3 qTwo)) = true := by decide
example : gEqB (BO2.det2 (mSub (mScale (gOfRat qZero) I2) cartanC3Mat))
    (gOfRat (LP2.cycloPoly3 qZero)) = true := by decide
example : 2 + 3 + 3 = BO0.su3Dim := by decide

/-! ### Coupled vacuum, gauge action and the twelve-boson Gram matrix -/

example : gEqB (ewColVac 1) gOne = true := by decide
example : gEqB (ewColVac 2) gZero = true := by decide
example : gEqB (ewColVac 4) gZero = true := by decide
example : gEqB (inner5 ewColVac ewColVac) gOne = true := by decide
example : gEqB (gauge12Act qTwo qOne 0 1) (BO0.ewAct qTwo qOne 0 1) = true := by decide
example : gEqB (gauge12Act qTwo qOne 4 2) gZero = true := by decide
example : qEqB (gauge12Gram qFour qTwo qOne 0 2) (BO0.ewGram qFour qTwo qOne 0 2) = true := by decide
example : qEqB (gauge12Gram qFour qTwo qOne 4 4) qZero = true := by decide
example : qEqB (gauge12Gram qFour qTwo qOne 0 4) qZero = true := by decide
example : qEqB (gauge12Gram qFour qTwo qOne 7 1) qZero = true := by decide
example : 1 + BO0.su3Dim = 9 := by decide
example : 9 + 3 = 12 := by decide

example : (List.finRange 12).all
    (fun a => qEqB (matVec12 (gauge12Gram qFour qTwo qOne)
      (photon12 qTwo qOne) a) qZero) = true := by decide
example : (List.finRange 12).all
    (fun a => qEqB (matVec12 (gauge12Gram qFour qTwo qOne)
      (zBoson12 qTwo qOne) a)
      (qMul (BO0.mZSq qFour qTwo qOne) (zBoson12 qTwo qOne a))) = true := by decide
example : (List.finRange 8).all
    (fun k => (List.finRange 12).all
      (fun a => qEqB (matVec12 (gauge12Gram qFour qTwo qOne)
        (gluon12 k) a) qZero)) = true := by decide

end HD1

end Qubiticks
