import Qubiticks.Era1.Strata3_Leptonic.LP0_Radar_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.0 — WITNESS.

Concrete checks for the leptonic radar draft: the information budget and the
region masks, the radar lapse and shift reads at the explicit share triple, the
minimal windows, the cyclotomic powers and the four-point transform with its
Parseval energy, the three read classes and the polygon Betti numbers.  Nothing
here proves a tier statement; each check is a closed decision or reduction.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP0

open Qubiticks.QB0

/-! ### The information budget, hidden bits and region masks -/

example : infoBudget 5 1 = 4 := by decide
example : infoBudget 3 4 = 3 := by decide
example : infoBudget 10 0 = 0 := by decide
example : infoBudget 7 2 = 7 := by decide
example : hiddenBits 10 3 = 7 := by decide
example : hiddenBits 4 4 = 0 := by decide
example : singleVertexHidden 1 = 0 := by decide
example : singleVertexHidden 5 = 4 := by decide
example : chargeSteps = 2 := by decide
example : spinSteps 5 = 3 := by decide
example : spinSteps 2 = 0 := by decide
example : boundaryAlgExcess 3 = 6 := by decide
example : boundaryAlgExcess 1 = 0 := by decide
example : regionMaskDim false false = 9 := by decide
example : regionMaskDim true false = 10 := by decide
example : regionMaskDim false true = 17 := by decide
example : regionMaskDim true true = 18 := by decide
example : validRegionDim (regionMaskDim true false) := by
  unfold validRegionDim regionMaskDim
  decide
example : validRegionDim (regionMaskDim false true) := by
  unfold validRegionDim regionMaskDim
  decide

/-! ### The two-leg radar reads at (ell, om, s) = (3, 5, 1) -/

/-- The share three. -/
def wEll : RatV3 := ⟨3, 1, by decide⟩

/-- The share five. -/
def wOm : RatV3 := ⟨5, 1, by decide⟩

/-- The share one. -/
def wS : RatV3 := ⟨1, 1, by decide⟩

/-- The inverse of the minus leg, one quarter. -/
def wInvMinus : RatV3 := ⟨1, 4, by decide⟩

/-- The inverse of the plus leg, one sixth. -/
def wInvPlus : RatV3 := ⟨1, 6, by decide⟩

example : qEqB (radarLegPlus wEll wInvMinus) ⟨3, 4, by decide⟩ = true := by decide
example : qEqB (radarLegMinus wEll wInvPlus) qHalf = true := by decide
example : qEqB (radarRoundTrip wEll wInvMinus wInvPlus) ⟨5, 4, by decide⟩ = true := by
  decide
example : qEqB (radarLapseRead wEll wInvMinus wInvPlus) ⟨5, 8, by decide⟩ = true := by
  decide
example : qEqB (radarShiftRead wEll wInvMinus wInvPlus) ⟨1, 8, by decide⟩ = true := by
  decide
example : minRadarWindow 1 = 2 := by decide
example : minRadarWindow 2 = 4 := by decide
example : minRadarWindow 3 = 6 := by decide
example : minRadarWindow 4 = 8 := by decide

/-! ### The cyclotomic powers and the four-point transform -/

example : gEqB (zeta4Pow 0) gOne = true := by decide
example : gEqB (zeta4Pow 1) gI = true := by decide
example : gEqB (zeta4Pow 2) (gNeg gOne) = true := by decide
example : gEqB (zeta4Pow 3) (gNeg gI) = true := by decide
example : gEqB (zeta4Pow 4) gOne = true := by decide
example : gEqB (zeta4Pow 5) gI = true := by decide
example : gEqB (gAdd (gMul (zeta4Pow 1) (zeta4Pow 1)) gOne) gZero = true := by
  decide

/-- A concrete four-point Gaussian signal. -/
def wSig : Fin 4 → GaussianRat := fun t =>
  match t.val with
  | 0 => gOne
  | 1 => gI
  | 2 => gNeg gOne
  | _ => gAdd gOne gI

example : gEqB (idft4 (dft4 wSig) ⟨0, by decide⟩) (wSig ⟨0, by decide⟩) = true := by
  decide
example : gEqB (idft4 (dft4 wSig) ⟨1, by decide⟩) (wSig ⟨1, by decide⟩) = true := by
  decide
example : gEqB (idft4 (dft4 wSig) ⟨2, by decide⟩) (wSig ⟨2, by decide⟩) = true := by
  decide
example : gEqB (idft4 (dft4 wSig) ⟨3, by decide⟩) (wSig ⟨3, by decide⟩) = true := by
  decide
example : qEqB (energy4 wSig) (qMul qFour (energy4 (dft4 wSig))) = true := by
  decide

/-! ### The three read classes and the polygon floor -/

example : allReadClasses.length = 3 := by decide
example : ReadClass.endCharge ≠ ReadClass.intWinding := by decide
example : polyEint 2 = 2 := by decide
example : polyDirEdges 2 = 4 := by decide
example : polyBetti1 2 = 3 := by decide
example : polyBetti1 3 = 4 := by decide
example : polyBetti1 4 = 5 := by decide
example : polyBetti1 5 = 6 := by decide
example : polyBetti1 6 = 7 := by decide
example : BO2.inRung 2 .EM = true := by decide
example : BO2.inRung 2 .S = false := by decide
example : BO2.inRung 3 .Dm = false := by decide

end LP0

end Qubiticks
