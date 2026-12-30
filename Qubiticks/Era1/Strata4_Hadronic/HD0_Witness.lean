import Qubiticks.Era1.Strata4_Hadronic.HD0_Quark_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs

/-!
Era 1 • Strata 4 (Hadronic) — HD.0 — WITNESS.

Concrete checks for the hadronic opening draft: the four quark-leg rows, the
anomaly cancellation sum, the SU(3) tensor split, the five Platonic solids, the
local colour floor, the defect minimal polynomial at the exact surface root, the
composite baryon and meson charges, the rung-three charge-sector weights and
their sums, the pole read products and the neutron-proton threshold share.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace HD0

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.QB2

/-! ### The four quark-leg rows, reversal and the anomaly cancellation sum -/

example : allQuarkLegs.length = 4 := by decide

example : qEqB (qLegT3 .uL) qHalf = true := by decide
example : qEqB (qLegT3 .dL) (qNeg qHalf) = true := by decide
example : qEqB (qLegT3 .uBarR) (qNeg qHalf) = true := by decide
example : qEqB (qLegT3 .dBarR) qHalf = true := by decide

example : qEqB (qLegY .uL) QB1.qSixth = true := by decide
example : qEqB (qLegY .dL) QB1.qSixth = true := by decide
example : qEqB (qLegY .uBarR) (qNeg QB1.qSixth) = true := by decide
example : qEqB (qLegY .dBarR) (qNeg QB1.qSixth) = true := by decide

example : qEqB (qLegQ .uL) LP2.qTwoThirds = true := by decide
example : qEqB (qLegQ .dL) (qNeg qThird) = true := by decide
example : qEqB (qLegQ .uBarR) (qNeg LP2.qTwoThirds) = true := by decide
example : qEqB (qLegQ .dBarR) qThird = true := by decide

example : qLegIsLeft .uL = true ∧ qLegIsLeft .dL = true ∧
    qLegIsLeft .uBarR = false ∧ qLegIsLeft .dBarR = false := by decide

example : revQuarkLeg .uL = .uBarR ∧ revQuarkLeg .uBarR = .uL ∧
    revQuarkLeg .dL = .dBarR ∧ revQuarkLeg .dBarR = .dL := by decide

example : ∀ q : QuarkLeg, revQuarkLeg (revQuarkLeg q) = q := by
  intro q
  cases q <;> decide

example : ∀ q : QuarkLeg, qEq (qAdd (qLegT3 q) (qLegY q)) (qLegQ q) := by
  intro q
  cases q
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)

example : qEqB genChargeSum qZero = true := by decide

/-! ### Rung activation and the SU(3) tensor split -/

example : BO2.inRung 3 .S = true := by decide
example : BO2.inRung 3 .Dm = false := by decide
example : 3 * BO2.ifaceRank .S = QB1.nQuark := by decide
example : qEqB (qMul qThree QB2.deltaQ) QB2.deltaL = true := by decide
example : mesonRepDim = 1 + BO0.su3Dim := by decide
example : baryonRepDim = 1 + 10 + 16 := by decide
example : baryonSingletDim + baryonDecupletDim + baryonMixedDim = 27 := by decide
example : baryonMixedDim = C_q := by decide
example : baryonMixedDim = 2 * BO0.su3Dim := by decide

/-! ### The five Platonic solids, their degrees and the local colour floor -/

example : allPlatonic.length = 5 := by decide

example : platV .tetra = 4 ∧ platE .tetra = 6 ∧ platF .tetra = 4 ∧
    platDeg .tetra = 3 ∧ platFace .tetra = 3 := by decide
example : platV .cube = 8 ∧ platE .cube = 12 ∧ platF .cube = 6 ∧
    platDeg .cube = 3 ∧ platFace .cube = 4 := by decide
example : platV .octa = 6 ∧ platE .octa = 12 ∧ platF .octa = 8 ∧
    platDeg .octa = 4 ∧ platFace .octa = 3 := by decide
example : platV .dodeca = 20 ∧ platE .dodeca = 30 ∧ platF .dodeca = 12 ∧
    platDeg .dodeca = 3 ∧ platFace .dodeca = 5 := by decide
example : platV .icosa = 12 ∧ platE .icosa = 30 ∧ platF .icosa = 20 ∧
    platDeg .icosa = 5 ∧ platFace .icosa = 3 := by decide

example : ∀ P : Platonic, platEuler P = 2 := by
  intro P
  cases P <;> decide

example : ∀ P : Platonic, 2 * platE P = platV P * platDeg P := by
  intro P
  cases P <;> decide

example : ∀ P : Platonic, 2 * platE P = platF P * platFace P := by
  intro P
  cases P <;> decide

example : ∀ P : Platonic,
    qEq (qMul (qOfInt (platV P)) (platDefectFrac P)) qTwo := by
  intro P
  cases P <;> exact (qEqB_iff _ _).mp (by decide)

example : platFitsCap .tetra = true ∧ platFitsCap .cube = true ∧
    platFitsCap .octa = false ∧ platFitsCap .dodeca = true ∧
    platFitsCap .icosa = false := by decide

example : platV .tetra = 4 ∧ platE .tetra = QB1.E_int ∧
    platDeg .tetra = nColors := by decide
example : ∀ P : Platonic, platV .tetra ≤ platV P := by
  intro P
  cases P <;> decide

/-! ### The degree-sixteen defect field and its rational-root checks -/

example : defectFieldDeg = C_q := by decide
example : defectFieldDeg = 16 := by decide

example : qEqB (polyCubeDS qZero) qTwo = true := by decide
example : qEqB (polyIcosaDS qZero) qOne = true := by decide
example : qEqB (polyDodecaDS qZero) qOne = true := by decide

def s2EqB (x y : LP2.RatSqrt2) : Bool :=
  qEqB x.1 y.1 && qEqB x.2 y.2

def polyCubeOnS2 (x : LP2.RatSqrt2) : LP2.RatSqrt2 :=
  LP2.s2Add
    (LP2.s2Sub (LP2.s2Mul x x)
      (LP2.s2Mul (LP2.s2OfRat qFour) x))
    (LP2.s2OfRat qTwo)

/-- The exact quadratic-extension value at two minus the square root of two. -/
example : s2EqB (polyCubeOnS2 (qTwo, qNeg qOne)) LP2.s2Zero = true := by decide

/-! ### Composite baryon and meson charges -/

example : qEqB (baryonQ .u .u .u) qTwo = true := by decide
example : qEqB (baryonQ .u .u .d) qOne = true := by decide
example : qEqB (baryonQ .u .d .u) qOne = true := by decide
example : qEqB (baryonQ .u .d .d) qZero = true := by decide
example : qEqB (baryonQ .d .u .u) qOne = true := by decide
example : qEqB (baryonQ .d .u .d) qZero = true := by decide
example : qEqB (baryonQ .d .d .u) qZero = true := by decide
example : qEqB (baryonQ .d .d .d) (qNeg qOne) = true := by decide

example : qEqB (mesonQ .u .u) qZero = true := by decide
example : qEqB (mesonQ .u .d) qOne = true := by decide
example : qEqB (mesonQ .d .u) (qNeg qOne) = true := by decide
example : qEqB (mesonQ .d .d) qZero = true := by decide

example : qEqB qFourThirds (qOfInt 4) = false := by decide
example : qEqB (qMul qThree qFourThirds) (qOfInt 4) = true := by decide

/-! ### Rung-three charge-sector weights and their sums -/

example : chargeWeight 3 (-3) = 1 := by decide
example : chargeWeight 3 (-2) = 6 := by decide
example : chargeWeight 3 (-1) = 15 := by decide
example : chargeWeight 3 0 = 20 := by decide
example : chargeWeight 3 1 = 15 := by decide
example : chargeWeight 3 2 = 6 := by decide
example : chargeWeight 3 3 = 1 := by decide
example : chargeWeight 3 (-4) = 0 ∧ chargeWeight 3 4 = 0 := by decide

example : chargeWeightSum 0 = 1 := by decide
example : chargeWeightSum 1 = 4 := by decide
example : chargeWeightSum 2 = 16 := by decide
example : chargeWeightSum 3 = 64 := by decide
example : chargeWeightSum 4 = 256 := by decide

example : 3 * chargeWeight 3 0 = 4 * chargeWeight 3 1 := by decide
example : qEqB (qMul qFourThirds (qOfInt (chargeWeight 3 1))) (qOfInt (chargeWeight 3 0)) = true := by decide

/-! ### Entropy gap, pole reads and the neutron-proton threshold -/

example : poleN = 2 ^ 8 * 5 := by decide
example : poleP = 2 ^ 6 * 3 * 5 := by decide
example : poleN * chargeWeight 3 1 = poleP * chargeWeight 3 0 := by decide
example : 3 * poleN = 4 * poleP := by decide

example : nwgCount = 18 := by decide
example : nwgCount = 3 * QB1.E_int := by decide
example : 8 * nwgCount = QB1.nCrystal := by decide
example : qEqB npSufficientEps QB2.qEighth = true := by decide
example : qLtB npSufficientEps qTwoFifteenths = true := by decide

end HD0

end Qubiticks
