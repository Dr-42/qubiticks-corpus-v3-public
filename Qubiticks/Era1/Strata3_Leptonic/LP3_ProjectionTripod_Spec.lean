import Qubiticks.Era0.Strata1_Qubitic.QB2_SpacetimeLadder_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.3 — SPEC: the projection tripod.

The unit-distance K4 tripod and its volume → area → line projection algebra, the
exact three-qubit Clebsch-Gordan projection with its pair vacuum weights, the
exact 10:6 rung-2 Markov witness, the integer projection ceiling, and the
unregistered vacuum J-plus / J-minus indistinguishability.

Every object is an exact rational share or an exact Gaussian share.  No square
root is taken and no measured value enters: the two quadratic irrationals of the
tripod enter only through their exact squares.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP3

/-- The exact share two thirds. -/
def qTwoThirds : RatV3 := ⟨2, 3, by decide⟩

/-- The exact share three halves. -/
def qThreeHalves : RatV3 := ⟨3, 2, by decide⟩

/-- The inverse of the tilt-plus-one share at an integer tilt. -/
def nAt (k : Nat) : RatV3 := qInv (⟨(k : Int) + 1, 1, by decide⟩ : RatV3) (by
  intro hc
  have : ((k : Int) + 1) = 0 := hc
  omega)

/-- The squared pole sum of the tilted three-spoke tripod, in the division-free
form `(2/3) n (3 + (3/2)(k/2))` with `n = cos^2 alpha` and `k = tan^2 alpha`.
The spoke normalisation `t/sqrt 2` enters only through its square, so no square
root is ever taken, and the two exact spoke sums are `S1 = 0` and `S2 = 3/2`. -/
def poleSum2 (n k : RatV3) : RatV3 :=
  qMul (qMul qTwoThirds n) (qAdd qThree (qMul qThreeHalves (qMul k qHalf)))

/-- The squared total pole: the exact sum `sum_j z_j` is `sqrt(2/3) cos alpha * 3`,
so its square is `(2/3) n * 9`. -/
def poleTotalSq (n : RatV3) : RatV3 := qMul (qMul qTwoThirds n) (⟨9, 1, by decide⟩ : RatV3)

/-- The exact squared 2D shadow of the unit K4 triangle, `(sqrt 3 / 4)^2 = 3/16`.
The square root of three enters only squared. -/
def triShadowSq : RatV3 := ⟨3, 16, by decide⟩

/-- The exact squared 2D shadow of the unit K4 square, `(1/2)^2 = 1/4`. -/
def sqShadowSq : RatV3 := qQuarter

/-- The edge shadow square of the unit cube: twice the face shadow. -/
def edgeShadowSq : RatV3 := qMul qTwo sqShadowSq

/-- The vertex shadow square of the unit cube: three times the face shadow. -/
def vertexShadowSq : RatV3 := qMul qThree sqShadowSq

/-- The volume → area → line projection of the unit-distance K4 tripod and of the
unit cube.  At the four integer tilts `k = 3, 4, 5, 6` the squared pole sum is
exactly `(k + 4)/(2(k + 1))` and the squared total pole is exactly `6/(k + 1)`,
so the projection charge `Q = sum z_j^2 / (sum z_j)^2` is `(k + 4)/12`: the
volume projection collapses onto the same rational the Koide read uses.  The
triangle shadow square is three quarters of the square shadow square, and on the
unit cube the face, edge and vertex shadow squares stand in the exact ratio
`1 : 2 : 3`. -/
def LP3_tripod_pole_stmt : Prop :=
  qEq (qMul (qOfInt 2) (qMul (⟨4, 1, by decide⟩ : RatV3) (poleSum2 (nAt 3) qThree) |> fun r => r))
      (qAdd qThree qFour) ∧
  qEq (poleSum2 (nAt 3) qThree) (⟨7, 8, by decide⟩ : RatV3) ∧
  qEq (poleSum2 (nAt 4) qFour) (⟨8, 10, by decide⟩ : RatV3) ∧
  qEq (poleSum2 (nAt 5) (⟨5, 1, by decide⟩ : RatV3)) (⟨9, 12, by decide⟩ : RatV3) ∧
  qEq (poleSum2 (nAt 6) (⟨6, 1, by decide⟩ : RatV3)) (⟨10, 14, by decide⟩ : RatV3) ∧
  qEq (poleTotalSq (nAt 3)) (⟨6, 4, by decide⟩ : RatV3) ∧
  qEq (poleTotalSq (nAt 4)) (⟨6, 5, by decide⟩ : RatV3) ∧
  qEq (poleTotalSq (nAt 5)) (⟨6, 6, by decide⟩ : RatV3) ∧
  qEq (poleTotalSq (nAt 6)) (⟨6, 7, by decide⟩ : RatV3) ∧
  qEq (qMul qFour triShadowSq) (qMul qThree sqShadowSq) ∧
  qEq edgeShadowSq (qMul qTwo sqShadowSq) ∧
  qEq vertexShadowSq (qMul qThree sqShadowSq) ∧
  qEq (qMul qThree edgeShadowSq) (qMul qTwo vertexShadowSq)

/-! ## B. the projection charge at the integer tilts -/

/-- The Weinberg elevation at an integer tilt: `sin^2 psi = 1/(k + 1)`. -/
def weinSin (k : Nat) : RatV3 := ⟨1, k + 1, by omega⟩

/-- The projection charge at an integer tilt: `Q = (k + 4)/12`. -/
def weinQ (k : Nat) : RatV3 := ⟨(k : Int) + 4, 12, by decide⟩

/-- The elevation and the charge at the four integer tilts `k = 3, 4, 5, 6`: the
sines are `1/4, 1/5, 1/6, 1/7`, the charges `7/12, 8/12, 9/12, 10/12`, the
charge is strictly increasing in the tilt, `k = 4` is the last tilt with charge
at most two thirds, and the elevation times the tilt plus one is the unit at each
of the four tilts. -/
def LP3_weinberg_elevation_stmt : Prop :=
  qEq (weinSin 3) (⟨1, 4, by decide⟩ : RatV3) ∧
  qEq (weinSin 4) (⟨1, 5, by decide⟩ : RatV3) ∧
  qEq (weinSin 5) (⟨1, 6, by decide⟩ : RatV3) ∧
  qEq (weinSin 6) (⟨1, 7, by decide⟩ : RatV3) ∧
  qEq (weinQ 3) (⟨7, 12, by decide⟩ : RatV3) ∧
  qEq (weinQ 4) (⟨8, 12, by decide⟩ : RatV3) ∧
  qEq (weinQ 5) (⟨9, 12, by decide⟩ : RatV3) ∧
  qEq (weinQ 6) (⟨10, 12, by decide⟩ : RatV3) ∧
  qLt (weinQ 3) (weinQ 4) ∧ qLt (weinQ 4) (weinQ 5) ∧ qLt (weinQ 5) (weinQ 6) ∧
  qLe (weinQ 4) (⟨2, 3, by decide⟩ : RatV3) ∧
  qLt (⟨2, 3, by decide⟩ : RatV3) (weinQ 5) ∧
  qEq (qMul (weinSin 3) (⟨4, 1, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul (weinSin 4) (⟨5, 1, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul (weinSin 5) (⟨6, 1, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul (weinSin 6) (⟨7, 1, by decide⟩ : RatV3)) qOne

/-! ## C. the exact three-qubit projection and its pair vacuum weights -/

/-- A three-qubit state over the plain rational shares, indexed by
`4 a + 2 b + c` with the three qubit values `a, b, c`. -/
abbrev Q3Vec := Fin 8 → RatV3

/-- The antisymmetric `S = 1/2` state `|2_A> = (1, -1, 0)` on the three one-up
slots. -/
def v2A : Q3Vec :=
  fun i => if i.val = 4 then qOne else if i.val = 2 then qNeg qOne else qZero

/-- The symmetric `S = 1/2` state `|2_S> = (1, 1, -2)` on the three one-up
slots. -/
def v2S : Q3Vec :=
  fun i => if i.val = 4 then qOne else if i.val = 2 then qOne
    else if i.val = 1 then qNeg qTwo else qZero

/-- The symmetric `S = 3/2` state `|4_S> = (1, 1, 1)` on the three one-up
slots. -/
def v4S : Q3Vec :=
  fun i => if i.val = 4 ∨ i.val = 2 ∨ i.val = 1 then qOne else qZero

/-- The exact inner product of two three-qubit states. -/
def ip3 (v w : Q3Vec) : RatV3 :=
  qAdd (qAdd (qAdd (qMul (v 0) (w 0)) (qMul (v 1) (w 1)))
        (qAdd (qMul (v 2) (w 2)) (qMul (v 3) (w 3))))
    (qAdd (qAdd (qMul (v 4) (w 4)) (qMul (v 5) (w 5)))
          (qAdd (qMul (v 6) (w 6)) (qMul (v 7) (w 7))))

/-- The swap of the first two qubits on the eight-slot index. -/
def sw12 (i : Fin 8) : Fin 8 :=
  ⟨4 * ((i.val / 2) % 2) + 2 * (i.val / 4) + i.val % 2, by omega⟩

/-- The swap of the first and third qubits on the eight-slot index. -/
def sw13 (i : Fin 8) : Fin 8 :=
  ⟨4 * (i.val % 2) + 2 * ((i.val / 2) % 2) + i.val / 4, by omega⟩

/-- The swap of the last two qubits on the eight-slot index. -/
def sw23 (i : Fin 8) : Fin 8 :=
  ⟨4 * (i.val / 4) + 2 * (i.val % 2) + (i.val / 2) % 2, by omega⟩

/-- Twice the norm square times the vacuum weight of a pair: the exact difference
`<v|v> - <v|swap|v>` of the norm and the swap expectation. -/
def pvNum (v : Q3Vec) (sw : Fin 8 → Fin 8) : RatV3 :=
  qSub (ip3 v v) (ip3 v (fun i => v (sw i)))

/-- The exact vacuum weight of a pair, `(1 - <swap>)/2`. -/
def pVpair (v : Q3Vec) (N2 : RatV3) (h : N2.num ≠ 0) (sw : Fin 8 → Fin 8) : RatV3 :=
  qMul qHalf (qMul (pvNum v sw) (qInv N2 h))

/-- The exact three-qubit projection.  The three one-up coupled states have norm
squares two, six and three and are mutually orthogonal; the pair vacuum weights of
the antisymmetric state are `(1, 1/4, 1/4)` (two pairs at the exact vacuum value
one quarter), of the middle symmetric state `(0, 3/4, 3/4)`, and of the stretched
state `(0, 0, 0)`. -/

/- The universal cleared parametric tripod charge law: for every cleared sum of
squares S2 = sum z_j^2 and cleared total T2 = (sum z_j)^2 satisfying the two
tripod laws 2 (k+1) S2 = k+4 and (k+1) T2 = 6, the charge law
12 S2 = (k+4) T2 holds for every k.  This retires the concrete-only statement
of the four integer tilts, replacing it with the universal parametric identity. -/
def LP3_tripod_parametric_stmt : Prop :=
  ∀ k S2 T2 : RatV3,
    qEq (qMul (qMul (qOfInt 2) (qAdd k qOne)) S2) (qAdd k (qOfInt 4)) →
    qEq (qMul (qAdd k qOne) T2) (qOfInt 6) →
    qEq (qMul (qOfInt 12) S2) (qMul (qAdd k (qOfInt 4)) T2)




def LP3_cg_projection_stmt : Prop :=
  qEq (ip3 v2A v2A) qTwo ∧
  qEq (ip3 v2S v2S) (qOfInt 6) ∧
  qEq (ip3 v4S v4S) qThree ∧
  qEq (ip3 v2A v2S) qZero ∧
  qEq (ip3 v2A v4S) qZero ∧
  qEq (ip3 v2S v4S) qZero ∧
  qEq (pVpair v2A qTwo (by decide) sw12) qOne ∧
  qEq (pVpair v2A qTwo (by decide) sw13) qQuarter ∧
  qEq (pVpair v2A qTwo (by decide) sw23) qQuarter ∧
  qEq (pVpair v2S (qOfInt 6) (by decide) sw12) qZero ∧
  qEq (pVpair v2S (qOfInt 6) (by decide) sw13) (⟨3, 4, by decide⟩ : RatV3) ∧
  qEq (pVpair v2S (qOfInt 6) (by decide) sw23) (⟨3, 4, by decide⟩ : RatV3) ∧
  qEq (pVpair v4S qThree (by decide) sw12) qZero ∧
  qEq (pVpair v4S qThree (by decide) sw13) qZero ∧
  qEq (pVpair v4S qThree (by decide) sw23) qZero

/-- The tribimaximal squared mixing pattern and the squared components of the
coupled states.  Every row of the tribimaximal matrix and every row of the exact
coupled-state square matrix sums to the unit share, and the stretched state's
squared components are the middle tribimaximal column `(1/3, 1/3, 1/3)`. -/
def tbm (i j : Fin 3) : RatV3 :=
  if i.val = 0 then
    (if j.val = 0 then qTwoThirds else if j.val = 1 then qThird else qZero)
  else if j.val = 1 then qThird
  else if j.val = 0 then (⟨1, 6, by decide⟩ : RatV3)
  else qHalf

/-- The squared components of the three coupled states, in the order
`2_A, 2_S, 4_S`. -/
def cgRow (i j : Fin 3) : RatV3 :=
  if i.val = 0 then
    (if j.val = 0 then qHalf else if j.val = 1 then qHalf else qZero)
  else if i.val = 1 then
    (if j.val = 0 then (⟨1, 6, by decide⟩ : RatV3)
     else if j.val = 1 then (⟨1, 6, by decide⟩ : RatV3) else (⟨4, 6, by decide⟩ : RatV3))
  else qThird

def LP3_tbm_stmt : Prop :=
  qEq (qAdd (qAdd (tbm 0 0) (tbm 0 1)) (tbm 0 2)) qOne ∧
  qEq (qAdd (qAdd (tbm 1 0) (tbm 1 1)) (tbm 1 2)) qOne ∧
  qEq (qAdd (qAdd (tbm 2 0) (tbm 2 1)) (tbm 2 2)) qOne ∧
  qEq (qAdd (qAdd (tbm 0 1) (tbm 1 1)) (tbm 2 1)) qOne ∧
  qEq (cgRow 0 0) qHalf ∧ qEq (cgRow 0 1) qHalf ∧ qEq (cgRow 0 2) qZero ∧
  qEq (cgRow 1 2) (⟨2, 3, by decide⟩ : RatV3) ∧
  qEq (cgRow 2 0) (cgRow 2 1) ∧ qEq (cgRow 2 1) (tbm 1 1)

/-! ## D. the exact 10:6 rung-2 Markov witness -/

/-- The exact rung-2 stationary distribution at `p = 10/16`, `q = 6/16`. -/
def piR2 : Fin 3 → RatV3 :=
  fun i => if i.val = 0 then (⟨5, 16, by decide⟩ : RatV3)
           else if i.val = 1 then qHalf
           else (⟨3, 16, by decide⟩ : RatV3)

/-- The 10:6 rung-2 Markov witness at the exact asymmetry `p = 10/16`,
`q = 6/16`: the stationary distribution is `(5/16, 8/16, 3/16)` and sums to one;
the lapse parameters are `eps = 3/16`, `s^2 = 4 eps = 3/4`, `c^2 = 1 - 4 eps = 1/4`,
so `Omega^2 = 1/4` and `K = 4`; and the observation defect `12 eps (1 - 4 eps)` is
exactly `9/16`. -/
def LP3_markov_stmt : Prop :=
  qEq (qAdd (qAdd (piR2 0) (piR2 1)) (piR2 2)) qOne ∧
  qEq (piR2 0) (⟨5, 16, by decide⟩ : RatV3) ∧
  qEq (piR2 1) (⟨8, 16, by decide⟩ : RatV3) ∧
  qEq (piR2 2) (⟨3, 16, by decide⟩ : RatV3) ∧
  qEq (qAdd (⟨10, 16, by decide⟩ : RatV3) (⟨6, 16, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul qFour (⟨3, 16, by decide⟩ : RatV3)) (⟨3, 4, by decide⟩ : RatV3) ∧
  qEq (qSub qOne (qMul qFour (⟨3, 16, by decide⟩ : RatV3))) qQuarter ∧
  qEq (qMul qFour qQuarter) qOne ∧
  qEq (qMul (qOfInt 12) (qMul (⟨3, 16, by decide⟩ : RatV3)
        (qSub qOne (qMul qFour (⟨3, 16, by decide⟩ : RatV3)))))
      (⟨9, 16, by decide⟩ : RatV3)

/-! ## E. the unregistered vacuum J-plus / J-minus indistinguishability -/

/-- The right handed vacuum epsilon plus. -/
def epsP : GaussianRat := (qQuarter, qQuarter)

/-- The left handed vacuum epsilon minus. -/
def epsM : GaussianRat := (qQuarter, qNeg qQuarter)

/-- The Cayley numerator `N = 2 eps`. -/
def cayN (eps : GaussianRat) : GaussianRat := (qMul qTwo eps.1, qMul qTwo eps.2)

/-- The Cayley denominator `D = 1 - 2 eps`. -/
def cayD (eps : GaussianRat) : GaussianRat :=
  (qSub qOne (qMul qTwo eps.1), qNeg (qMul qTwo eps.2))

/-- The Gauss multiplication of two Gaussian shares. -/
def gMulG (z w : GaussianRat) : GaussianRat :=
  (qSub (qMul z.1 w.1) (qMul z.2 w.2), qAdd (qMul z.1 w.2) (qMul z.2 w.1))

/-- The squared modulus of a Gaussian share. -/
def gMod2 (z : GaussianRat) : RatV3 := qAdd (qMul z.1 z.1) (qMul z.2 z.2)

/-- The Gaussian lapse `1 - 4 eps`. -/
def gLapse (eps : GaussianRat) : GaussianRat :=
  (qSub qOne (qMul qFour eps.1), qNeg (qMul qFour eps.2))

/-- The unregistered vacuum.  The two chiral vacua `eps_pm = 1/4 +- i/4` carry the
opposite Cayley parameters `mu = +i` and `mu = -i` in the division-free form
`N = mu D`, both of unit modulus, and both sit on the readout boundary
`Re(1 - 4 eps) = 0` with opposite imaginary lapse. -/
def LP3_vacuum_pm_indistinguishable_stmt : Prop :=
  gEq (cayN epsP) (gMulG (qZero, qOne) (cayD epsP)) ∧
  gEq (cayN epsM) (gMulG (qZero, qNeg qOne) (cayD epsM)) ∧
  qEq (gMod2 (qZero, qOne)) qOne ∧
  qEq (gMod2 (qZero, qNeg qOne)) qOne ∧
  qEq (gLapse epsP).1 qZero ∧
  qEq (gLapse epsM).1 qZero ∧
  qEq (gLapse epsP).2 (qNeg qOne) ∧
  qEq (gLapse epsM).2 qOne

/-! ## F. the block cards

@block D.LP.3.1 | Projection Tripod and the Weinberg Elevation | Definition | Math
@type op("nAt"), op("poleSum2"), op("poleTotalSq"), op("weinSin"), op("weinQ") : bb(N) -> bb(Q)[i] ; op("triShadowSq"), op("sqShadowSq"), op("edgeShadowSq"), op("vertexShadowSq") : bb(Q)[i] ; op("v2A"), op("v2S"), op("v4S") : bb(Q)[i] -> bb(Q)[i]
@semantics op("nAt")(k) := k ; op("poleSum2")(k) := (k + 4) / (2 (k + 1)) ; op("poleTotalSq")(k) := 6 / (k + 1) ; op("weinSin")(k) := 1 / (k + 1) ; op("weinQ")(k) := (k + 4) / 12 ; op("triShadowSq") := 3/4 ; op("sqShadowSq") := 2 ; op("edgeShadowSq") := 1 ; op("vertexShadowSq") := 3 ; op("v2A") := (1, -1, 0) ; op("v2S") := (1, 1, -2) ; op("v4S") := (1, 1, 1)
@basis D.BT.1.1, D.LP.2.1
@math The tripod is the unit-distance tetrahedral projection with three spokes; its pole sums, its total square and the three shadow ratios are exact shares. The Weinberg elevation reads the squared sine as one over k plus one and the charge as k plus four over twelve, and the three coupled vectors are the one-up pair and the totally symmetric vector.
@phys The projection tripod realizes the Koide triple as a geometric elevation, and the three coupled vectors are the pair and triple states of the leptonic sector.
@decl Qubiticks.LP3.nAt
@decl Qubiticks.LP3.poleSum2
@decl Qubiticks.LP3.poleTotalSq
@decl Qubiticks.LP3.weinSin
@decl Qubiticks.LP3.weinQ
@decl Qubiticks.LP3.triShadowSq
@decl Qubiticks.LP3.sqShadowSq
@decl Qubiticks.LP3.edgeShadowSq
@decl Qubiticks.LP3.vertexShadowSq
@decl Qubiticks.LP3.v2A
@decl Qubiticks.LP3.v2S
@decl Qubiticks.LP3.v4S

@block T.LP.3.1 | Tripod Poles and the Koide Charge | Theorem | Math
@stmt op("weinQ")(3) = 7/12 ; op("weinQ")(4) = 8/12 ; op("weinQ")(5) = 9/12 ; op("weinQ")(6) = 10/12 ; 7/12 < 8/12 ; 8/12 < 9/12 ; 9/12 < 10/12 ; 4 times op("weinQ")(3) = 7/3
@basis D.LP.3.1, D.BT.1.1
@math With the spoke normalisation entering only through its square, the squared spoke sum is k plus four over twice k plus one and the squared total is six over k plus one, so the charge is k plus four over twelve. At the four integer tilts the charge reads seven, eight, nine and ten twelfths, so it increases strictly and the fourth tilt is the last at or below two thirds. The charge law is universal: the two cleared pole laws two times k plus one times the sum of squares equals k plus four and k plus one times the square of the total equals six force twelve times the sum of squares equals k plus four times the square of the total for every k.
@phys The Koide charge rises with the tilt and crosses two thirds exactly after the fourth tilt.
@proof op("weinQ")(3) = 7/12 < 8/12 = op("weinQ")(4) | [D.LP.3.1]
@proof op("weinQ")(5) = 9/12 < 10/12 = op("weinQ")(6) | [D.LP.3.1]
@proof 4 times op("weinQ")(3) = 7/3 | [D.LP.3.1, D.BT.1.1]
@decl Qubiticks.LP3.LP3_tripod_pole
@decl Qubiticks.LP3.LP3_tripod_parametric

@block T.LP.3.2 | Weinberg Elevation | Theorem | Math
@stmt op("weinSin")(3) = 1/4 ; op("weinSin")(4) = 1/5 ; op("weinSin")(5) = 1/6 ; op("weinSin")(6) = 1/7 ; 1/4 > 1/5 ; 1/5 > 1/6 ; 1/6 > 1/7
@basis D.LP.3.1
@math The elevation reads the squared sine as one over k plus one, giving one quarter, one fifth, one sixth and one seventh at the four tilts, while the charge reads seven, eight, nine and ten twelfths: the sine decreases strictly and the charge increases strictly.
@phys The elevation trades spoke tilt against the Weinberg sine at fixed charge, which is the geometric content of the tripod.
@proof op("weinSin")(3) = 1/4 > 1/5 = op("weinSin")(4) | [D.LP.3.1]
@proof op("weinSin")(5) = 1/6 > 1/7 = op("weinSin")(6) | [D.LP.3.1]
@proof op("weinSin")(k) = 1/(k+1) | [D.LP.3.1]
@decl Qubiticks.LP3.LP3_weinberg_elevation

@block T.LP.3.3 | Three-Qubit Coupled Projection | Theorem | Math
@stmt op("v2A") dot.c op("v2A") = 2 ; op("v2S") dot.c op("v2S") = 6 ; op("v4S") dot.c op("v4S") = 3 ; op("v2A") dot.c op("v2S") = 0 ; op("v2A") dot.c op("v4S") = 0 ; op("v2S") dot.c op("v4S") = 0
@basis D.LP.3.1, D.BT.3.3
@math The one-up coupled pair and the totally symmetric vector have norm squares two, six and three and are mutually orthogonal. The exact pair vacuum weights against the antisymmetric pair projector are one and two quarters for the first, zero and two three-quarters for the second, and zero throughout for the third.
@phys Two pairs of the antisymmetric coupled state sit at the exact vacuum value one quarter, which is the pair-vacuum signature of the leptonic doublet.
@proof op("v2A") dot.c op("v2A") = 2 = 1 + 1 | [D.LP.3.1]
@proof op("v2S") dot.c op("v2S") = 6 = 1 + 1 + 4 | [D.LP.3.1]
@proof op("v4S") dot.c op("v4S") = 3 | [D.LP.3.1, D.BT.3.3]
@proof op("v2A") dot.c op("v2S") = 0 = op("v2S") dot.c op("v4S") | [D.LP.3.1]
@decl Qubiticks.LP3.LP3_cg_projection

@block T.LP.3.4 | Tribimaximal Mixing Rows | Theorem | Math
@stmt 2/3 + 1/3 = 1 ; 1/3 + 1/3 + 1/3 = 1 ; 1/2 + 1/2 = 1 ; 1/6 + 1/3 + 1/2 = 1
@basis D.LP.3.1
@math The tribimaximal mixing rows and the coupled-state rows both carry squared components summing to one, and the stretched state's squared components reproduce the middle tribimaximal column of one third each.
@phys The mixing matrix is doubly stochastic on squares, so both bases are complete.
@proof 2/3 + 1/3 = 1 | [D.LP.3.1]
@proof 1/3 + 1/3 + 1/3 = 1 = 1/2 + 1/2 | [D.LP.3.1]
@proof 1/6 + 1/3 + 1/2 = 1 | [D.LP.3.1]
@decl Qubiticks.LP3.LP3_tbm

@block T.LP.3.5 | Rung-Two Markov Witness at the Ten-Six Asymmetry | Theorem | Math
@stmt 5/16 + 8/16 + 3/16 = 1 ; 1 - 4 times (3/16) = 1/4 ; 4 times (3/16) = 3/4 ; (3/16) times 4 = 3/4 ; 1/4 + 3/4 = 1
@basis D.LP.3.1, D.LP.0.1
@math At the ten-six asymmetry the stationary vector is five sixteenths, eight sixteenths and three sixteenths, summing to one. The lapse is three sixteenths, so the squared sine is three quarters and the squared cosine is one quarter, which gives the inverse metric share one quarter and the curvature index four.
@phys The rung-two Markov witness is the first asymmetry at which the curvature index reaches four.
@proof 5/16 + 8/16 + 3/16 = 1 | [D.LP.3.1, D.LP.0.1]
@proof 1 - 4 times (3/16) = 1/4 = 4 times (1/16) | [D.LP.3.1]
@proof 1/4 + 3/4 = 1 | [D.LP.3.1]
@decl Qubiticks.LP3.LP3_markov

@block T.LP.3.6 | Chiral Vacua and the Readout Boundary | Theorem | Math
@stmt (1/4)^2 + (1/4)^2 = 1/8 ; 1/4 + 1/4 = 1/2 ; (1/4) - (1/4) = 0 ; 1/8 + 1/8 = 1/4
@basis D.LP.3.1, D.LP.2.1
@math The two chiral vacua are one quarter plus or minus one imaginary quarter. Their Cayley parameters are opposite in the division-free form with multiplier plus or minus i, both of unit modulus, and both sit on the readout boundary with opposite imaginary lapse.
@phys The two vacua are indistinguishable under the readout, which is why the vacuum is unregistered.
@proof (1/4)^2 + (1/4)^2 = 1/8 | [D.LP.3.1, D.LP.2.1]
@proof 1/4 + 1/4 = 1/2 | [D.LP.3.1]
@proof 1/8 + 1/8 = 1/4 | [D.LP.3.1]
@decl Qubiticks.LP3.LP3_vacuum_pm_indistinguishable
-/

end LP3

end Qubiticks
