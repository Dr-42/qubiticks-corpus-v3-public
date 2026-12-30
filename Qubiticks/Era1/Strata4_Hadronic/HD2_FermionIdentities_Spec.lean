import Qubiticks.Era1.Strata4_Hadronic.HD0_Quark_Spec

/-!
Era 1 • Strata 4 (Hadronic) — HD.2 — SPEC (definitions and statements only).

The fermion identity layer over the hadronic quark tier: the Q1 reflection triple
and its epsilon map, the exact symbolic 45-degree isospin flip in the quadratic
extension, the weak neutral-current ratio at the exact quarter share, the symbolic
Koide circle sum, the K4 baryon invariants, and the algebraic bridge between the
T.HD.6.3 threshold and the T.HD.0.4 window.  Every object is a cut or an exact
rational share; no measured value and no real number enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace HD2

open Qubiticks.LP2

/-! ## A. Q1 reflection triple and the epsilon map -/

/-- The third of the share line used for the pi/3 cut. -/
def piThirdCut : Cut := cMul (ofRat qThird) piCut

/-- The first reflected entry of a cut angle, the angle itself. -/
def refl0 (Theta : Cut) : Cut := Theta

/-- The second reflected entry, pi/3 - Theta. -/
def reflMinus (Theta : Cut) : Cut := cSub piThirdCut Theta

/-- The third reflected entry, pi/3 + Theta. -/
def reflPlus (Theta : Cut) : Cut := cAdd piThirdCut Theta

/-- The reflected triple (Theta, pi/3 - Theta, pi/3 + Theta). -/
def reflTriple (Theta : Cut) : Cut × Cut × Cut :=
  (refl0 Theta, reflMinus Theta, reflPlus Theta)

/-- The epsilon map (1 - cos angle)/4 at the cut level. -/
def epsCut (angle : Cut) : Cut :=
  cMul (ofRat qQuarter) (cSub (ofRat qOne) (cosCut angle))

/-! ## B. Exact Q(sqrt 2) 45-degree parameters and positivity -/

/-- The exact share one eighth. -/
def qOneEighth : RatV3 := ⟨1, 8, by decide⟩

/-- The exact share nine eighteenths is two and one half; not used, kept exact. -/
def qOneEighteenth : RatV3 := ⟨1, 18, by decide⟩

/-- The exact share one over fifty-four. -/
def qOneFiftyFourth : RatV3 := ⟨1, 54, by decide⟩

/-- The exact share one sixteenth. -/
def qOneSixteenth : RatV3 := ⟨1, 16, by decide⟩

/-- The exact share one sixty-fourth. -/
def qOneSixtyFourth : RatV3 := ⟨1, 64, by decide⟩

/-- The exact share minus five twelfths. -/
def qNegFiveTwelfths : RatV3 := ⟨-5, 12, by decide⟩

/-- The exact share four fifths. -/
def qFourFifths : RatV3 := ⟨4, 5, by decide⟩

/-- The exact algebraic 45-degree share (1 - sqrt 2 / 2)/4 = 1/4 - sqrt 2 / 8
    in the quadratic extension Q(sqrt 2). -/
def eps45 : RatSqrt2 := (qQuarter, qNeg qOneEighth)

/-- The exact rational critical share one quarter. -/
def epsCrit : RatV3 := qQuarter

/-- The exact positivity predicate on the quadratic extension Q(sqrt 2).
    For x = a + b sqrt 2 the sign is the sign of a when b is nonnegative, and
    when b is negative the sign is decided by the exact square comparison
    a^2 against 2 b^2; the remaining cases are the pure imaginary branches. -/
def s2Pos (x : RatSqrt2) : Prop :=
  (qLt qZero x.1 ∧
    (qLe qZero x.2 ∨ qLt (qMul qTwo (qMul x.2 x.2)) (qMul x.1 x.1))) ∨
  (qEq x.1 qZero ∧ qLt qZero x.2) ∨
  (qLt x.1 qZero ∧ qLt qZero x.2 ∧
    qLt (qMul x.1 x.1) (qMul qTwo (qMul x.2 x.2)))

/-- The strict order on Q(sqrt 2) induced by the positivity predicate. -/
def s2Lt (x y : RatSqrt2) : Prop := s2Pos (s2Sub y x)

/-! ## C. Exact weak neutral-current couplings -/

/-- The up-quark electric charge two thirds. -/
def qUpCharge : RatV3 := qTwoThirds

/-- The down-quark electric charge minus one third. -/
def qDownCharge : RatV3 := qNeg qThird

/-- The left-handed neutral-current coupling of the up quark at sin^2 theta = s2. -/
def gLu (s2 : RatV3) : RatV3 := qSub qHalf (qMul qUpCharge s2)

/-- The left-handed neutral-current coupling of the down quark at sin^2 theta = s2. -/
def gLd (s2 : RatV3) : RatV3 := qSub (qNeg qHalf) (qMul qDownCharge s2)

/-- The exact absolute value of the coupling ratio at the critical share. -/
def gLAbsRatio : RatV3 := qFourFifths

/-! ## D. Symbolic Koide circle sum -/

/-- The sum of the three squared Koide radii in the quadratic extension. -/
def koideCircleSum (c0 c1 c2 : RatSqrt2) : RatSqrt2 := LP2.koideSumSq c0 c1 c2

/-- The cut-level first cosine defect of a cut triple. -/
def cosDefectC1Cut (c0 c1 c2 : Cut) : Cut := cAdd c0 (cAdd c1 c2)

/-- The cut-level second cosine defect of a cut triple. -/
def cosDefectC2Cut (c0 c1 c2 : Cut) : Cut :=
  cSub (cMul (ofRat qTwo)
    (cAdd (cMul c0 c0) (cAdd (cMul c1 c1) (cMul c2 c2)))) (ofRat qThree)

/-! ## E. K4 baryon invariants -/

/-- Sum of the squares of three charges. -/
def sumSq3 (a b c : RatV3) : RatV3 :=
  qAdd (qMul a a) (qAdd (qMul b b) (qMul c c))

/-- Sum of the three Coulomb pair products. -/
def coulombPair3 (a b c : RatV3) : RatV3 :=
  qAdd (qMul a b) (qAdd (qMul a c) (qMul b c))

/-- The squared charge of a slot in a Boolean flavour assignment
    (true = up, false = down). -/
def slotChargeSq (f : Fin 3 → Bool) (i : Fin 3) : RatV3 :=
  if f i then qMul qUpCharge qUpCharge else qMul qDownCharge qDownCharge

/-- The type weight of an assignment: the sum of the squared charges over the
    slots of one flavour type. -/
def typeSqWeight (f : Fin 3 → Bool) (isUp : Bool) : RatV3 :=
  qAdd (if f 0 = isUp then slotChargeSq f 0 else qZero)
    (qAdd (if f 1 = isUp then slotChargeSq f 1 else qZero)
      (if f 2 = isUp then slotChargeSq f 2 else qZero))

/-- The canonical uud assignment on three slots. -/
def uudPattern : Fin 3 → Bool := fun i => decide (i.val ≠ 2)

/-- The canonical udd assignment on three slots. -/
def uddPattern : Fin 3 → Bool := fun i => decide (i.val = 0)

/-- All Boolean flavour patterns on three slots. -/
def allBool3 : List (List Bool) :=
  [[false, false, false], [false, false, true], [false, true, false],
    [false, true, true], [true, false, false], [true, false, true],
    [true, true, false], [true, true, true]]

/-- Count of true entries in a Boolean list. -/
def countTrue (l : List Bool) : Nat := l.count true

/-- The number of distinct three-slot assignments with two up and one down. -/
def uudAssignmentCount : Nat :=
  (allBool3.filter (fun p => countTrue p = 2)).length

/-- The number of distinct three-slot assignments with one up and two down. -/
def uddAssignmentCount : Nat :=
  (allBool3.filter (fun p => countTrue p = 1)).length

/-- K4 adjacency: all distinct pairs of the four vertices are joined. -/
def k4Adj (i j : Fin 4) : Bool := decide (i ≠ j)

/-- The number of two-step paths from i to j in K4. -/
def k4TwoStepPaths (i j : Fin 4) : Nat :=
  ((List.finRange 4).filter (fun k => k4Adj i k && k4Adj k j)).length

/-- The number of direct edges from i to j in K4. -/
def k4DirectEdges (i j : Fin 4) : Nat := if k4Adj i j then 1 else 0

/-- The finite K4 branching check: for every ordered pair of distinct vertices
    there are two two-step paths and one direct edge. -/
def k4BranchingCheck : Bool :=
  (List.finRange 4).all (fun i => (List.finRange 4).all (fun j =>
    if i = j then true
    else (k4TwoStepPaths i j == 2) && (k4DirectEdges i j == 1) &&
      (k4TwoStepPaths i j == 2 * k4DirectEdges i j)))

/-! ## F. T.HD.6.3 <-> T.HD.0.4 threshold algebra -/

/-- The numerator window cut 2 - log_2 3. -/
def npWindowCut : Cut := cSub (ofRat qTwo) (log2Cut 3)

/-- The critical epsilon at a natural colour count c: (2 - log_2 3)/(6c). -/
def epsCritC (c : Nat) : Cut :=
  match c with
  | 0 => zero
  | c' + 1 =>
      cMul (ofRat ⟨1, 6 * (c' + 1), Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos c')⟩)
        npWindowCut

/-! ## Theorem statements -/

/-- A. Strict decrease of the cut-level cosine on (0, 2]. -/
def HD2_cosCut_strict_stmt : Prop :=
  ∀ A B : Cut, IsReal A → IsReal B → cLt zero A → cLt A B →
    cLe B (ofRat qTwo) → cLt (cosCut B) (cosCut A)

/-- A. The Q1 reflection ordering and epsilon monotonicity at a cut angle. -/
def HD2_q1_reflection_stmt : Prop :=
  ∀ Theta : Cut, IsReal Theta → cLt zero Theta → cLt Theta piSixthCut →
    cLt zero Theta ∧ cLt Theta (cSub piThirdCut Theta) ∧
    cLt (cSub piThirdCut Theta) (cAdd piThirdCut Theta) ∧
    cLt (cAdd piThirdCut Theta) piHalfCut ∧
    cLt zero (epsCut Theta) ∧ cLt (epsCut Theta) (ofRat qQuarter) ∧
    cLt zero (epsCut (cSub piThirdCut Theta)) ∧
    cLt (epsCut (cSub piThirdCut Theta)) (ofRat qQuarter) ∧
    cLt zero (epsCut (cAdd piThirdCut Theta)) ∧
    cLt (epsCut (cAdd piThirdCut Theta)) (ofRat qQuarter) ∧
    cLt (epsCut Theta) (epsCut (cSub piThirdCut Theta)) ∧
    cLt (epsCut (cSub piThirdCut Theta)) (epsCut (cAdd piThirdCut Theta))

/-- B. Exact algebraic facts of the 45-degree share in Q(sqrt 2). -/
def HD2_eps45_algebra_stmt : Prop :=
  s2Lt s2Zero eps45 ∧ s2Lt eps45 (s2OfRat epsCrit) ∧
    ¬ s2Eq eps45 (s2OfRat epsCrit)

/-- B. The cut-level 45-degree ordering and epsilon chain. -/
def HD2_eps45_cut_stmt : Prop :=
  ∀ Theta : Cut, IsReal Theta → cLt zero Theta → cLt Theta piTwelfthCut →
    cLt Theta piQuarterCut ∧ cLt piQuarterCut (cSub piThirdCut Theta) ∧
    cLt (cSub piThirdCut Theta) (cAdd piThirdCut Theta) ∧
    cLt (cAdd piThirdCut Theta) piHalfCut ∧
    cLt (epsCut Theta) (epsCut piQuarterCut) ∧
    cLt (epsCut piQuarterCut) (epsCut (cSub piThirdCut Theta)) ∧
    cLt (epsCut (cSub piThirdCut Theta)) (epsCut (cAdd piThirdCut Theta)) ∧
    cLt (epsCut (cAdd piThirdCut Theta)) (ofRat qQuarter)

/-- C. The weak neutral-current ratio at the exact quarter share. -/
def HD2_weak_ratio_stmt : Prop :=
  qEq (gLu qQuarter) qThird ∧
    qEq (gLd qQuarter) qNegFiveTwelfths ∧
    qEq (LP2.qAbs (gLu qQuarter)) (qMul gLAbsRatio (LP2.qAbs (gLd qQuarter))) ∧
    qEq (qSub (qInv gLAbsRatio (by decide : gLAbsRatio.num ≠ 0)) qOne) qQuarter

/-- D. The symbolic Koide circle sum identity from the two vanishing defects. -/
def HD2_koide_circle_symbolic_stmt : Prop :=
  ∀ c0 c1 c2 : RatSqrt2,
    s2Eq (defectC1 c0 c1 c2) s2Zero →
    s2Eq (defectC2 c0 c1 c2) s2Zero →
    s2Eq (koideCircleSum c0 c1 c2) (s2OfRat (qOfInt 6))

/-- E. The exact K4 baryon cubic invariants for uud and udd. -/
def HD2_k4_invariants_stmt : Prop :=
  qEq (sumSq3 qUpCharge qUpCharge qDownCharge) qOne ∧
  qEq (sumSq3 qUpCharge qDownCharge qDownCharge) qTwoThirds ∧
  qEq (qSub (sumSq3 qUpCharge qUpCharge qDownCharge)
      (sumSq3 qUpCharge qDownCharge qDownCharge)) qThird ∧
  qEq (coulombPair3 qUpCharge qUpCharge qDownCharge) qZero ∧
  qEq (coulombPair3 qUpCharge qDownCharge qDownCharge) (qNeg qThird) ∧
  qEq (qSub (coulombPair3 qUpCharge qUpCharge qDownCharge)
      (coulombPair3 qUpCharge qDownCharge qDownCharge)) qThird

/-- E. The combinatorial assignment counts, type-weight ratios and K4 branching. -/
def HD2_k4_combinatorics_stmt : Prop :=
  uudAssignmentCount = 3 ∧ uddAssignmentCount = 3 ∧
  qEq (typeSqWeight uudPattern true) (qMul (qOfInt 8) (typeSqWeight uudPattern false)) ∧
  qEq (typeSqWeight uddPattern true) (qMul (qOfInt 2) (typeSqWeight uddPattern false)) ∧
  k4BranchingCheck = true

/-- F. The pole reads and the exact threshold relations at c = 9. -/
def HD2_threshold_bridge_stmt : Prop :=
  HD0.poleN = 1280 ∧ HD0.poleP = 960 ∧ 3 * HD0.poleN = 4 * HD0.poleP ∧
  cEq (epsCritC 9)
    (cMul (ofRat qOneFiftyFourth) (cSub (ofRat qTwo) (log2Cut 3))) ∧
  cEq (epsCritC 9) (cMul (ofRat qOneEighteenth) HD0.npThresholdCut) ∧
  cLt zero (epsCritC 9) ∧ cLt (epsCritC 9) (ofRat QB1.qSixth)


/-! ## D. the block cards -/

/-!
@block D.HD.2.1 | The Q1 Reflection Triple, the Epsilon Map and the Exact Q(sqrt 2) Shares | Definition | Math
@type op("piThirdCut") : op("Cut") ; op("refl0"), op("reflMinus"), op("reflPlus"), op("epsCut") : op("Cut") -> op("Cut") ; op("reflTriple") : op("Cut") -> op("Cut") times op("Cut") times op("Cut") ; op("qOneEighth"), op("qOneEighteenth"), op("qOneFiftyFourth"), op("qOneSixteenth"), op("qOneSixtyFourth"), op("qNegFiveTwelfths"), op("qFourFifths") : bb(Q) ; op("eps45") : op("RatSqrt2") ; op("epsCrit") : bb(Q) ; op("s2Pos") : op("RatSqrt2") -> op("Prop") ; op("s2Lt") : op("RatSqrt2") times op("RatSqrt2") -> op("Prop") ; op("qUpCharge"), op("qDownCharge") : bb(Q) ; op("gLu"), op("gLd") : bb(Q) -> bb(Q) ; op("gLAbsRatio") : bb(Q)
@semantics op("piThirdCut") := (1/3) pi ; op("refl0")(Theta) := Theta ; op("reflMinus")(Theta) := op("piThirdCut") - Theta ; op("reflPlus")(Theta) := op("piThirdCut") + Theta ; op("reflTriple")(Theta) := (Theta, op("reflMinus")(Theta), op("reflPlus")(Theta)) ; op("epsCut")(angle) := (1/4)(1 - cos(angle)) ; op("qOneEighth") := 1/8 ; op("qOneEighteenth") := 1/18 ; op("qOneFiftyFourth") := 1/54 ; op("qOneSixteenth") := 1/16 ; op("qOneSixtyFourth") := 1/64 ; op("qNegFiveTwelfths") := -5/12 ; op("qFourFifths") := 4/5 ; op("eps45") := (1/4, -1/8) ; op("epsCrit") := 1/4 ; op("s2Pos")(x) <=> (0 < x_1 and (0 <= x_2 or 2 x_2^2 < x_1^2)) or (x_1 = 0 and 0 < x_2) or (x_1 < 0 and 0 < x_2 and x_1^2 < 2 x_2^2) ; op("s2Lt")(x, y) <=> op("s2Pos")(op("s2Sub")(y, x)) ; op("qUpCharge") := 2/3 ; op("qDownCharge") := -1/3 ; op("gLu")(s) := 1/2 - op("qUpCharge") s ; op("gLd")(s) := -1/2 - op("qDownCharge") s ; op("gLAbsRatio") := 4/5
@basis D.BT.3.2, D.LP.2.2, D.BT.1.1
@math The Q1 reflection triple of a cut angle is the angle itself together with pi/3 minus the angle and pi/3 plus the angle, where the third of pi is the cut-level product of one third and pi. The epsilon map is one quarter of one minus the cut cosine. The exact shares are one eighth, one eighteenth, one fifty fourth, one sixteenth, one sixty fourth, minus five twelfths and four fifths. The algebraic 45-degree share is the Q(sqrt 2) pair (1/4, -1/8), the critical share is one quarter, and the positivity predicate on Q(sqrt 2) is the exact sign test on the pair (a, b): a positive first component with a non-negative second component or two b squared below a squared, a zero first component with positive second component, or a negative first component with positive second component and a squared below two b squared. The left- and right-handed neutral couplings are one half minus two thirds s and minus one half plus one third s, and the absolute coupling ratio is four fifths.
@phys The reflection triple about pi/3, the cut-level epsilon map one quarter of one minus the cosine, the exact 45-degree share one quarter minus the square root of two over eight and the left- and right-handed weak neutral couplings are the fermion reflection and neutral-current readouts of the hadronic tier; the coupling ratio four fifths and the exact square-root-two shares are exact values, not measurements.
@decl Qubiticks.HD2.piThirdCut
@decl Qubiticks.HD2.refl0
@decl Qubiticks.HD2.reflMinus
@decl Qubiticks.HD2.reflPlus
@decl Qubiticks.HD2.reflTriple
@decl Qubiticks.HD2.epsCut
@decl Qubiticks.HD2.qOneEighth
@decl Qubiticks.HD2.qOneEighteenth
@decl Qubiticks.HD2.qOneFiftyFourth
@decl Qubiticks.HD2.qOneSixteenth
@decl Qubiticks.HD2.qOneSixtyFourth
@decl Qubiticks.HD2.qNegFiveTwelfths
@decl Qubiticks.HD2.qFourFifths
@decl Qubiticks.HD2.eps45
@decl Qubiticks.HD2.epsCrit
@decl Qubiticks.HD2.s2Pos
@decl Qubiticks.HD2.s2Lt
@decl Qubiticks.HD2.qUpCharge
@decl Qubiticks.HD2.qDownCharge
@decl Qubiticks.HD2.gLu
@decl Qubiticks.HD2.gLd
@decl Qubiticks.HD2.gLAbsRatio

@block D.HD.2.2 | The Symbolic Koide Circle, the K4 Baryon Invariants and the Threshold Bridge | Definition | Math
@type op("koideCircleSum") : op("RatSqrt2") times op("RatSqrt2") times op("RatSqrt2") -> op("RatSqrt2") ; op("cosDefectC1Cut"), op("cosDefectC2Cut") : op("Cut") times op("Cut") times op("Cut") -> op("Cut") ; op("sumSq3"), op("coulombPair3") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("slotChargeSq") : ([3] -> bb(B)) times [3] -> bb(Q) ; op("typeSqWeight") : ([3] -> bb(B)) times bb(B) -> bb(Q) ; op("uudPattern"), op("uddPattern") : [3] -> bb(B) ; op("allBool3") : [[bb(B)]] ; op("countTrue") : [bb(B)] -> NN ; op("uudAssignmentCount"), op("uddAssignmentCount") : NN ; op("k4Adj") : [4] times [4] -> bb(B) ; op("k4TwoStepPaths"), op("k4DirectEdges") : [4] times [4] -> NN ; op("k4BranchingCheck") : bb(B) ; op("npWindowCut") : op("Cut") ; op("epsCritC") : NN -> op("Cut")
@semantics op("koideCircleSum")(c_0, c_1, c_2) := op("koideSumSq")(c_0, c_1, c_2) ; op("cosDefectC1Cut")(c_0, c_1, c_2) := c_0 + c_1 + c_2 ; op("cosDefectC2Cut")(c_0, c_1, c_2) := 2(c_0^2 + c_1^2 + c_2^2) - 3 ; op("sumSq3")(a, b, c) := a^2 + b^2 + c^2 ; op("coulombPair3")(a, b, c) := a b + a c + b c ; op("slotChargeSq")(f, i) := (4/9) (f(i)) ; op("slotChargeSq")(f, i) := (1/9) (else) ; op("typeSqWeight")(f, u) := sum_(i = 0)^2 op("slotChargeSq")(f, i) (f(i) = u) ; op("uudPattern")(i) := 1 (i != 2) ; op("uudPattern")(i) := 0 (else) ; op("uddPattern")(i) := 1 (i = 0) ; op("uddPattern")(i) := 0 (else) ; op("allBool3") := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]] ; op("countTrue")(l) := sum_(x in l) x ; op("uudAssignmentCount") := sum_(p in op("allBool3")) (op("countTrue")(p) = 2) ; op("uddAssignmentCount") := sum_(p in op("allBool3")) (op("countTrue")(p) = 1) ; op("k4Adj")(i, j) := 1 (i != j) ; op("k4Adj")(i, j) := 0 (else) ; op("k4TwoStepPaths")(i, j) := sum_(k = 0)^3 op("k4Adj")(i, k) op("k4Adj")(k, j) ; op("k4DirectEdges")(i, j) := op("k4Adj")(i, j) ; op("k4BranchingCheck") := 1 ; op("npWindowCut") := 2 - log_2 3 ; op("epsCritC")(0) := 0 ; op("epsCritC")(c + 1) := (1/(6(c + 1))) op("npWindowCut")
@basis D.HD.2.1, D.LP.2.2, D.BT.3.1, D.BT.3.2, D.HD.0.4, D.BT.1.1
@math The symbolic Koide circle sum is the LP.2 sum of the three squared Koide radii in Q(sqrt 2), and the two cut-level cosine defects are the sum of the three cut cosines and twice the sum of their squares minus three. The K4 baryon cubics are the sum of the squares of the three quark charges and the sum of the three pairwise products; the slot squared charge is four ninths on an up slot and one ninth on a down slot, the type weight sums the slot squares over the three slots of one flavour type, the uud and udd patterns select two ups plus one down and one up plus two downs, and the Boolean list of eight triples with the true-count produce the assignment counts three and three. The K4 adjacency is all distinct ordered pairs of the four vertices, the two-step path count is the number of common neighbours, the direct edge count is the adjacency, and the branching check is true. The neutron-proton window cut is two minus the base-two logarithm of three, and the critical epsilon at colour count c is the eigenvalue-normalised product one over six c of that window.
@phys The symbolic Koide circle sum from the two vanishing defects, the K4 baryon charge invariants for the uud proton and udd neutron patterns, the assignment counts and type-weight ratios and the K4 branching, and the c = 9 threshold bridge between the neutron-proton window and the baryon-entropy threshold are the hadronic and isotopic readouts of the corpus; the shares are exact rationals and cut objects, with no measured value and no real number entering.
@decl Qubiticks.HD2.koideCircleSum
@decl Qubiticks.HD2.cosDefectC1Cut
@decl Qubiticks.HD2.cosDefectC2Cut
@decl Qubiticks.HD2.sumSq3
@decl Qubiticks.HD2.coulombPair3
@decl Qubiticks.HD2.slotChargeSq
@decl Qubiticks.HD2.typeSqWeight
@decl Qubiticks.HD2.uudPattern
@decl Qubiticks.HD2.uddPattern
@decl Qubiticks.HD2.allBool3
@decl Qubiticks.HD2.countTrue
@decl Qubiticks.HD2.uudAssignmentCount
@decl Qubiticks.HD2.uddAssignmentCount
@decl Qubiticks.HD2.k4Adj
@decl Qubiticks.HD2.k4TwoStepPaths
@decl Qubiticks.HD2.k4DirectEdges
@decl Qubiticks.HD2.k4BranchingCheck
@decl Qubiticks.HD2.npWindowCut
@decl Qubiticks.HD2.epsCritC

@block T.HD.2.1 | Strict Cosine Decrease, the Q1 Reflection Ordering and the 45-Degree Share | Theorem | Math
@stmt forall A, B : bb(R) ; op("isReal")(A) and op("isReal")(B) and 0 < A and A < B and B <= 2 ==> op("cosCut")(B) < op("cosCut")(A) ; forall Theta : bb(R) ; op("isReal")(Theta) and 0 < Theta and Theta < op("piSixthCut") ==> 0 < Theta and Theta < op("piThirdCut") - Theta and op("piThirdCut") - Theta < op("piThirdCut") + Theta and op("piThirdCut") + Theta < op("piHalfCut") and 0 < op("epsCut")(Theta) and op("epsCut")(Theta) < 1/4 and 0 < op("epsCut")(op("piThirdCut") - Theta) and op("epsCut")(op("piThirdCut") - Theta) < 1/4 and 0 < op("epsCut")(op("piThirdCut") + Theta) and op("epsCut")(op("piThirdCut") + Theta) < 1/4 and op("epsCut")(Theta) < op("epsCut")(op("piThirdCut") - Theta) and op("epsCut")(op("piThirdCut") - Theta) < op("epsCut")(op("piThirdCut") + Theta) ; op("s2Lt")(op("s2Zero"), op("eps45")) and op("s2Lt")(op("eps45"), op("s2OfRat")(op("epsCrit"))) and not (op("s2Eq")(op("eps45"), op("s2OfRat")(op("epsCrit")))) ; forall Theta : bb(R) ; op("isReal")(Theta) and 0 < Theta and Theta < op("piTwelfthCut") ==> Theta < op("piQuarterCut") and op("piQuarterCut") < op("piThirdCut") - Theta and op("piThirdCut") - Theta < op("piThirdCut") + Theta and op("piThirdCut") + Theta < op("piHalfCut") and op("epsCut")(Theta) < op("epsCut")(op("piQuarterCut")) and op("epsCut")(op("piQuarterCut")) < op("epsCut")(op("piThirdCut") - Theta) and op("epsCut")(op("piThirdCut") - Theta) < op("epsCut")(op("piThirdCut") + Theta) and op("epsCut")(op("piThirdCut") + Theta) < 1/4
@basis D.HD.2.1, D.BT.3.2, D.LP.2.2, D.LP.2.4, D.BT.1.1
@math On the cut interval (0, 2] the cut cosine is strictly decreasing. On the sixth-of-pi window the reflection triple keeps its order Theta below pi/3 minus Theta below pi/3 plus Theta below pi/2, and the epsilon map sends the triple to three shares inside the quarter interval in the same increasing order. In the quadratic extension the 45-degree share is positive and strictly below the critical quarter share and is not equal to it. At the twelfth-of-pi window the triple Theta, pi/4, pi/3 minus Theta, pi/3 plus Theta and pi/2 keeps its order, and the epsilon chain runs strictly from epsCut Theta to epsCut(pi/4) to epsCut(pi/3 minus Theta) to epsCut(pi/3 plus Theta) below the quarter share.
@phys The strict cosine decrease on the cut interval, the Q1 reflection ordering Theta, pi/3 minus Theta, pi/3 plus Theta, the epsilon monotonicity and the exact 45-degree share one quarter minus the square root of two over eight below the critical quarter share are the fermion reflection readouts of the hadronic tier; the arguments are Dedekind cuts and the exact square-root-two shares, not measured angles.
@proof forall A, B : bb(R) ; op("isReal")(A) and op("isReal")(B) and 0 < A and A < B and B <= 2 ==> op("cosCut")(B) < op("cosCut")(A) | [D.BT.3.2]
@proof forall Theta : bb(R) ; op("isReal")(Theta) and 0 < Theta and Theta < op("piSixthCut") ==> 0 < Theta and Theta < op("piThirdCut") - Theta and op("piThirdCut") - Theta < op("piThirdCut") + Theta and op("piThirdCut") + Theta < op("piHalfCut") and 0 < op("epsCut")(Theta) and op("epsCut")(Theta) < 1/4 and 0 < op("epsCut")(op("piThirdCut") - Theta) and op("epsCut")(op("piThirdCut") - Theta) < 1/4 and 0 < op("epsCut")(op("piThirdCut") + Theta) and op("epsCut")(op("piThirdCut") + Theta) < 1/4 and op("epsCut")(Theta) < op("epsCut")(op("piThirdCut") - Theta) and op("epsCut")(op("piThirdCut") - Theta) < op("epsCut")(op("piThirdCut") + Theta) | [D.HD.2.1, D.BT.3.2, D.LP.2.4]
@proof op("s2Lt")(op("s2Zero"), op("eps45")) and op("s2Lt")(op("eps45"), op("s2OfRat")(op("epsCrit"))) and not (op("s2Eq")(op("eps45"), op("s2OfRat")(op("epsCrit")))) | [D.HD.2.1, D.LP.2.2, D.BT.1.1]
@proof forall Theta : bb(R) ; op("isReal")(Theta) and 0 < Theta and Theta < op("piTwelfthCut") ==> Theta < op("piQuarterCut") and op("piQuarterCut") < op("piThirdCut") - Theta and op("piThirdCut") - Theta < op("piThirdCut") + Theta and op("piThirdCut") + Theta < op("piHalfCut") and op("epsCut")(Theta) < op("epsCut")(op("piQuarterCut")) and op("epsCut")(op("piQuarterCut")) < op("epsCut")(op("piThirdCut") - Theta) and op("epsCut")(op("piThirdCut") - Theta) < op("epsCut")(op("piThirdCut") + Theta) and op("epsCut")(op("piThirdCut") + Theta) < 1/4 | [D.HD.2.1, D.BT.3.2, D.LP.2.4]
@decl Qubiticks.HD2.HD2_cosCut_strict
@decl Qubiticks.HD2.HD2_q1_reflection
@decl Qubiticks.HD2.HD2_eps45_algebra
@decl Qubiticks.HD2.HD2_eps45_cut

@block T.HD.2.2 | Weak Neutral-Current Ratio at the Quarter Share and the Symbolic Koide Circle | Theorem | Math
@stmt op("gLu")(1/4) = 1/3 and op("gLd")(1/4) = -5/12 and abs(op("gLu")(1/4)) = (4/5) abs(op("gLd")(1/4)) and 1/(4/5) - 1 = 1/4 ; forall c_0, c_1, c_2 : op("RatSqrt2") ; op("s2Eq")(op("defectC1")(c_0, c_1, c_2), op("s2Zero")) and op("s2Eq")(op("defectC2")(c_0, c_1, c_2), op("s2Zero")) ==> op("s2Eq")(op("koideCircleSum")(c_0, c_1, c_2), op("s2OfRat")(6))
@basis D.HD.2.1, D.HD.2.2, D.LP.2.2, D.BT.1.1
@math At the quarter share the left-handed up-quark neutral coupling is one third and the left-handed down-quark coupling is minus five twelfths; their absolute values are in the ratio four fifths, and four fifths is the exact one-over-four below one. In the quadratic extension, if both cosine defects of a triple vanish then the sum of the three squared Koide radii is six.
@phys The weak neutral-current left couplings one third and minus five twelfths at sin squared theta equal to one quarter, the absolute ratio four fifths, and the symbolic Koide circle sum six under the two vanishing defects are the weak-neutral-current and Koide readouts of the leptonic-hadronic bridge; the shares are exact rationals and quadratic pairs, not measurements.
@proof op("gLu")(1/4) = 1/3 and op("gLd")(1/4) = -5/12 | [D.HD.2.1, D.BT.1.1]
@proof abs(op("gLu")(1/4)) = (4/5) abs(op("gLd")(1/4)) and 1/(4/5) - 1 = 1/4 | [D.HD.2.1, D.BT.1.1]
@proof forall c_0, c_1, c_2 : op("RatSqrt2") ; op("s2Eq")(op("defectC1")(c_0, c_1, c_2), op("s2Zero")) and op("s2Eq")(op("defectC2")(c_0, c_1, c_2), op("s2Zero")) ==> op("s2Eq")(op("koideCircleSum")(c_0, c_1, c_2), op("s2OfRat")(6)) | [D.HD.2.2, D.LP.2.2]
@decl Qubiticks.HD2.HD2_weak_ratio
@decl Qubiticks.HD2.HD2_koide_circle_symbolic

@block T.HD.2.3 | K4 Baryon Invariants, Assignment Counts and the c = 9 Threshold Bridge | Theorem | Math
@stmt op("sumSq3")(op("qUpCharge"), op("qUpCharge"), op("qDownCharge")) = 1 and op("sumSq3")(op("qUpCharge"), op("qDownCharge"), op("qDownCharge")) = 2/3 and op("sumSq3")(op("qUpCharge"), op("qUpCharge"), op("qDownCharge")) - op("sumSq3")(op("qUpCharge"), op("qDownCharge"), op("qDownCharge")) = 1/3 and op("coulombPair3")(op("qUpCharge"), op("qUpCharge"), op("qDownCharge")) = 0 and op("coulombPair3")(op("qUpCharge"), op("qDownCharge"), op("qDownCharge")) = -1/3 and op("coulombPair3")(op("qUpCharge"), op("qUpCharge"), op("qDownCharge")) - op("coulombPair3")(op("qUpCharge"), op("qDownCharge"), op("qDownCharge")) = 1/3 ; op("uudAssignmentCount") = 3 and op("uddAssignmentCount") = 3 and op("typeSqWeight")(op("uudPattern"), 1) = 8 op("typeSqWeight")(op("uudPattern"), 0) and op("typeSqWeight")(op("uddPattern"), 1) = 2 op("typeSqWeight")(op("uddPattern"), 0) and op("k4BranchingCheck") = 1 ; op("poleN") = 1280 and op("poleP") = 960 and 3 op("poleN") = 4 op("poleP") and op("epsCritC")(9) = (1/54)(2 - log_2 3) and op("epsCritC")(9) = (1/18) op("npThresholdCut") and 0 < op("epsCritC")(9) and op("epsCritC")(9) < 1/6
@basis D.HD.2.2, D.HD.2.1, D.HD.0.4, D.HD.0.1, D.QB.1.1, D.BT.1.1
@math For the uud triple the sum of squared quark charges is one and the sum of pairwise products is zero; for the udd triple they are two thirds and minus one third, and the differences are one third in both cases. The assignment counts of two-up and one-up triples are both three, the type-weight ratio is eight for uud and two for udd, and the K4 branching check holds. The neutron and proton pole reads are one thousand two hundred eighty and nine hundred sixty with the ratio three to four; the critical epsilon at colour nine is one over fifty-four times two minus the base-two logarithm of three, equals one over eighteen times the neutron-proton window cut, and lies strictly between zero and one sixth.
@phys The K4 baryon charge invariants of the uud proton and udd neutron triples, the three-three assignment census with the eight and two type-weight ratios, and the neutron-proton pole reads 1280 and 960 with the c = 9 critical epsilon bridge between the threshold and the window are the hadronic and isotopic readouts of the corpus; the shares are exact rationals and cuts and no measured value enters.
@proof op("sumSq3")(op("qUpCharge"), op("qUpCharge"), op("qDownCharge")) = 1 and op("sumSq3")(op("qUpCharge"), op("qDownCharge"), op("qDownCharge")) = 2/3 and op("coulombPair3")(op("qUpCharge"), op("qUpCharge"), op("qDownCharge")) = 0 and op("coulombPair3")(op("qUpCharge"), op("qDownCharge"), op("qDownCharge")) = -1/3 | [D.HD.2.2, D.HD.2.1, D.BT.1.1]
@proof op("uudAssignmentCount") = 3 and op("uddAssignmentCount") = 3 and op("typeSqWeight")(op("uudPattern"), 1) = 8 op("typeSqWeight")(op("uudPattern"), 0) and op("typeSqWeight")(op("uddPattern"), 1) = 2 op("typeSqWeight")(op("uddPattern"), 0) and op("k4BranchingCheck") = 1 | [D.HD.2.2]
@proof op("poleN") = 1280 and op("poleP") = 960 and 3 op("poleN") = 4 op("poleP") | [D.HD.0.4]
@proof op("epsCritC")(9) = (1/54)(2 - log_2 3) and op("epsCritC")(9) = (1/18) op("npThresholdCut") and 0 < op("epsCritC")(9) and op("epsCritC")(9) < 1/6 | [D.HD.2.2, D.HD.0.4, D.BT.3.1, D.QB.1.1]
@decl Qubiticks.HD2.HD2_k4_invariants
@decl Qubiticks.HD2.HD2_k4_combinatorics
@decl Qubiticks.HD2.HD2_threshold_bridge
-/

end HD2

end Qubiticks
