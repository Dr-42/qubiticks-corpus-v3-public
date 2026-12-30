import Qubiticks.Era0.Strata1_Qubitic.QB6_KerrErgoregionAndDecayShares_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.7 — SPEC: relativistic rapidity doubling, the
silver-ratio square, the two-boost Wigner triangles, the electroweak step-four
ladder with CKM tilt and the universal CPT sum rule, and the four-dimensional
spacetime nuclear magic tower.

Everything is exact integer, rational or natural-number arithmetic.  No float,
no measured quantity and no logarithm enters.  The two-boost identities are the
cleared rational triangles of the Janus balance and the Buchdahl limit; the
silver-square arithmetic is the exact norm of the unit `1 + sqrt 2` and its
square `3 + 2 sqrt 2`; the collective ladder is the closed square-difference
table of the step-four pairs with the CKM tilt and the CP phase triangle; and
the magic tower is the recursive three-dimensional cumulative shell whose
cleared form is the four-dimensional shell, together with the spin-orbit
intruder closures.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Qubiticks

namespace QB7

open Qubiticks

/-! ## A. rapidity doubling, the silver ratio and the Wigner triangles -/

/-- The first coordinate `ac + 2bd` of the product of `a + b sqrt 2` and
`c + d sqrt 2` in the integer pair model. -/
def s2MulA (a b c d : Int) : Int := a * c + 2 * b * d

/-- The second coordinate `ad + bc` of the product of `a + b sqrt 2` and
`c + d sqrt 2` in the integer pair model. -/
def s2MulB (a b c d : Int) : Int := a * d + b * c

/-- The norm `a^2 - 2 b^2` of the pair `a + b sqrt 2`. -/
def s2Norm (a b : Int) : Int := a * a - 2 * b * b

/-- The squared Janus balance velocity `beta_J^2 = 1/2`. -/
def betaJsq : RatV3 := ⟨1, 2, by decide⟩

/-- The squared Buchdahl limit velocity `beta_B^2 = 8/9`. -/
def betaBsq : RatV3 := ⟨8, 9, by decide⟩

/-- The Janus Wigner sine square `sin^2 theta_J = 1/9`. -/
def sin2ThetaJ : RatV3 := ⟨1, 9, by decide⟩

/-- The Janus Wigner cosine square `cos^2 theta_J = 8/9`. -/
def cos2ThetaJ : RatV3 := ⟨8, 9, by decide⟩

/-- The Buchdahl Wigner cosine `cos theta_B = 3/5`. -/
def cosThetaB : RatV3 := ⟨3, 5, by decide⟩

/-- The Buchdahl Wigner sine `sin theta_B = 4/5`. -/
def sinThetaB : RatV3 := ⟨4, 5, by decide⟩

/-- The Beltrami share `mu_Beltrami = 3/5`. -/
def muBeltrami : RatV3 := ⟨3, 5, by decide⟩

/-- The cleared velocity-addition law `(1 + beta_J^2)^2 beta_B^2 =
4 beta_J^2`, the silver-square identities `s2MulA 1 1 1 1 = 3`,
`s2MulB 1 1 1 1 = 2`, `s2Norm 1 1 = -1`, `s2Norm 3 2 = 1`, and the two
Wigner triangles of the Janus balance and the Buchdahl limit. -/
def QB7_rapidity_doubling_and_wigner_triangles_stmt : Prop :=
  qEq (qMul (qMul (qAdd qOne betaJsq) (qAdd qOne betaJsq)) betaBsq)
      (qMul qFour betaJsq) ∧
  (s2MulA 1 1 1 1 = 3) ∧
  (s2MulB 1 1 1 1 = 2) ∧
  (s2Norm 1 1 = -1) ∧
  (s2Norm 3 2 = 1) ∧
  qEq (qAdd sin2ThetaJ cos2ThetaJ) qOne ∧
  qEq cos2ThetaJ betaBsq ∧
  qEq (qAdd (qMul cosThetaB cosThetaB) (qMul sinThetaB sinThetaB)) qOne ∧
  (3 * 3 + 4 * 4 = 5 * 5) ∧
  qEq muBeltrami cosThetaB ∧
  qEq cosThetaB (⟨3, 5, by decide⟩ : RatV3) ∧
  qEq sinThetaB (⟨4, 5, by decide⟩ : RatV3)

/-! ## B. the step-four electroweak ladder, the CKM tilt and the CPT sum rule -/

/-- The electroweak coupling share `g_2 = 32/49`. -/
def g2Ladder : RatV3 := ⟨32, 49, by decide⟩

/-- The top Yukawa square `y_{t,0}^2 = 2592/2401`. -/
def yt0Sq : RatV3 := ⟨2592, 2401, by decide⟩

/-- The CKM tilt share `4/45`. -/
def ckmTilt : RatV3 := ⟨4, 45, by decide⟩

/-- The CP cosine square `cos^2 delta = 1/6`. -/
def cos2Delta : RatV3 := ⟨1, 6, by decide⟩

/-- The CP sine square `sin^2 delta = 5/6`. -/
def sin2Delta : RatV3 := ⟨5, 6, by decide⟩

/-- The CP phase ratio `tan^2 delta = 5`. -/
def tan2Delta : RatV3 := ⟨5, 1, by decide⟩

/-- The universal CPT Pythagorean generation sum rule: if the three shares sum
to zero, the first equals the sum of the negated other two. -/
def cptSum (c0 c1 c2 : RatV3) : Prop :=
  qEq (qAdd (qAdd c0 c1) c2) qZero →
  qEq c0 (qAdd (qNeg c1) (qNeg c2))

/-- The exact step-four collective ladder at `N = 16, 20, 24, 28` (squares,
first differences, constant second difference `32 = 2 * 16`, and the four
cleared ratios), the CKM tilt ratio and CP phase triangle, and the universal
CPT sum rule over `RatV3`. -/
def QB7_ew_step4_ladder_ckm_and_cpt_sum_stmt : Prop :=
  ((16 * 16 = 256) ∧ (20 * 20 = 400) ∧ (24 * 24 = 576) ∧ (28 * 28 = 784) ∧
   (400 - 256 = 144) ∧ (576 - 400 = 176) ∧ (784 - 576 = 208) ∧
   (176 - 144 = 32) ∧ (208 - 176 = 32) ∧ (32 = 2 * 16) ∧
   (2 * 256 * 49 = 32 * 784) ∧
   (576 * 49 = 36 * 784) ∧
   (576 * 4 = 9 * 256) ∧
   (2 * 36 * 36 = 2592) ∧ (49 * 49 = 2401) ∧
   qEq g2Ladder (⟨32, 49, by decide⟩ : RatV3) ∧
   qEq yt0Sq (⟨2592, 2401, by decide⟩ : RatV3) ∧
   (6 * 2 * 45 = 4 * 5 * 27) ∧
   (4 * 1 * 45 = 4 * 5 * 9) ∧
   qEq ckmTilt (⟨4, 45, by decide⟩ : RatV3) ∧
   qEq (qMul (⟨6, 5, by decide⟩ : RatV3) (⟨2, 27, by decide⟩ : RatV3)) ckmTilt ∧
   qEq (qMul (⟨4, 5, by decide⟩ : RatV3) (⟨1, 9, by decide⟩ : RatV3)) ckmTilt ∧
   qEq (qMul (qSub qOne cosThetaB) (⟨2, 9, by decide⟩ : RatV3)) ckmTilt ∧
   qEq (qAdd cos2Delta sin2Delta) qOne ∧
   qEq sin2Delta (qMul tan2Delta cos2Delta)) ∧
  (∀ c0 c1 c2 : RatV3, cptSum c0 c1 c2)

/-! ## C. the four-dimensional spacetime nuclear magic tower -/

/-- The three-dimensional shell degeneracy `d3(k) = (k + 1)(k + 2)`, which is
twice the binomial coefficient `C(k + 2, 2)`. -/
def d3 (k : Nat) : Nat := (k + 1) * (k + 2)

/-- The cumulative three-dimensional shell sum, defined recursively from
`d3(0)`. -/
def sum3D : Nat → Nat
  | 0 => d3 0
  | n + 1 => sum3D n + d3 (n + 1)

/-- The four-dimensional spacetime shell `(n + 1)(n + 2)(n + 3)/3`. -/
def shell4D (n : Nat) : Nat := (n + 1) * (n + 2) * (n + 3) / 3

/-- The spin-orbit intruder closure `shell4D(n) + 2(n + 2)`. -/
def magicSO (n : Nat) : Nat := shell4D n + 2 * (n + 2)

/-- The universal three-dimensional cumulative identity, the universal
spin-orbit magic identity, the three pure four-dimensional shells, the six
intruder closures and the five shell capacities matching `m^2 + m + 2` for
`m = 4 .. 8`. -/
def QB7_4d_spacetime_nuclear_magic_tower_stmt : Prop :=
  (∀ n : Nat, 3 * sum3D n = (n + 1) * (n + 2) * (n + 3)) ∧
  (∀ n : Nat, 3 * magicSO n = (n + 2) * (n * n + 4 * n + 9)) ∧
  ((shell4D 0 = 2) ∧ (shell4D 1 = 8) ∧ (shell4D 2 = 20) ∧
   (magicSO 2 = 28) ∧ (magicSO 3 = 50) ∧ (magicSO 4 = 82) ∧
   (magicSO 5 = 126) ∧ (magicSO 6 = 184) ∧ (magicSO 7 = 258) ∧
   (magicSO 3 - magicSO 2 = 22) ∧ (magicSO 4 - magicSO 3 = 32) ∧
   (magicSO 5 - magicSO 4 = 44) ∧ (magicSO 6 - magicSO 5 = 58) ∧
   (magicSO 7 - magicSO 6 = 74) ∧
   (4 * 4 + 4 + 2 = 22) ∧ (5 * 5 + 5 + 2 = 32) ∧
   (6 * 6 + 6 + 2 = 44) ∧ (7 * 7 + 7 + 2 = 58) ∧
   (8 * 8 + 8 + 2 = 74)) ∧
  (QB1.nClosureBase = magicSO 4 ∧ QB1.nClosureTotal = magicSO 5)

/-! ## D. the block cards

@block D.QB.7.1 | Lorentz Rapidity Doubling, Silver Ratio and Wigner Triangles | Definition | Math
@type op("s2MulA"), op("s2MulB") : bb(Z) times bb(Z) times bb(Z) times bb(Z) -> bb(Z) ; op("s2Norm") : bb(Z) times bb(Z) -> bb(Z) ; op("betaJsq"), op("betaBsq"), op("sin2ThetaJ"), op("cos2ThetaJ"), op("cosThetaB"), op("sinThetaB"), op("muBeltrami") : bb(Q)[i]
@semantics op("s2MulA")(a, b, c, d) := a c + 2 b d ; op("s2MulB")(a, b, c, d) := a d + b c ; op("s2Norm")(a, b) := a^2 - 2 b^2 ; op("betaJsq") := 1/2 ; op("betaBsq") := 8/9 ; op("sin2ThetaJ") := 1/9 ; op("cos2ThetaJ") := 8/9 ; op("cosThetaB") := 3/5 ; op("sinThetaB") := 4/5 ; op("muBeltrami") := 3/5
@basis D.QB.6.1, D.QB.3.1, D.BT.1.1
@math The silver-ratio ring is the integer pair model of a plus b times the square root of two: the first product coordinate is a c plus twice b d, the second is a d plus b c, and the norm is a squared minus twice b squared. The rapidity doubling law is stated cleared of division: one plus the Janus squared beta, squared, times the Buchdahl squared beta is four times the Janus squared beta. The Janus Wigner triangle has sine square one ninth and cosine square eight ninths; the Buchdahl triangle has cosine three fifths and sine four fifths, with three squared plus four squared equal to five squared, and the Beltrami share is three fifths.
@phys At the Janus balance the velocity share is one half and at the Buchdahl limit it is eight ninths, so the relative rapidity is exactly doubled; the unit of the silver ring and its square carry the exact normalisation of the boost; and the two Wigner triangles are the pair of two-boost rotations at the two anchors, with the Beltrami half-angle share three fifths.
@decl Qubiticks.QB7.s2MulA
@decl Qubiticks.QB7.s2MulB
@decl Qubiticks.QB7.s2Norm
@decl Qubiticks.QB7.betaJsq
@decl Qubiticks.QB7.betaBsq
@decl Qubiticks.QB7.sin2ThetaJ
@decl Qubiticks.QB7.cos2ThetaJ
@decl Qubiticks.QB7.cosThetaB
@decl Qubiticks.QB7.sinThetaB
@decl Qubiticks.QB7.muBeltrami

@block T.QB.7.1 | Rapidity Doubling, Silver Square and Wigner Triangles | Theorem | Math
@stmt (1 + op("betaJsq"))^2 op("betaBsq") = 4 op("betaJsq") ; op("s2MulA")(1, 1, 1, 1) = 3 ; op("s2MulB")(1, 1, 1, 1) = 2 ; op("s2Norm")(1, 1) = -1 ; op("s2Norm")(3, 2) = 1 ; op("sin2ThetaJ") + op("cos2ThetaJ") = 1 ; op("cos2ThetaJ") = op("betaBsq") ; (3/5)^2 + (4/5)^2 = 1 ; 3^2 + 4^2 = 5^2 ; op("muBeltrami") = op("cosThetaB")
@basis D.QB.7.1, D.QB.6.1, D.BT.1.1
@math The cleared velocity-addition law holds at the Janus and Buchdahl anchors. The silver-ring unit has norm minus one and its square is the pair three, two, of norm plus one. The Janus triangle has sine square one ninth and cosine square eight ninths, the Buchdahl triangle is the Pythagorean triple three, four, five, and the Beltrami share is three fifths.
@phys The two boosts compose to the exact doubling of the rapidity; the silver unit is the boost normalisation in the rational quadratic ring; and the two Wigner triangles are the exact rotation shares of the two anchors.
@proof (1 + op("betaJsq"))^2 op("betaBsq") = 4 op("betaJsq") ; op("s2Norm")(1, 1) = -1 ; op("s2Norm")(3, 2) = 1 | [D.QB.7.1]
@proof op("s2MulA")(1, 1, 1, 1) = 3 ; op("s2MulB")(1, 1, 1, 1) = 2 | [D.QB.7.1]
@proof op("sin2ThetaJ") + op("cos2ThetaJ") = 1 ; (3/5)^2 + (4/5)^2 = 1 ; 3^2 + 4^2 = 5^2 | [D.QB.7.1, D.BT.1.1]
@proof op("muBeltrami") = op("cosThetaB") ; op("cos2ThetaJ") = op("betaBsq") | [D.QB.7.1, D.QB.6.1]
@decl Qubiticks.QB7.QB7_rapidity_doubling_and_wigner_triangles

@block D.QB.7.2 | Electroweak Step-Four Ladder, CKM Tilt and CPT Sum Rule | Definition | Math
@type op("g2Ladder"), op("yt0Sq"), op("ckmTilt"), op("cos2Delta"), op("sin2Delta"), op("tan2Delta") : bb(Q)[i] ; op("cptSum") : bb(Q)[i]^3 -> bb(B)
@semantics op("g2Ladder") := 32/49 ; op("yt0Sq") := 2592/2401 ; op("ckmTilt") := 4/45 ; op("cos2Delta") := 1/6 ; op("sin2Delta") := 5/6 ; op("tan2Delta") := 5 ; op("cptSum")(c_0, c_1, c_2) <=> (c_0 + c_1 + c_2 = 0) ==> (c_0 = (-c_1) + (-c_2))
@basis D.QB.7.1, D.QB.6.1, D.BT.1.1
@math The step-four collective ladder reads the squares sixteen, twenty, twenty four and twenty eight; the first differences are one hundred forty four, one hundred seventy six and two hundred eight; the constant second difference is thirty two equal to twice sixteen; and the cleared coupling ratios are two times sixteen squared times forty nine equal to thirty two times twenty eight squared and twenty four squared times forty nine equal to thirty six times twenty eight squared. The top Yukawa square is two thousand five hundred ninety two over two thousand four hundred one. The CKM tilt is four forty fifths, reached by the three products six fifths times two twenty sevenths, four fifths times one ninth, and one minus three fifths times two ninths. The CP phase triangle has cosine square one sixth, sine square five sixths and tangent square five. The universal sum rule says that a vanishing three-term share sum makes the first term the sum of the two negated others.
@phys The ladder is the exact step-four electroweak collective pair spectrum, the tilt and the CP triangle are the mixing shares of the same ladder, and the sum rule is the universal certificate that three generation shares closing to zero are a Pythagorean triple.
@decl Qubiticks.QB7.g2Ladder
@decl Qubiticks.QB7.yt0Sq
@decl Qubiticks.QB7.ckmTilt
@decl Qubiticks.QB7.cos2Delta
@decl Qubiticks.QB7.sin2Delta
@decl Qubiticks.QB7.tan2Delta
@decl Qubiticks.QB7.cptSum

@block T.QB.7.2 | Step-Four Ladder, CKM Tilt and Universal CPT Sum Rule | Theorem | Math
@stmt 16^2 = 256 ; 20^2 = 400 ; 24^2 = 576 ; 28^2 = 784 ; 400 - 256 = 144 ; 576 - 400 = 176 ; 784 - 576 = 208 ; 176 - 144 = 32 ; 208 - 176 = 32 ; 32 = 2 times 16 ; 2 times 256 times 49 = 32 times 784 ; 576 times 49 = 36 times 784 ; 576 times 4 = 9 times 256 ; 2 times 36^2 = 2592 ; 49^2 = 2401 ; 6 times 2 times 45 = 4 times 5 times 27 ; 4 times 1 times 45 = 4 times 5 times 9 ; op("ckmTilt") = 4/45 ; op("cos2Delta") + op("sin2Delta") = 1 ; op("sin2Delta") = op("tan2Delta") op("cos2Delta") ; forall c_0, c_1, c_2 : bb(Q)[i] ; op("cptSum")(c_0, c_1, c_2)
@basis D.QB.7.2, D.QB.7.1, D.BT.1.1
@math The four squares, three first differences and constant second difference thirty two are proved; the coupling share is thirty two forty ninths, the squared ratio of the pairs is the cleared four-term chain, and the top Yukawa square is two thousand five hundred ninety two over two thousand four hundred one. The three CKM tilt products all equal four forty fifths; the CP cosine and sine squares sum to one and the sine square is the tangent square times the cosine square. The CPT sum rule holds for every three shares over the rational field.
@phys The step-four ladder is the electroweak pair spectrum; the tilt ratio and the CP triangle are its mixing half-angles; and the vanishing-sum theorem is the universal generator of the three-generation Pythagorean identity.
@proof 16^2 = 256 ; 20^2 = 400 ; 24^2 = 576 ; 28^2 = 784 | [D.QB.7.2]
@proof 2 times 256 times 49 = 32 times 784 ; 576 times 49 = 36 times 784 ; 576 times 4 = 9 times 256 | [D.QB.7.2, D.BT.1.1]
@proof op("ckmTilt") = 4/45 ; op("cos2Delta") + op("sin2Delta") = 1 ; op("sin2Delta") = op("tan2Delta") op("cos2Delta") | [D.QB.7.2]
@proof forall c_0, c_1, c_2 : bb(Q)[i] ; op("cptSum")(c_0, c_1, c_2) | [D.QB.7.2, D.BT.1.1]
@decl Qubiticks.QB7.QB7_ew_step4_ladder_ckm_and_cpt_sum

@block D.QB.7.3 | Four-Dimensional Spacetime Nuclear Magic Tower | Definition | Math
@type op("d3"), op("sum3D"), op("shell4D"), op("magicSO") : NN -> NN
@semantics op("d3")(k) := (k + 1)(k + 2) ; op("sum3D")(0) := op("d3")(0) ; op("sum3D")(n + 1) := op("sum3D")(n) + op("d3")(n + 1) ; op("shell4D")(n) := (n + 1)(n + 2)(n + 3)/3 ; op("magicSO")(n) := op("shell4D")(n) + 2(n + 2)
@basis D.QB.7.2, D.BT.1.1
@math The three-dimensional shell degeneracy is the product of k plus one and k plus two, its cumulative sum is recursive from the zero shell, the four-dimensional spacetime shell is the triple product of n plus one, n plus two and n plus three divided by three, and the spin-orbit intruder closure adds twice n plus two. All three identities are cleared natural-number identities, with no finite-set sum and no binomial coefficient taken as primitive.
@phys The cumulative three-dimensional shell and the four-dimensional spacetime shell are the two readings of the same magic tower; the spin-orbit term adds the exact intruder lift twice n plus two, whose closures are the nuclear magic numbers.
@decl Qubiticks.QB7.d3
@decl Qubiticks.QB7.sum3D
@decl Qubiticks.QB7.shell4D
@decl Qubiticks.QB7.magicSO

@block T.QB.7.3 | Four-Dimensional Magic Tower Identities and Closures | Theorem | Math
@stmt forall n : NN ; (3 op("sum3D")(n) = (n + 1)(n + 2)(n + 3) and 3 op("magicSO")(n) = (n + 2)(n^2 + 4 n + 9)) ; op("shell4D")(0) = 2 ; op("shell4D")(1) = 8 ; op("shell4D")(2) = 20 ; op("magicSO")(2) = 28 ; op("magicSO")(3) = 50 ; op("magicSO")(4) = 82 ; op("magicSO")(5) = 126 ; op("magicSO")(6) = 184 ; op("magicSO")(7) = 258 ; op("magicSO")(3) - op("magicSO")(2) = 22 ; op("magicSO")(4) - op("magicSO")(3) = 32 ; op("magicSO")(5) - op("magicSO")(4) = 44 ; op("magicSO")(6) - op("magicSO")(5) = 58 ; op("magicSO")(7) - op("magicSO")(6) = 74 ; op("nClosureBase") = op("magicSO")(4) ; op("nClosureTotal") = op("magicSO")(5) ; 4^2 + 4 + 2 = 22 ; 5^2 + 5 + 2 = 32 ; 6^2 + 6 + 2 = 44 ; 7^2 + 7 + 2 = 58 ; 8^2 + 8 + 2 = 74
@basis D.QB.7.3, D.QB.7.2, D.BT.1.1
@math The cleared three-dimensional cumulative sum equals the four-dimensional shell product for every natural number, and three times the spin-orbit closure equals n plus two times the quadratic n squared plus four n plus nine. The pure four-dimensional shells are two, eight and twenty. The intruder closures at two through seven are twenty eight, fifty, eighty two, one hundred twenty six, one hundred eighty four and two hundred fifty eight. The QB1 atomic shell-closure reference is kernel-proved equal to the tower: nClosureBase = 82 = magicSO 4 and nClosureTotal = 126 = magicSO 5, with 126 - 82 = 44 = nRegister. The five shell capacities are twenty two, thirty two, forty four, fifty eight and seventy four and match m squared plus m plus two at m equal to four through eight.
@phys The three-dimensional cumulative shell is exactly the four-dimensional spacetime shell; the spin-orbit closure reproduces the magic numbers, and the five capacities are the magic shell gaps.
@proof 3 op("sum3D")(n) = (n + 1)(n + 2)(n + 3) ; 3 op("magicSO")(n) = (n + 2)(n^2 + 4 n + 9) | [D.QB.7.3]
@proof op("shell4D")(0) = 2 ; op("shell4D")(1) = 8 ; op("shell4D")(2) = 20 | [D.QB.7.3, D.BT.1.1]
@proof op("magicSO")(2) = 28 ; op("magicSO")(3) = 50 ; op("magicSO")(4) = 82 ; op("magicSO")(5) = 126 ; op("magicSO")(6) = 184 ; op("magicSO")(7) = 258 | [D.QB.7.3, D.BT.1.1]
@proof op("magicSO")(3) - op("magicSO")(2) = 22 ; op("magicSO")(4) - op("magicSO")(3) = 32 ; op("magicSO")(5) - op("magicSO")(4) = 44 ; op("magicSO")(6) - op("magicSO")(5) = 58 ; op("magicSO")(7) - op("magicSO")(6) = 74 | [D.QB.7.3, D.BT.1.1]
@proof op("nClosureBase") = op("magicSO")(4) ; op("nClosureTotal") = op("magicSO")(5) | [D.QB.7.3, D.QB.1.3, D.BT.1.1]
@decl Qubiticks.QB7.QB7_4d_spacetime_nuclear_magic_tower
-/

end QB7

end Qubiticks
