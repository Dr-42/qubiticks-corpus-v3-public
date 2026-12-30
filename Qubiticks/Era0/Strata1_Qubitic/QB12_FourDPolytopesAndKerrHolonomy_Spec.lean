import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.12 — SPEC: the four-dimensional Platonic
Euler/Hopf/Catalan ledge, the symbolic Kerr ergosphere pair-holonomy with
its Pauli decomposition, and the cleared TM1 mixing sum rule with the
icosahedral reactor pole.

Everything is exact rational or natural arithmetic over the share line and
the Gaussian pair algebra: the polytope and moment data are closed natural
identities, the Kerr holonomy is the symbolic two-by-two Gaussian matrix
product `UK (UW UW) UKdag` in the Pauli basis, and the TM1 ledger is closed
share algebra plus a strict rational bracket.  Zero floats, zero division,
zero square roots.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB12

open Qubiticks

/-! ## A. the four-dimensional Platonic and Catalan data -/

/-- The even Lucas ladder `lucas2 0 = 2`, `lucas2 1 = 3`,
`lucas2 (k + 2) = 3 lucas2 (k + 1) − lucas2 k`. -/
def lucas2 : Nat → Nat
  | 0 => 2
  | 1 => 3
  | k + 2 => 3 * lucas2 (k + 1) - lucas2 k

/-- The `Q_8` cleared Catalan moment `mQ8x8 k = 2·4^k`. -/
def mQ8x8 (k : Nat) : Nat := 2 * 4 ^ k

/-- The `2T` (24-cell) cleared Catalan moment `m2Tx24 k = 2·4^k + 16`. -/
def m2Tx24 (k : Nat) : Nat := 2 * 4 ^ k + 16

/-- The `2I` (600-cell) cleared Catalan moment
`m2Ix120 k = 2·4^k + 40 + 24 lucas2 k`. -/
def m2Ix120 (k : Nat) : Nat := 2 * 4 ^ k + 40 + 24 * lucas2 k

/-- The four-dimensional Platonic Euler, Hopf and Catalan theorem of QB.12. -/
def QB12_four_d_polytopes_hopf_and_catalan_stmt : Prop :=
  (5 + 10 = 10 + 5) ∧ (5 * 4 = 2 * 10) ∧
  (8 + 32 = 24 + 16) ∧ (8 * 6 = 2 * 24) ∧
  (16 + 24 = 32 + 8) ∧ (16 * 4 = 2 * 32) ∧
  (24 + 96 = 96 + 24) ∧ (24 * 8 = 2 * 96) ∧
  (120 + 1200 = 720 + 600) ∧ (120 * 12 = 2 * 720) ∧
  (600 + 720 = 1200 + 120) ∧ (600 * 4 = 2 * 1200) ∧
  (8 + 16 = 24) ∧ (5 * 24 = 120) ∧
  (24 = 4 * 6) ∧ (24 = 6 * 4) ∧
  (120 = 4 * 30) ∧ (120 = 6 * 20) ∧ (120 = 10 * 12) ∧
  (lucas2 0 = 2) ∧ (lucas2 1 = 3) ∧ (lucas2 2 = 7) ∧
  (lucas2 3 = 18) ∧ (lucas2 4 = 47) ∧ (lucas2 5 = 123) ∧
  (lucas2 6 = 322) ∧
  (mQ8x8 1 = 8 * 1) ∧ (mQ8x8 2 = 8 * 4) ∧ ((4 : Nat) ≠ 2) ∧
  (m2Tx24 1 = 24 * 1) ∧ (m2Tx24 2 = 24 * 2) ∧
  (m2Tx24 3 = 24 * 6) ∧ ((6 : Nat) ≠ 5) ∧
  (m2Ix120 1 = 120 * 1) ∧ (m2Ix120 2 = 120 * 2) ∧
  (m2Ix120 3 = 120 * 5) ∧ (m2Ix120 4 = 120 * 14) ∧
  (m2Ix120 5 = 120 * 42) ∧ (m2Ix120 6 = 120 * 133) ∧
  (133 = 132 + 1) ∧ (133 = 19 * 7)

/-! ## B. the symbolic Kerr ergosphere pair holonomy -/

/-- The Kerr half-turn operator `UK(cK, sK) = cK I_2 − i sK σ_3`. -/
def UK (cK sK : RatV3) : Mat2 :=
  mSub (mScale (gOfRat cK) I2) (mScale (gMul gI (gOfRat sK)) sigma3)

/-- The adjoint Kerr half-turn `UKdag(cK, sK) = cK I_2 + i sK σ_3`. -/
def UKdag (cK sK : RatV3) : Mat2 :=
  mAdd (mScale (gOfRat cK) I2) (mScale (gMul gI (gOfRat sK)) sigma3)

/-- The weak-isospin half-turn operator `UW(cW, sW) = cW I_2 − i sW σ_1`. -/
def UW (cW sW : RatV3) : Mat2 :=
  mSub (mScale (gOfRat cW) I2) (mScale (gMul gI (gOfRat sW)) sigma1)

/-- The recombined Kerr ergosphere pair-drop holonomy
`Urec = UK · (UW · UW) · UKdag`. -/
def Urec (cK sK cW sW : RatV3) : Mat2 :=
  mMul (mMul (UK cK sK) (mMul (UW cW sW) (UW cW sW))) (UKdag cK sK)

/-- The diagonal Pauli component
`a0 = (cK² + sK²)(cW² − sW²)`. -/
def a0 (cK sK cW sW : RatV3) : RatV3 :=
  qMul (qAdd (qMul cK cK) (qMul sK sK)) (qSub (qMul cW cW) (qMul sW sW))

/-- The first off-diagonal Pauli component
`a1 = −2 cW sW (cK² − sK²)`. -/
def a1 (cK sK cW sW : RatV3) : RatV3 :=
  qNeg (qMul (qOfInt 2) (qMul (qMul cW sW) (qSub (qMul cK cK) (qMul sK sK))))

/-- The second off-diagonal Pauli component
`a2 = −4 cK sK cW sW`. -/
def a2 (cK sK cW sW : RatV3) : RatV3 :=
  qNeg (qMul (qOfInt 4) (qMul (qMul cK sK) (qMul cW sW)))

/-- The Kerr ergosphere pair-holonomy theorem of QB.12. -/
def QB12_kerr_ergosphere_pair_holonomy_stmt : Prop :=
  (∀ cK sK cW sW : RatV3,
    mEq (Urec cK sK cW sW)
      (mAdd (mScale (gOfRat (a0 cK sK cW sW)) I2)
        (mAdd (mScale (gMul gI (gOfRat (a1 cK sK cW sW))) sigma1)
              (mScale (gMul gI (gOfRat (a2 cK sK cW sW))) sigma2)))) ∧
  (∀ cK sK cW sW : RatV3,
    qEq (qAdd (qMul (a0 cK sK cW sW) (a0 cK sK cW sW))
          (qAdd (qMul (a1 cK sK cW sW) (a1 cK sK cW sW))
                (qMul (a2 cK sK cW sW) (a2 cK sK cW sW))))
      (qMul
        (qMul (qAdd (qMul cK cK) (qMul sK sK))
              (qAdd (qMul cK cK) (qMul sK sK)))
        (qMul (qAdd (qMul cW cW) (qMul sW sW))
              (qAdd (qMul cW cW) (qMul sW sW))))) ∧
  (∀ cK sK cW sW : RatV3,
    qEq sK qZero → qEq (a2 cK sK cW sW) qZero) ∧
  (∀ cK sK cW sW : RatV3,
    qEq sW qZero → qEq (a2 cK sK cW sW) qZero) ∧
  (∀ cK sK cW sW : RatV3,
    qEq (qAdd (qMul cK cK) (qMul sK sK)) qOne →
    qEq (qAdd (qMul cW cW) (qMul sW sW)) qOne →
    qEq (qAdd (qMul (a0 cK sK cW sW) (a0 cK sK cW sW))
          (qAdd (qMul (a1 cK sK cW sW) (a1 cK sK cW sW))
                (qMul (a2 cK sK cW sW) (a2 cK sK cW sW)))) qOne)

/-! ## C. the cleared TM1 mixing sum rule and the icosahedral pole -/

/-- The exact sixth of the icosahedral pole `1/54`. -/
def q1d54 : RatV3 := ⟨1, 54, by decide⟩

/-- The reactor-root bracket left endpoint `223/10000`. -/
def q223d10000 : RatV3 := ⟨223, 10000, by decide⟩

/-- The reactor-root bracket right endpoint `224/10000`. -/
def q224d10000 : RatV3 := ⟨224, 10000, by decide⟩

/-- The solar-sector share `uE2sq(c) = (1/3) c²`. -/
def uE2sq (c : RatV3) : RatV3 :=
  qMul qThird (qMul c c)

/-- The reactor-sector share
`uE3sq(s, cp, sp) = (1/3) s² (cp² + sp²)`. -/
def uE3sq (s cp sp : RatV3) : RatV3 :=
  qMul qThird (qMul (qMul s s) (qAdd (qMul cp cp) (qMul sp sp)))

/-- The icosahedral quadratic `icoP(x) = 144 x² − 48 x + 1`. -/
def icoP (x : RatV3) : RatV3 :=
  qAdd (qSub (qMul (qOfInt 144) (qMul x x)) (qMul (qOfInt 48) x)) qOne

/-- The TM1 sum-rule and icosahedral-pole theorem of QB.12. -/
def QB12_tm1_sum_rule_and_icosahedral_pole_stmt : Prop :=
  (∀ c s cp sp : RatV3,
    qEq (qAdd (qMul c c) (qMul s s)) qOne →
    qEq (qAdd (qMul cp cp) (qMul sp sp)) qOne →
    qEq (qMul (qOfInt 3) (qAdd (uE2sq c) (uE3sq s cp sp))) qOne) ∧
  (∀ c13sq s13sq s12sq : RatV3,
    qEq c13sq (qSub qOne s13sq) →
    qEq (qAdd (qMul (qMul (qOfInt 3) c13sq) s12sq) (qMul (qOfInt 3) s13sq)) qOne →
    qEq (qMul (qMul (qOfInt 3) (qSub qOne s13sq)) s12sq)
        (qSub qOne (qMul (qOfInt 3) s13sq))) ∧
  (∀ c s sp : RatV3,
    qEq (qMul (qOfInt 54)
          (qMul q1d54 (qMul (qMul (qMul c c) (qMul s s)) (qMul sp sp))))
        (qMul (qMul (qMul c c) (qMul s s)) (qMul sp sp))) ∧
  (∀ c s : RatV3,
    qEq (qAdd (qMul c c) (qMul s s)) qOne →
    qEq (qMul (qMul c c) (qMul s s))
        (qMul (qMul s s) (qSub qOne (qMul s s)))) ∧
  (∀ x : RatV3,
    qEq (qSub (qMul (qSub (qMul (qOfInt 12) x) (qOfInt 2))
                    (qSub (qMul (qOfInt 12) x) (qOfInt 2))) (qOfInt 3))
        (icoP x)) ∧
  qLt qZero (icoP q223d10000) ∧
  qLt (icoP q224d10000) qZero

/-! ## D. the block cards

@block D.QB.12.1 | Four-Dimensional Platonic Data and the Catalan Moment Ledgers | Definition | Math
@type op("lucas2") : NN -> NN ; op("mQ8x8"), op("m2Tx24"), op("m2Ix120") : NN -> NN
@semantics op("lucas2")(0) := 2 ; op("lucas2")(1) := 3 ; op("lucas2")(k + 2) := 3 times op("lucas2")(k + 1) - op("lucas2")(k) ; op("mQ8x8")(k) := 2 times 4^k ; op("m2Tx24")(k) := 2 times 4^k + 16 ; op("m2Ix120")(k) := 2 times 4^k + 40 + 24 times op("lucas2")(k)
@basis D.BT.1.1, D.QB.0.3
@math The even Lucas ladder is lucas2(0) = 2, lucas2(1) = 3 and lucas2(k + 2) = 3 lucas2(k + 1) - lucas2(k), so lucas2(1..6) = (3, 7, 18, 47, 123, 322). The three cleared Catalan moment ledgers are mQ8x8(k) = 2 times 4^k, m2Tx24(k) = 2 times 4^k + 16 and m2Ix120(k) = 2 times 4^k + 40 + 24 lucas2(k). Together with the six four-dimensional Platonic solid data (V, E, F, C; d4) = (5, 10, 10, 5; 4), (8, 24, 32, 16; 6), (16, 32, 24, 8; 4), (24, 96, 96, 24; 8), (120, 720, 1200, 600; 12) and (600, 1200, 720, 120; 4), the tier verifies the four-dimensional Euler law V + F = E + C, the handshaking law V d4 = 2 E, the Hopf vertex quotients 8 + 16 = 24, 5 times 24 = 120, 24 = 4 times 6 = 6 times 4 and 120 = 4 times 30 = 6 times 20 = 10 times 12 (the thirty Clifford frames, the dodecahedron and the icosahedron), and the exact breaks of the Q_8, 2T and 2I Catalan ladders.
@phys The six four-dimensional Platonic solids are the vertex figures of the qubit cell: their Euler and handshaking laws close the 4D counts, the Hopf fibration quotients identify the 24-cell with the vertices of the 16- and 8-cells and the 600-cell with the 120-cell, and the Q_8, 2T and 2I moment ladders break at k = 2, k = 3 and k = 6 exactly where the Catalan sequence stops matching the binary-clifford moments.
@decl Qubiticks.QB12.lucas2
@decl Qubiticks.QB12.mQ8x8
@decl Qubiticks.QB12.m2Tx24
@decl Qubiticks.QB12.m2Ix120

@block T.QB.12.1 | Four-Dimensional Euler Law, Hopf Quotients, and the Catalan Breaks | Theorem | Math
@stmt 5 + 10 = 10 + 5 ; 5 times 4 = 2 times 10 ; 8 + 32 = 24 + 16 ; 8 times 6 = 2 times 24 ; 16 + 24 = 32 + 8 ; 16 times 4 = 2 times 32 ; 24 + 96 = 96 + 24 ; 24 times 8 = 2 times 96 ; 120 + 1200 = 720 + 600 ; 120 times 12 = 2 times 720 ; 600 + 720 = 1200 + 120 ; 600 times 4 = 2 times 1200 ; 8 + 16 = 24 ; 5 times 24 = 120 ; 24 = 4 times 6 ; 24 = 6 times 4 ; 120 = 4 times 30 ; 120 = 6 times 20 ; 120 = 10 times 12 ; op("lucas2")(0) = 2 ; op("lucas2")(1) = 3 ; op("lucas2")(2) = 7 ; op("lucas2")(3) = 18 ; op("lucas2")(4) = 47 ; op("lucas2")(5) = 123 ; op("lucas2")(6) = 322 ; op("mQ8x8")(1) = 8 ; op("mQ8x8")(2) = 8 times 4 ; 4 != 2 ; op("m2Tx24")(1) = 24 ; op("m2Tx24")(2) = 24 times 2 ; op("m2Tx24")(3) = 24 times 6 ; 6 != 5 ; op("m2Ix120")(1) = 120 ; op("m2Ix120")(2) = 120 times 2 ; op("m2Ix120")(3) = 120 times 5 ; op("m2Ix120")(4) = 120 times 14 ; op("m2Ix120")(5) = 120 times 42 ; op("m2Ix120")(6) = 120 times 133 ; 133 = 132 + 1 ; 133 = 19 times 7
@basis D.QB.12.1, D.BT.1.1, D.QB.0.3
@math The six four-dimensional Platonic solids satisfy the Euler law V + F = E + C and the handshaking law V d4 = 2 E: (5, 10, 10, 5; 4), (8, 24, 32, 16; 6), (16, 32, 24, 8; 4), (24, 96, 96, 24; 8), (120, 720, 1200, 600; 12) and (600, 1200, 720, 120; 4). The Hopf fiber quotients close the vertex inclusions 8 + 16 = 24, 5 times 24 = 120, 24 = 4 times 6 = 6 times 4 and 120 = 4 times 30 = 6 times 20 = 10 times 12. The even Lucas numbers are lucas2(0..6) = (2, 3, 7, 18, 47, 123, 322). The Q_8 ladder mQ8x8(k) = 2 times 4^k matches k = 1 and breaks at k = 2: mQ8x8(1) = 8 and mQ8x8(2) = 8 times 4, with 4 != 2. The 2T ladder m2Tx24(k) = 2 times 4^k + 16 matches through k = 2 and breaks at k = 3: m2Tx24(1) = 24, m2Tx24(2) = 24 times 2, m2Tx24(3) = 24 times 6, with 6 != 5. The 2I ladder m2Ix120(k) = 2 times 4^k + 40 + 24 lucas2(k) matches through k = 5 and breaks onto 133 at k = 6: m2Ix120(1..5) = 120 times (1, 2, 5, 14, 42), while m2Ix120(6) = 120 times 133 with 133 = 132 + 1 = 19 times 7.
@phys The four-dimensional Platonic solids are the vertex/edge/face/cell counts of the qubit cell's four-dimensional geometry; their Euler and handshaking laws close the 4D count, the Hopf fibration identifies the 600-cell with the 120-cell through the thirty Clifford frames, and the Q_8, 2T and 2I moment ladders break exactly where the Catalan sequence departs from the binary-clifford moment.
@proof 5 + 10 = 10 + 5 ; 5 times 4 = 2 times 10 ; 8 + 32 = 24 + 16 ; 8 times 6 = 2 times 24 ; 16 + 24 = 32 + 8 ; 16 times 4 = 2 times 32 ; 24 + 96 = 96 + 24 ; 24 times 8 = 2 times 96 ; 120 + 1200 = 720 + 600 ; 120 times 12 = 2 times 720 ; 600 + 720 = 1200 + 120 ; 600 times 4 = 2 times 1200 | [D.QB.12.1, D.BT.1.1]
@proof 8 + 16 = 24 ; 5 times 24 = 120 ; 24 = 4 times 6 ; 24 = 6 times 4 ; 120 = 4 times 30 ; 120 = 6 times 20 ; 120 = 10 times 12 | [D.QB.12.1, D.BT.1.1, D.QB.0.3]
@proof op("lucas2")(0) = 2 ; op("lucas2")(1) = 3 ; op("lucas2")(2) = 7 ; op("lucas2")(3) = 18 ; op("lucas2")(4) = 47 ; op("lucas2")(5) = 123 ; op("lucas2")(6) = 322 ; op("mQ8x8")(1) = 8 ; op("mQ8x8")(2) = 8 times 4 ; 4 != 2 ; op("m2Tx24")(1) = 24 ; op("m2Tx24")(2) = 24 times 2 ; op("m2Tx24")(3) = 24 times 6 ; 6 != 5 | [D.QB.12.1, D.BT.1.1]
@proof op("m2Ix120")(1) = 120 ; op("m2Ix120")(2) = 120 times 2 ; op("m2Ix120")(3) = 120 times 5 ; op("m2Ix120")(4) = 120 times 14 ; op("m2Ix120")(5) = 120 times 42 ; op("m2Ix120")(6) = 120 times 133 ; 133 = 132 + 1 ; 133 = 19 times 7 | [D.QB.12.1, D.BT.1.1]
@decl Qubiticks.QB12.QB12_four_d_polytopes_hopf_and_catalan

@block D.QB.12.2 | Kerr Ergosphere Holonomy Operators | Definition | Math
@type op("UK"), op("UKdag"), op("UW") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(2) ; op("Urec") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(2) ; op("a0"), op("a1"), op("a2") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("UK")(c, s) := c op("I2") - i s sigma_3 ; op("UKdag")(c, s) := c op("I2") + i s sigma_3 ; op("UW")(w, t) := w op("I2") - i t sigma_1 ; op("Urec")(c, s, w, t) := op("UK")(c, s) op("UW")(w, t) op("UW")(w, t) op("UKdag")(c, s) ; op("a0")(c, s, w, t) := (c^2 + s^2)(w^2 - t^2) ; op("a1")(c, s, w, t) := -2 w t (c^2 - s^2) ; op("a2")(c, s, w, t) := -4 c s w t
@basis D.BT.3.3, D.BT.3.4, D.QB.0.3
@math The Kerr half-turn and its adjoint are UK(c, s) = c I_2 - i s sigma_3 and UKdag(c, s) = c I_2 + i s sigma_3; the weak-isospin half-turn is UW(w, t) = w I_2 - i t sigma_1. The recombined pair-drop holonomy is Urec(c, s, w, t) = UK(c, s)(UW(w, t) UW(w, t))UKdag(c, s). Its three scalar Pauli components are a0(c, s, w, t) = (c^2 + s^2)(w^2 - t^2), a1(c, s, w, t) = -2 w t (c^2 - s^2) and a2(c, s, w, t) = -4 c s w t.
@phys UK is the Kerr half-turn about the third Pauli axis and UW the weak-isospin half-turn about the first; their pair-drop recombination Urec is the ergosphere holonomy whose diagonal part is a0 and whose off-circle charge-parity part is carried by a1 and a2.
@decl Qubiticks.QB12.UK
@decl Qubiticks.QB12.UKdag
@decl Qubiticks.QB12.UW
@decl Qubiticks.QB12.Urec
@decl Qubiticks.QB12.a0
@decl Qubiticks.QB12.a1
@decl Qubiticks.QB12.a2

@block T.QB.12.2 | Universal Kerr Pauli Decomposition, Norm Law, and CP Guards | Theorem | Math
@stmt forall c, s, w, t : bb(Q)[i] ; op("Urec")(c, s, w, t) = op("a0")(c, s, w, t) op("I2") + i op("a1")(c, s, w, t) sigma_1 + i op("a2")(c, s, w, t) sigma_2 ; forall c, s, w, t : bb(Q)[i] ; op("a0")(c, s, w, t)^2 + op("a1")(c, s, w, t)^2 + op("a2")(c, s, w, t)^2 = (c^2 + s^2)^2 (w^2 + t^2)^2 ; forall c, s, w, t : bb(Q)[i] ; (s = 0) ==> (op("a2")(c, s, w, t) = 0) ; forall c, s, w, t : bb(Q)[i] ; (t = 0) ==> (op("a2")(c, s, w, t) = 0) ; forall c, s, w, t : bb(Q)[i] ; (c^2 + s^2 = 1) and (w^2 + t^2 = 1) ==> (op("a0")(c, s, w, t)^2 + op("a1")(c, s, w, t)^2 + op("a2")(c, s, w, t)^2 = 1)
@basis D.QB.12.2, D.BT.3.3, D.BT.3.4, D.QB.0.3
@math Universally over the Gaussian shares, the recombined Kerr holonomy is the exact Pauli combination Urec(c, s, w, t) = a0(c, s, w, t) I_2 + i a1(c, s, w, t) sigma_1 + i a2(c, s, w, t) sigma_2, with zero sigma_3 component even off the unit circle. Its Pauli norm obeys a0^2 + a1^2 + a2^2 = (c^2 + s^2)^2 (w^2 + t^2)^2. The charge-parity component vanishes at zero Kerr spin, s = 0, and at zero weak asymmetry, t = 0. On both unit circles c^2 + s^2 = 1 and w^2 + t^2 = 1 the norm is exactly 1.
@phys The diagonal a0 is the off-circle m = 0 Kerr component, while a1 and a2 are the two m = 1 charge-parity components; the norm conservation is the unitary Pauli length law, and the CP guards show that the antisymmetric a2 component requires both a nonzero Kerr spin and a nonzero weak-isospin asymmetry.
@proof forall c, s, w, t : bb(Q)[i] ; op("Urec")(c, s, w, t) = op("a0")(c, s, w, t) op("I2") + i op("a1")(c, s, w, t) sigma_1 + i op("a2")(c, s, w, t) sigma_2 | [D.QB.12.2, D.BT.3.3, D.QB.0.3]
@proof forall c, s, w, t : bb(Q)[i] ; op("a0")(c, s, w, t)^2 + op("a1")(c, s, w, t)^2 + op("a2")(c, s, w, t)^2 = (c^2 + s^2)^2 (w^2 + t^2)^2 | [D.QB.12.2, D.BT.1.1, D.BT.3.3]
@proof forall c, s, w, t : bb(Q)[i] ; (s = 0) ==> (op("a2")(c, s, w, t) = 0) ; (t = 0) ==> (op("a2")(c, s, w, t) = 0) | [D.QB.12.2, D.BT.1.1]
@proof forall c, s, w, t : bb(Q)[i] ; (c^2 + s^2 = 1) and (w^2 + t^2 = 1) ==> (op("a0")(c, s, w, t)^2 + op("a1")(c, s, w, t)^2 + op("a2")(c, s, w, t)^2 = 1) | [D.QB.12.2, D.BT.1.1]
@decl Qubiticks.QB12.QB12_kerr_ergosphere_pair_holonomy

@block D.QB.12.3 | Cleared TM1 Mixing Ledger and the Icosahedral Polynomial | Definition | Math
@type op("q1d54"), op("q223d10000"), op("q224d10000") : bb(Q)[i] ; op("uE2sq") : bb(Q)[i] -> bb(Q)[i] ; op("uE3sq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("icoP") : bb(Q)[i] -> bb(Q)[i]
@semantics op("q1d54") := 1/54 ; op("q223d10000") := 223/10000 ; op("q224d10000") := 224/10000 ; op("uE2sq")(c) := (1/3) c^2 ; op("uE3sq")(s, p, q) := (1/3) s^2 (p^2 + q^2) ; op("icoP")(x) := 144 x^2 - 48 x + 1
@basis D.BT.1.1, D.BT.3.3, D.QB.11.3
@math The solar-sector share is uE2sq(c) = (1/3) c^2 and the reactor-sector share is uE3sq(s, p, q) = (1/3) s^2 (p^2 + q^2). The exact sixth is q1d54 = 1/54, and the two strict bracket endpoints are q223d10000 = 223/10000 and q224d10000 = 224/10000. The icosahedral reactor polynomial is icoP(x) = 144 x^2 - 48 x + 1.
@phys The TM1 mixing sum rule is the exact |U_e2|^2 + |U_e3|^2 = 1/3 relation of the solar and reactor angles; the Jarlskog invariant is the 54 J^2 law, and the reactor angle sits at the icosahedral pole (2 - sqrt(3))/12, bracketed strictly by 223/10000 and 224/10000.
@decl Qubiticks.QB12.q1d54
@decl Qubiticks.QB12.q223d10000
@decl Qubiticks.QB12.q224d10000
@decl Qubiticks.QB12.uE2sq
@decl Qubiticks.QB12.uE3sq
@decl Qubiticks.QB12.icoP

@block T.QB.12.3 | TM1 Sum Rule, Jarlskog Law, and the Icosahedral Reactor Pole | Theorem | Math
@stmt forall c, s, p, q : bb(Q)[i] ; (c^2 + s^2 = 1) and (p^2 + q^2 = 1) ==> (3 times (op("uE2sq")(c) + op("uE3sq")(s, p, q)) = 1) ; forall u, v, r : bb(Q)[i] ; (u = 1 - v) and (3 u r + 3 v = 1) ==> (3 times (1 - v) r = 1 - 3 v) ; forall c, s, p : bb(Q)[i] ; 54 times ((1/54) c^2 s^2 p^2) = c^2 s^2 p^2 ; forall c, s : bb(Q)[i] ; (c^2 + s^2 = 1) ==> (c^2 s^2 = s^2 (1 - s^2)) ; forall x : bb(Q)[i] ; (12 x - 2)^2 - 3 = 144 x^2 - 48 x + 1 ; op("icoP")(op("q223d10000")) > 0 ; op("icoP")(op("q224d10000")) < 0
@basis D.QB.12.3, D.BT.1.1, D.QB.11.3
@math Assuming c^2 + s^2 = 1 and p^2 + q^2 = 1, the cleared TM1 sum rule is 3 times (uE2sq(c) + uE3sq(s, p, q)) = 1, i.e. |U_e2|^2 + |U_e3|^2 = 1/3. Assuming u = 1 - v and 3 u r + 3 v = 1, the cleared solar-reactor identity is 3 times (1 - v) r = 1 - 3 v. The cleared Jarlskog squared law is 54 times ((1/54) c^2 s^2 p^2) = c^2 s^2 p^2, and on the circle c^2 + s^2 = 1 it is c^2 s^2 = s^2 (1 - s^2). The icosahedral quadratic factors exactly as (12 x - 2)^2 - 3 = 144 x^2 - 48 x + 1, and the strict rational bracket icoP(223/10000) > 0, icoP(224/10000) < 0 places the reactor root strictly in (223/10000, 224/10000).
@proof forall c, s, p, q : bb(Q)[i] ; (c^2 + s^2 = 1) and (p^2 + q^2 = 1) ==> (3 times (op("uE2sq")(c) + op("uE3sq")(s, p, q)) = 1) | [D.QB.12.3, D.BT.1.1]
@proof forall u, v, r : bb(Q)[i] ; (u = 1 - v) and (3 u r + 3 v = 1) ==> (3 times (1 - v) r = 1 - 3 v) | [D.QB.12.3, D.BT.1.1, D.QB.11.3]
@proof forall c, s, p : bb(Q)[i] ; 54 times ((1/54) c^2 s^2 p^2) = c^2 s^2 p^2 ; forall c, s : bb(Q)[i] ; (c^2 + s^2 = 1) ==> (c^2 s^2 = s^2 (1 - s^2)) | [D.QB.12.3, D.BT.1.1]
@proof forall x : bb(Q)[i] ; (12 x - 2)^2 - 3 = 144 x^2 - 48 x + 1 ; op("icoP")(op("q223d10000")) > 0 ; op("icoP")(op("q224d10000")) < 0 | [D.QB.12.3, D.BT.1.1]
@decl Qubiticks.QB12.QB12_tm1_sum_rule_and_icosahedral_pole

-/

end QB12

end Qubiticks
