import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT7_MultiQuarkSimplexAndClusters_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec

/-!
Era 2 - Strata 6 (Isotopic) - IT.10 - unified nuclear binding closure:
SPEC (definitions and statements).

Pure `RatV3` and `Nat` algebra: the discrete 3D lattice bond count with the
K4 topological excess, the Kerr-shell valence modulation with the QB7 magic
shell ladder, and the stride-pairing open-floodgates closure at A = 5 with
the isotopic pairing isolation and the unbound-gap predicates. Zero floats,
zero division, zero square roots.

  IT10_lattice_bonds_and_k4_topological_excess_stmt
        the universal `e3DL` expansion, the volume-surface law, the exact
        rational bracket on 4^(2/3), and the K4 topological excess.
  IT10_kerr_qb7_shell_modulation_and_magic_ladder_stmt
        the mid-shell reflection and square completion of `shMod`, the boundary
        values, the QB7 magic shell capacities and the doubly-magic sums.
  IT10_open_floodgates_asymptotics_and_pairing_isolation_stmt
        the A = 5 stride extension with the Geps5 and gDel5 closures, the
        monotone share chain, the isotopic 3-point pairing isolation and the
        unbound-gap predicates.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT10

open Qubiticks

/-! ## A. the discrete lattice bond count -/

/-- The discrete 3D lattice bond count `e3DL(L) = 3 L^2 (L - 1)`. -/
def e3DL (L : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 3) (qMul L L)) (qSub L qOne)

/-- The share `5/2`. -/
def q5_2 : RatV3 := ⟨5, 2, by decide⟩

/-- The share `13/5`. -/
def q13_5 : RatV3 := ⟨13, 5, by decide⟩

/-- The share `9/2`. -/
def q9_2 : RatV3 := ⟨9, 2, by decide⟩

/-- The share `3/2`. -/
def q3_2 : RatV3 := ⟨3, 2, by decide⟩

/-- The lattice bond theorem of IT.10: the universal expansion
`e3DL(L) = 3 L^3 - 3 L^2`, the volume-surface law
`3 L^3 (u/3) - 3 L^2 (v/3) = u L^3 - v L^2`, the exact rational bracket
`(5/2)^3 < 16 < (13/5)^3`, and the K4 topological excess identities
`3 (4 - 5/2) = 9/2`, `6 - 9/2 = 3/2` and `9/2 < 6`. -/
def IT10_lattice_bonds_and_k4_topological_excess_stmt : Prop :=
  (∀ L : RatV3,
    qEq (e3DL L)
      (qSub (qMul (qOfInt 3) (qMul (qMul L L) L))
        (qMul (qOfInt 3) (qMul L L)))) ∧
  (∀ L u v : RatV3,
    qEq
      (qSub
        (qMul (qMul (qOfInt 3) (qMul (qMul L L) L)) (qMul u qThird))
        (qMul (qMul (qOfInt 3) (qMul L L)) (qMul v qThird)))
      (qSub (qMul u (qMul (qMul L L) L)) (qMul v (qMul L L)))) ∧
  (qLt (qMul q5_2 (qMul q5_2 q5_2)) (qOfInt 16) ∧
   qLt (qOfInt 16) (qMul q13_5 (qMul q13_5 q13_5)) ∧
   125 < 128 ∧ 2000 < 2197 ∧
   5 ^ 3 = 125 ∧ 2 ^ 3 = 8 ∧ 13 ^ 3 = 2197 ∧
   16 * 8 = 128 ∧ 16 * 125 = 2000) ∧
  (qEq (qMul (qOfInt 3) (qSub (qOfInt 4) q5_2)) q9_2 ∧
   qEq (qSub (qOfInt 6) q9_2) q3_2 ∧
   qLt q9_2 (qOfInt 6))

/-! ## B. the Kerr-shell modulation and the magic ladder -/

/-- The pair share `wPair(f) = 4 f (1 - f)`. -/
def wPair (f : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 4) f) (qSub qOne f)

/-- The Kerr-shell valence modulation `shMod(f) = 1/2 - wPair(f)`. -/
def shMod (f : RatV3) : RatV3 :=
  qSub qHalf (wPair f)

/-- The QB7 magic boundary map: the three 3D shells followed by the five
spin-orbit closures. -/
def magicBound : Nat → Nat
  | 0 => Qubiticks.QB7.shell4D 0
  | 1 => Qubiticks.QB7.shell4D 1
  | 2 => Qubiticks.QB7.shell4D 2
  | 3 => Qubiticks.QB7.magicSO 2
  | 4 => Qubiticks.QB7.magicSO 3
  | 5 => Qubiticks.QB7.magicSO 4
  | 6 => Qubiticks.QB7.magicSO 5
  | 7 => Qubiticks.QB7.magicSO 6
  | _ => 0

/-- The eight magic boundaries. -/
def magicBounds : List Nat :=
  [magicBound 0, magicBound 1, magicBound 2, magicBound 3,
   magicBound 4, magicBound 5, magicBound 6, magicBound 7]

/-- The seven magic capacities, the successive boundary differences. -/
def magicCaps : List Nat :=
  [magicBound 1 - magicBound 0,
   magicBound 2 - magicBound 1,
   magicBound 3 - magicBound 2,
   magicBound 4 - magicBound 3,
   magicBound 5 - magicBound 4,
   magicBound 6 - magicBound 5,
   magicBound 7 - magicBound 6]

/-- The Kerr-shell and magic-ladder theorem of IT.10: the universal mid-shell
reflection `shMod(1 - f) = shMod(f)`, the exact square completion
`shMod(f) = 4 (f - 1/2)^2 - 1/2`, the four boundary values, the seven magic
capacities between the eight QB7 boundaries, and the five doubled
doubly-magic boundary sums `36 < 40 < 60 < 130 < 178`. -/
def IT10_kerr_qb7_shell_modulation_and_magic_ladder_stmt : Prop :=
  (∀ f : RatV3,
    qEq (shMod (qSub qOne f)) (shMod f)) ∧
  (∀ f : RatV3,
    qEq (shMod f)
      (qSub
        (qMul (qOfInt 4)
          (qMul (qSub f qHalf) (qSub f qHalf)))
        qHalf)) ∧
  (qEq (shMod qZero) qHalf ∧
   qEq (shMod qOne) qHalf ∧
   qEq (shMod qHalf) (qNeg qHalf) ∧
   qEq (qAdd (shMod qZero) (shMod qHalf)) qZero) ∧
  (magicCaps = [6, 12, 8, 22, 32, 44, 58] ∧
   magicBounds = [2, 8, 20, 28, 50, 82, 126, 184] ∧
   (6 + 12) + (6 + 12) = 36 ∧
   (12 + 8) + (12 + 8) = 40 ∧
   (8 + 22) + (8 + 22) = 60 ∧
   (22 + 32) + (32 + 44) = 130 ∧
   (32 + 44) + (44 + 58) = 178 ∧
   36 < 40 ∧ 40 < 60 ∧ 60 < 130 ∧ 130 < 178)

/-! ## C. the open-floodgates asymptotics and pairing isolation -/

/-- The all-baryon `A = 5` shell factor `Geps5 = 1401400`. -/
def geps5 : Nat := 1401400

/-- The `A = 5` excess `gDel5 = strideG 15 - geps5`. -/
def gDel5 : Nat := 25750725

/-- The share `147/155`. -/
def q147_155 : RatV3 := ⟨147, 155, by decide⟩

/-- The neutron separation share `sNeut(B_A, B_p) = B_A - B_p`. -/
def sNeut (BA Bprev : RatV3) : RatV3 := qSub BA Bprev

/-- The two-alpha breakup share `qTwoAlpha(B_8, B_4) = 2 B_4 - B_8`. -/
def qTwoAlpha (B8 B4 : RatV3) : RatV3 :=
  qSub (qMul (qOfInt 2) B4) B8

/-- The open-floodgates asymptotics and pairing-isolation theorem of IT.10:
the `A = 5` stride value `strideG 15 = 27152125`, the `Geps5` factorial
closure, the `gDel5` excess and its `147/155` share, the AT4 boundary values,
the monotone share chain `0 < 3/5 < 9/11 < 387/427 < 147/155 < 1`, the
two universal fixed-Z isotopic 3-point pairing identities, and the two
unbound-gap equivalences for `sNeut` and `qTwoAlpha`. -/
def IT10_open_floodgates_asymptotics_and_pairing_isolation_stmt : Prop :=
  (Qubiticks.IT7.strideG 15 = 27152125 ∧
   geps5 = 1401400 ∧
   Qubiticks.AT4.factN 5 * 6 ^ 5 * geps5 = Qubiticks.AT4.factN 15 ∧
   gDel5 = 25750725 ∧
   gDel5 = Qubiticks.IT7.strideG 15 - geps5 ∧
   gDel5 * 155 = 147 * Qubiticks.IT7.strideG 15 ∧
   Qubiticks.AT4.Geps 1 = 1 ∧
   Qubiticks.AT4.Geps 2 = 10 ∧
   Qubiticks.AT4.Geps 3 = 280 ∧
   Qubiticks.AT4.Geps 4 = 15400 ∧
   qLt qZero Qubiticks.IT7.q3_5 ∧
   qLt Qubiticks.IT7.q3_5 Qubiticks.IT7.q9_11 ∧
   qLt Qubiticks.IT7.q9_11 Qubiticks.IT7.q387_427 ∧
   qLt Qubiticks.IT7.q387_427 q147_155 ∧
   qLt q147_155 qOne) ∧
  (∀ B0 dB Dp : RatV3,
    qEq
      (qAdd
        (qSub (qAdd B0 Dp) (qMul (qOfInt 2) (qAdd B0 dB)))
        (qAdd (qAdd B0 (qMul (qOfInt 2) dB)) Dp))
      (qMul (qOfInt 2) Dp)) ∧
  (∀ B0 dB Dp : RatV3,
    qEq
      (qAdd
        (qSub (qSub B0 Dp) (qMul (qOfInt 2) (qAdd B0 dB)))
        (qSub (qAdd B0 (qMul (qOfInt 2) dB)) Dp))
      (qNeg (qMul (qOfInt 2) Dp))) ∧
  (∀ BA Bprev : RatV3,
    (qLt (sNeut BA Bprev) qZero ↔ qLt BA Bprev)) ∧
  (∀ B8 B4 : RatV3,
    (qLt qZero (qTwoAlpha B8 B4) ↔
      qLt B8 (qMul (qOfInt 2) B4)))

/-!
## E. the block cards

@block D.IT.10.1 | Lattice Bond Shares and the Topological Excess | Definition | Math
@type op("e3DL") : bb(Q)[i] -> bb(Q)[i] ; op("q5_2"), op("q13_5"), op("q9_2"), op("q3_2") : bb(Q)[i]
@semantics op("e3DL")(L) := 3 (L^2) (L - 1) ; op("q5_2") := 5/2 ; op("q13_5") := 13/5 ; op("q9_2") := 9/2 ; op("q3_2") := 3/2
@basis D.BT.1.1, D.BT.3.3
@math The discrete 3D lattice bond count is e3DL(L) = 3 L^2 (L - 1), equal to 3 L^3 - 3 L^2. The concrete shares are 5/2, 13/5, 9/2 and 3/2.
@phys A three-dimensional cubic lattice of side L has L^3 sites and 3 L^2 (L - 1) nearest-neighbour bonds: 3 L^2 bonds per layer across L - 1 layer gaps. Dividing the volume and surface coefficients by three yields the liquid-drop volume-surface law u L^3 - v L^2. For the tetrahedral K4 simplex with four vertices the six bonds exceed the lattice count at the four-nucleon volume by more than 3/2. Standard Math (standard liquid-drop and lattice bond formulas; ref in docs/STANDARD_MATH_REFS.md): the liquid-drop volume-surface law is the standard macroscopic nuclear readout evaluated on the corpus AT4, QB7 and QB14 shares.
@decl Qubiticks.IT10.e3DL
@decl Qubiticks.IT10.q5_2
@decl Qubiticks.IT10.q13_5
@decl Qubiticks.IT10.q9_2
@decl Qubiticks.IT10.q3_2

@block T.IT.10.1 | Lattice Bonds, the 4^(2/3) Bracket and the K4 Excess | Theorem | Math
@stmt forall L : bb(Q)[i] ; op("e3DL")(L) = 3 (L^3) - 3 (L^2) ; forall L, u, v : bb(Q)[i] ; 3 (L^3) (u/3) - 3 (L^2) (v/3) = u (L^3) - v (L^2) ; (5/2)^3 < 16 ; 16 < (13/5)^3 ; 125 < 128 ; 2000 < 2197 ; 5^3 = 125 ; 2^3 = 8 ; 13^3 = 2197 ; 16 times 8 = 128 ; 16 times 125 = 2000 ; 3 (4 - 5/2) = 9/2 ; 6 - 9/2 = 3/2 ; 9/2 < 6
@basis D.IT.10.1, D.BT.1.1, D.BT.3.3
@math Universally over the shares, e3DL(L) = 3 L^3 - 3 L^2, so 3 L^3 (u/3) - 3 L^2 (v/3) = u L^3 - v L^2. The exact rational bracket is (5/2)^3 < 16 < (13/5)^3, cleared as 125 < 128 and 2000 < 2197 with 5^3 = 125, 2^3 = 8, 13^3 = 2197, 16 times 8 = 128 and 16 times 125 = 2000. The K4 excess arithmetic is 3 (4 - 5/2) = 9/2, 6 - 9/2 = 3/2 and 9/2 < 6.
@phys The edge count 3 L^2 (L - 1) is exact for the cubic lattice: each of the L layers carries 2 L (L - 1) in-plane bonds and there are 2 L^2 vertical bonds between adjacent layers, giving 3 L^2 (L - 1). The bracket 5/2 < 4^(2/3) < 13/5 bounds the four-nucleon effective length; hence the lattice count 12 - 3 (4^(2/3)) is at most 9/2, and the six K4 simplex bonds exceed it by at least 6 - 9/2 = 3/2.
@proof forall L : bb(Q)[i] ; op("e3DL")(L) = 3 (L^3) - 3 (L^2) ; forall L, u, v : bb(Q)[i] ; 3 (L^3) (u/3) - 3 (L^2) (v/3) = u (L^3) - v (L^2) | [D.IT.10.1, D.BT.1.1, D.BT.3.3]
@proof (5/2)^3 < 16 ; 16 < (13/5)^3 ; 125 < 128 ; 2000 < 2197 ; 5^3 = 125 ; 2^3 = 8 ; 13^3 = 2197 ; 16 times 8 = 128 ; 16 times 125 = 2000 | [D.IT.10.1, D.BT.1.1]
@proof 3 (4 - 5/2) = 9/2 ; 6 - 9/2 = 3/2 ; 9/2 < 6 | [D.IT.10.1, D.BT.1.1]
@decl Qubiticks.IT10.IT10_lattice_bonds_and_k4_topological_excess

@block D.IT.10.2 | Kerr-Shell Valence Modulation and the Magic Ladder | Definition | Math
@type op("wPair"), op("shMod") : bb(Q)[i] -> bb(Q)[i] ; op("magicBound") : NN -> NN ; op("magicCaps"), op("magicBounds") : [NN]
@semantics op("wPair")(f) := 4 f (1 - f) ; op("shMod")(f) := 1/2 - op("wPair")(f) ; op("magicBound")(0) := op("shell4D")(0) ; op("magicBound")(1) := op("shell4D")(1) ; op("magicBound")(2) := op("shell4D")(2) ; op("magicBound")(3) := op("magicSO")(2) ; op("magicBound")(4) := op("magicSO")(3) ; op("magicBound")(5) := op("magicSO")(4) ; op("magicBound")(6) := op("magicSO")(5) ; op("magicBound")(7) := op("magicSO")(6) ; op("magicBound")(n) := 0 (else) ; op("magicBounds") := [op("magicBound")(0), op("magicBound")(1), op("magicBound")(2), op("magicBound")(3), op("magicBound")(4), op("magicBound")(5), op("magicBound")(6), op("magicBound")(7)] ; op("magicCaps") := [op("magicBound")(1) - op("magicBound")(0), op("magicBound")(2) - op("magicBound")(1), op("magicBound")(3) - op("magicBound")(2), op("magicBound")(4) - op("magicBound")(3), op("magicBound")(5) - op("magicBound")(4), op("magicBound")(6) - op("magicBound")(5), op("magicBound")(7) - op("magicBound")(6)]
@basis D.BT.1.1, D.QB.7.3
@math The Kerr-shell valence modulation is wPair(f) = 4 f (1 - f) and shMod(f) = 1/2 - wPair(f). The QB7 magic boundaries are the three 3D shells shell4D(0), shell4D(1), shell4D(2) followed by the five spin-orbit closures magicSO(2), magicSO(3), magicSO(4), magicSO(5), magicSO(6); the seven capacities are the successive differences of these eight boundaries.
@phys Standard Math (standard liquid-drop and lattice bond formulas; ref in docs/STANDARD_MATH_REFS.md): the Kerr-shell valence modulation template and the empirical doubly-magic nuclide labels (16O, 40Ca, 56Ni, 132Sn, 208Pb) are standard nuclear-shell readouts evaluated on the QB.7 boundaries; the shell modulation shMod is symmetric under particle-hole exchange f -> 1 - f and completes to 4 (f - 1/2)^2 - 1/2; its unique minimum is -1/2 at mid-shell, and its maxima +1/2 occur at the magic closures f = 0 and f = 1. The eight QB7 boundaries 2, 8, 20, 28, 50, 82, 126, 184 give the seven capacities 6, 12, 8, 22, 32, 44, 58; the doubled doubly-magic boundary sums 36, 40, 60, 130, 178 increase strictly from oxygen-16 through lead-208.
@decl Qubiticks.IT10.wPair
@decl Qubiticks.IT10.shMod
@decl Qubiticks.IT10.magicBound
@decl Qubiticks.IT10.magicBounds
@decl Qubiticks.IT10.magicCaps

@block T.IT.10.2 | Mid-Shell Reflection, Square Completion and the Magic Ladder | Theorem | Math
@stmt forall f : bb(Q)[i] ; op("shMod")(1 - f) = op("shMod")(f) ; forall f : bb(Q)[i] ; op("shMod")(f) = 4 (f - 1/2)^2 - 1/2 ; op("shMod")(0) = 1/2 ; op("shMod")(1) = 1/2 ; op("shMod")(1/2) = -1/2 ; op("shMod")(0) + op("shMod")(1/2) = 0 ; op("magicCaps") = [6, 12, 8, 22, 32, 44, 58] ; op("magicBounds") = [2, 8, 20, 28, 50, 82, 126, 184] ; (6 + 12) + (6 + 12) = 36 ; (12 + 8) + (12 + 8) = 40 ; (8 + 22) + (8 + 22) = 60 ; (22 + 32) + (32 + 44) = 130 ; (32 + 44) + (44 + 58) = 178 ; 36 < 40 < 60 < 130 < 178
@basis D.IT.10.2, D.BT.1.1, D.QB.7.3
@math Universally over the shares, shMod(1 - f) = shMod(f) and shMod(f) = 4 (f - 1/2)^2 - 1/2. The boundary values are shMod(0) = 1/2, shMod(1) = 1/2, shMod(1/2) = -1/2 and shMod(0) + shMod(1/2) = 0. The magic capacities equal [6, 12, 8, 22, 32, 44, 58] and the boundaries equal [2, 8, 20, 28, 50, 82, 126, 184]. The doubled doubly-magic sums are (6 + 12) + (6 + 12) = 36 for oxygen-16, (12 + 8) + (12 + 8) = 40 for calcium-40, (8 + 22) + (8 + 22) = 60 for nickel-56, (22 + 32) + (32 + 44) = 130 for tin-132, and (32 + 44) + (44 + 58) = 178 for lead-208, with 36 < 40 < 60 < 130 < 178.
@phys Standard Math (standard liquid-drop and lattice bond formulas; ref in docs/STANDARD_MATH_REFS.md): the Kerr-shell valence modulation template and the empirical doubly-magic nuclide labels (16O, 40Ca, 56Ni, 132Sn, 208Pb) are standard nuclear-shell readouts evaluated on the QB.7 boundaries; the reflection symmetry makes mid-shell the extremum: the square completion shows shMod has the unique minimum -1/2 at f = 1/2 and the maxima +1/2 at the magic closures, so pairing is strongest at mid-shell and vanishes at closed shells. The capacities between the QB7 boundaries reproduce the familiar nuclear shell gaps 2, 6, 12, 8, 22, 32, 44, 58, and the strict chain 36 < 40 < 60 < 130 < 178 orders the doubly-magic boundary sums from oxygen-16 to lead-208.
@proof forall f : bb(Q)[i] ; op("shMod")(1 - f) = op("shMod")(f) ; forall f : bb(Q)[i] ; op("shMod")(f) = 4 (f - 1/2)^2 - 1/2 | [D.IT.10.2, D.BT.1.1]
@proof op("shMod")(0) = 1/2 ; op("shMod")(1) = 1/2 ; op("shMod")(1/2) = -1/2 ; op("shMod")(0) + op("shMod")(1/2) = 0 | [D.IT.10.2, D.BT.1.1]
@proof op("magicCaps") = [6, 12, 8, 22, 32, 44, 58] ; op("magicBounds") = [2, 8, 20, 28, 50, 82, 126, 184] | [D.IT.10.2, D.QB.7.3]
@proof (6 + 12) + (6 + 12) = 36 ; (12 + 8) + (12 + 8) = 40 ; (8 + 22) + (8 + 22) = 60 ; (22 + 32) + (32 + 44) = 130 ; (32 + 44) + (44 + 58) = 178 ; 36 < 40 < 60 < 130 < 178 | [D.IT.10.2, D.QB.7.3]
@decl Qubiticks.IT10.IT10_kerr_qb7_shell_modulation_and_magic_ladder

@block D.IT.10.3 | Open-Floodgates Shares and Pairing Isolation | Definition | Math
@type op("geps5"), op("gDel5") : NN ; op("q147_155") : bb(Q)[i] ; op("sNeut"), op("qTwoAlpha") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("geps5") := 1401400 ; op("gDel5") := 25750725 ; op("q147_155") := 147/155 ; op("sNeut")(B_A, B_p) := B_A - B_p ; op("qTwoAlpha")(B_8, B_4) := 2 B_4 - B_8
@basis D.BT.1.1, D.IT.7.3, D.AT.4.1
@math The A = 5 all-baryon shell factor is geps5 = 1401400, the excess is gDel5 = 25750725 and the reduced share is q147_155 = 147/155. The neutron separation is sNeut(B_A, B_p) = B_A - B_p and the two-alpha breakup is qTwoAlpha(B_8, B_4) = 2 B_4 - B_8.
@phys At A = 5 a shell factor 1401400 is the continuation of the AT4 Geps sequence past A = 4; strideG(15) = 27152125 and the excess gDel5 = 25750725 gives the reduced open-floodgates share 147/155. The neutron separation share and the two-alpha breakup share turn the negative separation and positive breakup signs into simple binding-energy inequalities.
@decl Qubiticks.IT10.geps5
@decl Qubiticks.IT10.gDel5
@decl Qubiticks.IT10.q147_155
@decl Qubiticks.IT10.sNeut
@decl Qubiticks.IT10.qTwoAlpha

@block T.IT.10.3 | The A = 5 Stride Closure, Pairing Isolation and Unbound Gaps | Theorem | Math
@stmt op("strideG")(15) = 27152125 ; op("geps5") = 1401400 ; op("factN")(5) times 6^5 times op("geps5") = op("factN")(15) ; op("gDel5") = 25750725 ; op("gDel5") = op("strideG")(15) - op("geps5") ; op("gDel5") times 155 = 147 times op("strideG")(15) ; op("Geps")(1) = 1 ; op("Geps")(2) = 10 ; op("Geps")(3) = 280 ; op("Geps")(4) = 15400 ; 0 < 3/5 ; 3/5 < 9/11 ; 9/11 < 387/427 ; 387/427 < 147/155 ; 147/155 < 1 ; forall B_0, d, D_p : bb(Q)[i] ; (B_0 + D_p) - 2 (B_0 + d) + (B_0 + 2 d + D_p) = 2 D_p ; forall B_0, d, D_p : bb(Q)[i] ; (B_0 - D_p) - 2 (B_0 + d) + (B_0 + 2 d - D_p) = -(2 D_p) ; forall B_A, B_p : bb(Q)[i] ; (op("sNeut")(B_A, B_p) < 0 <=> B_A < B_p) ; forall B_8, B_4 : bb(Q)[i] ; (0 < op("qTwoAlpha")(B_8, B_4) <=> B_8 < 2 B_4)
@basis D.IT.10.3, D.BT.1.1, D.IT.7.3, D.AT.4.1
@math The A = 5 stride closure reads strideG(15) = 27152125, geps5 = 1401400, factN(5) times 6^5 times geps5 = factN(15), gDel5 = 25750725, gDel5 = strideG(15) - geps5 and gDel5 times 155 = 147 times strideG(15). The AT4 boundary values are Geps(1) = 1, Geps(2) = 10, Geps(3) = 280 and Geps(4) = 15400. The strict chain is 0 < 3/5 < 9/11 < 387/427 < 147/155 < 1. Universally, the even and odd fixed-Z isotopic 3-point sums are (B_0 + D_p) - 2 (B_0 + d) + (B_0 + 2 d + D_p) = 2 D_p and (B_0 - D_p) - 2 (B_0 + d) + (B_0 + 2 d - D_p) = -(2 D_p). The unbound predicates are sNeut(B_A, B_p) < 0 <=> B_A < B_p and 0 < qTwoAlpha(B_8, B_4) <=> B_8 < 2 B_4.
@phys The A = 5 row closes the open-floodgates table: 5! times 6^5 times 1401400 equals 15!, so geps5 is the A = 5 member of the AT4 Geps sequence; the excess over strideG(15) reduces to the share 147/155, and the chain 3/5 < 9/11 < 387/427 < 147/155 < 1 shows the monotone approach to one. The 3-point second differences isolate the deuteron/alpha pairing share Dp in fixed-Z isotopic chains, and the separation and breakup predicates identify 5He and 8Be as unbound when the relevant binding difference has the negative sign. Standard Math (standard liquid-drop and lattice bond formulas; ref in docs/STANDARD_MATH_REFS.md): the fixed-Z three-point pairing template and the separation/breakup predicates are standard macroscopic nuclear readouts evaluated on the corpus AT4, QB7 and QB14 shares.
@proof op("strideG")(15) = 27152125 ; op("geps5") = 1401400 ; op("factN")(5) times 6^5 times op("geps5") = op("factN")(15) ; op("gDel5") = 25750725 ; op("gDel5") = op("strideG")(15) - op("geps5") ; op("gDel5") times 155 = 147 times op("strideG")(15) ; op("Geps")(1) = 1 ; op("Geps")(2) = 10 ; op("Geps")(3) = 280 ; op("Geps")(4) = 15400 | [D.IT.10.3, D.IT.7.3, D.AT.4.1]
@proof 0 < 3/5 ; 3/5 < 9/11 ; 9/11 < 387/427 ; 387/427 < 147/155 ; 147/155 < 1 | [D.IT.10.3, D.IT.7.3, D.BT.1.1]
@proof forall B_0, d, D_p : bb(Q)[i] ; (B_0 + D_p) - 2 (B_0 + d) + (B_0 + 2 d + D_p) = 2 D_p ; forall B_0, d, D_p : bb(Q)[i] ; (B_0 - D_p) - 2 (B_0 + d) + (B_0 + 2 d - D_p) = -(2 D_p) | [D.IT.10.3, D.BT.1.1]
@proof forall B_A, B_p : bb(Q)[i] ; (op("sNeut")(B_A, B_p) < 0 <=> B_A < B_p) ; forall B_8, B_4 : bb(Q)[i] ; (0 < op("qTwoAlpha")(B_8, B_4) <=> B_8 < 2 B_4) | [D.IT.10.3, D.BT.1.1]
@decl Qubiticks.IT10.IT10_open_floodgates_asymptotics_and_pairing_isolation

-/

end IT10

end Qubiticks
