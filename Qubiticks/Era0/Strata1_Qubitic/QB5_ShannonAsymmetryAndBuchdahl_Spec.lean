import Qubiticks.Era0.Strata1_Qubitic.QB3_CartanClosureAndVacuumDrop_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.5 — SPEC: the Shannon asymmetry and the
Buchdahl–Koide ambient ladder.

The tier states two exact things and nothing else.

  * The 2T-twirled Werner state that QB.3 took apart quadratically has an
    *asymmetric* Shannon content.  At the matter floor the eigenvalues are
    `(0, 1/3, 1/3, 1/3)`, so the live ratio against the circular `1/4` is
    exactly `4/3`, which is the log argument of `D(rho(0) || rho_circ)`.  At the
    `2:1` boundary they are `(1/2, 1/6, 1/6, 1/6)`, at ratios `2` once and `2/3`
    three times; the ratio product is `2 * (2/3) = 4/3` while the total weight
    is unit on both sides, so `2 D(rho(1/2) || rho_circ) = ln(4/3)`.  That
    doubling is what QB.3's symmetric quadratic negentropy `nez(0) = nez(1/2) =
    1/6` cannot see.

  * The two directed relative entropies at the boundary differ by an exact
    rational.  Clearing the uniform reference turns each direction into one log
    argument: forward `4 * (4/3)^2 = 16/9`, reverse `(1/2) * (3/2)^3 = 27/16`.
    The comparison `256 > 243` is an integer one with integer margin `13`, and
    the rational gap is `16/9 - 27/16 = 13/144`.  No transcendental enters.

  * The Buchdahl–Koide ambient ladder is `eps_q(c) = c/4`, `Omega^2(c) = 1 - c`,
    the matter weight cleared as `(1 + c + c^2) w = 1`, and
    `W_pair(c) = c (1 - c)`, read at the five canonical landmarks
    `c = 0, 1/2, 2/3, 8/9, 1`.  The quark share is strictly increasing along the
    ladder and the matter weight strictly decreasing, so no two landmarks share
    a weight and the pair weight vanishes at exactly the two ends.

Every share is exact and every comparison is integer-cleared.  The tier is
Init-only: no `Finset`, no `Nat.choose`, no decision procedure that branches on
a proposition.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace QB5

open Qubiticks

/-! ## A. the exact Werner spectrum against the circular vacuum -/

/-- The vector-share eigenvalue `p` of the 2T-twirled Werner state
`rho(p) = ((1-p)/3) Pi_R + p Pi_V`. -/
def wVec (p : RatV3) : RatV3 := p

/-- The reflection eigenvalue `(1 - p)/3`, carried in threefold multiplicity. -/
def wRef (p : RatV3) : RatV3 := qMul (qSub qOne p) qThird

/-- The ratio of an eigenvalue against the circular share `1/4`, written as
multiplication by four: `e / (1/4) = 4 e`.  No division is ever taken. -/
def ratioC (e : RatV3) : RatV3 := qMul qFour e

/-- The total vector population of a share. -/
def vecW (p : RatV3) : RatV3 := p

/-- The total reflection population of a share: three copies of `(1-p)/3`. -/
def refW (p : RatV3) : RatV3 := qSub qOne p

/-- Two thirds, as an exact share. -/
def qTwoThirds : RatV3 := ⟨2, 3, by decide⟩

/-- Three halves, as an exact share. -/
def qThreeHalvesQB5 : RatV3 := ⟨3, 2, by decide⟩

/-- The forward log argument of the directional read, cleared of the `1/4`:
`4 * 2 * 2 * (2/3) * (2/3) = 16/9 = (4/3)^2`. -/
def klForwardArg : RatV3 :=
  qMul (ratioC (wVec qHalf))
       (qMul (ratioC (wRef qHalf)) (qMul (ratioC (wVec qHalf)) (ratioC (wRef qHalf))))

/-- The reverse log argument of the directional read: `(1/2) * (3/2)^3 = 27/16`. -/
def klReverseArg : RatV3 :=
  qMul qHalf (qMul qThreeHalvesQB5 (qMul qThreeHalvesQB5 qThreeHalvesQB5))

/-- The common log argument of the symmetric read at the matter floor: `4/3`,
the argument of `D(rho(0) || rho_circ) = ln(4/3) = Sigma_B`. -/
def klFloorArg : RatV3 := ratioC (wRef qZero)

/-- The `2:1` Shannon relative-entropy asymmetry together with the exact
directional splitting.  The floor spectrum `(0, 1/3, 1/3, 1/3)` has live ratio
`4/3` and unit reflection weight; the boundary spectrum `(1/2, 1/6, 1/6, 1/6)`
has ratios `2` once and `2/3` three times, unit total weight, and ratio product
`4/3`; the two directional arguments are `16/9` and `27/16`, compared by
`256 > 243` with integer margin `13` and rational gap `13/144`. -/
def QB5_shannon_2_to_1_and_directional_kl_stmt : Prop :=
  qEq (wVec qZero) qZero ∧
  qEq (wRef qZero) qThird ∧
  qEq (vecW qZero) qZero ∧
  qEq (refW qZero) qOne ∧
  qEq (wVec qHalf) qHalf ∧
  qEq (wRef qHalf) (⟨1, 6, by decide⟩ : RatV3) ∧
  qEq (ratioC (wRef qZero)) (⟨4, 3, by decide⟩ : RatV3) ∧
  qEq klFloorArg (⟨4, 3, by decide⟩ : RatV3) ∧
  qEq (ratioC (wVec qHalf)) qTwo ∧
  qEq (ratioC (wRef qHalf)) qTwoThirds ∧
  qEq (qMul (ratioC (wVec qHalf)) (ratioC (wRef qHalf)))
      (⟨4, 3, by decide⟩ : RatV3) ∧
  qEq (vecW qHalf) (refW qHalf) ∧
  qEq (qMul qTwo (refW qHalf)) qOne ∧
  qEq (qAdd (vecW qHalf) (qMul qThree (wRef qHalf))) qOne ∧
  qEq klForwardArg (⟨16, 9, by decide⟩ : RatV3) ∧
  qEq (qMul (⟨4, 3, by decide⟩ : RatV3) (⟨4, 3, by decide⟩ : RatV3))
      (⟨16, 9, by decide⟩ : RatV3) ∧
  qEq klReverseArg (⟨27, 16, by decide⟩ : RatV3) ∧
  (16 * 16 = 256) ∧
  (9 * 27 = 243) ∧
  (16 * 16 > 9 * 27) ∧
  (16 * 16 - 9 * 27 = 13) ∧
  qEq (qSub (⟨16, 9, by decide⟩ : RatV3) (⟨27, 16, by decide⟩ : RatV3))
      (⟨13, 144, by decide⟩ : RatV3) ∧
  (16 * 9 = 144) ∧
  (256 - 243 = 13)

/-! ## B. the Buchdahl–Koide ambient ladder -/

/-- The quark share of a compactness: `eps_q(c) = c/4`. -/
def epsQ (c : RatV3) : RatV3 := qMul c qQuarter

/-- The lapse square of a compactness: `Omega^2(c) = 1 - c`. -/
def omSq (c : RatV3) : RatV3 := qSub qOne c

/-- The matter-weight denominator `1 + c + c^2`. -/
def wArg (c : RatV3) : RatV3 := qAdd qOne (qAdd c (qMul c c))

/-- The division-free matter-weight predicate `(1 + c + c^2) w = 1`. -/
def wMatC (c w : RatV3) : Prop := qEq (qMul (wArg c) w) qOne

/-- The pair weight `W_pair(c) = c (1 - c)`. -/
def wPairC (c : RatV3) : RatV3 := qMul c (qSub qOne c)

/-- The matter floor `c = 0`. -/
def cFloor : RatV3 := qZero

/-- The Janus balance `c = 1/2`. -/
def cJanus : RatV3 := qHalf

/-- The photon sphere `c = 2/3`. -/
def cPhoton : RatV3 := qTwoThirds

/-- The GR Buchdahl limit `c = 8/9`. -/
def cBuchdahl : RatV3 := ⟨8, 9, by decide⟩

/-- The event horizon `c = 1`. -/
def cHorizon : RatV3 := qOne

/-- The five landmark matter weights, listed so that the ladder's strict
anti-monotonicity is a statement about exact shares rather than a search. -/
def w1 : RatV3 := qOne

def w4_7 : RatV3 := ⟨4, 7, by decide⟩

def w9_19 : RatV3 := ⟨9, 19, by decide⟩

def w81_217 : RatV3 := ⟨81, 217, by decide⟩

def w1_3 : RatV3 := ⟨1, 3, by decide⟩

/-- The ambient ladder at the five canonical compactness landmarks.  The floor
`c = 0` reads `(0, 1, 1, 0)`; the Janus balance `c = 1/2` reads
`(1/8, 1/2, 4/7, 1/4)` with the quark share equal to the neutrino step and the
pair weight at its unique peak; the photon sphere `c = 2/3` reads
`(1/6, 1/3, 9/19, 2/9)`; the GR Buchdahl limit `c = 8/9` reads
`(2/9, 1/9, 81/217, 8/81)` with the quark share equal to the lepton step and
the lapse square equal to the squared third; and the horizon `c = 1` reads
`(1/4, 0, 1/3, 0)`.  The quark share is strictly increasing across the ladder,
the matter weight is strictly decreasing, and the pair weight is positive only
at the three interior landmarks. -/
def QB5_buchdahl_koide_and_ambient_ladder_stmt : Prop :=
  qEq (epsQ cFloor) qZero ∧
  qEq (omSq cFloor) qOne ∧
  wMatC cFloor w1 ∧
  qEq (wPairC cFloor) qZero ∧
  qEq (epsQ cJanus) (⟨1, 8, by decide⟩ : RatV3) ∧
  qEq (epsQ cJanus) QB2.deltaNu ∧
  qEq (omSq cJanus) qHalf ∧
  wMatC cJanus w4_7 ∧
  qEq (wPairC cJanus) qQuarter ∧
  qEq (epsQ cPhoton) (⟨1, 6, by decide⟩ : RatV3) ∧
  qEq (omSq cPhoton) (⟨1, 3, by decide⟩ : RatV3) ∧
  wMatC cPhoton w9_19 ∧
  qEq (wPairC cPhoton) (⟨2, 9, by decide⟩ : RatV3) ∧
  qEq (epsQ cBuchdahl) (⟨2, 9, by decide⟩ : RatV3) ∧
  qEq (epsQ cBuchdahl) QB2.deltaL ∧
  qEq (omSq cBuchdahl) (⟨1, 9, by decide⟩ : RatV3) ∧
  wMatC cBuchdahl w81_217 ∧
  qEq (wPairC cBuchdahl) (⟨8, 81, by decide⟩ : RatV3) ∧
  qEq (epsQ cHorizon) qQuarter ∧
  qEq (omSq cHorizon) qZero ∧
  wMatC cHorizon w1_3 ∧
  qEq (wPairC cHorizon) qZero ∧
  qLt qZero (epsQ cJanus) ∧
  qLt (epsQ cJanus) (epsQ cPhoton) ∧
  qLt (epsQ cPhoton) (epsQ cBuchdahl) ∧
  qLt (epsQ cBuchdahl) (epsQ cHorizon) ∧
  qEq (epsQ cBuchdahl) (⟨2, 9, by decide⟩ : RatV3) ∧
  qLt (⟨1, 3, by decide⟩ : RatV3) w81_217 ∧
  qLt w81_217 w9_19 ∧
  qLt w9_19 w4_7 ∧
  qLt w4_7 w1 ∧
  qLt (wPairC cPhoton) (wPairC cJanus) ∧
  qLt qZero (wPairC cPhoton)

/-! ## C. the block cards

@block D.QB.5.1 | Werner Spectrum Ratios and the Ambient Ladder | Definition | Math
@type op("wVec"), op("wRef"), op("vecW"), op("refW") : bb(Q)[i] -> bb(Q)[i] ; op("ratioC"), op("epsQ"), op("omSq"), op("wArg"), op("wPairC") : bb(Q)[i] -> bb(Q)[i] ; op("wMatC") : bb(Q)[i] -> bb(Q)[i] -> bb(B) ; op("klForwardArg"), op("klReverseArg"), op("klFloorArg") : bb(Q)[i] ; op("qTwoThirds"), op("qThreeHalves") : bb(Q)[i] ; op("cFloor"), op("cJanus"), op("cPhoton"), op("cBuchdahl"), op("cHorizon") : bb(Q)[i] ; op("w1"), op("w4_7"), op("w9_19"), op("w81_217"), op("w1_3") : bb(Q)[i]
@semantics op("wVec")(p) := p ; op("wRef")(p) := (1 - p)/3 ; op("ratioC")(e) := 4 e ; op("vecW")(p) := p ; op("refW")(p) := 1 - p ; op("epsQ")(c) := c/4 ; op("omSq")(c) := 1 - c ; op("wArg")(c) := 1 + c + c^2 ; op("wMatC")(c, w) := (1 + c + c^2) w = 1 ; op("wPairC")(c) := c (1 - c) ; op("klForwardArg") := op("ratioC")(op("wVec")(1/2)) op("ratioC")(op("wRef")(1/2)) op("ratioC")(op("wVec")(1/2)) op("ratioC")(op("wRef")(1/2)) ; op("klReverseArg") := (1/2) (3/2)^3 ; op("klFloorArg") := op("ratioC")(op("wRef")(0)) ; op("cFloor") := 0 ; op("cJanus") := 1/2 ; op("cPhoton") := 2/3 ; op("cBuchdahl") := 8/9 ; op("cHorizon") := 1
@basis D.QB.3.1, D.QB.2.1, D.BT.1.1
@math The Werner state of the pair carries one vector eigenvalue and three reflection eigenvalues; against the circular quarter their ratios are four times the eigenvalues, so every log argument is an exact share and no logarithm is ever taken. The ambient compactness family reads the quark share as a quarter of the compactness, the lapse square as its complement, the matter weight as the reciprocal of the Koide denominator one plus c plus c squared, and the pair weight as the compactness times its complement.
@phys The reflection-to-vector balance is the matter-antimatter readout of the pair, and the ambient ladder is the compactness scale along which that readout is evaluated.
@decl Qubiticks.QB5.wVec
@decl Qubiticks.QB5.wRef
@decl Qubiticks.QB5.ratioC
@decl Qubiticks.QB5.vecW
@decl Qubiticks.QB5.refW
@decl Qubiticks.QB5.qTwoThirds
@decl Qubiticks.QB5.qThreeHalvesQB5
@decl Qubiticks.QB5.klForwardArg
@decl Qubiticks.QB5.klReverseArg
@decl Qubiticks.QB5.klFloorArg
@decl Qubiticks.QB5.epsQ
@decl Qubiticks.QB5.omSq
@decl Qubiticks.QB5.wArg
@decl Qubiticks.QB5.wMatC
@decl Qubiticks.QB5.wPairC
@decl Qubiticks.QB5.cFloor
@decl Qubiticks.QB5.cJanus
@decl Qubiticks.QB5.cPhoton
@decl Qubiticks.QB5.cBuchdahl
@decl Qubiticks.QB5.cHorizon
@decl Qubiticks.QB5.w1
@decl Qubiticks.QB5.w4_7
@decl Qubiticks.QB5.w9_19
@decl Qubiticks.QB5.w81_217
@decl Qubiticks.QB5.w1_3

@block T.QB.5.1 | Shannon Two to One Asymmetry and Directional Divergence | Theorem | Math
@stmt op("ratioC")(op("wRef")(0)) = 4/3 ; op("ratioC")(op("wVec")(1/2)) = 2 ; op("ratioC")(op("wRef")(1/2)) = 2/3 ; op("vecW")(1/2) = op("refW")(1/2) ; op("klForwardArg") = 16/9 ; op("klReverseArg") = 27/16 ; 16 times 16 > 9 times 27 ; 16 times 16 - 9 times 27 = 13
@basis D.QB.5.1, D.QB.2.1
@math The floor ratios give four thirds, the boundary ratios give two and two thirds with equal total weight on the two sides, and their product is again four thirds, so the boundary read is exactly half the floor read. The two directions at the boundary give sixteen ninths and twenty seven sixteenths, and their comparison is the integer comparison two hundred fifty six against two hundred forty three with integer margin thirteen and exact gap thirteen over one hundred forty four.
@phys The Shannon content of the pair is not even about the vacuum share: the quadratic negentropy of the previous tier cannot separate the floor from the boundary, while the relative entropy doubles exactly.
@proof op("ratioC")(op("wRef")(0)) = 4/3 ; op("vecW")(1/2) = op("refW")(1/2) | [D.QB.5.1]
@proof op("klForwardArg") = 16/9 ; 16 times 16 = 256 | [D.QB.5.1]
@proof op("klReverseArg") = 27/16 ; 9 times 27 = 243 | [D.QB.5.1]
@proof 16 times 16 - 9 times 27 = 13 ; 16 times 9 = 144 | [D.QB.5.1, D.QB.2.1]
@decl Qubiticks.QB5.QB5_shannon_2_to_1_and_directional_kl

@block T.QB.5.2 | Buchdahl Koide Ambient Ladder | Theorem | Math
@stmt op("epsQ")(0) = 0 ; op("epsQ")(1/2) = 1/8 ; op("epsQ")(2/3) = 1/6 ; op("epsQ")(8/9) = 2/9 ; op("epsQ")(1) = 1/4 ; op("wMatC")(8/9, 81/217) ; op("wPairC")(1/2) = 1/4 ; 0 < 1/8 < 1/6 < 2/9 < 1/4
@basis D.QB.5.1, D.QB.2.1
@math Across the five landmarks the quark share reads nothing, one eighth, one sixth, two ninths and one quarter, strictly increasing, while the matter weight reads one, four sevenths, nine nineteenths, eighty one over two hundred seventeen and one third, strictly decreasing, and the pair weight vanishes at the two ends and peaks at one quarter at the Janus balance.
@phys The compactness ladder is the scale on which the quark share climbs from nothing to a quarter while the matter share falls, and the pair weight is maximal exactly where the two are balanced.
@proof op("epsQ")(1/2) = 1/8 ; op("epsQ")(8/9) = 2/9 | [D.QB.5.1]
@proof op("wMatC")(1/2, 4/7) ; op("wMatC")(8/9, 81/217) | [D.QB.5.1]
@proof op("wPairC")(1/2) = 1/4 ; op("wPairC")(1) = 0 | [D.QB.5.1, D.QB.2.1]
@decl Qubiticks.QB5.QB5_buchdahl_koide_and_ambient_ladder
-/

end QB5

end Qubiticks
