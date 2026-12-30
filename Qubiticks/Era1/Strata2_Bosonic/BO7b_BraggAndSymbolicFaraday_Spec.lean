import Qubiticks.Era1.Strata2_Bosonic.BO7_CarrierGraphAndRadiativeOptima_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.7b — SPEC: Gaussian Bragg selection.

The Gaussian-unit phase character summed over the four polytope vertex sets, with
exact destructive cancellation on the two selected wave vectors and the surviving
24-cell amplitude of modulus four.

Every object is an exact Gaussian share.  No trigonometric function, no square
root, no measured value enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO7b

open Qubiticks

/-! ## A. the polytope vertex sets -/

/-- A lattice vertex, written as four integer coordinates. -/
abbrev Vtx := Int × Int × Int × Int

/-- The four vertices of the K4 simplex. -/
def k4 : List Vtx := [(1, 1, 1, 1), (1, -1, -1, -1), (-1, 1, -1, -1), (-1, -1, 1, -1)]

/-- The eight vertices of the Q3 cube. -/
def q3 : List Vtx := [(1,1,1,1),(1,1,1,-1),(1,1,-1,1),(1,1,-1,-1),(1,-1,1,1),(1,-1,1,-1),(1,-1,-1,1),(1,-1,-1,-1)]

/-- The sixteen vertices of the hypercube, written as the eight of Q3 and their
negatives. -/
def hc16 : List Vtx := q3 ++ q3.map (fun v => (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2))

/-- The twenty-four vertices of the D4 24-cell: the twelve permutations of
`(+-1, +-1, 0, 0)` with both signs, in the first-coordinate-positive half plus
their negatives. -/
def dc24 : List Vtx :=
  [(1,1,0,0),(1,-1,0,0),(1,0,1,0),(1,0,-1,0),(1,0,0,1),(1,0,0,-1),
   (0,1,1,0),(0,1,-1,0),(0,1,0,1),(0,1,0,-1),(0,0,1,1),(0,0,1,-1),
   (-1,1,0,0),(-1,-1,0,0),(-1,0,1,0),(-1,0,-1,0),(-1,0,0,1),(-1,0,0,-1),
   (0,-1,1,0),(0,-1,-1,0),(0,-1,0,1),(0,-1,0,-1),(0,0,-1,1),(0,0,-1,-1)]

/-! ## B. the Gaussian-unit phase character -/

/-- A Gaussian unit is one of the four exact values `1, i, -1, -i`, encoded by its
quarter-turn index. -/
def unit (k : Int) : GaussianRat :=
  if k = 0 then (qOne, qZero) else if k = 1 then (qZero, qOne)
    else if k = 2 then (qNeg qOne, qZero) else (qZero, qNeg qOne)

/-- The Gaussian product. -/
def gMulB (z w : GaussianRat) : GaussianRat :=
  (qSub (qMul z.1 w.1) (qMul z.2 w.2), qAdd (qMul z.1 w.2) (qMul z.2 w.1))

/-- The character contribution of one coordinate: `phi^1 = phi`, `phi^0 = 1` and
`phi^-1 = conj phi` for the exact quarter-turn phases used here. -/
def unitPow (phi : GaussianRat) (a : Int) : GaussianRat :=
  if a = 0 then (qOne, qZero) else if a = 1 then phi else (phi.1, qNeg phi.2)

/-- The phase character `chi(v, phi) = prod_a phi_a^{v_a}`. -/
def chi (v : Vtx) (phi : Vtx) : GaussianRat :=
  gMulB (gMulB (unitPow (unit phi.1) v.1) (unitPow (unit phi.2.1) v.2.1))
    (gMulB (unitPow (unit phi.2.2.1) v.2.2.1) (unitPow (unit phi.2.2.2) v.2.2.2))

/-- The Gaussian sum over a vertex set. -/
def bragg (vs : List Vtx) (phi : Vtx) : GaussianRat :=
  vs.foldr (fun v acc => gAdd (chi v phi) acc) (qZero, qZero)

/-- The squared modulus of a Gaussian share. -/
def mod2 (z : GaussianRat) : RatV3 := qAdd (qMul z.1 z.1) (qMul z.2 z.2)

/-- The two selected wave vectors: `W = (i, i, 1, 1)` and `J2 = (-1, i, 1, 1)`, in
quarter-turn coordinates. -/
def Wv : Vtx := (1, 1, 0, 0)
def J2v : Vtx := (2, 1, 0, 0)

/-- The exact Gaussian Bragg selection.  On both selected wave vectors the K4, Q3
and hypercube amplitudes cancel destructively, while the 24-cell amplitude
survives with the opposite signs `+4` and `-4` and squared modulus `16 = C_q`. -/
def BO7b_gaussian_bragg_selection_stmt : Prop :=
  gEq (bragg k4 Wv) (qZero, qZero) ∧
  gEq (bragg q3 Wv) (qZero, qZero) ∧
  gEq (bragg hc16 Wv) (qZero, qZero) ∧
  gEq (bragg dc24 Wv) (qFour, qZero) ∧
  gEq (bragg k4 J2v) (qZero, qZero) ∧
  gEq (bragg q3 J2v) (qZero, qZero) ∧
  gEq (bragg hc16 J2v) (qZero, qZero) ∧
  gEq (bragg dc24 J2v) (qNeg qFour, qZero) ∧
  qEq (mod2 (bragg dc24 Wv)) (qOfInt 16) ∧
  qEq (mod2 (bragg dc24 J2v)) (qOfInt 16)

/-! ## D. the block cards

@block D.BO.7b.1 | Polytope Vertices and the Gaussian Phase Character | Definition | Math
@type op("k4"), op("q3"), op("hc16"), op("dc24") : bb(Z) ; op("unit") : bb(Z) -> bb(Q)[i] ; op("gMulB") : bb(Q)[i] -> bb(Q)[i] -> bb(Q)[i] ; op("unitPow") : bb(Q)[i] -> bb(Z) -> bb(Q)[i] ; op("chi") : bb(Z) -> bb(Z) -> bb(Q)[i] ; op("bragg") : bb(Z) -> bb(Z) -> bb(Q)[i] ; op("mod2") : bb(Q)[i] -> bb(Q)[i] ; op("Wv"), op("J2v") : bb(Z)
@semantics op("k4") := [(1, 1, 1, 1), (1, -1, -1, -1), (-1, 1, -1, -1), (-1, -1, 1, -1)] ; op("q3") := [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)] ; op("hc16") := op("q3") union (-op("q3")) ; op("dc24") := op("hc16") union [(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)] ; op("unit")(k) := i^k ; op("gMulB")(z, w) := z dot.c w ; op("unitPow")(phi, a) := op("gMulB")(op("unitPow")(phi, a - 1), phi) ; op("chi")(v, phi) := op("unitPow")(phi, v_1 + v_2 + v_3 + v_4) ; op("bragg")(S, phi) := sum_(v in S) op("chi")(v, phi) ; op("mod2")(z) := op("Re")(z)^2 + op("Im")(z)^2 ; op("Wv") := (1, 1, 0, 0) ; op("J2v") := (2, 1, 0, 0)
@basis D.BT.1.1, D.BT.3.3
@math The four polytope vertex sets are the K4 simplex, the Q3 cube, the polar hypercube and the twenty-four cell. The character of a vertex is the product of the four coordinate phases, each an exact quarter-turn Gaussian unit read as phi, one or the conjugate of phi, and the Bragg amplitude is the Gaussian sum of that character over the vertex list. The squared modulus is the sum of the two squared shares.
@phys The two selected wave vectors are the W vector with two imaginary coordinates and the J2 vector with one real reversal; the phase character evaluated there is the discrete Fourier amplitude of the polytope vertex set.
@decl Qubiticks.BO7b.k4
@decl Qubiticks.BO7b.q3
@decl Qubiticks.BO7b.hc16
@decl Qubiticks.BO7b.dc24
@decl Qubiticks.BO7b.unit
@decl Qubiticks.BO7b.gMulB
@decl Qubiticks.BO7b.unitPow
@decl Qubiticks.BO7b.chi
@decl Qubiticks.BO7b.bragg
@decl Qubiticks.BO7b.mod2
@decl Qubiticks.BO7b.Wv
@decl Qubiticks.BO7b.J2v

@block T.BO.7b.1 | Gaussian Bragg Selection on the Twenty-Four Cell | Theorem | Math
@stmt op("bragg")(op("k4"), op("Wv")) = 0 ; op("bragg")(op("q3"), op("Wv")) = 0 ; op("bragg")(op("hc16"), op("Wv")) = 0 ; op("bragg")(op("dc24"), op("Wv")) = 4 ; op("bragg")(op("k4"), op("J2v")) = 0 ; op("bragg")(op("q3"), op("J2v")) = 0 ; op("bragg")(op("hc16"), op("J2v")) = 0 ; op("bragg")(op("dc24"), op("J2v")) = -4 ; op("mod2")(op("bragg")(op("dc24"), op("Wv"))) = 16 ; op("mod2")(op("bragg")(op("dc24"), op("J2v"))) = 16
@basis D.BO.7b.1, D.BT.1.1
@math On the W vector the K4, Q3 and hypercube amplitudes cancel exactly to zero while the twenty-four cell survives at plus four; on the J2 vector the same three vanish and the twenty-four cell survives at minus four. The squared modulus of the surviving amplitude is sixteen in both cases.
@phys The Bragg selection is exact: the two low-symmetry polytopes cancel destructively on the selected wave vectors and only the maximally symmetric twenty-four cell diffracts, with intensity sixteen equal to the pair capacity.
@proof op("bragg")(op("k4"), op("Wv")) = 0 | [D.BO.7b.1]
@proof op("bragg")(op("q3"), op("Wv")) = 0 = op("bragg")(op("hc16"), op("Wv")) | [D.BO.7b.1]
@proof op("bragg")(op("dc24"), op("Wv")) = 4 = -op("bragg")(op("dc24"), op("J2v")) | [D.BO.7b.1]
@proof op("mod2")(op("bragg")(op("dc24"), op("Wv"))) = 16 = op("mod2")(op("bragg")(op("dc24"), op("J2v"))) | [D.BO.7b.1, D.BT.1.1]
@decl Qubiticks.BO7b.BO7b_gaussian_bragg_selection
-/

end BO7b

end Qubiticks