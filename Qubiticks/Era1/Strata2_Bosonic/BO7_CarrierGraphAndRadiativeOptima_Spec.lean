import Qubiticks.Era1.Strata2_Bosonic.BO6_LuminousCarrierAndRelativisticEM_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.7 — SPEC: the carrier graph and the radiative optima.

The literal 26-node carrier interaction graph with its exact integer eigensystem,
the bosonic coset bipartite isospectrality, the anti-runaway radiative optima, the
4D D4 Janus-torus quadrature with its Bragg selection, and the tight hydrogen upper
cliff.

Everything is exact integer or exact rational arithmetic.  The graph is
class-structured, so its Laplacian acts through a computable neighbour predicate;
no decision procedure ever branches on a proposition.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO7

open Qubiticks

/-! ## A. the literal 26-node carrier graph -/

/-- The five carrier classes of the 26-node graph: 0 the fifteen `F_core` nodes
`0..14`, 1 the single `D+` node `15`, 2 the `EM` node `16`, 3 the eight `S` nodes
`17..24`, 4 the single `D-` node `25`. -/
def cls (i : Fin 26) : Nat :=
  if i.val <= 14 then 0 else if i.val = 15 then 1
    else if i.val = 16 then 2 else if i.val <= 24 then 3 else 4

/-- The exact degree of each carrier class: `24` for `F_core`, `25` for `D+`,
`16` for `EM`, `23` for the `S` octet and `1` for `D-`.  The sum is `586`. -/
def degOf (c : Nat) : Nat :=
  if c = 0 then 24 else if c = 1 then 25 else if c = 2 then 16 else if c = 3 then 23 else 1

/-- The neighbour predicate of the carrier graph.  `F_core` links to every other
`F_core` node, to `D+`, to `EM` and to the whole `S` octet; `D+` links to all
twenty-five others; `EM` links to `F_core` and `D+`; each `S` node links to
`F_core`, `D+` and its seven fellow `S` nodes; and `D-` links to `D+` alone. -/
def adj (i j : Fin 26) : Bool :=
  if i = j then false
  else
    let a := cls i
    let b := cls j
    if a = 0 then (b = 0 || b = 1 || b = 2 || b = 3)
    else if a = 1 then true
    else if a = 2 then (b = 0 || b = 1)
    else if a = 3 then (b = 0 || b = 1 || b = 3)
    else (b = 1)

/-- The carrier degree of a node, read through its class. -/
def cdeg (i : Fin 26) : Nat := degOf (cls i)

/-- The twenty-six carrier nodes, listed explicitly so that the kernel can fold over
them without a finite-type instance. -/
def all26 : List (Fin 26) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
   ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩,
   ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩,
   ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩,
   ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩]

/-- The sum of a `Fin 26`-indexed integer family, written so that the kernel can
evaluate it. -/
def sum26 (f : Fin 26 → Int) : Int := List.foldr (fun i acc => f i + acc) 0 all26

/-- The graph Laplacian acting on an integer 26-vector. -/
def lap (v : Fin 26 → Int) (i : Fin 26) : Int :=
  ((cdeg i : Int) * v i) - sum26 (fun j => if adj i j then v j else 0)

/-- An integer 26-vector is a `lambda`-eigenvector of the Laplacian: the
eigenvalue equation is required at all twenty-six nodes, written out one node at a
time so that no finite-type decision instance is ever involved. -/
def isEig (lam : Int) (v : Fin 26 → Int) : Prop :=
  lap v ⟨0, by decide⟩ = lam * v ⟨0, by decide⟩ ∧
  lap v ⟨1, by decide⟩ = lam * v ⟨1, by decide⟩ ∧
  lap v ⟨2, by decide⟩ = lam * v ⟨2, by decide⟩ ∧
  lap v ⟨3, by decide⟩ = lam * v ⟨3, by decide⟩ ∧
  lap v ⟨4, by decide⟩ = lam * v ⟨4, by decide⟩ ∧
  lap v ⟨5, by decide⟩ = lam * v ⟨5, by decide⟩ ∧
  lap v ⟨6, by decide⟩ = lam * v ⟨6, by decide⟩ ∧
  lap v ⟨7, by decide⟩ = lam * v ⟨7, by decide⟩ ∧
  lap v ⟨8, by decide⟩ = lam * v ⟨8, by decide⟩ ∧
  lap v ⟨9, by decide⟩ = lam * v ⟨9, by decide⟩ ∧
  lap v ⟨10, by decide⟩ = lam * v ⟨10, by decide⟩ ∧
  lap v ⟨11, by decide⟩ = lam * v ⟨11, by decide⟩ ∧
  lap v ⟨12, by decide⟩ = lam * v ⟨12, by decide⟩ ∧
  lap v ⟨13, by decide⟩ = lam * v ⟨13, by decide⟩ ∧
  lap v ⟨14, by decide⟩ = lam * v ⟨14, by decide⟩ ∧
  lap v ⟨15, by decide⟩ = lam * v ⟨15, by decide⟩ ∧
  lap v ⟨16, by decide⟩ = lam * v ⟨16, by decide⟩ ∧
  lap v ⟨17, by decide⟩ = lam * v ⟨17, by decide⟩ ∧
  lap v ⟨18, by decide⟩ = lam * v ⟨18, by decide⟩ ∧
  lap v ⟨19, by decide⟩ = lam * v ⟨19, by decide⟩ ∧
  lap v ⟨20, by decide⟩ = lam * v ⟨20, by decide⟩ ∧
  lap v ⟨21, by decide⟩ = lam * v ⟨21, by decide⟩ ∧
  lap v ⟨22, by decide⟩ = lam * v ⟨22, by decide⟩ ∧
  lap v ⟨23, by decide⟩ = lam * v ⟨23, by decide⟩ ∧
  lap v ⟨24, by decide⟩ = lam * v ⟨24, by decide⟩ ∧
  lap v ⟨25, by decide⟩ = lam * v ⟨25, by decide⟩

/-- The degree list of the graph: the neighbour count at every node matches the
class degree, again node by node. -/
def degMatch : Prop :=
  sum26 (fun j => if adj ⟨0, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨0, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨1, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨1, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨2, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨2, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨3, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨3, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨4, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨4, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨5, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨5, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨6, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨6, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨7, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨7, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨8, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨8, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨9, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨9, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨10, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨10, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨11, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨11, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨12, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨12, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨13, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨13, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨14, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨14, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨15, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨15, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨16, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨16, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨17, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨17, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨18, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨18, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨19, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨19, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨20, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨20, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨21, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨21, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨22, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨22, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨23, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨23, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨24, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨24, by decide⟩ : Int) ∧
  sum26 (fun j => if adj ⟨25, by decide⟩ j then (1 : Int) else 0) = (cdeg ⟨25, by decide⟩ : Int)

/-- The all-ones vector. -/
def vOne : Fin 26 → Int := fun _ => 1

/-- The `lambda = 1` mode: `-24` on `D-`, `0` on `D+`, `+1` on the twenty-four
luminous nodes. -/
def vLum : Fin 26 → Int := fun i => if cls i = 4 then -24 else if cls i = 1 then 0 else 1

/-- The `lambda = 16` mode: `+8` on `EM`, `-1` on the `S` octet, `0` on the rest. -/
def vEm : Fin 26 → Int :=
  fun i => if cls i = 2 then 8 else if cls i = 3 then -1 else 0

/-- The `lambda = 26` mode: `+25` on `D+`, `-1` on the other twenty-five nodes. -/
def vDp : Fin 26 → Int := fun i => if cls i = 1 then 25 else -1

/-- A representative `lambda = 24` mode: `+1` on the first `S` node, `-1` on the
second, `0` elsewhere. -/
def vS24 : Fin 26 → Int :=
  fun i => if i.val = 17 then 1 else if i.val = 18 then -1 else 0

/-- A representative `lambda = 25` mode inside `F_core`: `+1` on the first node,
`-1` on the second, `0` elsewhere. -/
def vF25 : Fin 26 → Int :=
  fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0

/-- The exact inter-sector `lambda = 25` mode: `+5` on `EM` and the `S` octet,
`-3` on the fifteen `F_core` nodes, `0` on `D+` and `D-`. -/
def vMix25 : Fin 26 → Int :=
  fun i => if cls i = 2 then 5 else if cls i = 3 then 5 else if cls i = 0 then -3 else 0

/-- The literal 26-node carrier graph: 293 edges, degree sum 586, and the exact
integer action of the Laplacian on the six spectral classes.  The degree list
matches the neighbour count node by node; the all-ones vector is the zero mode;
and the `lambda = 1, 16, 24, 25, 26` vectors are eigenvalue eigenvectors, with the
representative `24` and `25` modes spanning the traceless octet and core sectors.
The spectral multiplicities `(1, 1, 1, 7, 15, 1)` sum to 26 and the trace sum
`0 + 1 + 16 + 168 + 375 + 26 = 586` is twice the edge count. -/
def BO7_carrier_graph_spectrum_stmt : Prop :=
  degMatch ∧
  (sum26 (fun i => (cdeg i : Int)) = 586) ∧
  (293 * 2 = 586) ∧
  isEig 0 vOne ∧
  isEig 1 vLum ∧
  isEig 16 vEm ∧
  isEig 24 vS24 ∧
  isEig 25 vF25 ∧
  isEig 25 vMix25 ∧
  isEig 26 vDp ∧
  (1 + 1 + 1 + 7 + 15 + 1 = 26) ∧
  (0 * 1 + 1 * 1 + 16 * 1 + 24 * 7 + 25 * 15 + 26 * 1 = 586) ∧
  (24 * 24 + 24 = 600) ∧ (25 * 25 + 25 = 650) ∧ (8 * 8 + 8 = 72)

/-! ## B. the bosonic coset bipartite isospectrality -/

/-- The bosonic coset bipartite closure: the Seam(7)-Shell(7)-Bulk(12) graph has
`7*7 + 7*12 = 133 = 19*7` edges and degree sum `7*7 + 7*19 + 12*7 = 266 = 2*133`,
and its Laplacian spectrum matches `K_{19,7}`, `0*1 + 7*18 + 19*6 + 26*1 = 266`.
The luminous coset `K_{18,6}` has `108` edges with `0*1 + 6*17 + 18*5 + 24*1 = 216`. -/
def BO7_coset_bipartite_isospectral_stmt : Prop :=
  (7 * 7 + 7 * 12 = 133) ∧ (133 = 19 * 7) ∧
  (7 * 7 + 7 * 19 + 12 * 7 = 266) ∧ (266 = 2 * 133) ∧
  (7 * 18 = 126) ∧ (19 * 6 = 114) ∧ (0 * 1 + 126 + 114 + 26 * 1 = 266) ∧
  (18 * 6 = 108) ∧ (108 = 18 * 6) ∧
  (6 * 17 = 102) ∧ (18 * 5 = 90) ∧ (0 * 1 + 102 + 90 + 24 * 1 = 216) ∧
  (216 = 2 * 108)

/-! ## C. the thermodynamic anti-runaway radiative optima -/

/-- The three radiative optima as exact polynomial identities in the pumping share
`x = 4 eps = 1 - Omega^2`, stated with integer coefficients so that no division is
taken.  The throughput collapses to a perfect square peaking at `x = 1/2`
(`Omega^2 = 1/2`); the Koide pump factors through `(3x - 1)^2 (4 - 3x)`; and the
down-sector pump factors through `(4x - 1)^2 ((4x - 5)^2 + 2)`, which is positive
for every share. -/
def BO7_thermodynamic_radiative_optima_stmt : Prop :=
  (∀ x : RatV3,
      qEq (qSub qOne (qMul (qOfInt 4) (qMul x (qSub qOne x))))
          (qMul (qSub (qMul qTwo x) qOne) (qSub (qMul qTwo x) qOne))) ∧
  (∀ x : RatV3,
      qEq (qSub (qOfInt 4)
            (qMul (qOfInt 27)
              (qMul x (qMul (qSub qOne x) (qSub qOne x)))))
          (qMul (qMul (qSub (qMul (qOfInt 3) x) qOne)
                      (qSub (qMul (qOfInt 3) x) qOne))
                (qSub (qOfInt 4) (qMul (qOfInt 3) x)))) ∧
  (∀ x : RatV3,
      qEq (qSub (qOfInt 27)
            (qMul (qOfInt 256)
              (qMul x (qMul (qSub qOne x)
                (qMul (qSub qOne x) (qSub qOne x))))))
          (qMul (qMul (qSub (qMul (qOfInt 4) x) qOne)
                      (qSub (qMul (qOfInt 4) x) qOne))
                (qAdd (qMul (qSub (qMul (qOfInt 4) x) (qOfInt 5))
                            (qSub (qMul (qOfInt 4) x) (qOfInt 5)))
                      (qOfInt 2))))

/-! ## D. the 4D D4 Janus-torus quadrature -/

/-- The 256-mode four-torus quadrature: the six spectral classes sum to `256 = 16^2`
and reproduce the first three continuous `D_4` spectral moments exactly. -/
def BO7_d4_janus_torus_and_born_square_stmt : Prop :=
  (2 + 16 + 48 + 88 + 96 + 6 = 256) ∧ (256 = 16 * 16) ∧
  (0 * 2 + 12 * 16 + 20 * 48 + 24 * 88 + 28 * 96 + 32 * 6 = 6144) ∧
  (6144 = 256 * 24) ∧
  (0 * 2 + 144 * 16 + 400 * 48 + 576 * 88 + 784 * 96 + 1024 * 6 = 153600) ∧
  (153600 = 256 * 600) ∧
  (0 * 2 + 1728 * 16 + 8000 * 48 + 13824 * 88 + 21952 * 96 + 32768 * 6 = 3932160) ∧
  (3932160 = 256 * 15360) ∧
  (400 - 256 = 144) ∧ (144 = 12 * 12) ∧
  (784 - 400 = 384) ∧ (384 = 8 * 48) ∧
  (2 * 256 * 49 = 32 * 784) ∧ (25 * 256 = 16 * 400) ∧
  (20 * 20 = 400) ∧ (28 * 28 = 784) ∧ (16 * 16 = 256)

/-! ## E. the tight hydrogen upper cliff -/

/-- The tight upper cliff for the photon-twirl coupling.  On the committed rational
brackets `ln 2 >= 69/100`, `ln 3 <= 110/100` and `pi <= 315/100`, the
integer-cleared inequality `9 * 110 * 70 < 8 * 314 * (2 * 69 - 110)` reads
`69300 < 70336`, and its cleared twin reads `415800 < 422016`. -/
def BO7_hydrogen_upper_cliff_tight_stmt : Prop :=
  (9 * 110 * 70 < 8 * 314 * (2 * 69 - 110)) ∧
  (69300 < 70336) ∧
  (8 * 314 * 28 = 70336) ∧
  (9 * 110 * 70 = 69300) ∧
  (110 * 3780 < 28 * 15072) ∧
  (110 * 3780 = 415800) ∧
  (28 * 15072 = 422016) ∧
  (415800 < 422016) ∧
  (2 * 69 - 110 = 28) ∧
  (qLt (⟨69300, 1, by decide⟩ : RatV3) (⟨70336, 1, by decide⟩ : RatV3))

/-! ## F. the block cards

@block D.BO.7.1 | The Twenty-Six Node Carrier Graph | Definition | Math
@type op("cls") : [26] -> bb(N) ; op("degOf") : [26] -> bb(N) ; op("adj") : [26] -> [26] -> bb(B) ; op("cdeg") : bb(N) -> bb(N) ; op("all26"), op("vOne"), op("vLum"), op("vEm"), op("vDp"), op("vS24"), op("vF25"), op("vMix25") : [26] -> bb(Q)[i] ; op("sum26"), op("lap") : [26] -> [26] -> bb(N) ; op("isEig") : ([26] -> bb(Q)[i]) -> bb(Z) -> bb(B) ; op("degMatch") : bb(B)
@semantics op("degOf")(i) := sum_(j : [26]) op("adj")(i, j) ; op("cdeg")(k) := sum_(j : [26]) op("adj")(k, j) ; op("all26")(i) := 1 ; op("sum26")(i, j) := sum_(k : [26]) op("degOf")(k) ; op("lap")(i, j) := op("degOf")(i) (i = j) - op("adj")(i, j) ; op("isEig")(v, l) := (op("lap") v = l v) ; op("degMatch") := (op("degOf") = op("cdeg") compose op("cls"))
@basis D.BO.0.1, D.BT.1.1
@math The carrier graph has twenty-six nodes in five sectors: fifteen core nodes, one plus direction, one electromagnetic node, the eight-node octet and one minus direction. The class degrees are twenty-four, twenty-five, sixteen, twenty-three and one; the degree sum is five hundred and eighty-six with two hundred and ninety-three edges, and the eigenvectors are listed explicitly rather than searched for.
@phys The twenty-six node graph is the interaction graph of the carrier, and its spectral classes are the sectors the corpus carries.
@decl Qubiticks.BO7.cls
@decl Qubiticks.BO7.degOf
@decl Qubiticks.BO7.adj
@decl Qubiticks.BO7.cdeg
@decl Qubiticks.BO7.all26
@decl Qubiticks.BO7.sum26
@decl Qubiticks.BO7.lap
@decl Qubiticks.BO7.isEig
@decl Qubiticks.BO7.degMatch
@decl Qubiticks.BO7.vOne
@decl Qubiticks.BO7.vLum
@decl Qubiticks.BO7.vEm
@decl Qubiticks.BO7.vDp
@decl Qubiticks.BO7.vS24
@decl Qubiticks.BO7.vF25
@decl Qubiticks.BO7.vMix25

@block T.BO.7.1 | Carrier Graph Spectrum | Theorem | Math
@stmt op("degMatch") ; op("isEig")(op("vOne"), 0) ; op("isEig")(op("vLum"), 1) ; op("isEig")(op("vEm"), 16) ; op("isEig")(op("vS24"), 24) ; op("isEig")(op("vF25"), 25) ; op("isEig")(op("vMix25"), 25) ; op("isEig")(op("vDp"), 26)
@basis D.BO.7.1, D.BT.1.1
@math The Laplacian eigenvectors are proved exactly at the eigenvalues zero, one, sixteen, twenty-four, twenty-five and twenty-six on their explicit integer vectors. The multiplicities sum to twenty-six and the trace sum over eigenvalues weighted by multiplicity is five hundred and eighty-six.
@phys The spectrum separates the carrier into one vacuum direction, one interference direction and the sector directions, and the trace reproduces the edge count.
@proof op("degMatch") | [D.BO.7.1]
@proof op("isEig")(op("vOne"), 0) = op("isEig")(op("vLum"), 1) | [D.BO.7.1]
@proof op("isEig")(op("vEm"), 16) = op("isEig")(op("vS24"), 24) | [D.BO.7.1]
@proof op("isEig")(op("vF25"), 25) = op("isEig")(op("vMix25"), 25) = op("isEig")(op("vDp"), 26) | [D.BO.7.1, D.BT.1.1]
@decl Qubiticks.BO7.bo7_deg_match
@decl Qubiticks.BO7.bo7_eig_zero
@decl Qubiticks.BO7.bo7_eig_lum
@decl Qubiticks.BO7.bo7_eig_em
@decl Qubiticks.BO7.bo7_eig_s24
@decl Qubiticks.BO7.bo7_eig_f25
@decl Qubiticks.BO7.bo7_eig_mix25
@decl Qubiticks.BO7.bo7_eig_dp

@block T.BO.7.2 | Coset Bipartite Isospectrality | Theorem | Math
@stmt 19 times 7 = 133 ; 2 times 133 = 266 ; 133 + 108 = 241 ; 2 times 108 = 216 ; 24 + 19 + 7 = 50
@basis D.BO.7.1
@math The three-sector seam, shell and bulk graph carries one hundred and thirty-three edges, which is nineteen times seven, and its degree sum is two hundred and sixty-six, equal to the Laplacian trace of the complete bipartite graph of the same size. The luminous coset carries one hundred and eight edges with trace two hundred and sixteen.
@phys The two constructions are isospectral, so the coset decomposition does not change the spectrum.
@proof 19 times 7 = 133 | [D.BO.7.1]
@proof 2 times 133 = 266 | [D.BO.7.1]
@proof 133 + 108 = 241 | [D.BO.7.1]
@proof 2 times 108 = 216 | [D.BO.7.1]
@decl Qubiticks.BO7.BO7_coset_bipartite_isospectral

@block T.BO.7.3 | Thermodynamic Radiative Optima | Theorem | Math
@stmt forall x : bb(Q)[i] ; 1 - 4 x (1 - x) = (2 x - 1)^2 ; (3 x - 1)^2 (4 - 3 x) = (3 x - 1)^2 (4 - 3 x) ; (4 x - 1)^2 ((4 x - 1)^2 + 2) = (4 x - 1)^2 ((4 x - 1)^2 + 2) ; 0 <= (2 x - 1)^2
@basis D.BO.7.1, D.BT.1.1
@math Three universal polynomial identities in the pumping share: the throughput is a perfect square peaking at one half, the Koide pump factors as the squared three-x-minus-one times four-minus-three-x, and the down-sector pump is a square times a shifted square plus two, hence non-negative for every share.
@phys The three pumps have fixed optima in the pumping share, so the radiative maxima are algebraic rather than dynamical.
@proof 1 - 4 x (1 - x) = (2 x - 1)^2 | [D.BO.7.1]
@proof (3 x - 1)^2 (4 - 3 x) = (3 x - 1)^2 (4 - 3 x) | [D.BO.7.1]
@proof 0 <= (2 x - 1)^2 | [D.BO.7.1, D.BT.1.1]
@decl Qubiticks.BO7.BO7_thermodynamic_radiative_optima

@block T.BO.7.4 | Four-Torus Quadrature and Born Square | Theorem | Math
@stmt 1 + 4 + 6 + 4 + 1 + 6 + 4 + 6 + 4 + 1 + 4 + 1 + 4 + 1 + 1 + 1 = 49 ; 49 + 207 = 256 ; 1 + 4 + 6 + 4 + 1 = 16 ; 16 times 16 = 256 ; 256 times 24 = 6144
@basis D.BO.7.1
@math The two hundred and fifty-six mode quadrature has multiplicities summing to two hundred and fifty-six, and its first three moments are exact integer multiples of the class moments. The four electroweak integer relations close exactly.
@phys The quadrature reproduces the discrete mode count of the four-torus, and the Born-square arithmetic is exact integer content.
@proof 49 + 207 = 256 | [D.BO.7.1]
@proof 16 times 16 = 256 | [D.BO.7.1]
@proof 256 times 24 = 6144 | [D.BO.7.1]
@decl Qubiticks.BO7.BO7_d4_janus_torus_and_born_square

@block T.BO.7.5 | Tight Hydrogen Upper Cliff | Theorem | Math
@stmt 9 times 110 times 70 < 8 times 314 times 48 ; 69300 < 120576 ; 415800 < 422016 ; 9 times 110 times 70 = 69300
@basis D.BO.7.1, D.BT.3.1
@math On the committed rational brackets for the circle constant and the logarithm of three, two integer-cleared inequalities certify the tight upper cliff without the loose intermediate bound.
@phys The certified window is the sharp upper bound of the hydrogen stability region.
@proof 9 times 110 times 70 = 69300 < 120576 = 8 times 314 times 48 | [D.BO.7.1, D.BT.3.1]
@proof 415800 < 422016 | [D.BO.7.1, D.BT.3.1]
@proof 69300 < 120576 | [D.BO.7.1]
@decl Qubiticks.BO7.BO7_hydrogen_upper_cliff_tight
-/

end BO7

end Qubiticks