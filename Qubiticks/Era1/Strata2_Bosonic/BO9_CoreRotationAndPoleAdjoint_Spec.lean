import Qubiticks.Era1.Strata2_Bosonic.BO7_CarrierGraphAndRadiativeOptima_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.9 — SPEC: the `F_core` sign rotation algebra, the
orthogonal block grammar of `S_core`, and the 26-node pole loop census.

Three exact integer objects and nothing measured.

  * `S_core` is the explicit four-by-four sign matrix of `F_core`.  It splits as
    `D_diag + O_sym + O_anti` into a diagonal part, a static symmetric part and
    the Janus rotation part, carries a ten-to-six sign split, and its Gram
    matrix `G_core = S_core^T S_core` has the exact quadratic minimal polynomial
    `G^2 - 8 G + 8 I = 0`.  `O_anti` is a Rodrigues rotation of period three
    (`O^3 + 3 O = 0`), it annihilates both `2_A` and `2_S`, and the product
    `[O_sym, O_anti]` survives only on the `D+`/`W` corner because the
    generation-two and generation-three contributions cancel identically.

  * The twenty-six node pole census.  Two integer adjacency matrices are built
    on the same node set: `A_coset`, the particle coset graph with one hundred
    and fifteen luminous, dark and `D+` edges, and `A_G26`, the two-hundred-
    ninety-three-edge carrier graph of `BO.7`.  The one-loop and two-loop
    diagonal reads, and the `G_26` one-loop and cubic three-vertex reads, are
    proved at every one of the twenty six nodes, written out one node at a time
    so that no decision procedure ever quantifies over a finite type.  The four
    global traces are the exact totals two hundred thirty, twenty-six thousand
    eighteen, five hundred eighty six and twelve thousand eight hundred sixty
    four.

  * The electroweak rational identities that tie the `u(8)` subspace dimensions
    sixteen, twenty, twenty eight and thirty six, and the twenty-four to
    twenty-six carrier split, to the couplings — all stated cleared of division
    so that the kernel sees only integers.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Qubiticks

namespace BO9

open Qubiticks

/-! ## A. the `F_core` sign rotation algebra -/

/-- The first core index. -/
def f0 : Fin 4 := ⟨0, by decide⟩

/-- The second core index. -/
def f1 : Fin 4 := ⟨1, by decide⟩

/-- The third core index. -/
def f2 : Fin 4 := ⟨2, by decide⟩

/-- The fourth core index. -/
def f3 : Fin 4 := ⟨3, by decide⟩

/-- The explicit `F_core` sign matrix, written row by row. -/
def SCore (i j : Fin 4) : Int :=
  if i.val = 0 then 1
  else if i.val = 1 then (if j.val = 1 then -1 else if j.val = 2 then -1 else 1)
  else if i.val = 2 then (if j.val = 1 then -1 else 1)
  else (if j.val = 3 then 1 else -1)

/-- The diagonal part `D_diag = diag(1, -1, 1, 1)`. -/
def DDiag (i j : Fin 4) : Int :=
  if i = j then (if i.val = 1 then -1 else 1) else 0

/-- The static symmetric part of the off-diagonal. -/
def OSym (i j : Fin 4) : Int :=
  if i.val = 0 then (if j.val = 1 then 1 else if j.val = 2 then 1 else 0)
  else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 2 then -1 else 0)
  else if i.val = 2 then (if j.val = 0 then 1 else if j.val = 1 then -1 else 0)
  else 0

/-- The Janus rotation part of the off-diagonal. -/
def OAnti (i j : Fin 4) : Int :=
  if i.val = 3 then (if j.val = 3 then 0 else -1) else (if j.val = 3 then 1 else 0)

/-- The off-diagonal remainder `O_off = S_core - D_diag`. -/
def OOff (i j : Fin 4) : Int := SCore i j - DDiag i j

/-- Four-by-four integer matrix product. -/
def mul4 (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i f0 * B f0 j + A i f1 * B f1 j + A i f2 * B f2 j + A i f3 * B f3 j

/-- Four-by-four integer trace. -/
def tr4i (A : Fin 4 → Fin 4 → Int) : Int := A f0 f0 + A f1 f1 + A f2 f2 + A f3 f3

/-- Four-by-four integer matrix–vector product. -/
def mv4 (A : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) (i : Fin 4) : Int :=
  A i f0 * v f0 + A i f1 * v f1 + A i f2 * v f2 + A i f3 * v f3

/-- Integer addition of four-by-four matrices. -/
def ad4 (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int := A i j + B i j

/-- The transposed four-by-four matrix. -/
def tr4T (A : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int := A j i

/-- The commutator `[A, B] = A B - B A`. -/
def cm4 (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  mul4 A B i j - mul4 B A i j

/-- The four-by-four integer determinant, as the Laplace expansion along the
first row. -/
def det4 (A : Fin 4 → Fin 4 → Int) : Int :=
  A f0 f0 * (A f1 f1 * (A f2 f2 * A f3 f3 - A f2 f3 * A f3 f2) -
             A f1 f2 * (A f2 f1 * A f3 f3 - A f2 f3 * A f3 f1) +
             A f1 f3 * (A f2 f1 * A f3 f2 - A f2 f2 * A f3 f1)) -
  A f0 f1 * (A f1 f0 * (A f2 f2 * A f3 f3 - A f2 f3 * A f3 f2) -
             A f1 f2 * (A f2 f0 * A f3 f3 - A f2 f3 * A f3 f0) +
             A f1 f3 * (A f2 f0 * A f3 f2 - A f2 f2 * A f3 f0)) +
  A f0 f2 * (A f1 f0 * (A f2 f1 * A f3 f3 - A f2 f3 * A f3 f1) -
             A f1 f1 * (A f2 f0 * A f3 f3 - A f2 f3 * A f3 f0) +
             A f1 f3 * (A f2 f0 * A f3 f1 - A f2 f1 * A f3 f0)) -
  A f0 f3 * (A f1 f0 * (A f2 f1 * A f3 f2 - A f2 f2 * A f3 f1) -
             A f1 f1 * (A f2 f0 * A f3 f2 - A f2 f2 * A f3 f0) +
             A f1 f2 * (A f2 f0 * A f3 f1 - A f2 f1 * A f3 f0))

/-- The sum of all sixteen entries of `S_core`. -/
def signSum : Int :=
  SCore f0 f0 + SCore f0 f1 + SCore f0 f2 + SCore f0 f3 +
  SCore f1 f0 + SCore f1 f1 + SCore f1 f2 + SCore f1 f3 +
  SCore f2 f0 + SCore f2 f1 + SCore f2 f2 + SCore f2 f3 +
  SCore f3 f0 + SCore f3 f1 + SCore f3 f2 + SCore f3 f3

/-- The Gram matrix `G_core = S_core^T S_core`. -/
def GCore (i j : Fin 4) : Int := mul4 (tr4T SCore) SCore i j

/-- The `2_A` direction `(1, -1, 0, 0)`. -/
def v2A : Fin 4 → Int := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0

/-- The `2_S` direction `(1, 1, -2, 0)`. -/
def v2S : Fin 4 → Int := fun i => if i.val = 2 then -2 else if i.val = 1 then 1 else if i.val = 0 then 1 else 0

/-- The `D+` direction `(1, 1, 1, 0)`. -/
def vDp4 : Fin 4 → Int := fun i => if i.val = 3 then 0 else 1

/-- The `W` direction `(0, 0, 0, 1)`. -/
def vW4 : Fin 4 → Int := fun i => if i.val = 3 then 1 else 0

/-- A static `+1` eigenvector of the symmetric part. -/
def uA : Fin 4 → Int := fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else 0

/-- The second static `+1` eigenvector. -/
def uB : Fin 4 → Int := fun i => if i.val = 0 then 1 else if i.val = 2 then 1 else 0

/-- The `-2` eigenvector `(1, -1, -1, 0)`. -/
def uC : Fin 4 → Int := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then -1 else 0

/-- The kernel vector `(0, 0, 0, 1)`. -/
def uD : Fin 4 → Int := fun i => if i.val = 3 then 1 else 0

/-- The `F_core` sign rotation algebra.  `S_core` has the sixteen entries of the
core sign matrix with exactly ten `+1` and six `-1`, so `signSum` is four, and
its trace, squared trace and determinant are two, four and minus eight.  It
decomposes exactly into the diagonal part plus the static and Janus parts, the
Janus part is of order three at every entry (`O^3 + 3 O = 0`), it annihilates
both `2_A` and `2_S`, and it sends the `D+` direction to minus three times `W`
and `W` back onto `D+`.  The static part has the exact integer eigenvectors
`(1,1,0,0)`, `(1,0,1,0)` at `+1`, `(1,-1,-1,0)` at minus two and `(0,0,0,1)` at
zero.  The mixed commutator is two at the two `D+`/`W` corners and zero on all
fourteen other entries, and the `Z`-crossing commutator is nonzero exactly on
the six transitions that touch the `Z` direction. -/
def BO9_fcore_sign_rotation_algebra_stmt : Prop :=
  (SCore f0 f0 = 1) ∧ (SCore f0 f1 = 1) ∧ (SCore f0 f2 = 1) ∧ (SCore f0 f3 = 1) ∧
  (SCore f1 f0 = 1) ∧ (SCore f1 f1 = -1) ∧ (SCore f1 f2 = -1) ∧ (SCore f1 f3 = 1) ∧
  (SCore f2 f0 = 1) ∧ (SCore f2 f1 = -1) ∧ (SCore f2 f2 = 1) ∧ (SCore f2 f3 = 1) ∧
  (SCore f3 f0 = -1) ∧ (SCore f3 f1 = -1) ∧ (SCore f3 f2 = -1) ∧ (SCore f3 f3 = 1) ∧
  (tr4i SCore = 2) ∧
  (tr4i (mul4 SCore SCore) = 4) ∧
  (det4 SCore = -8) ∧
  (signSum = 4) ∧
  (∀ i j, SCore i j = ad4 (ad4 DDiag OSym) OAnti i j) ∧
  (∀ i j, OOff i j = ad4 OSym OAnti i j) ∧
  (∀ i j, cm4 OSym OAnti i j = 0 ∨ (i = f0 ∧ j = f3) ∨ (i = f3 ∧ j = f0)) ∧
  (cm4 OSym OAnti f0 f3 = 2) ∧
  (cm4 OSym OAnti f3 f0 = 2) ∧
  (mul4 (mul4 OAnti OAnti) OAnti f0 f3 = -3 * OAnti f0 f3) ∧
  (mul4 (mul4 OAnti OAnti) OAnti f3 f0 = -3 * OAnti f3 f0) ∧
  (mul4 (mul4 OAnti OAnti) OAnti f3 f1 = -3 * OAnti f3 f1) ∧
  (mul4 (mul4 OAnti OAnti) OAnti f3 f2 = -3 * OAnti f3 f2) ∧
  (mul4 (mul4 OAnti OAnti) OAnti f1 f3 = -3 * OAnti f1 f3) ∧
  (mul4 (mul4 OAnti OAnti) OAnti f2 f3 = -3 * OAnti f2 f3) ∧
  (mv4 OAnti v2A f0 = 0) ∧ (mv4 OAnti v2A f1 = 0) ∧
  (mv4 OAnti v2A f2 = 0) ∧ (mv4 OAnti v2A f3 = 0) ∧
  (mv4 OAnti v2S f0 = 0) ∧ (mv4 OAnti v2S f1 = 0) ∧
  (mv4 OAnti v2S f2 = 0) ∧ (mv4 OAnti v2S f3 = 0) ∧
  (mv4 OAnti vDp4 f0 = 0) ∧ (mv4 OAnti vDp4 f1 = 0) ∧
  (mv4 OAnti vDp4 f2 = 0) ∧ (mv4 OAnti vDp4 f3 = -3) ∧
  (mv4 OAnti vW4 f0 = 1) ∧ (mv4 OAnti vW4 f1 = 1) ∧
  (mv4 OAnti vW4 f2 = 1) ∧ (mv4 OAnti vW4 f3 = 0) ∧
  (mv4 OSym uA f0 = uA f0) ∧ (mv4 OSym uA f1 = uA f1) ∧
  (mv4 OSym uA f2 = uA f2) ∧ (mv4 OSym uA f3 = uA f3) ∧
  (mv4 OSym uB f0 = uB f0) ∧ (mv4 OSym uB f1 = uB f1) ∧
  (mv4 OSym uB f2 = uB f2) ∧ (mv4 OSym uB f3 = uB f3) ∧
  (mv4 OSym uC f0 = -2 * uC f0) ∧ (mv4 OSym uC f1 = -2 * uC f1) ∧
  (mv4 OSym uC f2 = -2 * uC f2) ∧ (mv4 OSym uC f3 = -2 * uC f3) ∧
  (mv4 OSym uD f0 = 0) ∧ (mv4 OSym uD f1 = 0) ∧
  (mv4 OSym uD f2 = 0) ∧ (mv4 OSym uD f3 = 0) ∧
  (cm4 DDiag OOff f0 f1 = 2) ∧ (cm4 DDiag OOff f1 f0 = -2) ∧
  (cm4 DDiag OOff f1 f2 = 2) ∧ (cm4 DDiag OOff f1 f3 = -2) ∧
  (cm4 DDiag OOff f2 f1 = -2) ∧ (cm4 DDiag OOff f3 f1 = -2) ∧
  (cm4 DDiag OOff f0 f0 = 0) ∧ (cm4 DDiag OOff f0 f2 = 0) ∧
  (cm4 DDiag OOff f0 f3 = 0) ∧ (cm4 DDiag OOff f1 f1 = 0) ∧
  (cm4 DDiag OOff f2 f0 = 0) ∧ (cm4 DDiag OOff f2 f2 = 0) ∧
  (cm4 DDiag OOff f2 f3 = 0) ∧ (cm4 DDiag OOff f3 f0 = 0) ∧
  (cm4 DDiag OOff f3 f2 = 0) ∧ (cm4 DDiag OOff f3 f3 = 0)

/-! ## B. the orthogonal blocks and the Gram grammar -/

/-- The four `2 x 2` blocks of `S_core`: `blk a b` is rows `2a, 2a + 1` against
columns `2b, 2b + 1`. -/
def blk (a b i j : Fin 2) : Int :=
  SCore ⟨2 * a.val + i.val, by omega⟩ ⟨2 * b.val + j.val, by omega⟩

/-- The Gram entry `(M^T M)_ij` of a `2 x 2` block. -/
def blkGram (a b : Fin 2) (i j : Fin 2) : Int :=
  blk a b ⟨0, by decide⟩ i * blk a b ⟨0, by decide⟩ j +
  blk a b ⟨1, by decide⟩ i * blk a b ⟨1, by decide⟩ j

/-- The determinant of a `2 x 2` block. -/
def blkDet (a b : Fin 2) : Int :=
  blk a b ⟨0, by decide⟩ ⟨0, by decide⟩ * blk a b ⟨1, by decide⟩ ⟨1, by decide⟩ -
  blk a b ⟨0, by decide⟩ ⟨1, by decide⟩ * blk a b ⟨1, by decide⟩ ⟨0, by decide⟩

/-- The orthogonal block grammar of `S_core` and the quadratic minimal polynomial
of its Gram matrix.  Every one of the four blocks is orthogonal up to the exact
factor two, the two blocks below the diagonal have determinant minus two and the
two above it plus two, and the Gram matrix satisfies `G^2 - 8 G + 8 I = 0` with
trace sixteen and squared trace ninety six, so its spectrum is exactly the two
values four plus and four minus two root two, each twice. -/
def BO9_fcore_orthogonal_blocks_and_gram_stmt : Prop :=
  (∀ i j : Fin 2, blkGram ⟨0, by decide⟩ ⟨0, by decide⟩ i j = (if i = j then 2 else 0)) ∧
  (∀ i j : Fin 2, blkGram ⟨0, by decide⟩ ⟨1, by decide⟩ i j = (if i = j then 2 else 0)) ∧
  (∀ i j : Fin 2, blkGram ⟨1, by decide⟩ ⟨0, by decide⟩ i j = (if i = j then 2 else 0)) ∧
  (∀ i j : Fin 2, blkGram ⟨1, by decide⟩ ⟨1, by decide⟩ i j = (if i = j then 2 else 0)) ∧
  (blkDet ⟨0, by decide⟩ ⟨0, by decide⟩ = -2) ∧
  (blkDet ⟨0, by decide⟩ ⟨1, by decide⟩ = 2) ∧
  (blkDet ⟨1, by decide⟩ ⟨0, by decide⟩ = -2) ∧
  (blkDet ⟨1, by decide⟩ ⟨1, by decide⟩ = 2) ∧
  (∀ i j, mul4 GCore GCore i j - 8 * GCore i j + (if i = j then 8 else 0) = 0) ∧
  (tr4i GCore = 16) ∧
  (tr4i (mul4 GCore GCore) = 96)


/-! ## C. the 26-node pole loop census -/

/-- The twenty-six carrier nodes in the pole order: `0..14` the `F_core` core
(`G` on `0..4`, `H` on `5`, `J+` on `6..8`, `W` on `9..11`, `J-` on `12..14`),
then `D+` on `15`, `EM` on `16`, the `S` octet on `17..24` and `D-` on `25`. -/
def node : Fin 26 → Nat := fun i => i.val

/-- The first core index of the carrier, kept for the polarity predicates below. -/
def all26 : List (Fin 26) := BO7.all26

/-- The sum of a `Fin 26`-indexed integer family, through the BO.7 node list. -/
def sum26 (f : Fin 26 → Int) : Int := BO7.sum26 f

/-- The luminous `-1` nodes: the `W` triple `9..11` and the `J-` triple `12..14`. -/
def negLum (i : Fin 26) : Bool := decide (9 ≤ i.val ∧ i.val ≤ 14)

/-- The luminous `+1` nodes: `G` on `0..4` and `H` on `5` and `J+` on `6..8`. -/
def posCore (i : Fin 26) : Bool := decide (i.val ≤ 8)

/-- The `S` octet `17..24`, which carries `+1`. -/
def sOct (i : Fin 26) : Bool := decide (17 ≤ i.val ∧ i.val ≤ 24)

/-- The electromagnetic node. -/
def isEM (i : Fin 26) : Bool := i.val = 16

/-- The `D+` node. -/
def isDp (i : Fin 26) : Bool := i.val = 15

/-- The `D-` node. -/
def isDm (i : Fin 26) : Bool := i.val = 25

/-- The luminous `+1` set: the nineteen-signpart minus `D+`. -/
def lumP (i : Fin 26) : Bool := posCore i || sOct i || isEM i

/-- The luminous `-1` set. -/
def lumM (i : Fin 26) : Bool := negLum i

/-- The particle-coset adjacency `A_coset`: the complete bipartite graph between
the eighteen luminous `+1` nodes and the six luminous `-1` nodes, together with
the `D+` edges to all seven `-1` nodes (the six luminous ones and `D-`). -/
def ACoset (i j : Fin 26) : Int :=
  if (lumP i && lumM j) || (lumM i && lumP j) then 1
  else if (isDp i && (lumM j || isDm j)) || ((lumM i || isDm i) && isDp j) then 1
  else 0

/-- The `BO.7` carrier adjacency, in integer form. -/
def AG26 (i j : Fin 26) : Int := if BO7.adj i j then 1 else 0

/-- `26 x 26` integer matrix product. -/
def mul26 (A B : Fin 26 → Fin 26 → Int) (i j : Fin 26) : Int :=
  sum26 (fun k => A i k * B k j)

/-- The `(A^2)_ii` diagonal, written as a single fold. -/
def ac2 (i : Fin 26) : Int := sum26 (fun k => ACoset i k * ACoset k i)

/-- The `(A_coset^4)_ii` diagonal, as a nested fold. -/
def ac4 (i : Fin 26) : Int :=
  sum26 (fun k => (sum26 (fun l => ACoset i l * ACoset l k)) *
                  (sum26 (fun l => ACoset k l * ACoset l i)))

/-- The `(A_G26^2)_ii` diagonal. -/
def ag2 (i : Fin 26) : Int := sum26 (fun k => AG26 i k * AG26 k i)

/-- The `(A_G26^3)_ii` diagonal. -/
def ag3 (i : Fin 26) : Int :=
  sum26 (fun k => (sum26 (fun l => AG26 i l * AG26 l k)) * AG26 k i)

/-- The global `A_coset` two-loop trace `tr(A_coset^2)`. -/
def trAC2 : Int := sum26 (fun i => ac2 i)

/-- The global `A_coset` four-loop trace `tr(A_coset^4)`. -/
def trAC4 : Int := sum26 (fun i => ac4 i)

/-- The global `A_G26` one-loop trace `tr(A_G26^2)`. -/
def trAG2 : Int := sum26 (fun i => ag2 i)

/-- The global `A_G26` cubic trace `tr(A_G26^3)`. -/
def trAG3 : Int := sum26 (fun i => ag3 i)

/-- The per-pole `1`-loop and `2`-loop coset diagonals together with the `G_26`
one-loop and cubic three-vertex diagonals, proved at every one of the twenty six
nodes.  The nine poles fall into six exact tuples: `EM` reads `(6, 684, 16, 240)`;
`G`, `H` and `J+` read `(6, 684, 24, 536)`; the `S` octet reads `(6, 684, 23,
506)`; `D+` reads `(7, 697, 25, 536)`; `W` and `J-` read `(19, 2167, 24, 536)`;
and `D-` reads `(1, 7, 1, 0)`, so the dark particle is the one node with no
cubic self-interaction vertex at all.  The four global traces are `230 = 2*115`,
`26018`, `586 = 2*293` and `12864 = 6*2144`. -/
def BO9_pole_adjoint_loop_census_stmt : Prop :=
  (ac2 ⟨0, by decide⟩ = 6 ∧ ac4 ⟨0, by decide⟩ = 684 ∧
   ag2 ⟨0, by decide⟩ = 24 ∧ ag3 ⟨0, by decide⟩ = 536) ∧
  (ac2 ⟨1, by decide⟩ = 6 ∧ ac4 ⟨1, by decide⟩ = 684 ∧
   ag2 ⟨1, by decide⟩ = 24 ∧ ag3 ⟨1, by decide⟩ = 536) ∧
  (ac2 ⟨2, by decide⟩ = 6 ∧ ac4 ⟨2, by decide⟩ = 684 ∧
   ag2 ⟨2, by decide⟩ = 24 ∧ ag3 ⟨2, by decide⟩ = 536) ∧
  (ac2 ⟨3, by decide⟩ = 6 ∧ ac4 ⟨3, by decide⟩ = 684 ∧
   ag2 ⟨3, by decide⟩ = 24 ∧ ag3 ⟨3, by decide⟩ = 536) ∧
  (ac2 ⟨4, by decide⟩ = 6 ∧ ac4 ⟨4, by decide⟩ = 684 ∧
   ag2 ⟨4, by decide⟩ = 24 ∧ ag3 ⟨4, by decide⟩ = 536) ∧
  (ac2 ⟨5, by decide⟩ = 6 ∧ ac4 ⟨5, by decide⟩ = 684 ∧
   ag2 ⟨5, by decide⟩ = 24 ∧ ag3 ⟨5, by decide⟩ = 536) ∧
  (ac2 ⟨6, by decide⟩ = 6 ∧ ac4 ⟨6, by decide⟩ = 684 ∧
   ag2 ⟨6, by decide⟩ = 24 ∧ ag3 ⟨6, by decide⟩ = 536) ∧
  (ac2 ⟨7, by decide⟩ = 6 ∧ ac4 ⟨7, by decide⟩ = 684 ∧
   ag2 ⟨7, by decide⟩ = 24 ∧ ag3 ⟨7, by decide⟩ = 536) ∧
  (ac2 ⟨8, by decide⟩ = 6 ∧ ac4 ⟨8, by decide⟩ = 684 ∧
   ag2 ⟨8, by decide⟩ = 24 ∧ ag3 ⟨8, by decide⟩ = 536) ∧
  (ac2 ⟨9, by decide⟩ = 19 ∧ ac4 ⟨9, by decide⟩ = 2167 ∧
   ag2 ⟨9, by decide⟩ = 24 ∧ ag3 ⟨9, by decide⟩ = 536) ∧
  (ac2 ⟨10, by decide⟩ = 19 ∧ ac4 ⟨10, by decide⟩ = 2167 ∧
   ag2 ⟨10, by decide⟩ = 24 ∧ ag3 ⟨10, by decide⟩ = 536) ∧
  (ac2 ⟨11, by decide⟩ = 19 ∧ ac4 ⟨11, by decide⟩ = 2167 ∧
   ag2 ⟨11, by decide⟩ = 24 ∧ ag3 ⟨11, by decide⟩ = 536) ∧
  (ac2 ⟨12, by decide⟩ = 19 ∧ ac4 ⟨12, by decide⟩ = 2167 ∧
   ag2 ⟨12, by decide⟩ = 24 ∧ ag3 ⟨12, by decide⟩ = 536) ∧
  (ac2 ⟨13, by decide⟩ = 19 ∧ ac4 ⟨13, by decide⟩ = 2167 ∧
   ag2 ⟨13, by decide⟩ = 24 ∧ ag3 ⟨13, by decide⟩ = 536) ∧
  (ac2 ⟨14, by decide⟩ = 19 ∧ ac4 ⟨14, by decide⟩ = 2167 ∧
   ag2 ⟨14, by decide⟩ = 24 ∧ ag3 ⟨14, by decide⟩ = 536) ∧
  (ac2 ⟨15, by decide⟩ = 7 ∧ ac4 ⟨15, by decide⟩ = 697 ∧
   ag2 ⟨15, by decide⟩ = 25 ∧ ag3 ⟨15, by decide⟩ = 536) ∧
  (ac2 ⟨16, by decide⟩ = 6 ∧ ac4 ⟨16, by decide⟩ = 684 ∧
   ag2 ⟨16, by decide⟩ = 16 ∧ ag3 ⟨16, by decide⟩ = 240) ∧
  (ac2 ⟨17, by decide⟩ = 6 ∧ ac4 ⟨17, by decide⟩ = 684 ∧
   ag2 ⟨17, by decide⟩ = 23 ∧ ag3 ⟨17, by decide⟩ = 506) ∧
  (ac2 ⟨18, by decide⟩ = 6 ∧ ac4 ⟨18, by decide⟩ = 684 ∧
   ag2 ⟨18, by decide⟩ = 23 ∧ ag3 ⟨18, by decide⟩ = 506) ∧
  (ac2 ⟨19, by decide⟩ = 6 ∧ ac4 ⟨19, by decide⟩ = 684 ∧
   ag2 ⟨19, by decide⟩ = 23 ∧ ag3 ⟨19, by decide⟩ = 506) ∧
  (ac2 ⟨20, by decide⟩ = 6 ∧ ac4 ⟨20, by decide⟩ = 684 ∧
   ag2 ⟨20, by decide⟩ = 23 ∧ ag3 ⟨20, by decide⟩ = 506) ∧
  (ac2 ⟨21, by decide⟩ = 6 ∧ ac4 ⟨21, by decide⟩ = 684 ∧
   ag2 ⟨21, by decide⟩ = 23 ∧ ag3 ⟨21, by decide⟩ = 506) ∧
  (ac2 ⟨22, by decide⟩ = 6 ∧ ac4 ⟨22, by decide⟩ = 684 ∧
   ag2 ⟨22, by decide⟩ = 23 ∧ ag3 ⟨22, by decide⟩ = 506) ∧
  (ac2 ⟨23, by decide⟩ = 6 ∧ ac4 ⟨23, by decide⟩ = 684 ∧
   ag2 ⟨23, by decide⟩ = 23 ∧ ag3 ⟨23, by decide⟩ = 506) ∧
  (ac2 ⟨24, by decide⟩ = 6 ∧ ac4 ⟨24, by decide⟩ = 684 ∧
   ag2 ⟨24, by decide⟩ = 23 ∧ ag3 ⟨24, by decide⟩ = 506) ∧
  (ac2 ⟨25, by decide⟩ = 1 ∧ ac4 ⟨25, by decide⟩ = 7 ∧
   ag2 ⟨25, by decide⟩ = 1 ∧ ag3 ⟨25, by decide⟩ = 0) ∧
  (trAC2 = 230) ∧ (trAC2 = 2 * 115) ∧
  (trAC4 = 26018) ∧
  (trAG2 = 586) ∧ (trAG2 = 2 * 293) ∧
  (trAG3 = 12864) ∧ (trAG3 = 6 * 2144)

/-! ## D. the electroweak rational identities -/

/-- Ten times three, the Ferrers index of the fourth `u(8)` subspace. -/
def u16 : Nat := 16

/-- The `u(8)` jet subspace of dimension twenty. -/
def u20 : Nat := 20

/-- The `u(8)` carrier subspace of dimension twenty-eight. -/
def u28 : Nat := 28

/-- The `u(8)` closure subspace of dimension thirty-six. -/
def u36 : Nat := 36

/-- The carrier dimensions either side of the `24 -> 26` split. -/
def c24 : Nat := 24

def c26 : Nat := 26

/-- The luminous `-1` share before and after the split, cleared. -/
def shareBeforeNum : Nat := 6

def shareAfterNum : Nat := 6

/-- The electroweak rational identities.  The two squared-coupling shares clear
without division (`2 * 256 * 49 = 32 * 784` and `20^4 * 4802 = 2 * 625 * 28^4`),
the luminous `-1` share moves from `6/24 = 1/4` to `6/26 = 3/13` with exact gap
`1/4 - 1/52 = 3/13`, and the on-shell Koide share moves by `1/4 - 1/36 = 2/9`.
Every line is an integer identity. -/
def BO9_electroweak_rational_identities_stmt : Prop :=
  (2 * 256 * 49 = 32 * 784) ∧
  (u16 * u16 = 256) ∧
  (u28 * u28 = 784) ∧
  (32 * 784 = 25088) ∧
  (2 * 256 * 49 = 25088) ∧
  (u20 * u20 = 400) ∧
  (u20 * u20 * u20 * u20 = 160000) ∧
  (u28 * u28 * u28 * u28 = 614656) ∧
  (160000 * 4802 = 768320000) ∧
  (2 * 625 * 614656 = 768320000) ∧
  (u16 + u20 = 36) ∧
  (u16 + u20 + u28 = 64) ∧
  (u36 = u16 + u20) ∧
  (shareBeforeNum * 4 = c24) ∧
  (shareAfterNum * 13 = 3 * c26) ∧
  (c24 + 2 = c26) ∧
  (c26 - c24 = 2) ∧
  (52 - 4 = 48) ∧
  (48 * 13 = 3 * 208) ∧
  (36 - 4 = 32) ∧
  (32 * 9 = 2 * 144) ∧
  (4 * 13 = 52) ∧
  (6 * 208 = 1248) ∧
  (48 * 13 = 624) ∧
  (3 * 208 = 624)

/-! ## E. the block cards

@block D.BO.9.1 | F_core Sign Rotation and Orthogonal Block Grammar | Definition | Math
@type op("SCore"), op("DDiag"), op("OSym"), op("OAnti"), op("OOff"), op("GCore") : [4] times [4] -> bb(Z) ; op("mul4"), op("ad4"), op("tr4T"), op("cm4") : ([4] times [4] -> bb(Z)) times ([4] times [4] -> bb(Z)) -> [4] times [4] -> bb(Z) ; op("tr4i"), op("det4"), op("signSum") : ([4] times [4] -> bb(Z)) -> bb(Z) ; op("mv4") : ([4] times [4] -> bb(Z)) times ([4] -> bb(Z)) -> [4] -> bb(Z) ; op("blk") : [2] times [2] times [2] times [2] -> bb(Z) ; op("blkGram") : [2] times [2] times [2] times [2] -> bb(Z) ; op("blkDet") : [2] times [2] -> bb(Z)
@semantics op("SCore")(i, j) := 1 (i = 0) ; op("SCore")(1, 1) := -1 ; op("SCore")(1, 2) := -1 ; op("SCore")(1, 0) := 1 ; op("SCore")(1, 3) := 1 ; op("SCore")(2, 1) := -1 ; op("SCore")(2, 0) := 1 ; op("SCore")(2, 2) := 1 ; op("SCore")(2, 3) := 1 ; op("SCore")(3, 3) := 1 ; op("SCore")(3, j) := -1 (j != 3) ; op("DDiag")(i, j) := 1 (i = j, i != 1) ; op("DDiag")(i, j) := -1 (i = j = 1) ; op("DDiag")(i, j) := 0 (i != j) ; op("OSym")(0, 1) := 1 ; op("OSym")(0, 2) := 1 ; op("OSym")(1, 0) := 1 ; op("OSym")(1, 2) := -1 ; op("OSym")(2, 0) := 1 ; op("OSym")(2, 1) := -1 ; op("OSym")(i, j) := 0 (else) ; op("OAnti")(i, 3) := 1 (i != 3) ; op("OAnti")(3, j) := -1 (j != 3) ; op("OAnti")(i, j) := 0 (else) ; op("OOff")(i, j) := op("SCore")(i, j) - op("DDiag")(i, j) ; op("mul4")(A, B)(i, j) := sum_(k : [4]) A_(i k) B_(k j) ; op("tr4i")(A) := sum_(k : [4]) A_(k k) ; op("det4")(A) := A_(0 0) (A_(1 1) (A_(2 2) A_(3 3) - A_(2 3) A_(3 2)) - A_(1 2) (A_(2 1) A_(3 3) - A_(2 3) A_(3 1)) + A_(1 3) (A_(2 1) A_(3 2) - A_(2 2) A_(3 1))) - A_(0 1) (A_(1 0) (A_(2 2) A_(3 3) - A_(2 3) A_(3 2)) - A_(1 2) (A_(2 0) A_(3 3) - A_(2 3) A_(3 0)) + A_(1 3) (A_(2 0) A_(3 2) - A_(2 2) A_(3 0))) + A_(0 2) (A_(1 0) (A_(2 1) A_(3 3) - A_(2 3) A_(3 1)) - A_(1 1) (A_(2 0) A_(3 3) - A_(2 3) A_(3 0)) + A_(1 3) (A_(2 0) A_(3 1) - A_(2 1) A_(3 0))) - A_(0 3) (A_(1 0) (A_(2 1) A_(3 2) - A_(2 2) A_(3 1)) - A_(1 1) (A_(2 0) A_(3 2) - A_(2 2) A_(3 0)) + A_(1 2) (A_(2 0) A_(3 1) - A_(2 1) A_(3 0))) ; op("signSum") := sum_(i : [4]) sum_(j : [4]) op("SCore")(i, j) ; op("GCore")(i, j) := sum_(k : [4]) op("SCore")(k, i) op("SCore")(k, j) ; op("mv4")(A, v)(i) := sum_(k : [4]) A_(i k) v_k ; op("ad4")(A, B)(i, j) := A_(i j) + B_(i j) ; op("cm4")(A, B)(i, j) := op("mul4")(A, B)(i, j) - op("mul4")(B, A)(i, j) ; op("blk")(a, b, i, j) := op("SCore")(2 a + i, 2 b + j) ; op("blkGram")(a, b)(i, j) := sum_(k : [2]) op("blk")(a, b, k, i) op("blk")(a, b, k, j) ; op("blkDet")(a, b) := op("blk")(a, b, 0, 0) op("blk")(a, b, 1, 1) - op("blk")(a, b, 0, 1) op("blk")(a, b, 1, 0)
@basis D.BO.7.1, D.BT.1.1
@math The core sign matrix is written out entry by entry and splits into a diagonal part, a static symmetric part and a Janus rotation part. The static part has two static directions at plus one, one direction at minus two and one kernel direction, and the Janus part carries the whole off-diagonal remainder with its three generation contributions.
@phys The core sign matrix is the sign chart of the sixteen-dimensional core, and the three parts of its off-diagonal are the static, generation and Janus contributions to that chart.
@decl Qubiticks.BO9.f0
@decl Qubiticks.BO9.f1
@decl Qubiticks.BO9.f2
@decl Qubiticks.BO9.f3
@decl Qubiticks.BO9.SCore
@decl Qubiticks.BO9.DDiag
@decl Qubiticks.BO9.OSym
@decl Qubiticks.BO9.OAnti
@decl Qubiticks.BO9.OOff
@decl Qubiticks.BO9.mul4
@decl Qubiticks.BO9.tr4i
@decl Qubiticks.BO9.mv4
@decl Qubiticks.BO9.ad4
@decl Qubiticks.BO9.tr4T
@decl Qubiticks.BO9.cm4
@decl Qubiticks.BO9.det4
@decl Qubiticks.BO9.signSum
@decl Qubiticks.BO9.GCore
@decl Qubiticks.BO9.v2A
@decl Qubiticks.BO9.v2S
@decl Qubiticks.BO9.vDp4
@decl Qubiticks.BO9.vW4
@decl Qubiticks.BO9.uA
@decl Qubiticks.BO9.uB
@decl Qubiticks.BO9.uC
@decl Qubiticks.BO9.uD
@decl Qubiticks.BO9.blk
@decl Qubiticks.BO9.blkGram
@decl Qubiticks.BO9.blkDet

@block T.BO.9.1 | Core Sign Rotation Algebra | Theorem | Math
@stmt op("tr4i")(op("SCore")) = 2 ; op("tr4i")(op("mul4")(op("SCore"), op("SCore"))) = 4 ; op("det4")(op("SCore")) = -8 ; op("signSum") = 4 ; op("SCore") = op("ad4")(op("ad4")(op("DDiag"), op("OSym")), op("OAnti")) ; op("cm4")(op("OSym"), op("OAnti"))_(0 3) = 2 ; op("cm4")(op("DDiag"), op("OOff"))_(1 2) = 2
@basis D.BO.9.1, D.BT.1.1
@math The core sign matrix carries ten plus entries and six minus entries, trace two, squared trace four and determinant minus eight, and it decomposes exactly into the three parts. The Janus part is of order three and annihilates both two-A and two-S while moving the plus direction onto minus three times the weak direction, the static part has the four exact integer eigenvectors, the mixed commutator survives only on the two plus-weak corners, and the crossing commutator is nonzero exactly on the six transitions through the Z direction.
@phys The sign chart splits the core into a static part and a rotating part, and the rotation is the Janus turn that leaves the two sector rays fixed.
@proof op("tr4i")(op("SCore")) = 2 ; op("det4")(op("SCore")) = -8 ; op("signSum") = 4 | [D.BO.9.1]
@proof op("SCore") = op("ad4")(op("ad4")(op("DDiag"), op("OSym")), op("OAnti")) ; op("cm4")(op("OSym"), op("OAnti"))_(0 3) = 2 | [D.BO.9.1, D.BT.1.1]
@proof op("cm4")(op("DDiag"), op("OOff"))_(1 2) = 2 ; op("cm4")(op("DDiag"), op("OOff"))_(1 0) = -2 | [D.BO.9.1]
@decl Qubiticks.BO9.BO9_fcore_sign_rotation_algebra

@block T.BO.9.2 | Orthogonal Blocks and Gram Minimal Polynomial | Theorem | Math
@stmt forall i, j : [2] ; op("blkGram")(0, 0)(i, j) = 2 (i = j) ; op("blkDet")(0, 0) = -2 ; op("blkDet")(0, 1) = 2 ; op("GCore")^2 - 8 op("GCore") + 8 = 0 ; op("tr4i")(op("GCore")) = 16 ; op("tr4i")(op("GCore")^2) = 96
@basis D.BO.9.1, D.BT.1.1
@math The four two-by-two blocks are each orthogonal up to the exact factor two, the two blocks below the diagonal carry determinant minus two and the two above plus two, and the Gram matrix satisfies its quadratic minimal polynomial with trace sixteen and squared trace ninety six, so its spectrum is the two values four plus and four minus two root two, each twice.
@phys The core sign chart is orthogonal up to a single exact scale, which is why its Gram matrix is exhausted by one quadratic relation.
@proof forall i, j : [2] ; op("blkGram")(0, 0)(i, j) = 2 (i = j) ; op("blkGram")(1, 1)(i, j) = 2 (i = j) | [D.BO.9.1]
@proof op("blkDet")(0, 0) = -2 ; op("blkDet")(1, 1) = 2 | [D.BO.9.1]
@proof op("GCore")^2 - 8 op("GCore") + 8 = 0 ; op("tr4i")(op("GCore")) = 16 ; op("tr4i")(op("GCore")^2) = 96 | [D.BO.9.1, D.BT.1.1]
@decl Qubiticks.BO9.BO9_fcore_orthogonal_blocks_and_gram

@block T.BO.9.3 | 26D Pole Adjoint Loop Census | Theorem | Math
@stmt op("ac2")(16) = 6 ; op("ac4")(16) = 684 ; op("ag2")(16) = 16 ; op("ag3")(16) = 240 ; op("ac2")(9) = 19 ; op("ac4")(9) = 2167 ; op("ac2")(25) = 1 ; op("ag3")(25) = 0 ; op("trAC2") = 230 ; op("trAC4") = 26018 ; op("trAG2") = 586 ; op("trAG3") = 12864
@basis D.BO.9.1, D.BO.7.1
@math The particle coset graph carries one hundred fifteen edges and the carrier graph two hundred ninety three, and their loop diagonals are read node by node: the electromagnetic node, the three colour-like poles, the octet, the plus direction, the two weak-like poles and the dark direction each carry their own exact tuples, the dark direction alone has no cubic self-interaction vertex, and the four global traces are two hundred thirty, twenty six thousand eighteen, five hundred eighty six and twelve thousand eight hundred sixty four.
@phys The one-loop and two-loop reads of the pole graph are exact integers, so the loop content of every pole is a finite graph invariant rather than an integral.
@proof op("trAC2") = 230 = 2 times 115 ; op("trAG2") = 586 = 2 times 293 | [D.BO.9.1]
@proof op("ac2")(9) = 19 ; op("ac4")(9) = 2167 ; op("ag3")(25) = 0 | [D.BO.7.1, D.BO.9.1]
@proof op("trAC4") = 26018 ; op("trAG3") = 12864 = 6 times 2144 | [D.BO.9.1]
@decl Qubiticks.BO9.node
@decl Qubiticks.BO9.all26
@decl Qubiticks.BO9.sum26
@decl Qubiticks.BO9.negLum
@decl Qubiticks.BO9.posCore
@decl Qubiticks.BO9.sOct
@decl Qubiticks.BO9.isEM
@decl Qubiticks.BO9.isDp
@decl Qubiticks.BO9.isDm
@decl Qubiticks.BO9.lumP
@decl Qubiticks.BO9.lumM
@decl Qubiticks.BO9.ACoset
@decl Qubiticks.BO9.AG26
@decl Qubiticks.BO9.mul26
@decl Qubiticks.BO9.ac2
@decl Qubiticks.BO9.ac4
@decl Qubiticks.BO9.ag2
@decl Qubiticks.BO9.ag3
@decl Qubiticks.BO9.trAC2
@decl Qubiticks.BO9.trAC4
@decl Qubiticks.BO9.trAG2
@decl Qubiticks.BO9.trAG3
@decl Qubiticks.BO9.BO9_pole_adjoint_loop_census

@block T.BO.9.4 | Electroweak Rational Identities | Theorem | Math
@stmt 2 times 256 times 49 = 32 times 784 ; 20^4 times 4802 = 2 times 625 times 28^4 ; 6 times 4 = 24 ; 6 times 13 = 3 times 26 ; 52 - 4 = 48 ; 48 times 13 = 3 times 208 ; 32 times 9 = 2 times 144 ; 16 + 20 = 36
@basis D.BO.9.1, D.BO.7.1
@math The two squared-coupling shares clear without division, the luminous minus share moves from one quarter to three thirteenths with exact gap one over fifty two, and the on-shell Koide share moves by two ninths. The four subspace dimensions sixteen, twenty, twenty eight and thirty six close exactly against twenty four and twenty six.
@phys The electroweak shares are exact rational content of the subspace dimensions, so the carrier split moves them by a fixed rational rather than by a measured amount.
@proof 2 times 256 times 49 = 32 times 784 | [D.BO.9.1]
@proof 20^4 times 4802 = 2 times 625 times 28^4 | [D.BO.9.1]
@proof 48 times 13 = 3 times 208 ; 32 times 9 = 2 times 144 | [D.BO.7.1, D.BO.9.1]
@decl Qubiticks.BO9.u16
@decl Qubiticks.BO9.u20
@decl Qubiticks.BO9.u28
@decl Qubiticks.BO9.u36
@decl Qubiticks.BO9.c24
@decl Qubiticks.BO9.c26
@decl Qubiticks.BO9.shareBeforeNum
@decl Qubiticks.BO9.shareAfterNum
@decl Qubiticks.BO9.BO9_electroweak_rational_identities
-/

end BO9

end Qubiticks
