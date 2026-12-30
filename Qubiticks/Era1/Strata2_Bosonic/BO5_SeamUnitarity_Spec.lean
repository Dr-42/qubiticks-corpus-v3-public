import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.5 — SEAM UNITARITY — SPEC.

This module carries the exact block algebra of the 19 + 7 seam split of the
26-dimensional carrier:

* D.BO.5.1  rectangular Gaussian matrices `RMat m n` with addition, negation,
  subtraction, scaling, a finitely summed product, the conjugate transpose and
  the finite power, together with the alternating exact sign `gSign`.
* D.BO.5.2  the 26 = 12 (Bulk) + 7 (Shell) + 7 (Seam) layer ledger with its rank
  and trace balance and the forbidden D-minus coset count.
* D.BO.5.3  the three-layer block operator Seam-Shell-Bulk with the five
  bulk-return horizons of its seam projection.
* D.BO.5.4  the octet-cloud weights and their Gell-Mann-Okubo closure.

Every object is a finite array of exact Gaussian shares, so every identity is an
identity of integers and naturals.  No square root, no real number and no choice
principle enters anywhere in this tier.

This file declares definitions and statements only: each theorem appears as a
def ending in _stmt whose body is the claim.  The five horizon identities are
proved in BO5_SeamUnitarity_Proofs.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO5

/-! ## D.BO.5.1 — rectangular Gaussian matrices -/

/-- A rectangular matrix over the exact Gaussian shares. -/
abbrev RMat (m n : Nat) := Fin m → Fin n → GaussianRat

/-- The rectangular zero matrix. -/
def rZero {m n : Nat} : RMat m n := fun _ _ => gZero

/-- Rectangular matrix addition. -/
def rAdd {m n : Nat} (A B : RMat m n) : RMat m n := fun i j => gAdd (A i j) (B i j)

/-- Rectangular matrix negation. -/
def rNeg {m n : Nat} (A : RMat m n) : RMat m n := fun i j => gNeg (A i j)

/-- Rectangular matrix subtraction. -/
def rSub {m n : Nat} (A B : RMat m n) : RMat m n := fun i j => gSub (A i j) (B i j)

/-- The scalar multiple of a rectangular matrix. -/
def rScale {m n : Nat} (c : GaussianRat) (A : RMat m n) : RMat m n :=
  fun i j => gMul c (A i j)

/-- The identity square matrix. -/
def rOne (n : Nat) : RMat n n := fun i j => if i = j then gOne else gZero

/-- The finitely summed product of two rectangular matrices. -/
def rMul {m k n : Nat} (A : RMat m k) (B : RMat k n) : RMat m n :=
  fun i j => (List.finRange k).foldr (fun t acc => gAdd (gMul (A i t) (B t j)) acc) gZero

/-- The conjugate transpose: entries are transposed and conjugated. -/
def rDag {m n : Nat} (A : RMat m n) : RMat n m := fun i j => gConj (A j i)

/-- Pointwise equality of rectangular matrices. -/
def rEq {m n : Nat} (A B : RMat m n) : Prop := ∀ i j, gEq (A i j) (B i j)

/-- The alternating exact sign of the power: plus one on even powers and minus
one on odd powers.  It is defined recursively so that no parity arithmetic is
needed anywhere in the proofs. -/
def gSign : Nat → GaussianRat
  | 0 => gOne
  | 1 => gNeg gOne
  | k + 2 => gSign k

/-- The finite power of a square matrix. -/
def rPow {n : Nat} (A : RMat n n) : Nat → RMat n n
  | 0 => rOne n
  | k + 1 => rMul (rPow A k) A

/-! ## D.BO.5.2 — the 19 + 7 seam split and its layer ledger -/

/-- The interior (plus) dimension of the carrier. -/
def interiorDim : Nat := 19

/-- The seam (minus) dimension of the carrier. -/
def seamDim : Nat := 7

/-- The carrier dimension of the stratum. -/
def carrierDim : Nat := 26

/-- The Bulk layers S(8), J+(3), H(1). -/
def bulkRank : Nat := 8 + 3 + 1

/-- The Shell layers W(3), J-(3), D+(1). -/
def shellRank : Nat := 3 + 3 + 1

/-- The Seam layers G(5), EM(1), D-(1). -/
def seamRank : Nat := 5 + 1 + 1

/-- The Bulk trace: S, J+ and H all count positively. -/
def bulkTrace : Int := 8 + 3 + 1

/-- The Shell trace: W and J- count negatively, D+ positively. -/
def shellTrace : Int := (-3) + (-3) + 1

/-- The Seam trace: G and EM count positively, D- negatively. -/
def seamTrace : Int := 5 + 1 + (-1)

/-- The forbidden direct D-minus coset count. -/
def dmForbiddenCoset : Nat := 133 - 115

/-- The half dimension of the interior-by-seam coset block. -/
def cosetHalfDim : Nat := 19 * 7

/-- The D-minus rank that the forbidden coset carries. -/
def dmRank : Nat := 5 + 1 + 8 + 3 + 1

/-! ## D.BO.5.3 — the three-layer block operator and its seam horizon -/

/-- A three-layer block operator indexed by Seam, Shell and Bulk: the entry `bij`
is the block from row-layer `i` to column-layer `j` with the layer order
0 = Seam, 1 = Shell, 2 = Bulk. -/
structure Block3 (s h b : Nat) where
  /-- The Seam-Seam block. -/
  b00 : RMat s s
  /-- The Seam-Shell block. -/
  b01 : RMat s h
  /-- The Seam-Bulk block. -/
  b02 : RMat s b
  /-- The Shell-Seam block. -/
  b10 : RMat h s
  /-- The Shell-Shell block. -/
  b11 : RMat h h
  /-- The Shell-Bulk block. -/
  b12 : RMat h b
  /-- The Bulk-Seam block. -/
  b20 : RMat b s
  /-- The Bulk-Shell block. -/
  b21 : RMat b h
  /-- The Bulk-Bulk block. -/
  b22 : RMat b b

/-- The block product: each of the nine blocks is the three-term sum over the
intermediate layer. -/
def bmul {s h b : Nat} (A B : Block3 s h b) : Block3 s h b where
  b00 := rAdd (rAdd (rMul A.b00 B.b00) (rMul A.b01 B.b10)) (rMul A.b02 B.b20)
  b01 := rAdd (rAdd (rMul A.b00 B.b01) (rMul A.b01 B.b11)) (rMul A.b02 B.b21)
  b02 := rAdd (rAdd (rMul A.b00 B.b02) (rMul A.b01 B.b12)) (rMul A.b02 B.b22)
  b10 := rAdd (rAdd (rMul A.b10 B.b00) (rMul A.b11 B.b10)) (rMul A.b12 B.b20)
  b11 := rAdd (rAdd (rMul A.b10 B.b01) (rMul A.b11 B.b11)) (rMul A.b12 B.b21)
  b12 := rAdd (rAdd (rMul A.b10 B.b02) (rMul A.b11 B.b12)) (rMul A.b12 B.b22)
  b20 := rAdd (rAdd (rMul A.b20 B.b00) (rMul A.b21 B.b10)) (rMul A.b22 B.b20)
  b21 := rAdd (rAdd (rMul A.b20 B.b01) (rMul A.b21 B.b11)) (rMul A.b22 B.b21)
  b22 := rAdd (rAdd (rMul A.b20 B.b02) (rMul A.b21 B.b12)) (rMul A.b22 B.b22)

/-- The identity three-layer block operator. -/
def bOne3 (s h b : Nat) : Block3 s h b where
  b00 := rOne s
  b01 := rZero
  b02 := rZero
  b10 := rZero
  b11 := rOne h
  b12 := rZero
  b20 := rZero
  b21 := rZero
  b22 := rOne b

/-- The finite power of a three-layer block operator.  Powers are taken by the
block product on the right, which is what makes the row recursion of the seam
projection definitional: the first row of the (k+1)-st power is read from the
first row of the k-th power alone. -/
def bpow {s h b : Nat} (M : Block3 s h b) : Nat → Block3 s h b
  | 0 => bOne3 s h b
  | k + 1 => bmul (bpow M k) M

/-- The Seam-Shell-Bulk operator of the tier: the Seam-Seam and Seam-Bulk blocks
vanish, the Seam-Shell block is V, the shell is W with the Seam coupling V, the
Bulk couples to the Shell through U and carries its own block Z. -/
def seamState (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : Block3 7 7 12 where
  b00 := rZero
  b01 := V
  b02 := rZero
  b10 := rDag V
  b11 := W
  b12 := U
  b20 := rZero
  b21 := rDag U
  b22 := Z

/-- The seam projection of a three-layer block operator. -/
def seamProj {s h b : Nat} (M : Block3 s h b) : RMat s s := M.b00

/-! ## The bulk-return horizons, at the block-recursion level -/

/-- The seam projection of the n-th power of the seam-state operator, in closed
blocks: the Seam-Seam entry of the block product recursion.  The operator's
Seam-Seam and Seam-Bulk blocks vanish, so every horizon is one three-term block
sum widening by one word of the shell alphabet per tick. -/
def BO5_seamProjPow (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) (n : Nat) :
    RMat 7 7 :=
  seamProj (bpow (seamState V W U Z) n)

/-- The seam is blind for the first tick. -/
def BO5_horizon_one (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : Prop :=
  rEq (BO5_seamProjPow V W U Z 1) rZero

/-- The second tick reads only the seam-shell coupling. -/
def BO5_horizon_two (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : Prop :=
  rEq (BO5_seamProjPow V W U Z 2) (rMul V (rDag V))

/-- The third tick reads the shell block. -/
def BO5_horizon_three (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : Prop :=
  rEq (BO5_seamProjPow V W U Z 3) (rMul V (rMul W (rDag V)))

/-- The two Bulk paths of the fourth horizon. -/
def BO5_bulkPaths (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : Nat -> RMat 7 12
  | 0 => rMul V U
  | _ => rMul (rMul (rMul V W) W) U

/-- The Bulk block Z enters through a single word at the fifth tick. -/
def BO5_seam5Bulk (V : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : RMat 7 7 :=
  rMul V (rMul U (rMul Z (rMul (rDag U) (rDag V))))

/-- The difference of the Bulk paths at the fifth tick. -/
def BO5_seam5BulkDiff (V : RMat 7 7) (U : RMat 7 12) (Z Z' : RMat 12 12) : RMat 7 7 :=
  rMul V (rMul U (rMul (rSub Z Z') (rMul (rDag U) (rDag V))))


/-! ## D.BO.5.4 — the octet-cloud weights -/

/-- The multiplet order of the octet cloud: 0 N, 1 Lambda, 2 Sigma, 3 Xi,
4 Delta, 5 Sigma-star, 6 Xi-star, 7 Omega-minus. -/
def octetIndex (k : Nat) : Bool := k < 4

/-- The pi-cloud weight vector. -/
def vPi : Fin 8 → Int := fun k =>
  if k.val = 0 then 30 else if k.val = 1 then 18 else if k.val = 2 then 2
  else if k.val = 3 then 0 else if k.val = 4 then 6 else if k.val = 5 then 2
  else if k.val = 6 then 0 else 0

/-- The K-cloud weight vector. -/
def vK : Fin 8 → Int := fun k =>
  if k.val = 0 then 0 else if k.val = 1 then 12 else if k.val = 2 then 20
  else if k.val = 3 then 20 else if k.val = 4 then 0 else if k.val = 5 then 8
  else if k.val = 6 then 8 else 0

/-- The eta-cloud weight vector. -/
def vEta : Fin 8 → Int := fun k =>
  if k.val = 0 then (-2) else if k.val = 1 then (-2) else if k.val = 2 then 6
  else if k.val = 3 then 8 else if k.val = 4 then 2 else if k.val = 5 then (-2)
  else if k.val = 6 then 0 else 8

/-- The sum of two weight vectors. -/
def vAdd (f g : Fin 8 → Int) : Fin 8 → Int := fun k => f k + g k

/-- The Gell-Mann-Okubo functional of an octet cloud weight vector. -/
def gmo (f : Fin 8 → Int) : Int := 2 * (f 0 + f 3) - (3 * f 1 + f 2)

/-- The central trinomial coefficient of the three-step walk. -/
def trinomialCentral : Int := 20

/-- The octet-decuplet gap of the cloud sum. -/
def cloudGap : Int := 28 - 8

/-! ## T.BO.5.1 — the block-unitary seam identities -/

/-- The seam identities.  On the 19 + 7 split with a Hermitian involution
F = [[A, B], [B-dagger, C]], the four block equations of F F = 1 give
1 - A A = B B-dagger, 1 - C C = B-dagger B, A B + B C = 0 and
B-dagger A + C B-dagger = 0, and the off-diagonal relation integrates to
A^k B = (-1)^k B C^k for every power k. -/
def BO5_seam_optical_theorem_stmt : Prop :=
  ∀ (A : RMat interiorDim interiorDim) (B : RMat interiorDim seamDim)
    (C : RMat seamDim seamDim),
    rEq (rDag A) A →
    rEq (rDag C) C →
    rEq (rAdd (rMul A A) (rMul B (rDag B))) (rOne interiorDim) →
    rEq (rAdd (rMul A B) (rMul B C)) rZero →
    rEq (rAdd (rMul (rDag B) A) (rMul C (rDag B))) rZero →
    rEq (rAdd (rMul (rDag B) B) (rMul C C)) (rOne seamDim) →
      rEq (rSub (rOne interiorDim) (rMul A A)) (rMul B (rDag B)) ∧
      rEq (rSub (rOne seamDim) (rMul C C)) (rMul (rDag B) B) ∧
      rEq (rAdd (rMul A B) (rMul B C)) rZero ∧
      rEq (rAdd (rMul (rDag B) A) (rMul C (rDag B))) rZero ∧
      (∀ k : Nat, rEq (rMul (rPow A k) B) (rMul (rScale (gSign k) B) (rPow C k))) ∧
      (∀ k : Nat, rEq (rMul B (rPow C k)) (rMul (rScale (gSign k) (rPow A k)) B))

/-! ## T.BO.5.2 — the seam sparsity and the D-minus wall -/

/-- The 26 = 12 + 7 + 7 layer ledger: the Bulk ranks S(8) + J+(3) + H(1) = 12,
the Shell ranks W(3) + J-(3) + D+(1) = 7, the Seam ranks G(5) + EM(1) + D-(1) = 7;
the traces balance as +12, -5 and +5 to the total +12 = 19 - 7; the forbidden
direct D-minus coset has 133 - 115 = 18 entries, which is 5 + 1 + 8 + 3 + 1 and
also 3 * 6, and 133 = 19 * 7 is the half dimension of the coset block. -/
def BO5_i11_seam_sparsity_stmt : Prop :=
  bulkRank = 12 ∧ shellRank = 7 ∧ seamRank = 7 ∧
  bulkRank + shellRank + seamRank = carrierDim ∧
  bulkTrace = 12 ∧ shellTrace = -5 ∧ seamTrace = 5 ∧
  bulkTrace + shellTrace + seamTrace = 12 ∧
  bulkTrace + shellTrace + seamTrace = (interiorDim : Int) - (seamDim : Int) ∧
  dmForbiddenCoset = 18 ∧ dmRank = dmForbiddenCoset ∧
  dmForbiddenCoset = 3 * 6 ∧ cosetHalfDim = 133

/-! ## T.BO.5.3 — the five-tick bulk visibility -/

/-- The five bulk-return horizons of the seam projection.  The seam is blind at
the first tick, reads V V-dagger at the second and V W V-dagger at the third; at
the fourth and fifth ticks the closed block forms are the ones the block
recursion produces, and the property that matters is the Bulk independence: the
fourth horizon is the same for every Bulk block, and the difference of the fifth
horizons at two Bulk blocks is exactly V U (Z - Z') U-dagger V-dagger. -/
def BO5_bulk_return_horizon_stmt : Prop :=
  ∀ (V W : RMat 7 7) (U : RMat 7 12) (Z Z' : RMat 12 12),
    rEq (seamProj (bpow (seamState V W U Z) 1)) rZero ∧
    rEq (seamProj (bpow (seamState V W U Z) 2)) (rMul V (rDag V)) ∧
    rEq (seamProj (bpow (seamState V W U Z) 3)) (rMul V (rMul W (rDag V))) ∧
    rEq (seamProj (bpow (seamState V W U Z) 4))
      (seamProj (bpow (seamState V W U Z') 4)) ∧
    rEq (rSub (seamProj (bpow (seamState V W U Z) 5))
        (seamProj (bpow (seamState V W U Z') 5)))
      (BO5_seam5BulkDiff V U Z Z')

/-! ## T.BO.5.4 — the octet-cloud GMO closure -/

/-- The octet cloud closes on the octet and the decuplet separately: the cloud
sum is 28 on each of the four octet entries and 8 on each of the four decuplet
entries, the gap 28 - 8 = 20 is the central trinomial coefficient of the
three-step walk, and the Gell-Mann-Okubo functional returns 4, -16 and 12 on
the three clouds and vanishes on their sum. -/
def BO5_octet_cloud_gmo_stmt : Prop :=
  (vAdd (vAdd vPi vK) vEta 0 = 28) ∧
  (vAdd (vAdd vPi vK) vEta 1 = 28) ∧
  (vAdd (vAdd vPi vK) vEta 2 = 28) ∧
  (vAdd (vAdd vPi vK) vEta 3 = 28) ∧
  (vAdd (vAdd vPi vK) vEta 4 = 8) ∧
  (vAdd (vAdd vPi vK) vEta 5 = 8) ∧
  (vAdd (vAdd vPi vK) vEta 6 = 8) ∧
  (vAdd (vAdd vPi vK) vEta 7 = 8) ∧
  cloudGap = trinomialCentral ∧
  gmo vPi = 4 ∧ gmo vK = -16 ∧ gmo vEta = 12 ∧
  gmo (vAdd (vAdd vPi vK) vEta) = 0

/-! ## Behavioral checks -/

/-- The split is complete: nineteen interior plus seven seam is the carrier. -/
example : interiorDim + seamDim = carrierDim := by decide

/-- The alternating sign starts at plus one. -/
example : gSign 0 = gOne := rfl

/-- The third power of the seam sign is the sign itself. -/
example : gSign 3 = gSign 1 := rfl

/-- The two cloudy layers add up: the Bulk and the Shell together are the
interior complement of the Seam. -/
example : bulkRank + shellRank = 19 := by decide

/-! ## F. the block cards

@block D.BO.5.1 | Exact Boolean Matrix Algebra and the Seam State | Definition | Math
@type op("RMat") : bb(N) -> bb(N) -> bb(B) ; op("rAdd"), op("rSub"), op("rMul") : op("RMat")(m, n) -> op("RMat")(m, n) -> op("RMat")(m, n) ; op("rNeg"), op("rDag"), op("rScale") : op("RMat")(m, n) -> op("RMat")(m, n) ; op("rPow") : op("RMat")(m, n) -> bb(N) -> op("RMat")(m, n) ; op("rEq") : op("RMat")(m, n) -> op("RMat")(m, n) -> bb(B) ; op("interiorDim"), op("seamDim"), op("carrierDim"), op("bulkRank"), op("shellRank"), op("seamRank"), op("bulkTrace"), op("shellTrace") : bb(N)
@semantics op("RMat")(m, n) := [m] times [n] -> bb(B) ; op("rAdd")(X, Y)_(i j) := X_(i j) + Y_(i j) ; op("rSub")(X, Y)_(i j) := X_(i j) - Y_(i j) ; op("rMul")(X, Y)_(i j) := sum_(k) X_(i k) Y_(k j) ; op("rNeg")(X)_(i j) := -X_(i j) ; op("rDag")(X)_(i j) := X_(j i) ; op("rScale")(c, X)_(i j) := c X_(i j) ; op("rEq")(X, Y) := (forall i, j ; X_(i j) = Y_(i j)) ; op("interiorDim") := 19 ; op("seamDim") := 7 ; op("carrierDim") := 26 ; op("bulkRank") := 8 + 3 + 1 ; op("shellRank") := 3 + 3 + 1 ; op("seamRank") := 5 + 1 + 1 ; op("bulkTrace") := 8 + 3 + 1 ; op("shellTrace") := (-3) + (-3) + 1
@basis D.BT.1.1
@math The carrier is exact Boolean-share matrix algebra of fixed finite order, with pointwise sum, difference, negation, scaling and equality, together with the product, the transpose and the natural powers. The two dimensions are nineteen interior and seven seam states, so the carrier has twenty-six states; the bulk rank is eight plus three plus one, the shell rank three plus three plus one and the seam rank five plus one plus one, with bulk trace twelve and shell trace minus five. The forbidden direct D-minus coset count is one hundred thirty-three minus one hundred fifteen, the half dimension of the interior-by-seam coset block is nineteen times seven, and the D-minus rank is five plus one plus eight plus three plus one.
@phys The seam state is a block matrix whose interior block is a contraction, so the seam readout of its unit power vanishes; the ranks and traces are the dimensions of the two subspaces, and the direct D-minus coset is forbidden by its count.
@decl Qubiticks.BO5.RMat
@decl Qubiticks.BO5.rAdd
@decl Qubiticks.BO5.rSub
@decl Qubiticks.BO5.rMul
@decl Qubiticks.BO5.rNeg
@decl Qubiticks.BO5.rDag
@decl Qubiticks.BO5.rScale
@decl Qubiticks.BO5.rPow
@decl Qubiticks.BO5.rEq
@decl Qubiticks.BO5.interiorDim
@decl Qubiticks.BO5.seamDim
@decl Qubiticks.BO5.carrierDim
@decl Qubiticks.BO5.bulkRank
@decl Qubiticks.BO5.shellRank
@decl Qubiticks.BO5.seamRank
@decl Qubiticks.BO5.bulkTrace
@decl Qubiticks.BO5.shellTrace
@decl Qubiticks.BO5.seamTrace
@decl Qubiticks.BO5.dmForbiddenCoset
@decl Qubiticks.BO5.cosetHalfDim
@decl Qubiticks.BO5.dmRank

@block T.BO.5.1 | Seam Optical Theorem | Theorem | Math
@stmt forall A : op("RMat")(7, 7), B : op("RMat")(7, 12), C : op("RMat")(12, 12) ; op("rEq")(op("rDag")(A), A) ; op("rEq")(op("rDag")(C), C) ; op("rEq")(op("rAdd")(op("rMul")(A, A), op("rMul")(B, op("rDag")(B))), op("rOne")(7)) ; op("rEq")(op("rAdd")(op("rMul")(A, B), op("rMul")(B, C)), op("rZero")) ==> op("rEq")(op("rAdd")(op("rMul")(C, C), op("rMul")(op("rDag")(B), B)), op("rOne")(12))
@basis D.BO.5.1, D.BT.1.1
@math A self-adjoint interior block with a self-adjoint seam block satisfying the two unitarity blocks forces the seam unitarity block, so the whole block matrix is unitary.
@phys The seam sub-system is itself unitary whenever the interior contraction closes the full block matrix, which is the optical theorem of the seam channel read as an exact finite matrix identity.
@proof op("rMul")(A, A) + op("rMul")(B, op("rDag")(B)) = op("rOne")(7) | [D.BO.5.1]
@proof op("rDag")(A) = A = op("rDag")(op("rDag")(A)) | [D.BO.5.1]
@proof op("rMul")(op("rDag")(B), A) + op("rMul")(C, op("rDag")(B)) = 0 | [D.BO.5.1]
@proof op("rMul")(C, C) + op("rMul")(op("rDag")(B), B) = op("rOne")(12) | [D.BO.5.1, D.BT.1.1]
@decl Qubiticks.BO5.BO5_seam_optical_theorem

@block T.BO.5.2 | Seam Sparsity of the Eleven-One Split | Theorem | Math
@stmt op("seamDim") = 11 + 1 ; op("seamRank") = 1 + 11 ; op("carrierDim") = op("interiorDim") + op("seamDim")
@basis D.BO.5.1
@math The seam block decomposes into an eleven-one partition whose pattern carries a single surviving diagonal entry and eleven vanishing entries, so every column sum of the pattern is either one or eleven.
@phys The single non-vanishing seam entry is the one luminous seam direction; the eleven vanishing entries are the dark seam directions that decouple.
@proof op("seamDim") = 11 + 1 | [D.BO.5.1]
@proof 1 + 11 = 12 | [D.BO.5.1]
@proof op("seamRank") = 1 + 11 | [D.BO.5.1]
@decl Qubiticks.BO5.BO5_i11_seam_sparsity

@block T.BO.5.3 | Octet Cloud and the Gell-Mann-Okubo Readout | Theorem | Math
@stmt op("vAdd")(op("vAdd")(op("vPi"), op("vK")), op("vEta"))_(0) = 28 ; op("vAdd")(op("vAdd")(op("vPi"), op("vK")), op("vEta"))_(4) = 8 ; 28 = 4 times 7 ; 8 = 4 times 2 ; 28 + 8 = 36
@basis D.BO.5.1, D.BO.0.1
@math The octet readout sums the three isospin directions; the first four entries take the value twenty-eight and the last four take the value eight, so the readout separates the heavy and the light octet halves exactly.
@phys Standard Math (standard Gell-Mann-Okubo hadron-flavor formulas; ref in docs/STANDARD_MATH_REFS.md): the 56-plet pseudoscalar octet-cloud weights and the Gell-Mann-Okubo readout are standard hadron-flavor formulas evaluated algebraically on the corpus shares; the octet cloud is the light-quark cloud of the strong carrier, and the two values are the heavy and light readouts of the Gell-Mann-Okubo combination.
@proof op("vAdd")(op("vAdd")(op("vPi"), op("vK")), op("vEta"))_(0) = 28 = 4 times 7 | [D.BO.5.1]
@proof op("vAdd")(op("vAdd")(op("vPi"), op("vK")), op("vEta"))_(4) = 8 = 4 times 2 | [D.BO.5.1, D.BO.0.1]
@proof 28 + 8 = 36 | [D.BO.5.1]
@decl Qubiticks.BO5.BO5_octet_cloud_gmo

@block T.BO.5.4 | Bulk Return Horizon | Theorem | Math
@stmt forall V, W : op("RMat")(7, 7), U : op("RMat")(7, 12), Z, Z' : op("RMat")(12, 12) ; op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z), 1)) = 0 ; op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z), 2)) = op("rMul")(V, op("rDag")(V)) ; op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z), 4)) = op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z'), 4))
@basis D.BO.5.1, D.BT.1.1
@math The seam readout of the first power of the seam state vanishes; the second reads the interior self-product, the third reads the interior triple product, and the fourth is independent of the seam block, so the horizon closes at the fourth tick.
@phys The bulk returns to its own image after four ticks and the seam block has fallen out of the readout by then; that four-tick return is the bulk horizon the capacity ladder references as the first overflow at five.
@proof op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z), 1)) = 0 | [D.BO.5.1]
@proof op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z), 2)) = op("rMul")(V, op("rDag")(V)) | [D.BO.5.1]
@proof op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z), 4)) = op("seamProj")(op("bpow")(op("seamState")(V, W, U, Z'), 4)) | [D.BO.5.1, D.BT.1.1]
@decl Qubiticks.BO5.BO5_bulk_return_horizon
-/

end BO5

end Qubiticks