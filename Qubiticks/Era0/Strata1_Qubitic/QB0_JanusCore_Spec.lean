import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 Janus core: index signs, off-diagonal Janus
currents, their Hilbert-Schmidt totals, the output sign split, the four
Casimir operators, and the star / K4 boundary-lock adjacencies.

All data here are exact rational or integer matrices over the committed QB.0
algebra.  The eight defining commutators of the tier are not restated here;
the current identities below are new consequences in the Janus orientations.
-/

namespace Qubiticks
namespace QB0Janus
open Qubiticks.QB0

/-! ## The sixteen QB.0 indices and their twist signs -/

/-- The sixteen QB.0 generator positions, in the ordering of `gen16Val`:
zero through six are the positive even part (identity, signature and the five
traceless quadrupoles); seven through nine are the three boosts; ten through
twelve are the three rotations; thirteen through fifteen are the three twist
generators. -/
abbrev QB0Index := Fin 16

/-- The twist sign of a QB.0 index: minus one on the boosts and twist
generators (indices seven through nine and thirteen through fifteen), plus one
on the other ten indices. -/
def qb0Sign (k : QB0Index) : Int :=
  if k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15
  then -1 else 1

/-- Boolean positivity test for indices. -/
def qb0IsPositive (k : QB0Index) : Bool := decide (qb0Sign k = 1)

/-- Boolean negativity test for indices. -/
def qb0IsNegative (k : QB0Index) : Bool := decide (qb0Sign k = -1)

/-- The sixteen indices in their natural order. -/
def qb0All : List QB0Index := List.finRange 16

/-- Count of positive indices. -/
def qb0PosCount : Nat := (qb0All.filter qb0IsPositive).length

/-- Count of negative indices. -/
def qb0NegCount : Nat := (qb0All.filter qb0IsNegative).length

/-- The signed trace of the sixteen indices: the sum of their twist signs. -/
def qb0SignTrace : Int :=
  (qb0All.map qb0Sign).foldr (fun z acc => z + acc) 0

/-- The index set has sixteen elements. -/
def T_QB0Janus_index_card_stmt : Prop := qb0All.length = 16

/-- Ten indices carry twist sign plus one. -/
def T_QB0Janus_index_posCount_stmt : Prop := qb0PosCount = 10

/-- Six indices carry twist sign minus one. -/
def T_QB0Janus_index_negCount_stmt : Prop := qb0NegCount = 6

/-- The index sign trace equals four. -/
def T_QB0Janus_index_signTrace_stmt : Prop := qb0SignTrace = 4

/-- The signed trace is the positive count minus the negative count. -/
def T_QB0Janus_index_trace_eq_stmt : Prop :=
  qb0SignTrace = (qb0PosCount : Int) - (qb0NegCount : Int)

/-! ## The four Janus current families -/

/-- The Janus rotation-boost current. -/
def C_JW (i j : Fin 3) : Mat4 := comm4 (J i) (W j)

/-- The Janus rotation-rotation current. -/
def C_JJ (i j : Fin 3) : Mat4 := comm4 (J i) (J j)

/-- The Janus signature-rotation current. -/
def C_JS (i : Fin 3) : Mat4 := comm4 Sigma_op (J i)

/-- The Janus rotation-twist current. -/
def C_JK (i j : Fin 3) : Mat4 := comm4 (J i) (K j)

/-- The Hermitian output attached to the rotation-boost current: minus the
imaginary unit times the commutator. -/
def H_JW (i j : Fin 3) : Mat4 := u4Bracket (J i) (W j)

/-- The Hermitian output attached to the rotation-rotation current. -/
def H_JJ (i j : Fin 3) : Mat4 := u4Bracket (J i) (J j)

/-- The Hermitian output attached to the signature-rotation current. -/
def H_JS (i : Fin 3) : Mat4 := u4Bracket Sigma_op (J i)

/-- The Hermitian output attached to the rotation-twist current. -/
def H_JK (i j : Fin 3) : Mat4 := u4Bracket (J i) (K j)

/-- The rotation-boost current in the Janus orientation. -/
def T_QB0Janus_C_JW_identity_stmt : Prop :=
  ∀ i j : Fin 3, mEq (C_JW i j) (mScale gI (epsComb i j J))

/-- The rotation-rotation current in the Janus orientation. -/
def T_QB0Janus_C_JJ_identity_stmt : Prop :=
  ∀ i j : Fin 3, mEq (C_JJ i j) (mScale gI (epsComb i j W))

/-- The signature-rotation current in the Janus orientation. -/
def T_QB0Janus_C_JS_identity_stmt : Prop :=
  ∀ i : Fin 3, mEq (C_JS i) (mScale gI (mScale (gOfRat qFour) (K i)))

/-- The rotation-twist current in the Janus orientation. -/
def T_QB0Janus_C_JK_identity_stmt : Prop :=
  ∀ i j : Fin 3,
    mEq (C_JK i j)
      (mScale gI (mSub (mScale (gOfRat (dlt3 i j)) Sigma_op) (E_sym i j)))

/-! ## Hilbert-Schmidt totals of the four families -/

/-- The Hilbert-Schmidt norm squared of a matrix, as the trace of the
conjugate-transpose product. -/
def hsNormSq (C : Mat4) : GaussianRat := mTr (mMul (dagger C) C)

/-- The list of a two-index family over the three space directions. -/
def familyList33 (F : Fin 3 → Fin 3 → Mat4) : List Mat4 :=
  (List.finRange 3).foldr
    (fun i acc => (List.finRange 3).map (fun j => F i j) ++ acc) []

/-- The list of a one-index family over the three space directions. -/
def familyList3 (F : Fin 3 → Mat4) : List Mat4 :=
  (List.finRange 3).map F

/-- The sum of the Hilbert-Schmidt norms squared over a family list. -/
def hsTotal (L : List Mat4) : GaussianRat :=
  L.foldr (fun C acc => gAdd (hsNormSq C) acc) gZero

/-- Total Hilbert-Schmidt norm squared of the rotation-boost family. -/
def totalJW : GaussianRat := hsTotal (familyList33 C_JW)

/-- Total Hilbert-Schmidt norm squared of the rotation-rotation family. -/
def totalJJ : GaussianRat := hsTotal (familyList33 C_JJ)

/-- Total Hilbert-Schmidt norm squared of the signature-rotation family. -/
def totalJS : GaussianRat := hsTotal (familyList3 C_JS)

/-- Total Hilbert-Schmidt norm squared of the rotation-twist family. -/
def totalJK : GaussianRat := hsTotal (familyList33 C_JK)

/-- The rotation-boost family total is twelve. -/
def T_QB0Janus_totalJW_stmt : Prop := gEq totalJW (gOfRat (qOfInt 12))

/-- The rotation-rotation family total is twelve. -/
def T_QB0Janus_totalJJ_stmt : Prop := gEq totalJJ (gOfRat (qOfInt 12))

/-- The signature-rotation family total is ninety-six. -/
def T_QB0Janus_totalJS_stmt : Prop := gEq totalJS (gOfRat (qOfInt 96))

/-- The rotation-twist family total is thirty-six. -/
def T_QB0Janus_totalJK_stmt : Prop := gEq totalJK (gOfRat (qOfInt 36))

/-! ## Rational coordinates and the positive / negative spans -/

/-- Index positivity as a proposition. -/
def IsPositiveIndex (k : QB0Index) : Prop := qb0Sign k = 1

/-- Index negativity as a proposition. -/
def IsNegativeIndex (k : QB0Index) : Prop := qb0Sign k = -1

/-- A rational coordinate vector is supported in the positive span. -/
def PositiveSupport (c : Fin 16 → RatV3) : Prop :=
  ∀ k : Fin 16, ¬ qEq (c k) qZero → IsPositiveIndex k

/-- A rational coordinate vector is supported in the negative span. -/
def NegativeSupport (c : Fin 16 → RatV3) : Prop :=
  ∀ k : Fin 16, ¬ qEq (c k) qZero → IsNegativeIndex k

/-- A matrix lies in the positive generator span. -/
def InPositiveSpan (X : Mat4) : Prop :=
  ∃ c : Fin 16 → RatV3, mEq X (gen16Comb c) ∧ PositiveSupport c

/-- A matrix lies in the negative generator span. -/
def InNegativeSpan (X : Mat4) : Prop :=
  ∃ c : Fin 16 → RatV3, mEq X (gen16Comb c) ∧ NegativeSupport c

/-- A coordinate vector supported on three consecutive indices. -/
def coef3 (base : Nat) (a b c : RatV3) : Fin 16 → RatV3 :=
  fun k =>
    if k.val = base then a
    else if k.val = base + 1 then b
    else if k.val = base + 2 then c
    else qZero

/-- Rat two thirds. -/
def qTwoThirds : RatV3 := ⟨2, 3, by decide⟩

/-- The rotation-boost output coordinates, on the rotation indices ten to
twelve. -/
def coefJW (i j : Fin 3) : Fin 16 → RatV3 :=
  coef3 10 (eps3 i j (0 : Fin 3)) (eps3 i j (1 : Fin 3)) (eps3 i j (2 : Fin 3))

/-- The rotation-rotation output coordinates, on the boost indices seven to
nine. -/
def coefJJ (i j : Fin 3) : Fin 16 → RatV3 :=
  coef3 7 (eps3 i j (0 : Fin 3)) (eps3 i j (1 : Fin 3)) (eps3 i j (2 : Fin 3))

/-- The signature-rotation output coordinates, on the twist indices thirteen
to fifteen. -/
def coefJS (i : Fin 3) : Fin 16 → RatV3 :=
  fun k =>
    if k.val = 13 ∧ i.val = 0 then qFour
    else if k.val = 14 ∧ i.val = 1 then qFour
    else if k.val = 15 ∧ i.val = 2 then qFour
    else qZero

/-- The rotation-twist output coordinates: the diagonal part is two thirds of
the signature direction minus the corresponding traceless diagonal
quadrupole, and the off-diagonal part is minus the corresponding traceless
off-diagonal quadrupole. -/
def coefJK (i j : Fin 3) : Fin 16 → RatV3 :=
  fun k =>
    if i = j then
      if k.val = 1 then qTwoThirds
      else if i.val = 0 ∧ k.val = 2 then qNeg qOne
      else if i.val = 1 ∧ k.val = 3 then qNeg qOne
      else if i.val = 2 ∧ k.val = 2 then qOne
      else if i.val = 2 ∧ k.val = 3 then qOne
      else qZero
    else
      if ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) ∧ k.val = 4
      then qNeg qOne
      else if ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)) ∧ k.val = 5
      then qNeg qOne
      else if ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)) ∧ k.val = 6
      then qNeg qOne
      else qZero

/-- The rotation-boost output lies in the positive span. -/
def T_QB0Janus_H_JW_pos_stmt : Prop :=
  ∀ i j : Fin 3, InPositiveSpan (H_JW i j)

/-- The rotation-rotation output lies in the negative span. -/
def T_QB0Janus_H_JJ_neg_stmt : Prop :=
  ∀ i j : Fin 3, InNegativeSpan (H_JJ i j)

/-- The signature-rotation output lies in the negative span. -/
def T_QB0Janus_H_JS_neg_stmt : Prop :=
  ∀ i : Fin 3, InNegativeSpan (H_JS i)

/-- The rotation-twist output lies in the positive span. -/
def T_QB0Janus_H_JK_pos_stmt : Prop :=
  ∀ i j : Fin 3, InPositiveSpan (H_JK i j)

/-- The positive output weight: the sum of the Hilbert-Schmidt totals of the
two families whose outputs lie in the positive span. -/
def posWeight : RatV3 := qAdd (totalJW.1) (totalJK.1)

/-- The negative output weight: the sum of the Hilbert-Schmidt totals of the
two families whose outputs lie in the negative span. -/
def negWeight : RatV3 := qAdd (totalJJ.1) (totalJS.1)

/-- The positive output weight is forty-eight. -/
def T_QB0Janus_posWeight_stmt : Prop := qEq posWeight (qOfInt 48)

/-- The negative output weight is one hundred eight. -/
def T_QB0Janus_negWeight_stmt : Prop := qEq negWeight (qOfInt 108)

/-- The two output weights are not equal. -/
def T_QB0Janus_weights_ne_stmt : Prop := ¬ qEq posWeight negWeight

/-- The two output weights are not in the ten-to-six index ratio. -/
def T_QB0Janus_weights_not_ratio_stmt : Prop :=
  ¬ qEq (qMul posWeight (qOfInt 6)) (qMul negWeight (qOfInt 10))

/-! ## Casimir operators -/

/-- The rotation-boost Casimir operator: minus the sum of squares of the nine
ordered currents. -/
def casimirJW : Mat4 :=
  mNeg (mSum 4 (familyList33 (fun i j => mMul (C_JW i j) (C_JW i j))))

/-- The rotation-rotation Casimir operator. -/
def casimirJJ : Mat4 :=
  mNeg (mSum 4 (familyList33 (fun i j => mMul (C_JJ i j) (C_JJ i j))))

/-- The signature-rotation Casimir operator. -/
def casimirJS : Mat4 :=
  mNeg (mSum 4 (familyList3 (fun i => mMul (C_JS i) (C_JS i))))

/-- The rotation-twist Casimir operator. -/
def casimirJK : Mat4 :=
  mNeg (mSum 4 (familyList33 (fun i j => mMul (C_JK i j) (C_JK i j))))

/-- Trace of the rotation-boost Casimir is twelve. -/
def T_QB0Janus_casimirJW_trace_stmt : Prop :=
  gEq (mTr casimirJW) (gOfRat (qOfInt 12))

/-- Trace of the rotation-rotation Casimir is twelve. -/
def T_QB0Janus_casimirJJ_trace_stmt : Prop :=
  gEq (mTr casimirJJ) (gOfRat (qOfInt 12))

/-- Trace of the signature-rotation Casimir is ninety-six. -/
def T_QB0Janus_casimirJS_trace_stmt : Prop :=
  gEq (mTr casimirJS) (gOfRat (qOfInt 96))

/-- Trace of the rotation-twist Casimir is thirty-six. -/
def T_QB0Janus_casimirJK_trace_stmt : Prop :=
  gEq (mTr casimirJK) (gOfRat (qOfInt 36))

/-- A diagonal four-by-four matrix over the Gaussian rationals. -/
def diag4 (a b c d : RatV3) : Mat4 :=
  fun i j =>
    if i = j then
      gOfRat
        (if i.val = 0 then a
         else if i.val = 1 then b
         else if i.val = 2 then c else d)
    else gZero

/-- A rational four-by-four matrix from integer entries. -/
def intMat4 (f : Fin 4 → Fin 4 → Int) : Mat4 :=
  fun i j => (qOfInt (f i j), qZero)

/-- A rational four-by-four matrix from sign entries. -/
def signMat4 (f : Fin 4 → Fin 4 → Bool) : Mat4 :=
  fun i j => if f i j then gOne else gNeg gOne

/-- A rational four-by-four matrix from half-third entries. -/
def qMat4 (f : Fin 4 → Fin 4 → RatV3) : Mat4 :=
  fun i j => gOfRat (f i j)

/-- The diagonalizing basis for the rotation-boost, signature-rotation and
rotation-twist Casimirs. -/
def P_JW : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then gOne
    else if i.val = 1 ∧ j.val = 1 then gOne
    else if i.val = 1 ∧ j.val = 3 then gOne
    else if i.val = 2 ∧ j.val = 1 then gOne
    else if i.val = 2 ∧ j.val = 3 then gNeg gOne
    else if i.val = 3 ∧ j.val = 2 then gOne
    else gZero

/-- The inverse of the diagonalizing basis `P_JW`. -/
def Pinv_JW : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then gOne
    else if i.val = 1 ∧ j.val = 1 then gHalf
    else if i.val = 1 ∧ j.val = 2 then gHalf
    else if i.val = 2 ∧ j.val = 3 then gOne
    else if i.val = 3 ∧ j.val = 1 then gHalf
    else if i.val = 3 ∧ j.val = 2 then gNeg gHalf
    else gZero

/-- The diagonalizing basis for the rotation-rotation Casimir. -/
def P_JJ : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then gOne
    else if i.val = 1 ∧ j.val = 0 then gOne
    else if i.val = 1 ∧ j.val = 3 then gOne
    else if i.val = 2 ∧ j.val = 0 then gNeg gOne
    else if i.val = 2 ∧ j.val = 3 then gOne
    else if i.val = 3 ∧ j.val = 2 then gOne
    else gZero

/-- The inverse of the diagonalizing basis `P_JJ`. -/
def Pinv_JJ : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then gHalf
    else if i.val = 0 ∧ j.val = 2 then gNeg gHalf
    else if i.val = 1 ∧ j.val = 0 then gOne
    else if i.val = 2 ∧ j.val = 3 then gOne
    else if i.val = 3 ∧ j.val = 1 then gHalf
    else if i.val = 3 ∧ j.val = 2 then gHalf
    else gZero

/-- `P_JW` and `Pinv_JW` are mutually inverse. -/
def T_QB0Janus_PJW_inv_stmt : Prop :=
  mEq (mMul P_JW Pinv_JW) I4 ∧ mEq (mMul Pinv_JW P_JW) I4

/-- `P_JJ` and `Pinv_JJ` are mutually inverse. -/
def T_QB0Janus_PJJ_inv_stmt : Prop :=
  mEq (mMul P_JJ Pinv_JJ) I4 ∧ mEq (mMul Pinv_JJ P_JJ) I4

/-- The rotation-boost Casimir diagonalizes to the spectrum two, two, two,
six. -/
def T_QB0Janus_casimirJW_diag_stmt : Prop :=
  mEq casimirJW
    (mMul (mMul P_JW (diag4 (qOfInt 2) (qOfInt 2) (qOfInt 2) (qOfInt 6)))
      Pinv_JW)

/-- The rotation-rotation Casimir diagonalizes to the spectrum zero, four,
four, four. -/
def T_QB0Janus_casimirJJ_diag_stmt : Prop :=
  mEq casimirJJ
    (mMul (mMul P_JJ (diag4 (qOfInt 0) (qOfInt 4) (qOfInt 4) (qOfInt 4)))
      Pinv_JJ)

/-- The signature-rotation Casimir diagonalizes to the spectrum sixteen,
sixteen, sixteen, forty-eight. -/
def T_QB0Janus_casimirJS_diag_stmt : Prop :=
  mEq casimirJS
    (mMul (mMul P_JW (diag4 (qOfInt 16) (qOfInt 16) (qOfInt 16) (qOfInt 48)))
      Pinv_JW)

/-- The rotation-twist Casimir diagonalizes to the spectrum eight, eight,
eight, twelve. -/
def T_QB0Janus_casimirJK_diag_stmt : Prop :=
  mEq casimirJK
    (mMul (mMul P_JW (diag4 (qOfInt 8) (qOfInt 8) (qOfInt 8) (qOfInt 12)))
      Pinv_JW)

/-! ## Star and K4 boundary-lock adjacencies -/

/-- The star adjacency on the four boundary-lock positions: the three spokes
from the hub three to the rim zero, one, two and their reverses. -/
def starAdj : Mat4 :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 3) ∨ (i.val = 1 ∧ j.val = 3) ∨
       (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) ∨
       (i.val = 3 ∧ j.val = 1) ∨ (i.val = 3 ∧ j.val = 2)
    then gOne else gZero

/-- The two-dimensional block of the star adjacency on the span of the
all-ones rim vector and the hub. -/
def starBlock2 : GMat 2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then gOne
    else if i.val = 1 ∧ j.val = 0 then gOfRat qThree
    else gZero

/-- The four-dimensional star block with the two-dimensional block in the
leading corner and zeros elsewhere. -/
def starBlock4 : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then gOne
    else if i.val = 1 ∧ j.val = 0 then gOfRat qThree
    else gZero

/-- The rational basis taking the star adjacency to the block form. -/
def P_star : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then gOne
    else if i.val = 0 ∧ j.val = 2 then gOne
    else if i.val = 0 ∧ j.val = 3 then gOne
    else if i.val = 1 ∧ j.val = 0 then gOne
    else if i.val = 1 ∧ j.val = 2 then gNeg gOne
    else if i.val = 2 ∧ j.val = 0 then gOne
    else if i.val = 2 ∧ j.val = 3 then gNeg gOne
    else if i.val = 3 ∧ j.val = 1 then gOne
    else gZero

/-- The inverse of the star basis. -/
def Pinv_star : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then gOfRat qThird
    else if i.val = 0 ∧ j.val = 1 then gOfRat qThird
    else if i.val = 0 ∧ j.val = 2 then gOfRat qThird
    else if i.val = 1 ∧ j.val = 3 then gOne
    else if i.val = 2 ∧ j.val = 0 then gOfRat qThird
    else if i.val = 2 ∧ j.val = 1 then gNeg (gOfRat qTwoThirds)
    else if i.val = 2 ∧ j.val = 2 then gOfRat qThird
    else if i.val = 3 ∧ j.val = 0 then gOfRat qThird
    else if i.val = 3 ∧ j.val = 1 then gOfRat qThird
    else if i.val = 3 ∧ j.val = 2 then gNeg (gOfRat qTwoThirds)
    else gZero

/-- The star basis and its inverse are mutually inverse. -/
def T_QB0Janus_Pstar_inv_stmt : Prop :=
  mEq (mMul P_star Pinv_star) I4 ∧ mEq (mMul Pinv_star P_star) I4

/-- The star adjacency is rationally similar to its two-by-two block plus a
two-dimensional zero block. -/
def T_QB0Janus_star_similar_stmt : Prop :=
  mEq starAdj (mMul (mMul P_star starBlock4) Pinv_star)

/-- The star block squares to three times the identity. -/
def T_QB0Janus_star_block2_sq_stmt : Prop :=
  mEq (mMul starBlock2 starBlock2) (mScale (gOfRat qThree) (mOne 2))

/-- The star adjacency Frobenius norm squared is six. -/
def T_QB0Janus_star_frob_stmt : Prop :=
  gEq (hsNormSq starAdj) (gOfRat (qOfInt 6))

/-- The star adjacency is traceless. -/
def T_QB0Janus_star_trace_stmt : Prop := gEq (mTr starAdj) gZero

/-- The star adjacency satisfies the rational cube identity. -/
def T_QB0Janus_star_cube_stmt : Prop :=
  mEq (mMul (mMul starAdj starAdj) starAdj)
    (mScale (gOfRat qThree) starAdj)

/-! ### The quadratic extension generated by a root of three -/

/-- Pairs representing the quadratic extension with a root of three: the pair
`(a, b)` is `a + b sqrt(3)`. -/
abbrev Sqrt3Pair := RatV3 × RatV3

/-- Zero in the quadratic extension. -/
def s3Zero : Sqrt3Pair := (qZero, qZero)

/-- One in the quadratic extension. -/
def s3One : Sqrt3Pair := (qOne, qZero)

/-- The positive root of three in the quadratic extension. -/
def s3Sqrt : Sqrt3Pair := (qZero, qOne)

/-- Addition in the quadratic extension. -/
def s3Add (x y : Sqrt3Pair) : Sqrt3Pair := (qAdd x.1 y.1, qAdd x.2 y.2)

/-- Negation in the quadratic extension. -/
def s3Neg (x : Sqrt3Pair) : Sqrt3Pair := (qNeg x.1, qNeg x.2)

/-- Multiplication in the quadratic extension. -/
def s3Mul (x y : Sqrt3Pair) : Sqrt3Pair :=
  (qAdd (qMul x.1 y.1) (qMul qThree (qMul x.2 y.2)),
   qAdd (qMul x.1 y.2) (qMul x.2 y.1))

/-- Equality in the quadratic extension. -/
def s3Eq (x y : Sqrt3Pair) : Prop := qEq x.1 y.1 ∧ qEq x.2 y.2

/-- A rational number in the quadratic extension. -/
def s3OfRat (r : RatV3) : Sqrt3Pair := (r, qZero)

/-- The two-component vector `(1, sqrt(3))`. -/
def sqrt3PlusVec : Fin 2 → Sqrt3Pair :=
  fun i => if i.val = 0 then s3One else s3Sqrt

/-- The two-component vector `(1, -sqrt(3))`. -/
def sqrt3MinusVec : Fin 2 → Sqrt3Pair :=
  fun i => if i.val = 0 then s3One else s3Neg s3Sqrt

/-- The action of a rational two-by-two matrix on a two-component vector over
the quadratic extension. -/
def s3MatVec2 (M : GMat 2) (v : Fin 2 → Sqrt3Pair) : Fin 2 → Sqrt3Pair :=
  fun i =>
    s3Add (s3Mul (s3OfRat (M i 0).1) (v 0))
          (s3Mul (s3OfRat (M i 1).1) (v 1))

/-- The plus eigenvector of the star block over the quadratic extension. -/
def T_QB0Janus_star_block2_eigen_plus_stmt : Prop :=
  ∀ i : Fin 2,
    s3Eq (s3MatVec2 starBlock2 sqrt3PlusVec i)
      (s3Mul s3Sqrt (sqrt3PlusVec i))

/-- The minus eigenvector of the star block over the quadratic extension. -/
def T_QB0Janus_star_block2_eigen_minus_stmt : Prop :=
  ∀ i : Fin 2,
    s3Eq (s3MatVec2 starBlock2 sqrt3MinusVec i)
      (s3Mul (s3Neg s3Sqrt) (sqrt3MinusVec i))

/-! ### K4 adjacency -/

/-- The complete-graph adjacency on four positions: zero on the diagonal and
one off it. -/
def k4Adj : Mat4 :=
  fun i j => if i = j then gZero else gOne

/-- The Hadamard diagonalizing basis for the K4 adjacency. -/
def P_K4 : Mat4 := signMat4 (fun i j =>
  if i.val = 1 ∧ (j.val = 1 ∨ j.val = 3) then false
  else if i.val = 2 ∧ (j.val = 2 ∨ j.val = 3) then false
  else if i.val = 3 ∧ (j.val = 1 ∨ j.val = 2) then false
  else true)

/-- The inverse of the Hadamard basis, one quarter of the basis itself. -/
def Pinv_K4 : Mat4 :=
  fun i j =>
    if i.val = 1 ∧ (j.val = 1 ∨ j.val = 3) then gNeg gQuarter
    else if i.val = 2 ∧ (j.val = 2 ∨ j.val = 3) then gNeg gQuarter
    else if i.val = 3 ∧ (j.val = 1 ∨ j.val = 2) then gNeg gQuarter
    else gQuarter

/-- The K4 adjacency Frobenius norm squared is twelve. -/
def T_QB0Janus_k4_frob_stmt : Prop :=
  gEq (hsNormSq k4Adj) (gOfRat (qOfInt 12))

/-- The K4 adjacency is rational-diagonalizable with eigenvalues three,
minus one, minus one, minus one. -/
def T_QB0Janus_k4_diag_stmt : Prop :=
  mEq k4Adj
    (mMul (mMul P_K4
        (diag4 (qOfInt 3) (qNeg qOne) (qNeg qOne) (qNeg qOne)))
      Pinv_K4)

/-- The K4 basis and its inverse are mutually inverse. -/
def T_QB0Janus_PK4_inv_stmt : Prop :=
  mEq (mMul P_K4 Pinv_K4) I4 ∧ mEq (mMul Pinv_K4 P_K4) I4


/-! ## D. the block cards -/

/-!
@block D.QB.0b.1 | Index Signs, Janus Currents and Hilbert-Schmidt Totals | Definition | Math
@type op("QB0Index") := [16] ; op("qb0Sign") : [16] -> ZZ ; op("qb0IsPositive"), op("qb0IsNegative") : [16] -> bb(B) ; op("qb0All") : [16] ; op("qb0PosCount"), op("qb0NegCount") : NN ; op("qb0SignTrace") : ZZ ; op("C_JW"), op("C_JJ"), op("C_JK") : [3] times [3] -> op("Mat")(4) ; op("C_JS") : [3] -> op("Mat")(4) ; op("H_JW"), op("H_JJ"), op("H_JK") : [3] times [3] -> op("Mat")(4) ; op("H_JS") : [3] -> op("Mat")(4) ; op("hsNormSq") : op("Mat")(4) -> bb(Q)[i] ; op("familyList33") : ([3] times [3] -> op("Mat")(4)) -> [op("Mat")(4)] ; op("familyList3") : ([3] -> op("Mat")(4)) -> [op("Mat")(4)] ; op("hsTotal") : [op("Mat")(4)] -> bb(Q)[i] ; op("totalJW"), op("totalJJ"), op("totalJS"), op("totalJK") : bb(Q)[i]
@semantics op("qb0Sign")(k) := -1 (k = 7 or k = 8 or k = 9 or k = 13 or k = 14 or k = 15) ; op("qb0Sign")(k) := 1 (else) ; op("qb0IsPositive")(k) := (op("qb0Sign")(k) = 1) ; op("qb0IsNegative")(k) := (op("qb0Sign")(k) = -1) ; op("qb0All") := [16] ; op("qb0PosCount") := 10 ; op("qb0NegCount") := 6 ; op("qb0SignTrace") := 4 ; op("C_JW")(i, j) := op("J")(i) op("W")(j) - op("W")(j) op("J")(i) ; op("C_JJ")(i, j) := op("J")(i) op("J")(j) - op("J")(j) op("J")(i) ; op("C_JS")(i) := Sigma op("J")(i) - op("J")(i) Sigma ; op("C_JK")(i, j) := op("J")(i) op("K")(j) - op("K")(j) op("J")(i) ; op("H_JW")(i, j) := (-i)(op("J")(i) op("W")(j) - op("W")(j) op("J")(i)) ; op("H_JJ")(i, j) := (-i)(op("J")(i) op("J")(j) - op("J")(j) op("J")(i)) ; op("H_JS")(i) := (-i)(Sigma op("J")(i) - op("J")(i) Sigma) ; op("H_JK")(i, j) := (-i)(op("J")(i) op("K")(j) - op("K")(j) op("J")(i)) ; op("hsNormSq")(C) := op("Tr")(op("dagger")(C) C) ; op("familyList33")(F) := [ F(i, j) : i in [3], j in [3] ] ; op("familyList3")(F) := [ F(i) : i in [3] ] ; op("hsTotal")(L) := sum_(C in L) op("hsNormSq")(C) ; op("totalJW") := op("hsTotal")(op("familyList33")(op("C_JW"))) ; op("totalJJ") := op("hsTotal")(op("familyList33")(op("C_JJ"))) ; op("totalJS") := op("hsTotal")(op("familyList3")(op("C_JS"))) ; op("totalJK") := op("hsTotal")(op("familyList33")(op("C_JK")))
@basis D.QB.0.1, D.QB.0.2, D.BT.3.3, D.BT.1.1
@math The sixteen generator positions split by twist sign: the ten positive indices are the identity, the signature, the five traceless quadrupoles and the three rotations, while the six negative indices are the three boosts and the three twist generators, with sign trace plus four. Four Janus current families are built from the rotation, boost, twist and signature generators: C_JW = J W - W J, C_JJ = J J - J J, C_JS = Sigma J - J Sigma and C_JK = J K - K J, and their Hermitian outputs are H = -i C. The Hilbert-Schmidt norm squared of a matrix is the trace of its conjugate-transpose product, and the totals over the nine, nine, three and nine family members are 12, 12, 96 and 36.
@phys The naming of the ten positive indices as the identity, signature, quadrupole and rotation directions and of the six negative indices as the boost and twist directions is the physical orientation of the Janus split on the committed QB.0 generator basis; the Hilbert-Schmidt totals are exact rational traces, not measured numbers.
@decl Qubiticks.QB0Janus.QB0Index
@decl Qubiticks.QB0Janus.qb0Sign
@decl Qubiticks.QB0Janus.qb0IsPositive
@decl Qubiticks.QB0Janus.qb0IsNegative
@decl Qubiticks.QB0Janus.qb0All
@decl Qubiticks.QB0Janus.qb0PosCount
@decl Qubiticks.QB0Janus.qb0NegCount
@decl Qubiticks.QB0Janus.qb0SignTrace
@decl Qubiticks.QB0Janus.C_JW
@decl Qubiticks.QB0Janus.C_JJ
@decl Qubiticks.QB0Janus.C_JS
@decl Qubiticks.QB0Janus.C_JK
@decl Qubiticks.QB0Janus.H_JW
@decl Qubiticks.QB0Janus.H_JJ
@decl Qubiticks.QB0Janus.H_JS
@decl Qubiticks.QB0Janus.H_JK
@decl Qubiticks.QB0Janus.hsNormSq
@decl Qubiticks.QB0Janus.familyList33
@decl Qubiticks.QB0Janus.familyList3
@decl Qubiticks.QB0Janus.hsTotal
@decl Qubiticks.QB0Janus.totalJW
@decl Qubiticks.QB0Janus.totalJJ
@decl Qubiticks.QB0Janus.totalJS
@decl Qubiticks.QB0Janus.totalJK

@block D.QB.0b.2 | Sign Supports, Coordinate Vectors and Casimir Bases | Definition | Math
@type op("IsPositiveIndex"), op("IsNegativeIndex") : [16] -> op("Prop") ; op("PositiveSupport"), op("NegativeSupport") : ([16] -> bb(Q)) -> op("Prop") ; op("InPositiveSpan"), op("InNegativeSpan") : op("Mat")(4) -> op("Prop") ; op("coef3") : NN times bb(Q) times bb(Q) times bb(Q) -> ([16] -> bb(Q)) ; op("qTwoThirds") : bb(Q) ; op("coefJW"), op("coefJJ"), op("coefJK") : [3] times [3] -> ([16] -> bb(Q)) ; op("coefJS") : [3] -> ([16] -> bb(Q)) ; op("posWeight"), op("negWeight") : bb(Q) ; op("casimirJW"), op("casimirJJ"), op("casimirJS"), op("casimirJK") : op("Mat")(4) ; op("diag4") : bb(Q) times bb(Q) times bb(Q) times bb(Q) -> op("Mat")(4) ; op("intMat4") : ([4] times [4] -> ZZ) -> op("Mat")(4) ; op("signMat4") : ([4] times [4] -> bb(B)) -> op("Mat")(4) ; op("qMat4") : ([4] times [4] -> bb(Q)) -> op("Mat")(4) ; op("P_JW"), op("Pinv_JW"), op("P_JJ"), op("Pinv_JJ") : op("Mat")(4)
@semantics op("IsPositiveIndex")(k) <=> op("qb0Sign")(k) = 1 ; op("IsNegativeIndex")(k) <=> op("qb0Sign")(k) = -1 ; op("PositiveSupport")(c) <=> forall k : [16] ; c(k) != 0 ==> op("IsPositiveIndex")(k) ; op("NegativeSupport")(c) <=> forall k : [16] ; c(k) != 0 ==> op("IsNegativeIndex")(k) ; op("InPositiveSpan")(X) <=> exists c : [16] -> bb(Q) ; X = sum_(k = 0)^15 c(k) op("gen")(k) and op("PositiveSupport")(c) ; op("InNegativeSpan")(X) <=> exists c : [16] -> bb(Q) ; X = sum_(k = 0)^15 c(k) op("gen")(k) and op("NegativeSupport")(c) ; op("coef3")(o, a, b, c)(k) := a (k = o) ; op("coef3")(o, a, b, c)(k) := b (k = o + 1) ; op("coef3")(o, a, b, c)(k) := c (k = o + 2) ; op("coef3")(o, a, b, c)(k) := 0 (else) ; op("qTwoThirds") := 2/3 ; op("coefJW")(i, j) := op("coef3")(10, epsilon_(i j 0), epsilon_(i j 1), epsilon_(i j 2)) ; op("coefJJ")(i, j) := op("coef3")(7, epsilon_(i j 0), epsilon_(i j 1), epsilon_(i j 2)) ; op("coefJS")(i)(k) := 4 (k = 13 and i = 0) ; op("coefJS")(i)(k) := 4 (k = 14 and i = 1) ; op("coefJS")(i)(k) := 4 (k = 15 and i = 2) ; op("coefJS")(i)(k) := 0 (else) ; op("coefJK")(i, j)(k) := 2/3 (i = j and k = 1) ; op("coefJK")(i, j)(k) := -1 (i = 0 and j = 0 and k = 2) ; op("coefJK")(i, j)(k) := -1 (i = 1 and j = 1 and k = 3) ; op("coefJK")(i, j)(k) := 1 (i = 2 and j = 2 and k = 2) ; op("coefJK")(i, j)(k) := 1 (i = 2 and j = 2 and k = 3) ; op("coefJK")(i, j)(k) := -1 (i != j and k = 3 + i + j) ; op("coefJK")(i, j)(k) := 0 (else) ; op("posWeight") := op("totalJW") + op("totalJK") ; op("negWeight") := op("totalJJ") + op("totalJS") ; op("casimirJW") := -(sum_(i = 0)^2 sum_(j = 0)^2 op("C_JW")(i, j) op("C_JW")(i, j)) ; op("casimirJJ") := -(sum_(i = 0)^2 sum_(j = 0)^2 op("C_JJ")(i, j) op("C_JJ")(i, j)) ; op("casimirJS") := -(sum_(i = 0)^2 op("C_JS")(i) op("C_JS")(i)) ; op("casimirJK") := -(sum_(i = 0)^2 sum_(j = 0)^2 op("C_JK")(i, j) op("C_JK")(i, j)) ; op("diag4")(a, b, c, d) := op("diag")(a, b, c, d) ; op("intMat4")(f)(i, j) := f(i, j) ; op("signMat4")(f)(i, j) := 1 (f(i, j)) ; op("signMat4")(f)(i, j) := -1 (else) ; op("qMat4")(f)(i, j) := f(i, j) ; op("P_JW")(0, 0) := 1 ; op("P_JW")(1, 1) := 1 ; op("P_JW")(1, 3) := 1 ; op("P_JW")(2, 1) := 1 ; op("P_JW")(2, 3) := -1 ; op("P_JW")(3, 2) := 1 ; op("P_JW")(i, j) := 0 (else) ; op("Pinv_JW")(0, 0) := 1 ; op("Pinv_JW")(1, 1) := 1/2 ; op("Pinv_JW")(1, 2) := 1/2 ; op("Pinv_JW")(2, 3) := 1 ; op("Pinv_JW")(3, 1) := 1/2 ; op("Pinv_JW")(3, 2) := -1/2 ; op("Pinv_JW")(i, j) := 0 (else) ; op("P_JJ")(0, 1) := 1 ; op("P_JJ")(1, 0) := 1 ; op("P_JJ")(1, 3) := 1 ; op("P_JJ")(2, 0) := -1 ; op("P_JJ")(2, 3) := 1 ; op("P_JJ")(3, 2) := 1 ; op("P_JJ")(i, j) := 0 (else) ; op("Pinv_JJ")(0, 1) := 1/2 ; op("Pinv_JJ")(0, 2) := -1/2 ; op("Pinv_JJ")(1, 0) := 1 ; op("Pinv_JJ")(2, 3) := 1 ; op("Pinv_JJ")(3, 1) := 1/2 ; op("Pinv_JJ")(3, 2) := 1/2 ; op("Pinv_JJ")(i, j) := 0 (else)
@basis D.QB.0b.1, D.QB.0.1, D.QB.0.2, D.BT.1.1, D.BT.3.3
@math The positive and negative index supports pick out the two halves of the generator coordinates, and the two spans are the sets of matrices whose coordinates vanish off one half. The coefficient vectors sit on consecutive triples: the rotation-boost output occupies indices 10 to 12 with the Levi-Civita triple, the rotation-rotation output occupies indices 7 to 9, the signature-rotation output puts a four on the twist index thirteen, fourteen or fifteen, and the rotation-twist output is two thirds of the signature at index one on the diagonal plus the traceless diagonals and minus the off-diagonal quadrupoles. The two output weights are the rational totals of the two positive families and the two negative families. Each Casimir operator is minus the sum of squares over its family, the diagonal bases P_JW, P_JJ and their inverses carry the four-by-four matrix entries of the tier, and diag4 and the three matrix constructors build the exact integer, sign and rational matrices used below.
@phys The positive-span and negative-span naming of the two halves, the two thirds share of the diagonal twist output, and the two weights 48 and 108 are the rational readout of the Janus sign split on the QB.0 generator basis; the quadratic Casimir operators are exact sums of squares and no measured value enters.
@decl Qubiticks.QB0Janus.IsPositiveIndex
@decl Qubiticks.QB0Janus.IsNegativeIndex
@decl Qubiticks.QB0Janus.PositiveSupport
@decl Qubiticks.QB0Janus.NegativeSupport
@decl Qubiticks.QB0Janus.InPositiveSpan
@decl Qubiticks.QB0Janus.InNegativeSpan
@decl Qubiticks.QB0Janus.coef3
@decl Qubiticks.QB0Janus.qTwoThirds
@decl Qubiticks.QB0Janus.coefJW
@decl Qubiticks.QB0Janus.coefJJ
@decl Qubiticks.QB0Janus.coefJS
@decl Qubiticks.QB0Janus.coefJK
@decl Qubiticks.QB0Janus.posWeight
@decl Qubiticks.QB0Janus.negWeight
@decl Qubiticks.QB0Janus.casimirJW
@decl Qubiticks.QB0Janus.casimirJJ
@decl Qubiticks.QB0Janus.casimirJS
@decl Qubiticks.QB0Janus.casimirJK
@decl Qubiticks.QB0Janus.diag4
@decl Qubiticks.QB0Janus.intMat4
@decl Qubiticks.QB0Janus.signMat4
@decl Qubiticks.QB0Janus.qMat4
@decl Qubiticks.QB0Janus.P_JW
@decl Qubiticks.QB0Janus.Pinv_JW
@decl Qubiticks.QB0Janus.P_JJ
@decl Qubiticks.QB0Janus.Pinv_JJ

@block D.QB.0b.3 | Star and K4 Boundary-Lock Adjacencies and the Root-Three Extension | Definition | Math
@type op("starAdj"), op("starBlock4"), op("P_star"), op("Pinv_star"), op("k4Adj"), op("P_K4"), op("Pinv_K4") : op("Mat")(4) ; op("starBlock2") : op("Mat")(2) ; op("Sqrt3Pair") := bb(Q) times bb(Q) ; op("s3Zero"), op("s3One"), op("s3Sqrt") : op("Sqrt3Pair") ; op("s3Add"), op("s3Neg"), op("s3Mul") : op("Sqrt3Pair") times op("Sqrt3Pair") -> op("Sqrt3Pair") ; op("s3Eq") : op("Sqrt3Pair") times op("Sqrt3Pair") -> op("Prop") ; op("s3OfRat") : bb(Q) -> op("Sqrt3Pair") ; op("sqrt3PlusVec"), op("sqrt3MinusVec") : [2] -> op("Sqrt3Pair") ; op("s3MatVec2") : op("Mat")(2) times ([2] -> op("Sqrt3Pair")) -> ([2] -> op("Sqrt3Pair"))
@semantics op("starAdj")(i, j) := 1 ((i = 0 and j = 3) or (i = 1 and j = 3) or (i = 2 and j = 3) or (i = 3 and j = 0) or (i = 3 and j = 1) or (i = 3 and j = 2)) ; op("starAdj")(i, j) := 0 (else) ; op("starBlock2")(0, 1) := 1 ; op("starBlock2")(1, 0) := 3 ; op("starBlock2")(i, j) := 0 (else) ; op("starBlock4")(0, 1) := 1 ; op("starBlock4")(1, 0) := 3 ; op("starBlock4")(i, j) := 0 (else) ; op("P_star")(0, 0) := 1 ; op("P_star")(0, 2) := 1 ; op("P_star")(0, 3) := 1 ; op("P_star")(1, 0) := 1 ; op("P_star")(1, 2) := -1 ; op("P_star")(2, 0) := 1 ; op("P_star")(2, 3) := -1 ; op("P_star")(3, 1) := 1 ; op("P_star")(i, j) := 0 (else) ; op("Pinv_star")(0, 0) := 1/3 ; op("Pinv_star")(0, 1) := 1/3 ; op("Pinv_star")(0, 2) := 1/3 ; op("Pinv_star")(1, 3) := 1 ; op("Pinv_star")(2, 0) := 1/3 ; op("Pinv_star")(2, 1) := -2/3 ; op("Pinv_star")(2, 2) := 1/3 ; op("Pinv_star")(3, 0) := 1/3 ; op("Pinv_star")(3, 1) := 1/3 ; op("Pinv_star")(3, 2) := -2/3 ; op("Pinv_star")(i, j) := 0 (else) ; op("s3Zero") := (0, 0) ; op("s3One") := (1, 0) ; op("s3Sqrt") := (0, 1) ; op("s3Add")(x, y) := (x_1 + y_1, x_2 + y_2) ; op("s3Neg")(x) := (-x_1, -x_2) ; op("s3Mul")(x, y) := (x_1 y_1 + 3 x_2 y_2, x_1 y_2 + x_2 y_1) ; op("s3Eq")(x, y) <=> x_1 = y_1 and x_2 = y_2 ; op("s3OfRat")(r) := (r, 0) ; op("sqrt3PlusVec")(0) := op("s3One") ; op("sqrt3PlusVec")(1) := op("s3Sqrt") ; op("sqrt3MinusVec")(0) := op("s3One") ; op("sqrt3MinusVec")(1) := op("s3Neg")(op("s3Sqrt")) ; op("s3MatVec2")(M, v)(i) := op("s3Add")(op("s3Mul")(op("s3OfRat")(Re(M(i, 0))), v(0)), op("s3Mul")(op("s3OfRat")(Re(M(i, 1))), v(1))) ; op("k4Adj")(i, j) := 0 (i = j) ; op("k4Adj")(i, j) := 1 (else) ; op("P_K4")(i, j) := -1 (i = 1 and (j = 1 or j = 3)) ; op("P_K4")(i, j) := -1 (i = 2 and (j = 2 or j = 3)) ; op("P_K4")(i, j) := -1 (i = 3 and (j = 1 or j = 2)) ; op("P_K4")(i, j) := 1 (else) ; op("Pinv_K4")(i, j) := -1/4 (i = 1 and (j = 1 or j = 3)) ; op("Pinv_K4")(i, j) := -1/4 (i = 2 and (j = 2 or j = 3)) ; op("Pinv_K4")(i, j) := -1/4 (i = 3 and (j = 1 or j = 2)) ; op("Pinv_K4")(i, j) := 1/4 (else)
@basis D.QB.0b.1, D.QB.0b.2, D.QB.0.1, D.BT.3.3, D.BT.1.1
@math The star adjacency joins a hub at three to the three rim positions zero, one and two; its two-dimensional block on the all-ones rim vector and the hub squares to three times the identity, and the four-dimensional block embeds it. The rational basis P_star with its inverse Pinv_star takes the star to its block form. The root-three extension is the pair a + b sqrt(3) with componentwise equality, componentwise addition and negation and the product (a, b)(c, d) = (a c + 3 b d, a d + b c). The plus and minus eigenvectors are (1, sqrt(3)) and (1, -sqrt(3)). The complete graph on four positions is the zero-diagonal unit-off-diagonal matrix, diagonalised by the Hadamard basis P_K4 with inverse Pinv_K4.
@phys The boundary-lock reading of the star hub and rim and of the K4 complete graph is the physical naming of the two rational adjacencies of the QB.0 boundary sector; the root-three pair is exact rational arithmetic and no measured value enters.
@decl Qubiticks.QB0Janus.starAdj
@decl Qubiticks.QB0Janus.starBlock2
@decl Qubiticks.QB0Janus.starBlock4
@decl Qubiticks.QB0Janus.P_star
@decl Qubiticks.QB0Janus.Pinv_star
@decl Qubiticks.QB0Janus.Sqrt3Pair
@decl Qubiticks.QB0Janus.s3Zero
@decl Qubiticks.QB0Janus.s3One
@decl Qubiticks.QB0Janus.s3Sqrt
@decl Qubiticks.QB0Janus.s3Add
@decl Qubiticks.QB0Janus.s3Neg
@decl Qubiticks.QB0Janus.s3Mul
@decl Qubiticks.QB0Janus.s3Eq
@decl Qubiticks.QB0Janus.s3OfRat
@decl Qubiticks.QB0Janus.sqrt3PlusVec
@decl Qubiticks.QB0Janus.sqrt3MinusVec
@decl Qubiticks.QB0Janus.s3MatVec2
@decl Qubiticks.QB0Janus.k4Adj
@decl Qubiticks.QB0Janus.P_K4
@decl Qubiticks.QB0Janus.Pinv_K4

@block T.QB.0b.1 | Index Sign Census, Janus Currents and Hilbert-Schmidt Totals | Theorem | Math
@stmt op("card")(op("qb0All")) = 16 ; op("qb0PosCount") = 10 ; op("qb0NegCount") = 6 ; op("qb0SignTrace") = 4 ; op("qb0SignTrace") = op("qb0PosCount") - op("qb0NegCount") ; forall i, j : [3] ; op("C_JW")(i, j) = i sum_(k = 0)^2 epsilon_(i j k) op("J")(k) ; forall i, j : [3] ; op("C_JJ")(i, j) = i sum_(k = 0)^2 epsilon_(i j k) op("W")(k) ; forall i : [3] ; op("C_JS")(i) = 4 i op("K")(i) ; forall i, j : [3] ; op("C_JK")(i, j) = i (delta_(i j) Sigma - op("E_sym")(i, j)) ; op("totalJW") = 12 ; op("totalJJ") = 12 ; op("totalJS") = 96 ; op("totalJK") = 36
@basis D.QB.0b.1, D.QB.0.1, D.QB.0.2, D.BT.1.1, D.BT.3.3
@math The sixteen indices carry ten plus signs and six minus signs with sign trace four, and the signed trace agrees with the difference of the two counts. The four Janus currents take their values on the generator basis with opposite orientation: the rotation-boost current is i times the Levi-Civita sum over the rotation generators, the rotation-rotation current is i times the Levi-Civita sum over the boost generators, the signature-rotation current is four i times the twist generator, and the rotation-twist current is i times the signature direction on the diagonal minus the symmetrised quadrupole. Summing the Hilbert-Schmidt norms squared over the families gives 12, 12, 96 and 36.
@phys The naming of the four current families as the rotation-boost, rotation-rotation, signature-rotation and rotation-twist channels is the physical orientation of the Janus split on the committed QB.0 generator basis; the four totals are exact rational sums of squares and carry no measured value.
@proof op("card")(op("qb0All")) = 16 ; op("qb0PosCount") = 10 ; op("qb0NegCount") = 6 ; op("qb0SignTrace") = 4 and op("qb0SignTrace") = op("qb0PosCount") - op("qb0NegCount") | [D.QB.0b.1, D.BT.1.1]
@proof forall i, j : [3] ; op("C_JW")(i, j) = i sum_(k = 0)^2 epsilon_(i j k) op("J")(k) and op("C_JJ")(i, j) = i sum_(k = 0)^2 epsilon_(i j k) op("W")(k) | [D.QB.0b.1, D.QB.0.2, D.BT.3.3]
@proof forall i : [3] ; op("C_JS")(i) = 4 i op("K")(i) and forall i, j : [3] ; op("C_JK")(i, j) = i (delta_(i j) Sigma - op("E_sym")(i, j)) | [D.QB.0b.1, D.QB.0.2, D.BT.3.3]
@proof op("totalJW") = 12 ; op("totalJJ") = 12 ; op("totalJS") = 96 ; op("totalJK") = 36 | [D.QB.0b.1, D.QB.0.2, D.BT.3.3]
@decl Qubiticks.QB0Janus.T_QB0Janus_index_card
@decl Qubiticks.QB0Janus.T_QB0Janus_index_posCount
@decl Qubiticks.QB0Janus.T_QB0Janus_index_negCount
@decl Qubiticks.QB0Janus.T_QB0Janus_index_signTrace
@decl Qubiticks.QB0Janus.T_QB0Janus_index_trace_eq
@decl Qubiticks.QB0Janus.T_QB0Janus_C_JW_identity
@decl Qubiticks.QB0Janus.T_QB0Janus_C_JJ_identity
@decl Qubiticks.QB0Janus.T_QB0Janus_C_JS_identity
@decl Qubiticks.QB0Janus.T_QB0Janus_C_JK_identity
@decl Qubiticks.QB0Janus.T_QB0Janus_totalJW
@decl Qubiticks.QB0Janus.T_QB0Janus_totalJJ
@decl Qubiticks.QB0Janus.T_QB0Janus_totalJS
@decl Qubiticks.QB0Janus.T_QB0Janus_totalJK

@block T.QB.0b.2 | Output Sign Split and the Two Janus Weights | Theorem | Math
@stmt forall i, j : [3] ; op("InPositiveSpan")(op("H_JW")(i, j)) ; forall i, j : [3] ; op("InNegativeSpan")(op("H_JJ")(i, j)) ; forall i : [3] ; op("InNegativeSpan")(op("H_JS")(i)) ; forall i, j : [3] ; op("InPositiveSpan")(op("H_JK")(i, j)) ; op("posWeight") = 48 ; op("negWeight") = 108 ; not (op("posWeight") = op("negWeight")) ; not (6 op("posWeight") = 10 op("negWeight"))
@basis D.QB.0b.2, D.QB.0b.1, D.QB.0.1, D.QB.0.2, D.BT.3.4, D.BT.1.1
@math The Hermitian outputs of the four Janus current families land in the two spans with opposite orientation: every rotation-boost output lies in the positive span, every rotation-rotation output in the negative span, every signature-rotation output in the negative span, and every rotation-twist output in the positive span. The two weights collect the rational Hilbert-Schmidt totals of the positive-span families and of the negative-span families, giving 48 and 108. They are unequal and they are not in the ten-to-six index ratio.
@phys The sign split of the four Janus outputs between the positive win and the negative win is the physical orientation readout of the Janus algebra on the QB.0 generator basis; the two weights 48 and 108 are exact rational numbers and the failure of the ten-to-six ratio is an algebraic fact, not a measurement.
@proof forall i, j : [3] ; op("InPositiveSpan")(op("H_JW")(i, j)) | [D.QB.0b.2, D.QB.0b.1, D.QB.0.2]
@proof forall i, j : [3] ; op("InNegativeSpan")(op("H_JJ")(i, j)) and forall i : [3] ; op("InNegativeSpan")(op("H_JS")(i)) | [D.QB.0b.2, D.QB.0b.1, D.QB.0.2]
@proof forall i, j : [3] ; op("InPositiveSpan")(op("H_JK")(i, j)) | [D.QB.0b.2, D.QB.0b.1, D.QB.0.2]
@proof op("posWeight") = 48 ; op("negWeight") = 108 ; not (op("posWeight") = op("negWeight")) ; not (6 op("posWeight") = 10 op("negWeight")) | [D.QB.0b.2, D.QB.0b.1, D.BT.1.1]
@decl Qubiticks.QB0Janus.T_QB0Janus_H_JW_pos
@decl Qubiticks.QB0Janus.T_QB0Janus_H_JJ_neg
@decl Qubiticks.QB0Janus.T_QB0Janus_H_JS_neg
@decl Qubiticks.QB0Janus.T_QB0Janus_H_JK_pos
@decl Qubiticks.QB0Janus.T_QB0Janus_posWeight
@decl Qubiticks.QB0Janus.T_QB0Janus_negWeight
@decl Qubiticks.QB0Janus.T_QB0Janus_weights_ne
@decl Qubiticks.QB0Janus.T_QB0Janus_weights_not_ratio

@block T.QB.0b.3 | Casimir Traces and the Two Diagonalisations | Theorem | Math
@stmt op("Tr")(op("casimirJW")) = 12 ; op("Tr")(op("casimirJJ")) = 12 ; op("Tr")(op("casimirJS")) = 96 ; op("Tr")(op("casimirJK")) = 36 ; op("P_JW") op("Pinv_JW") = 1 and op("Pinv_JW") op("P_JW") = 1 ; op("P_JJ") op("Pinv_JJ") = 1 and op("Pinv_JJ") op("P_JJ") = 1 ; op("casimirJW") = op("P_JW") op("diag4")(2, 2, 2, 6) op("Pinv_JW") ; op("casimirJJ") = op("P_JJ") op("diag4")(0, 4, 4, 4) op("Pinv_JJ") ; op("casimirJS") = op("P_JW") op("diag4")(16, 16, 16, 48) op("Pinv_JW") ; op("casimirJK") = op("P_JW") op("diag4")(8, 8, 8, 12) op("Pinv_JW")
@basis D.QB.0b.2, D.QB.0b.1, D.QB.0.1, D.BT.1.1, D.BT.3.3
@math The four Casimir operators have traces 12, 12, 96 and 36, and the rational bases and their inverses compose to the identity in both orders. The rotation-boost and signature-rotation and rotation-twist Casimirs are diagonalised by the JW basis with spectra two, two, two, six; sixteen, sixteen, sixteen, forty-eight; and eight, eight, eight, twelve, while the rotation-rotation Casimir is diagonalised by the JJ basis with spectrum zero, four, four, four.
@phys The Casimir eigenvalue patterns are the physical mass-squared reading of the Janus current algebras on the committed generator basis; the traces and spectra are exact rational diagonalisations, with no measured value entering.
@proof op("Tr")(op("casimirJW")) = 12 ; op("Tr")(op("casimirJJ")) = 12 ; op("Tr")(op("casimirJS")) = 96 ; op("Tr")(op("casimirJK")) = 36 | [D.QB.0b.2, D.QB.0b.1, D.BT.1.1]
@proof op("P_JW") op("Pinv_JW") = 1 and op("Pinv_JW") op("P_JW") = 1 and op("P_JJ") op("Pinv_JJ") = 1 and op("Pinv_JJ") op("P_JJ") = 1 | [D.QB.0b.2, D.BT.1.1]
@proof op("casimirJW") = op("P_JW") op("diag4")(2, 2, 2, 6) op("Pinv_JW") and op("casimirJJ") = op("P_JJ") op("diag4")(0, 4, 4, 4) op("Pinv_JJ") | [D.QB.0b.2, D.QB.0.1, D.BT.3.3]
@proof op("casimirJS") = op("P_JW") op("diag4")(16, 16, 16, 48) op("Pinv_JW") and op("casimirJK") = op("P_JW") op("diag4")(8, 8, 8, 12) op("Pinv_JW") | [D.QB.0b.2, D.QB.0.1, D.BT.3.3]
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJW_trace
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJJ_trace
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJS_trace
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJK_trace
@decl Qubiticks.QB0Janus.T_QB0Janus_PJW_inv
@decl Qubiticks.QB0Janus.T_QB0Janus_PJJ_inv
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJW_diag
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJJ_diag
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJS_diag
@decl Qubiticks.QB0Janus.T_QB0Janus_casimirJK_diag

@block T.QB.0b.4 | Star and K4 Boundary-Lock Adjacencies | Theorem | Math
@stmt op("Tr")(op("starAdj")) = 0 ; op("hsNormSq")(op("starAdj")) = 6 ; op("starBlock2")^2 = 3 ; op("starAdj")^3 = 3 op("starAdj") ; op("P_star") op("Pinv_star") = 1 and op("Pinv_star") op("P_star") = 1 ; op("starAdj") = op("P_star") op("starBlock4") op("Pinv_star") ; forall i : [2] ; op("s3Eq")(op("s3MatVec2")(op("starBlock2"), op("sqrt3PlusVec"))(i), op("s3Mul")(op("s3Sqrt"), op("sqrt3PlusVec")(i))) ; forall i : [2] ; op("s3Eq")(op("s3MatVec2")(op("starBlock2"), op("sqrt3MinusVec"))(i), op("s3Mul")(op("s3Neg")(op("s3Sqrt")), op("sqrt3MinusVec")(i))) ; op("hsNormSq")(op("k4Adj")) = 12 ; op("k4Adj") = op("P_K4") op("diag4")(3, -1, -1, -1) op("Pinv_K4") ; op("P_K4") op("Pinv_K4") = 1 and op("Pinv_K4") op("P_K4") = 1
@basis D.QB.0b.3, D.QB.0b.1, D.QB.0b.2, D.BT.1.1, D.BT.3.3
@math The star adjacency is traceless, has Hilbert-Schmidt norm squared six, cubes to three times itself, and is rationally similar to its two-dimensional block plus a zero block; the block squares to three times the identity and has the two eigenvectors (1, sqrt(3)) and (1, -sqrt(3)) with eigenvalues sqrt(3) and -sqrt(3) over the root-three extension. The K4 adjacency has Hilbert-Schmidt norm squared twelve and is diagonalised by the Hadamard basis to the spectrum three, minus one, minus one, minus one. Both bases and their inverses compose to the identity.
@phys The star hub-and-rim reading and the K4 complete-graph reading are the physical naming of the two rational boundary adjacencies of the QB.0 sector; the spectra and traces are exact rational values, and the root-three eigenvalues are exact algebraic values of the pair extension.
@proof op("Tr")(op("starAdj")) = 0 and op("hsNormSq")(op("starAdj")) = 6 and op("starBlock2")^2 = 3 and op("starAdj")^3 = 3 op("starAdj") | [D.QB.0b.3, D.QB.0b.1, D.BT.1.1]
@proof op("P_star") op("Pinv_star") = 1 and op("Pinv_star") op("P_star") = 1 and op("starAdj") = op("P_star") op("starBlock4") op("Pinv_star") | [D.QB.0b.3, D.BT.1.1]
@proof forall i : [2] ; op("s3Eq")(op("s3MatVec2")(op("starBlock2"), op("sqrt3PlusVec"))(i), op("s3Mul")(op("s3Sqrt"), op("sqrt3PlusVec")(i))) and forall i : [2] ; op("s3Eq")(op("s3MatVec2")(op("starBlock2"), op("sqrt3MinusVec"))(i), op("s3Mul")(op("s3Neg")(op("s3Sqrt")), op("sqrt3MinusVec")(i))) | [D.QB.0b.3, D.BT.3.3]
@proof op("hsNormSq")(op("k4Adj")) = 12 and op("k4Adj") = op("P_K4") op("diag4")(3, -1, -1, -1) op("Pinv_K4") and op("P_K4") op("Pinv_K4") = 1 and op("Pinv_K4") op("P_K4") = 1 | [D.QB.0b.3, D.QB.0b.2, D.BT.1.1]
@decl Qubiticks.QB0Janus.T_QB0Janus_Pstar_inv
@decl Qubiticks.QB0Janus.T_QB0Janus_star_similar
@decl Qubiticks.QB0Janus.T_QB0Janus_star_block2_sq
@decl Qubiticks.QB0Janus.T_QB0Janus_star_frob
@decl Qubiticks.QB0Janus.T_QB0Janus_star_trace
@decl Qubiticks.QB0Janus.T_QB0Janus_star_cube
@decl Qubiticks.QB0Janus.T_QB0Janus_star_block2_eigen_plus
@decl Qubiticks.QB0Janus.T_QB0Janus_star_block2_eigen_minus
@decl Qubiticks.QB0Janus.T_QB0Janus_k4_frob
@decl Qubiticks.QB0Janus.T_QB0Janus_k4_diag
@decl Qubiticks.QB0Janus.T_QB0Janus_PK4_inv
-/

end QB0Janus
end Qubiticks
