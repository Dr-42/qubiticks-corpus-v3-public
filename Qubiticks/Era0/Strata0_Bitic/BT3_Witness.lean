import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.3 — WITNESS.

Non-vacuity of the two carriers of the BT.3 tier and of the transcendental
constants they sit next to: the exact Gaussian rationals and their embedding into
the cut-valued complex numbers, the Pauli family and the sixteen pair operators,
the swap, the two projectors and the finite Pauli twirl, the classical diagonal
subalgebra with its non-commuting witness, the finite prefix sums of the exponential
and of the two logarithms, and the logarithmic cut evaluated at concrete shares.

Proof discipline: rfl / decide only.  Every check below is a closed computation on
exact shares, so it certifies that the definition computes to the stated value
instead of restating it as a hypothesis.  Two things are deliberately NOT here:

  * the cut identities of the embedding, gEmbed (gAdd z w) = gEmbed z + gEmbed w
    and its two siblings, are *statements* of D.BT.3.3 (D_BT_3_3_gEmbed_*_stmt):
    cut equality quantifies over every rational share, so it is not a closed
    computation.  The embedding is witnessed here at concrete points instead, by
    the membership of a concrete share in the two cuts;
  * the statements of T.BT.3.3 and T.BT.3.4 stay statements; the witnesses below
    are their decidable finite instances (sixteen entries, four directions,
    two or three concrete states), nothing more.

The finite Pauli twirl is checked on three concrete states at an enlarged
heartbeat budget, because the average runs sixteen matrix products per state.

STAGING NOTE.  There is deliberately no block annotation in this file, and no line
here begins with the annotation sigil, so the kernel ledger and the six-kernel
certificate are untouched by it.
-/

namespace Qubiticks

/-- The share n / 1, the natural number n seen on the share line. -/
def qOfNat (n : Nat) : RatV3 := ⟨(n : Int), 1, by decide⟩

-- ---------------------------------------------------------------------------
-- the Gaussian rationals
-- ---------------------------------------------------------------------------

/-- the imaginary unit squares to minus one -/
example : gEq (gMul gI gI) (gNeg gOne) := by decide

/-- i + i is the imaginary share two -/
example : gEq (gAdd gI gI) (qZero, qTwo) := by decide

/-- the product of 2 + 3i and 3 + 2i is the imaginary share thirteen -/
example : gEq (gMul (qTwo, qThree) (qThree, qTwo)) (qZero, qOfNat 13) := by decide

/-- the product of 1 + i with its conjugate is the real share two -/
example : gEq (gMul (qOne, qOne) (gConj (qOne, qOne))) (gOfRat qTwo) := by decide

/-- conjugation is an involution -/
example : gEq (gConj (gConj (qTwo, qThree))) (qTwo, qThree) := by decide

/-- distributivity on three concrete points -/
example :
    gEq (gMul (qTwo, qOne) (gAdd (qThree, qOne) (qOne, qFour)))
      (gAdd (gMul (qTwo, qOne) (qThree, qOne)) (gMul (qTwo, qOne) (qOne, qFour))) := by
  decide

/-- associativity on three concrete points -/
example :
    gEq (gMul (gMul (qTwo, qOne) (qThree, qOne)) (qOne, qFour))
      (gMul (qTwo, qOne) (gMul (qThree, qOne) (qOne, qFour))) := by
  decide

/-- inverse of a concrete point under addition -/
example : gEq (gAdd (qTwo, qThree) (gNeg (qTwo, qThree))) gZero := by decide

/-- the peak of the share line is fixed by the conjugation -/
example : gEq (gConj (gOfRat qHalf)) (gOfRat qHalf) := by decide

-- the embedding into the cut-valued complex numbers, at concrete points

/-- one is below the real part of the embedded one -/
example : (gEmbed gOne).re.L ⟨0, 1, by decide⟩ := by
  unfold gEmbed ofRat
  decide

/-- one is not below the real part of the embedded one -/
example : ¬ (gEmbed gOne).re.L ⟨1, 1, by decide⟩ := by
  unfold gEmbed ofRat
  decide

/-- the embedded imaginary unit carries nothing on its real part -/
example : ¬ (gEmbed gI).re.L ⟨0, 1, by decide⟩ := by
  unfold gEmbed ofRat
  decide

/-- the embedded imaginary unit lies above the imaginary origin -/
example : (gEmbed gI).im.L ⟨0, 1, by decide⟩ := by
  unfold gEmbed ofRat
  decide

/-- the sum one plus one embeds as a real cut above one -/
example : (gEmbed (gAdd gOne gOne)).re.L ⟨1, 1, by decide⟩ := by
  unfold gEmbed ofRat gAdd
  decide

-- ---------------------------------------------------------------------------
-- the Pauli family
-- ---------------------------------------------------------------------------

/-- sigma 0 is the identity on the first entry -/
example : gEq (sigma0 0 0) gOne := by decide

/-- sigma 0 is the identity on the last entry -/
example : gEq (sigma0 1 1) gOne := by decide

/-- sigma 1 carries one on the off-diagonal -/
example : gEq (sigma1 0 1) gOne := by decide

/-- sigma 1 has a zero on the diagonal -/
example : gEq (sigma1 0 0) gZero := by decide

/-- sigma 2 carries minus the imaginary unit above the diagonal -/
example : gEq (sigma2 0 1) (gNeg gI) := by decide

/-- sigma 2 carries the imaginary unit below the diagonal -/
example : gEq (sigma2 1 0) gI := by decide

/-- sigma 3 carries minus one on the last diagonal entry -/
example : gEq (sigma3 1 1) (gNeg gOne) := by decide

/-- sigma 3 has a zero off the diagonal -/
example : gEq (sigma3 0 1) gZero := by decide

/-- every entry of every pair operator is a zero, a unit or a unit times i -/
example :
    ∀ mu nu : Fin 4, ∀ i j : Fin 4,
      gEq (P mu nu i j) gZero ∨ gEq (P mu nu i j) gOne
        ∨ gEq (P mu nu i j) (gNeg gOne) ∨ gEq (P mu nu i j) gI
        ∨ gEq (P mu nu i j) (gNeg gI) := by
  decide

/-- the pair operator of two units is the four by four identity -/
example : mEq (P 0 0) I4 := by decide

/-- the corner entry of the pair operator of two units -/
example : gEq (P 0 0 0 0) gOne := by decide

/-- the corner entry of the pair operator of sigma 3 with sigma 3 -/
example : gEq (P 3 3 3 3) gOne := by decide

/-- an entry of the pair operator of sigma 1 with sigma 3 is minus one -/
example : gEq (P 1 3 1 3) (gNeg gOne) := by decide

/-- the pair operator of sigma 1 with sigma 2 carries the imaginary unit -/
example : gEq (P 1 2 1 2) gI := by decide

/-- a pair operator is Hermitian -/
example : IsHerm4 (P 1 2) := by decide

/-- the square of the pair operator of two units has trace four -/
example : gEq (tr4 (mMul (P 0 0) (P 0 0))) (gOfRat qFour) := by decide

/-- two distinct pair operators are trace-orthogonal -/
example : gEq (tr4 (mMul (P 0 1) (P 0 2))) gZero := by decide

/-- a pair operator of sigma 3 with itself has trace four -/
example : gEq (tr4 (mMul (P 3 1) (P 3 1))) (gOfRat qFour) := by decide

-- ---------------------------------------------------------------------------
-- the swap, the two projectors and the finite twirl
-- ---------------------------------------------------------------------------

/-- the swap squares to the identity -/
example : mEq (mMul S_mat S_mat) I4 := by decide

/-- the swap fixes a fixed index pair -/
example : gEq (S_mat 0 0) gOne := by decide

/-- the swap exchanges the two halves of the last index -/
example : gEq (S_mat 1 2) gOne := by decide

/-- the swap does not fix a non-trivially permuted pair -/
example : gEq (S_mat 0 1) gZero := by decide

/-- the swap has trace two -/
example : gEq (tr4 S_mat) (gOfRat (qOfNat 2)) := by decide

/-- the maximally mixed state has trace one -/
example : gEq (tr4 rho_circ) (gOfRat qOne) := by decide

/-- the symmetric projector has trace three -/
example : gEq (tr4 PiR) (gOfRat qThree) := by decide

/-- the antisymmetric projector has trace one -/
example : gEq (tr4 PiV) (gOfRat qOne) := by decide

/-- the two projectors add to the identity -/
example : mEq (mAdd PiR PiV) I4 := by decide

/-- the two projectors are orthogonal -/
example : mEq (mMul PiR PiV) (mZero 4) := by decide

/-- the circular state has vector share one quarter -/
example : gEq (pV rho_circ) gQuarter := by decide

/-- the antisymmetric projector is a pure vector share -/
example : gEq (pV PiV) gOne := by decide

/-- a third of the symmetric projector has no vector share -/
example : gEq (pV (mScale gThird PiR)) gZero := by decide

/-- a third of the antisymmetric projector has vector share one third -/
example : gEq (pV (mScale gThird PiV)) gThird := by decide

set_option maxHeartbeats 4000000 in
/-- the twirl of the identity is the maximally mixed state -/
example : mEq (twirl4 I4) (mScale (gMul (tr4 I4) gQuarter) I4) := by decide

set_option maxHeartbeats 4000000 in
/-- the twirl of the swap is half the identity -/
example : mEq (twirl4 S_mat) (mScale (gMul (tr4 S_mat) gQuarter) I4) := by decide

set_option maxHeartbeats 4000000 in
/-- the twirl of a pair operator has vector share zero -/
example : mEq (twirl4 (P 0 1)) (mScale (gMul (tr4 (P 0 1)) gQuarter) I4) := by decide

-- ---------------------------------------------------------------------------
-- the classical diagonal directions and the non-commuting witness
-- ---------------------------------------------------------------------------

/-- the four classical directions commute pairwise -/
example :
    ∀ a b c d : Fin 2,
      mEq (comm4 (P (diagIdx a) (diagIdx b)) (P (diagIdx c) (diagIdx d))) (mZero 4) := by
  decide

/-- the pair operator of two units is diagonal -/
example : IsDiag4 (P 0 0) := by decide

/-- the pair operator of sigma 3 with sigma 3 is diagonal -/
example : IsDiag4 (P 3 3) := by decide

/-- the pair operator of sigma 1 with sigma 3 is not diagonal -/
example : ¬ IsDiag4 (P 1 3) := by decide

/-- sigma 0 with sigma 1 and sigma 0 with sigma 2 do not commute -/
example : ¬ mEq (comm4 (P 0 1) (P 0 2)) (mZero 4) := by decide

/-- a pair operator commutes with the identity direction -/
example : mEq (comm4 (P 0 1) (P 0 0)) (mZero 4) := by decide

/-- the pair algebra has the sixteen directions of the pair channel -/
example : pairDim = C_q := by decide

/-- four commuting directions out of sixteen leave twelve -/
example : pairDim = diagDim + 12 := by decide

-- ---------------------------------------------------------------------------
-- the transcendental side: prefix sums and the logarithmic cut
-- ---------------------------------------------------------------------------

/-- the empty prefix sum of the exponential series is one -/
example : qEq (eSum 0) qOne := by decide

/-- the fifth prefix sum of the exponential series is 65 / 24 -/
example : qEq (eSum 4) ⟨65, 24, by decide⟩ := by decide

/-- the exponential prefix sums increase -/
example : qLt (eSum 3) (eSum 4) := by decide

/-- the empty prefix sum of the logarithm of two is zero -/
example : qEq (ln2Sum 0) qZero := by decide

/-- the fourth prefix sum of the logarithm of two is 131 / 192 -/
example : qEq (ln2Sum 4) ⟨131, 192, by decide⟩ := by decide

/-- the third prefix sum of the logarithm of three is 7379 / 6720 -/
example : qEq (ln3Sum 3) ⟨7379, 6720, by decide⟩ := by decide

/-- the logarithm of three is at least seven tenths -/
example : qLt ⟨7, 10, by decide⟩ (ln3Sum 3) := by decide

/-- every non-positive share is below the logarithmic cut -/
example : (log2Cut 3).L qZero := by
  unfold log2Cut
  decide

/-- one is below the logarithm of three -/
example : (log2Cut 3).L ⟨1, 1, by decide⟩ := by
  unfold log2Cut
  decide

/-- three halves are below the logarithm of three -/
example : (log2Cut 3).L ⟨3, 2, by decide⟩ := by
  unfold log2Cut
  decide

/-- two is not below the logarithm of three -/
example : ¬ (log2Cut 3).L ⟨2, 1, by decide⟩ := by
  unfold log2Cut
  decide

/-- eight fifths are not below the logarithm of three -/
example : ¬ (log2Cut 3).L ⟨8, 5, by decide⟩ := by
  unfold log2Cut
  decide

end Qubiticks
