import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — WITNESS (concrete checks only).

Every line below is a closed check: a definitional equality by `rfl`, or an
exact Bool test by `decide`.  Nothing here states a general law — the laws are
the statements of QB0_Algebra_Spec.lean and wait for their proof module.

The checks are written against the Bool test layer (`mEqB` and friends), whose
agreement with the Prop layer is itself stated in T.QB.0.0.  That keeps the
witness independent of instance search: a check either computes to true or it
does not, and the kernel decides which without any classical principle.

Two checks record results that differ from the briefed form, both measured with
exact rational arithmetic first:

  * the cyclic unitary cubes to minus the identity, not to the identity
    (U_c^3 = -I2, so U_c^6 = I2 and the induced conjugation has order three);
  * the canonical frame read in increasing order gives minus P 0 3, while the
    same four directions read in the briefed order give plus P 0 3.
-/

namespace Qubiticks

namespace QB0

/-! ### The generator enumeration is the intended one -/

example : gen16 0 = E0 := rfl

example : gen16 1 = Sigma_op := rfl

example : gen16 2 = E_hat 0 0 := rfl

example : gen16 6 = E_hat 1 2 := rfl

example : gen16 7 = W 0 := rfl

example : gen16 12 = J 2 := rfl

example : gen16 15 = K 2 := rfl

example : genDim = C_q := rfl

example : ppDim + pmDim + mpDim + mmDim = genDim := rfl

example : ppDim + pmDim = (mpDim + mmDim) + 4 := rfl

/-! ### The Pauli direction indexing is the lexicographic one -/

example : pauliP 0 = P 0 1 := rfl

example : pauliP 5 = P 1 2 := rfl

example : pauliP 9 = P 2 2 := rfl

example : pauliP 13 = P 3 2 := rfl

example : pauliP 14 = P 3 3 := rfl

/-! ### The thirty frames -/

example : allFrames.length = 30 := rfl

example : F0 = (5, 9, 13, 0) := rfl

example : (framesCarrying 0).length = 2 := by decide

example : (framesCarrying 5).length = 2 := by decide

/-! ### Sector eigenvalues on the generators -/

example : mEqB (S_op (W 0)) (mScale (gOfRat sPlus) (W 0)) = true := by decide

example : mEqB (T_op (W 0)) (mScale (gOfRat sMinus) (W 0)) = true := by decide

example : mEqB (S_op (J 0)) (mScale (gOfRat sMinus) (J 0)) = true := by decide

example : mEqB (T_op (J 0)) (mScale (gOfRat sPlus) (J 0)) = true := by decide

example : mEqB (S_op (E_hat 0 1)) (mScale (gOfRat sPlus) (E_hat 0 1)) = true := by decide

example : mEqB (T_op (K 1)) (mScale (gOfRat sMinus) (K 1)) = true := by decide

/-! ### Sample brackets of the table -/

example : mEqB (u4Bracket (W 0) (W 1)) (W 2) = true := by decide

example : mEqB (u4Bracket (W 1) (W 0)) (mNeg (W 2)) = true := by decide

example : mEqB (u4Bracket Sigma_op (J 0)) (mScale (gOfRat qFour) (K 0)) = true := by decide

example : mEqB (u4Bracket (J 0) (K 1)) (mNeg (E_sym 0 1)) = true := by decide

example : mEqB (u4Bracket (J 0) (K 0)) (mSub Sigma_op (E_sym 0 0)) = true := by decide

example : mEqB (u4Bracket (W 0) (J 1)) (J 2) = true := by decide

example : mEqB (u4Bracket (W 0) (K 1)) (K 2) = true := by decide

example : mEqB (u4Bracket E0 (Sigma_op)) (mZero 4) = true := by decide

/-! ### The projections -/

example : mEqB S_mat (mScale gHalf (mAdd E0 Sigma_op)) = true := by decide

example : mEqB PiR (mScale gQuarter (mAdd (mScale (gOfRat qThree) E0) Sigma_op)) = true := by decide

example : mEqB PiV (mScale gQuarter (mSub E0 Sigma_op)) = true := by decide

example : mEqB (mAdd (E_hat 0 0) (mAdd (E_hat 1 1) (E_hat 2 2))) (mZero 4) = true := by decide

example : mEqB (mMul (W 1) PiV) (mZero 4) = true := by decide

/-! ### The chirality operator of the canonical frame -/

example : mEqB (gammaF F0) (P 0 3) = true := by decide

example : mEqB (gammaF F0sorted) (mNeg (P 0 3)) = true := by decide

example : mEqB (mMul (gammaF F0) (gammaF F0)) I4 = true := by decide

example : anticomm4B (gammaF F0) (P 1 2) = true := by decide

example : mEqB (P_plus F0) (mScale gHalf (mAdd I4 (P 0 3))) = true := by decide

/-! ### The cyclic unitary and its conjugation -/

example : mEqB (mMul (dagger U_c) U_c) I2 = true := by decide

example : mEqB (mMul (mMul U_c U_c) U_c) (mNeg I2) = true := by decide

example : mEqB (mMul (mMul (mMul U_c U_c) U_c) (mMul (mMul U_c U_c) U_c)) I2 = true := by decide

example : mEqB (Ad_Uc (P 1 1)) (P 2 2) = true := by decide

example : mEqB (Ad_Uc (P 2 2)) (P 3 3) = true := by decide

example : mEqB (Ad_Uc (P 3 3)) (P 1 1) = true := by decide

example : mEqB (T_eta 0 (P 0 1)) (mNeg (P 0 1)) = true := by decide

example : mEqB (T_eta 0 (P 1 1)) (P 1 1) = true := by decide

example : mEqB (T_eta 1 (P 1 1)) (P 1 1) = true := by decide

example : mEqB (T_eta 1 (P 0 1)) (mNeg (P 0 1)) = true := by decide

example : mEqB (T_eta 2 (P 2 3)) (mNeg (P 2 3)) = true := by decide

/-! ### The real and virtual split at the circular state -/

example : qEqB (gRe (pV rho_circ)) qQuarter = true := by decide

example : IsRealPairB (qHalf) rho_circ = true := by decide

example : IsRealPairB (⟨1, 8, by decide⟩) rho_circ = false := by decide

-- the binary phase: the low window is bit zero (registration sign plus one),
-- the high window is bit one (registration sign minus one).
example : pairPhase (⟨1, 8, by decide⟩) rho_circ = A2.one := by decide

example : pairPhase qHalf rho_circ = A2.zero := by decide

example : pairPhase (⟨1, 8, by decide⟩) (mScale gThird PiR) = A2.zero := by decide

example : pairPhase (⟨1, 8, by decide⟩) PiV = A2.one := by decide

example : A2.sigma (pairPhase (⟨1, 8, by decide⟩) (mScale gThird PiR)) = 1 := by decide

example : A2.sigma (pairPhase (⟨1, 8, by decide⟩) PiV) = -1 := by decide

example : virtualInd (⟨1, 8, by decide⟩) rho_circ = A2.zero := by decide

example : virtualInd qHalf rho_circ = A2.one := by decide

-- the obstruction now carries the square: the four sign pairs square to I4 and
-- their traces are 4, 2, -2, -4.
example : mEqB (mMul (projComb gOne gOne) (projComb gOne gOne)) I4 = true := by decide

example : qEq (gRe (tr4 (projComb gOne gZero))) qThree := by decide

end QB0

end Qubiticks
