import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.0 — WITNESS.

Concrete finite checks for the first bosonic tier: every one of them is a decision
of a Boolean test over exact shares, an entry table of a closed matrix or a
recursive count, evaluated by the kernel.  Nothing here is a proof of a statement
of the tier; the checks pin the definitions to numbers a reader can verify by
hand.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO0

open Qubiticks.QB0

/-! ### The permutation copy -/

example : perm3 0 0 = 0 := by decide
example : perm3 1 0 = 1 := by decide
example : perm3 2 2 = 0 := by decide
example : perm3 4 1 = 2 := by decide
example : perm3 5 0 = 2 := by decide
example : qEqB (permSign3 1) (qNeg qOne) = true := by decide
example : qEqB (permSign3 4) qOne = true := by decide
example : ((List.finRange 6).all (fun p => mEqB (permMat3 p) I3)) = false := by decide
example : mEqB (permMat3 0) I3 = true := by decide
example : ((List.finRange 6).all (fun p =>
    mEqB (mMul (dagger (permMat3 p)) (permMat3 p)) I3)) = true := by decide
example : ((List.finRange 6).all (fun p =>
    mEqB (mMul (permMat3 p) (dagger (permMat3 p))) I3)) = true := by decide
example : ((List.finRange 6).all (fun p =>
    (List.finRange 6).all (fun q => (List.finRange 6).any (fun r =>
      mEqB (mMul (permMat3 p) (permMat3 q)) (permMat3 r))))) = true := by decide
example : ((List.finRange 6).all (fun p =>
    gEqB (det3 (permMat3 p)) (gOfRat (permSign3 p)))) = true := by decide
example : gEqB (det3 (permMat3 1)) (gOfRat (qNeg qOne)) = true := by decide

/-! ### The Gell-Mann basis and its brackets -/

example : ((List.finRange 8).all (fun a => hermB (gm8 a) && gEqB (tr3 (gm8 a)) gZero)) =
    true := by decide
example : ((List.finRange 8).all (fun a => (List.finRange 8).all (fun b =>
    gEqB (tr3 (mMul (gm8 a) (gm8 b)))
      (if a = b then gOfRat (gmNorm a) else gZero)))) = true := by decide
example : gEqB (tr3 (mMul (gm8 7) (gm8 7))) (gOfRat (qOfInt (6 : Int))) = true := by decide
example : gEqB (tr3 (mMul (gm8 0) (gm8 0))) (gOfRat qTwo) = true := by decide
example : mEqB (su3Bracket (gm8 0) (gm8 1)) (mScale (gOfRat qTwo) (gm8 2)) =
    true := by decide
example : mEqB (su3Bracket (gm8 3) (gm8 4)) (mAdd (gm8 2) (gm8 7)) = true := by decide
example : mEqB (su3Bracket (gm8 5) (gm8 6)) (mSub (gm8 7) (gm8 2)) = true := by decide
example : ((List.finRange 3).all (fun a =>
    mEqB (su3Bracket (gm8 7) (gm8 ⟨a.val, by omega⟩)) (mZero 3))) = true := by decide

/-! ### The two adjoint moves -/

example : mEqB (mMul (dagger U2_col) U2_col) I3 = true := by decide
example : gEqB (det3 U2_col) gOne = true := by decide
example : gEqB (det3 U5_col) gOne = true := by decide
example : mEqB (mMul (dagger U5_col) U5_col) I3 = true := by decide
-- the necessary sub-case of the adjoint statement: for each generator one of the
-- two moves fails to fix it even up to sign
example : ((List.finRange 8).all (fun a =>
    (!(mEqB (ad3 U2_col (gm8 a)) (gm8 a)) && !(mEqB (ad3 U2_col (gm8 a)) (mNeg (gm8 a)))) ||
    (!(mEqB (ad3 U5_col (gm8 a)) (gm8 a)) && !(mEqB (ad3 U5_col (gm8 a)) (mNeg (gm8 a))))))
    = true := by decide
example : mEqB (ad3 U2_col (gm8 0)) (mNeg (gm8 0)) = true := by decide
example : mEqB (ad3 U5_col (gm8 0)) (mNeg (gm8 5)) = true := by decide
example : mEqB (ad3 U5_col (gm8 0)) (gm8 0) = false := by decide
example : mEqB (ad3 U5_col (gm8 0)) (mNeg (gm8 0)) = false := by decide
example : mEqB (ad3 U2_col (gm8 4)) (gm8 4) = false := by decide

/-! ### The colour invariants -/

def colA : ColVec := fun i => if i.val = 0 then gOne else if i.val = 1 then gI else gZero

def colB : ColVec := fun i => if i.val = 0 then gI else if i.val = 1 then gOfRat qTwo else gOne

def colC : ColVec := fun i => if i.val = 2 then gOne else gZero

example : gEqB (meson3 (dualMat3Vec U2_col colA) (mat3Vec U2_col colB))
    (meson3 colA colB) = true := by decide
example : gEqB (baryon3 (mat3Vec U2_col colA) (mat3Vec U2_col colB) (mat3Vec U2_col colC))
    (baryon3 colA colB colC) = true := by decide
example : gEqB (baryon3 colA colB colC) (gOfRat (qOfInt (3 : Int))) = true := by decide

/-! ### The pairing count and the sealing indicator -/

example : pairCount 0 = 1 := by decide
example : pairCount 1 = 0 := by decide
example : pairCount 2 = 1 := by decide
example : pairCount 3 = 1 := by decide
example : pairCount 4 = 3 := by decide
example : pairCount 5 = 10 := by decide
example : pairCount 6 = 25 := by decide
example : pairCount 7 = 105 := by decide
example : mEqB (sealedStrong 3 (gm8 0)) (mZero 3) = true := by decide
example : mEqB (sealedStrong 0 (gm8 0)) (gm8 0) = true := by decide

/-! ### The chain flux, the Maxwell trace and the discrete conjugations -/

example : qEqB (chainCharge qOne qOne) qZero = true := by decide
example : qEqB (chainCharge qOne (qNeg qOne)) qOne = true := by decide
example : qEqB (chainFluxSum [qOne, qNeg qOne, qOne]) (qNeg (chainCharge qOne qOne)) =
    true := by decide
example : qEqB (chainFluxSum [qOne, qOne, qNeg qOne, qOne])
    (qNeg (chainCharge qOne qOne)) = true := by decide
example : qEqB (chainFluxSum [qHalf, qOne, qNeg qHalf])
    (qNeg (chainCharge qHalf (qNeg qHalf))) = true := by decide

/-- A sample antisymmetric field strength. -/
def sampF : Fin 4 -> Fin 4 -> RatV3 :=
  fun a b =>
    if a.val = 0 ∧ b.val = 1 then qOne
    else if a.val = 1 ∧ b.val = 0 then qNeg qOne
    else if a.val = 0 ∧ b.val = 2 then qHalf
    else if a.val = 2 ∧ b.val = 0 then qNeg qHalf
    else if a.val = 2 ∧ b.val = 3 then qTwo
    else if a.val = 3 ∧ b.val = 2 then qNeg qTwo
    else qZero

example : qEqB (maxwellTrace sampF) qZero = true := by decide
example : qEqB (maxwellTrace (fun _ _ => qZero)) qZero = true := by decide

/-- A sample chain datum. -/
def sampD : ChainData := ⟨3, 5, (qHalf, qThird)⟩

example : gEqB (cOp (cOp sampD)).weight sampD.weight = true := by decide
example : gEqB (pOp (pOp sampD)).weight sampD.weight = true := by decide
example : gEqB (revOp (revOp sampD)).weight sampD.weight = true := by decide
example : gEqB (cptOp (cptOp sampD)).weight sampD.weight = true := by decide
example : gEqB (cOp (pOp sampD)).weight (pOp (cOp sampD)).weight = true := by decide
example : gEqB (cOp (revOp sampD)).weight (revOp (cOp sampD)).weight = true := by decide
example : gEqB (pOp (revOp sampD)).weight (revOp (pOp sampD)).weight = true := by decide
example : qEqB (gNormSq (cptOp sampD).weight) (gNormSq sampD.weight) = true := by decide

/-! ### The electroweak Gram matrix at the sample couplings -/

def wMu : RatV3 := qOfInt (4 : Int)
def wG : RatV3 := qOfInt (3 : Int)
def wGh : RatV3 := qOfInt (4 : Int)

example : qEqB (mWSq wMu wG) (qOfInt (9 : Int)) = true := by decide
example : qEqB (mZSq wMu wG wGh) (qOfInt (25 : Int)) = true := by decide
example : qEqB (ewGram wMu wG wGh 2 2) (mWSq wMu wG) = true := by decide
example : qEqB (ewGram wMu wG wGh 3 3) (qMul qQuarter (qMul wMu (qMul wGh wGh))) =
    true := by decide
example : qEqB (ewGram wMu wG wGh 2 3)
    (qNeg (qMul qQuarter (qMul wMu (qMul wG wGh)))) = true := by decide
example : ((List.finRange 4).all (fun a => (List.finRange 4).all (fun b =>
    qEqB (ewGram wMu wG wGh a b) (ewBlock wMu wG wGh a b)))) = true := by decide
example : ((List.finRange 4).all (fun a =>
    qEqB (matVec4 (ewGram wMu wG wGh) (photonVec wG wGh) a) qZero)) = true := by decide
example : ((List.finRange 4).all (fun a =>
    qEqB (matVec4 (ewGram wMu wG wGh) (zBosonVec wG wGh) a)
      (qMul (mZSq wMu wG wGh) (zBosonVec wG wGh a)))) = true := by decide
example : qEqB (qMul (mWSq wMu wG) (qAdd (qMul wG wG) (qMul wGh wGh)))
    (qMul (mZSq wMu wG wGh) (qMul wG wG)) = true := by decide
example : ((List.finRange 2).all (fun i => gEqB (mat2Vec emChargeMat2 vacVec2 i) gZero)) =
    true := by decide
example : nPol true = 2 := by decide
example : nPol false = 3 := by decide

end BO0

end Qubiticks
