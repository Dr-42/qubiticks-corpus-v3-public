import Qubiticks.Era0.Strata1_Qubitic.QB12_FourDPolytopesAndKerrHolonomy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB10_OrthogonalJanusWindAndTunneling_Proofs
import Qubiticks.Core.RingKit

/-!
Era 0 • Strata 1 (Qubitic) — QB.12 — PROOFS.

Three theorems: the four-dimensional Platonic Euler/Hopf/Catalan ledge (§1),
the symbolic Kerr ergosphere pair-holonomy with its exact Pauli decomposition
and CP guards (§2), and the cleared TM1 mixing sum rule with the icosahedral
reactor pole (§3).  The natural data close by kernel decision; every symbolic
two-by-two Gaussian identity is a finite entry expansion through `gRing_eq`;
the scalar Pauli components close through `qRing_eq` on the share line.  No
choice.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB12

open Qubiticks

/-! ## Section 1: the four-dimensional Platonic and Catalan data -/

theorem QB12_four_d_polytopes_hopf_and_catalan :
    QB12_four_d_polytopes_hopf_and_catalan_stmt := by
  unfold QB12_four_d_polytopes_hopf_and_catalan_stmt
  decide

/-! ## Section 2: the Kerr holonomy and its Pauli decomposition -/

theorem fin2_all {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) :
    ∀ i : Fin 2, motive i :=
  fun i => Fin.cases h0 (fun i1 => Fin.cases h1 (fun i2 => Fin.elim0 i2) i1) i

def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b

def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def genv4 (A B C D : GaussianRat) : Nat → GaussianRat :=
  fun i => if i = 0 then A else if i = 1 then B else if i = 2 then C else D

def rv (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i
def rz : RingKit.RExpr := RingKit.RExpr.const 0
def ra (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b
def rm (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b

/-- The real share pair `cK − i sK`. -/
def gA (cK sK : RatV3) : GaussianRat := (cK, qNeg sK)

/-- The real share pair `cK + i sK`. -/
def gB (cK sK : RatV3) : GaussianRat := (cK, sK)

/-- The real share `cW`. -/
def gC (cW : RatV3) : GaussianRat := (cW, qZero)

/-- The pure imaginary share `−i sW`. -/
def gD (sW : RatV3) : GaussianRat := (qZero, qNeg sW)

/-- The two-by-two multiplication with no trailing zero summand. -/
def m2Mul (A B : Mat2) : Mat2 := fun i j =>
  gAdd (gMul (A i 0) (B 0 j)) (gMul (A i 1) (B 1 j))

theorem finRange2 : List.finRange 2 = [0, 1] := by decide

theorem m2Exp (X Y : Mat2) (i j : Fin 2) :
    mMul X Y i j = gAdd (gMul (X i 0) (Y 0 j)) (gAdd (gMul (X i 1) (Y 1 j)) gZero) := by
  simp only [mMul, finRange2, List.foldr]

theorem mMul_eq_m2Mul (A B : Mat2) : mEq (mMul A B) (m2Mul A B) := by
  intro i j
  rw [m2Exp]
  unfold m2Mul
  exact bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _)

theorem m2Mul_congr {A A' B B' : Mat2} (hA : mEq A A') (hB : mEq B B') :
    mEq (m2Mul A B) (m2Mul A' B') := by
  intro i j
  unfold m2Mul
  exact bt3_gAdd_congr (bt3_gMul_congr (hA i 0) (hB 0 j))
    (bt3_gMul_congr (hA i 1) (hB 1 j))

theorem mEq_refl {n : Nat} (A : GMat n) : mEq A A := fun _ _ => bt3_gEq_refl _

theorem mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) :
    mEq A C := fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem gSub_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gSub a b) (gSub a' b') :=
  bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

/-- The diagonal Gaussian matrix `diag A B`. -/
def Mdiag (A B : GaussianRat) : Mat2 := fun i j =>
  if i.val = 0 ∧ j.val = 0 then A
  else if i.val = 1 ∧ j.val = 1 then B else gZero

/-- The symmetric Gaussian matrix `[[C, D], [D, C]]`. -/
def Msym (C D : GaussianRat) : Mat2 := fun i j =>
  if i.val = j.val then C else D

/-- The sum `C² + D²`. -/
def Sval (C D : GaussianRat) : GaussianRat := gAdd (gMul C C) (gMul D D)

/-- The sum `C D + D C`. -/
def Tval (C D : GaussianRat) : GaussianRat := gAdd (gMul C D) (gMul D C)

/-- The entrywise closed form of `diag A B · sym C D · diag B A`. -/
def Mtarget (A B S T : GaussianRat) : Mat2 := fun i j =>
  if i.val = 0 ∧ j.val = 0 then gMul (gMul A S) B
  else if i.val = 0 ∧ j.val = 1 then gMul (gMul A T) A
  else if i.val = 1 ∧ j.val = 0 then gMul (gMul B T) B
  else if i.val = 1 ∧ j.val = 1 then gMul (gMul B S) A
  else gZero

/-- The declared Pauli right-hand side of the Kerr holonomy. -/
def PauliMat (cK sK cW sW : RatV3) : Mat2 :=
  mAdd (mScale (gOfRat (a0 cK sK cW sW)) I2)
    (mAdd (mScale (gMul gI (gOfRat (a1 cK sK cW sW))) sigma1)
          (mScale (gMul gI (gOfRat (a2 cK sK cW sW))) sigma2))

/-! ### The two-by-two Gaussian pairing lemmas -/

theorem gSub_gI_pair (cK sK : RatV3) :
    gEq (gSub (gOfRat cK) (gMul gI (gOfRat sK))) (gA cK sK) := by
  constructor
  · unfold gA gSub gAdd gOfRat gMul gI gNeg
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.var 0)
        (RingKit.RExpr.neg (RingKit.RExpr.sub
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.var 1))
          (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.const 0)))))
      (RingKit.RExpr.var 0) rfl
  · unfold gA gSub gAdd gOfRat gMul gI gNeg
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.const 0)
        (RingKit.RExpr.neg (RingKit.RExpr.add
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.var 1)))))
      (RingKit.RExpr.neg (RingKit.RExpr.var 1)) rfl

theorem gAdd_gI_pair (cK sK : RatV3) :
    gEq (gAdd (gOfRat cK) (gMul gI (gOfRat sK))) (gB cK sK) := by
  constructor
  · unfold gB gAdd gOfRat gMul gI
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.var 0)
        (RingKit.RExpr.sub
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.var 1))
          (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.const 0))))
      (RingKit.RExpr.var 0) rfl
  · unfold gB gAdd gOfRat gMul gI
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.const 0)
        (RingKit.RExpr.add
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.var 1))))
      (RingKit.RExpr.var 1) rfl

theorem gNeg_gI_pair (sW : RatV3) :
    gEq (gNeg (gMul gI (gOfRat sW))) (gD sW) := by
  constructor
  · unfold gD gNeg gMul gI gOfRat
    exact RingKit.qRing_eq (fun _ => sW)
      (RingKit.RExpr.neg (RingKit.RExpr.sub
        (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.const 0))))
      (RingKit.RExpr.const 0) rfl
  · unfold gD gNeg gMul gI gOfRat
    exact RingKit.qRing_eq (fun _ => sW)
      (RingKit.RExpr.neg (RingKit.RExpr.add
        (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0))
        (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.var 0))))
      (RingKit.RExpr.neg (RingKit.RExpr.var 0)) rfl

theorem gSub_gZero (a : GaussianRat) : gEq (gSub a gZero) a :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl a) bt3_gNeg_zero) (bt3_gAdd_zero_r a)

theorem gPair_add (a b : RatV3) :
    gEq (gAdd (gOfRat a) (gMul gI (gOfRat b))) (a, b) := by
  constructor
  · unfold gAdd gOfRat gMul gI
    exact RingKit.qRing_eq (qenv2 a b)
      (RingKit.RExpr.add (RingKit.RExpr.var 0)
        (RingKit.RExpr.sub
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.var 1))
          (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.const 0))))
      (RingKit.RExpr.var 0) rfl
  · unfold gAdd gOfRat gMul gI
    exact RingKit.qRing_eq (qenv2 a b)
      (RingKit.RExpr.add (RingKit.RExpr.const 0)
        (RingKit.RExpr.add
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.const 1) (RingKit.RExpr.var 1))))
      (RingKit.RExpr.var 1) rfl

theorem gI_sq : gEq (gMul gI gI) (gNeg gOne) := by decide

theorem gI_mul_gI (y : GaussianRat) : gEq (gMul (gMul gI y) gI) (gNeg y) := by
  have h1 : gEq (gMul (gMul gI y) gI) (gMul (gMul gI gI) y) :=
    RingKit.gRing_eq (fun i => if i = 0 then gI else y)
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.var 0))
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.var 1)) rfl
  have h2 : gEq (gMul (gMul gI gI) y) (gMul (gNeg gOne) y) :=
    bt3_gMul_congr gI_sq (bt3_gEq_refl y)
  have h3 : gEq (gMul (gNeg gOne) y) (gNeg y) := bt3_gMul_neg_one_l y
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

theorem gI_mul_gNeg_gI (y : GaussianRat) : gEq (gMul (gMul gI y) (gNeg gI)) y := by
  have h1 : gEq (gMul (gMul gI y) (gNeg gI)) (gMul (gMul gI (gNeg gI)) y) :=
    RingKit.gRing_eq (fun i => if i = 0 then gI else y)
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.neg (RingKit.RExpr.var 0)))
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.neg (RingKit.RExpr.var 0)))
        (RingKit.RExpr.var 1)) rfl
  have h2a : gEq (gMul gI (gNeg gI)) (gNeg (gMul gI gI)) :=
    RingKit.SetoidRing.negMulR RingKit.gaussRing gI gI
  have h2b : gEq (gNeg (gMul gI gI)) (gNeg (gNeg gOne)) := bt3_gNeg_congr gI_sq
  have h2c : gEq (gNeg (gNeg gOne)) gOne := bt3_gNeg_neg_l gOne
  have h2 : gEq (gMul gI (gNeg gI)) gOne := bt3_gEq_trans h2a (bt3_gEq_trans h2b h2c)
  have h3 : gEq (gMul (gMul gI (gNeg gI)) y) (gMul gOne y) :=
    bt3_gMul_congr h2 (bt3_gEq_refl y)
  have h4 : gEq (gMul gOne y) y := bt3_gMul_one_l y
  exact bt3_gEq_trans h1 (bt3_gEq_trans h3 h4)

theorem gNeg_gOfRat (a : RatV3) : gEq (gNeg (gOfRat a)) (gOfRat (qNeg a)) := by
  constructor
  · unfold gNeg gOfRat
    exact qEq_refl _
  · unfold gNeg gOfRat
    exact RingKit.qRing_eq (fun _ => a) (RingKit.RExpr.neg (RingKit.RExpr.const 0))
      (RingKit.RExpr.const 0) rfl

/-! ### The scalar diagonal and off-diagonal identities -/

theorem gA_sq (cK sK : RatV3) :
    gEq (gMul (gA cK sK) (gA cK sK))
        (qSub (qMul cK cK) (qMul sK sK), qNeg (qMul (qOfInt 2) (qMul cK sK))) := by
  constructor
  · unfold gA gMul
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.neg (RingKit.RExpr.var 1))))
      (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))) rfl
  · unfold gA gMul
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.neg (RingKit.RExpr.var 1)))
        (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.var 0)))
      (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
        (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)))) rfl

theorem gB_sq (cK sK : RatV3) :
    gEq (gMul (gB cK sK) (gB cK sK))
        (qSub (qMul cK cK) (qMul sK sK), qMul (qOfInt 2) (qMul cK sK)) := by
  constructor
  · unfold gB gMul
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
      (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))) rfl
  · unfold gB gMul
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 0)))
      (RingKit.RExpr.mul (RingKit.RExpr.const 2)
        (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))) rfl

theorem gAB (cK sK : RatV3) :
    gEq (gMul (gA cK sK) (gB cK sK))
        (gOfRat (qAdd (qMul cK cK) (qMul sK sK))) := by
  constructor
  · unfold gA gB gMul gOfRat
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.var 1)))
      (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))) rfl
  · unfold gA gB gMul gOfRat
    exact RingKit.qRing_eq (qenv2 cK sK)
      (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.var 0)))
      (RingKit.RExpr.const 0) rfl

theorem gS_val (cW sW : RatV3) :
    gEq (gAdd (gMul (gC cW) (gC cW)) (gMul (gD sW) (gD sW)))
        (gOfRat (qSub (qMul cW cW) (qMul sW sW))) := by
  constructor
  · unfold gC gD gMul gOfRat gAdd
    exact RingKit.qRing_eq (qenv2 cW sW)
      (RingKit.RExpr.add
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0)))
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.neg (RingKit.RExpr.var 1)))))
      (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))) rfl
  · unfold gC gD gMul gOfRat gAdd
    exact RingKit.qRing_eq (qenv2 cW sW)
      (RingKit.RExpr.add
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.var 0)))
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.neg (RingKit.RExpr.var 1)))
          (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.const 0))))
      (RingKit.RExpr.const 0) rfl

theorem gT_val (cW sW : RatV3) :
    gEq (gAdd (gMul (gC cW) (gD sW)) (gMul (gD sW) (gC cW)))
        (qZero, qNeg (qMul (qOfInt 2) (qMul cW sW))) := by
  constructor
  · unfold gC gD gMul gAdd
    exact RingKit.qRing_eq (qenv2 cW sW)
      (RingKit.RExpr.add
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.neg (RingKit.RExpr.var 1))))
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.var 0))
          (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.const 0))))
      (RingKit.RExpr.const 0) rfl
  · unfold gC gD gMul gAdd
    exact RingKit.qRing_eq (qenv2 cW sW)
      (RingKit.RExpr.add
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.neg (RingKit.RExpr.var 1)))
          (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0)))
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.const 0) (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul (RingKit.RExpr.neg (RingKit.RExpr.var 1)) (RingKit.RExpr.var 0))))
      (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
        (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)))) rfl

theorem gMul_AS_B (A B S : GaussianRat) :
    gEq (gMul (gMul A S) B) (gMul (gMul A B) S) :=
  RingKit.gRing_eq (fun i => if i = 0 then A else if i = 1 then B else S)
    (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 2))
      (RingKit.RExpr.var 1))
    (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
      (RingKit.RExpr.var 2)) rfl

theorem gPair_01 (a1v a2v : RatV3) :
    gEq (gAdd (gMul (gMul gI (gOfRat a1v)) gOne)
              (gMul (gMul gI (gOfRat a2v)) (gNeg gI)))
        (a2v, a1v) := by
  have h1 : gEq (gMul (gMul gI (gOfRat a1v)) gOne) (gMul gI (gOfRat a1v)) :=
    bt3_gMul_one_r _
  have h2 : gEq (gMul (gMul gI (gOfRat a2v)) (gNeg gI)) (gOfRat a2v) :=
    gI_mul_gNeg_gI _
  have h3 : gEq (gAdd (gMul (gMul gI (gOfRat a1v)) gOne)
          (gMul (gMul gI (gOfRat a2v)) (gNeg gI)))
      (gAdd (gMul gI (gOfRat a1v)) (gOfRat a2v)) := bt3_gAdd_congr h1 h2
  have h4 : gEq (gAdd (gMul gI (gOfRat a1v)) (gOfRat a2v))
      (gAdd (gOfRat a2v) (gMul gI (gOfRat a1v))) := bt3_gAdd_comm_l _ _
  exact bt3_gEq_trans h3 (bt3_gEq_trans h4 (gPair_add a2v a1v))

theorem gPair_10 (a1v a2v : RatV3) :
    gEq (gAdd (gMul (gMul gI (gOfRat a1v)) gOne)
              (gMul (gMul gI (gOfRat a2v)) gI))
        (qNeg a2v, a1v) := by
  have h1 : gEq (gMul (gMul gI (gOfRat a1v)) gOne) (gMul gI (gOfRat a1v)) :=
    bt3_gMul_one_r _
  have h2 : gEq (gMul (gMul gI (gOfRat a2v)) gI) (gNeg (gOfRat a2v)) :=
    gI_mul_gI _
  have h3 : gEq (gAdd (gMul (gMul gI (gOfRat a1v)) gOne)
          (gMul (gMul gI (gOfRat a2v)) gI))
      (gAdd (gMul gI (gOfRat a1v)) (gNeg (gOfRat a2v))) := bt3_gAdd_congr h1 h2
  have h4 : gEq (gAdd (gMul gI (gOfRat a1v)) (gNeg (gOfRat a2v)))
      (gAdd (gNeg (gOfRat a2v)) (gMul gI (gOfRat a1v))) := bt3_gAdd_comm_l _ _
  have h5 : gEq (gNeg (gOfRat a2v)) (gOfRat (qNeg a2v)) := gNeg_gOfRat a2v
  have h6 : gEq (gAdd (gNeg (gOfRat a2v)) (gMul gI (gOfRat a1v)))
      (gAdd (gOfRat (qNeg a2v)) (gMul gI (gOfRat a1v))) :=
    bt3_gAdd_congr h5 (bt3_gEq_refl _)
  exact bt3_gEq_trans h3 (bt3_gEq_trans h4 (bt3_gEq_trans h6 (gPair_add (qNeg a2v) a1v)))

theorem U00_scalar (cK sK cW sW : RatV3) :
    gEq (gMul (gMul (gA cK sK) (gAdd (gMul (gC cW) (gC cW)) (gMul (gD sW) (gD sW)))) (gB cK sK))
        (gOfRat (a0 cK sK cW sW)) := by
  let A := gA cK sK
  let B := gB cK sK
  let S := gAdd (gMul (gC cW) (gC cW)) (gMul (gD sW) (gD sW))
  have h1 : gEq (gMul (gMul A S) B) (gMul (gMul A B) S) := gMul_AS_B A B S
  have h2 : gEq (gMul (gMul A B) S)
      (gMul (gOfRat (qAdd (qMul cK cK) (qMul sK sK)))
            (gOfRat (qSub (qMul cW cW) (qMul sW sW)))) :=
    bt3_gMul_congr (gAB cK sK) (gS_val cW sW)
  have h3 : gEq (gMul (gOfRat (qAdd (qMul cK cK) (qMul sK sK)))
            (gOfRat (qSub (qMul cW cW) (qMul sW sW))))
      (gOfRat (qMul (qAdd (qMul cK cK) (qMul sK sK)) (qSub (qMul cW cW) (qMul sW sW)))) :=
    Qubiticks.QB10.gOfRat_mul _ _
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

theorem U11_scalar (cK sK cW sW : RatV3) :
    gEq (gMul (gMul (gB cK sK) (gAdd (gMul (gC cW) (gC cW)) (gMul (gD sW) (gD sW)))) (gA cK sK))
        (gOfRat (a0 cK sK cW sW)) := by
  let A := gA cK sK
  let B := gB cK sK
  let S := gAdd (gMul (gC cW) (gC cW)) (gMul (gD sW) (gD sW))
  have h1 : gEq (gMul (gMul B S) A) (gMul (gMul B A) S) := gMul_AS_B B A S
  have hBA : gEq (gMul B A) (gOfRat (qAdd (qMul cK cK) (qMul sK sK))) :=
    bt3_gEq_trans (bt3_gMul_comm_l B A) (gAB cK sK)
  have h2 : gEq (gMul (gMul B A) S)
      (gMul (gOfRat (qAdd (qMul cK cK) (qMul sK sK)))
            (gOfRat (qSub (qMul cW cW) (qMul sW sW)))) :=
    bt3_gMul_congr hBA (gS_val cW sW)
  have h3 : gEq (gMul (gOfRat (qAdd (qMul cK cK) (qMul sK sK)))
            (gOfRat (qSub (qMul cW cW) (qMul sW sW))))
      (gOfRat (qMul (qAdd (qMul cK cK) (qMul sK sK)) (qSub (qMul cW cW) (qMul sW sW)))) :=
    Qubiticks.QB10.gOfRat_mul _ _
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

theorem U01_scalar (cK sK cW sW : RatV3) :
    gEq (gMul (gMul (gA cK sK) (Tval (gC cW) (gD sW))) (gA cK sK))
        (a2 cK sK cW sW, a1 cK sK cW sW) := by
  let A := gA cK sK
  let T := Tval (gC cW) (gD sW)
  have hre : gEq (gMul (gMul A T) A) (gMul (gMul A A) T) :=
    RingKit.gRing_eq (fun i => if i = 0 then A else T)
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.var 0))
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.var 1)) rfl
  have hT := gT_val cW sW
  have h1 : gEq (gMul (gMul A A) T)
      (gMul (qSub (qMul cK cK) (qMul sK sK), qNeg (qMul (qOfInt 2) (qMul cK sK)))
            (qZero, qNeg (qMul (qOfInt 2) (qMul cW sW)))) :=
    bt3_gMul_congr (gA_sq cK sK) hT
  have h2 : gEq (gMul (qSub (qMul cK cK) (qMul sK sK), qNeg (qMul (qOfInt 2) (qMul cK sK)))
            (qZero, qNeg (qMul (qOfInt 2) (qMul cW sW))))
        (a2 cK sK cW sW, a1 cK sK cW sW) := by
    constructor
    · unfold a2 a1 gMul
      exact RingKit.qRing_eq (qenv4 cK sK cW sW)
        (RingKit.RExpr.sub
          (RingKit.RExpr.mul
            (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
              (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
            (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul
            (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))))
            (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))))))
        (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 4)
          (RingKit.RExpr.mul
            (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
            (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))))) rfl
    · unfold a2 a1 gMul
      exact RingKit.qRing_eq (qenv4 cK sK cW sW)
        (RingKit.RExpr.add
          (RingKit.RExpr.mul
            (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
              (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
            (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3)))))
          (RingKit.RExpr.mul
            (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))))
            (RingKit.RExpr.const 0)))
        (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
          (RingKit.RExpr.mul
            (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))
            (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
              (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))))) rfl
  exact bt3_gEq_trans hre (bt3_gEq_trans h1 h2)

theorem U10_scalar (cK sK cW sW : RatV3) :
    gEq (gMul (gMul (gB cK sK) (Tval (gC cW) (gD sW))) (gB cK sK))
        (qNeg (a2 cK sK cW sW), a1 cK sK cW sW) := by
  let B := gB cK sK
  let T := Tval (gC cW) (gD sW)
  have hre : gEq (gMul (gMul B T) B) (gMul (gMul B B) T) :=
    RingKit.gRing_eq (fun i => if i = 0 then B else T)
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.var 0))
      (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.var 1)) rfl
  have hT := gT_val cW sW
  have h1 : gEq (gMul (gMul B B) T)
      (gMul (qSub (qMul cK cK) (qMul sK sK), qMul (qOfInt 2) (qMul cK sK))
            (qZero, qNeg (qMul (qOfInt 2) (qMul cW sW)))) :=
    bt3_gMul_congr (gB_sq cK sK) hT
  have h2 : gEq (gMul (qSub (qMul cK cK) (qMul sK sK), qMul (qOfInt 2) (qMul cK sK))
            (qZero, qNeg (qMul (qOfInt 2) (qMul cW sW))))
        (qNeg (a2 cK sK cW sW), a1 cK sK cW sW) := by
    constructor
    · unfold a2 a1 gMul
      exact RingKit.qRing_eq (qenv4 cK sK cW sW)
        (RingKit.RExpr.sub
          (RingKit.RExpr.mul
            (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
              (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
            (RingKit.RExpr.const 0))
          (RingKit.RExpr.mul
            (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)))
            (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))))))
        (RingKit.RExpr.neg (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 4)
          (RingKit.RExpr.mul
            (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
            (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3)))))) rfl
    · unfold a2 a1 gMul
      exact RingKit.qRing_eq (qenv4 cK sK cW sW)
        (RingKit.RExpr.add
          (RingKit.RExpr.mul
            (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
              (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
            (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3)))))
          (RingKit.RExpr.mul
            (RingKit.RExpr.mul (RingKit.RExpr.const 2)
              (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)))
            (RingKit.RExpr.const 0)))
        (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
          (RingKit.RExpr.mul
            (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))
            (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
              (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))))) rfl
  exact bt3_gEq_trans hre (bt3_gEq_trans h1 h2)

/-! ### The Pauli matrix entries -/

theorem Pauli_entry_00 (cK sK cW sW : RatV3) :
    gEq (PauliMat cK sK cW sW 0 0) (gOfRat (a0 cK sK cW sW)) := by
  simp (config := { decide := true }) only [PauliMat, mAdd, mScale, I2, sigma1, sigma2, mOne,
    Fin.val_zero, Fin.val_one, ite_true, ite_false]
  have h1 : gEq (gMul (gOfRat (a0 cK sK cW sW)) gOne) (gOfRat (a0 cK sK cW sW)) :=
    bt3_gMul_one_r _
  have h2 : gEq (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gZero) gZero := bt3_gMul_zero_r _
  have h3 : gEq (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gZero) gZero := bt3_gMul_zero_r _
  have h4 : gEq (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gZero)
            (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gZero)) (gAdd gZero gZero) :=
    bt3_gAdd_congr h2 h3
  have h5 : gEq (gAdd gZero gZero) gZero := bt3_gAdd_zero_l gZero
  have h6 : gEq (gAdd (gMul (gOfRat (a0 cK sK cW sW)) gOne)
            (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gZero)
              (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gZero)))
            (gAdd (gOfRat (a0 cK sK cW sW)) gZero) :=
    bt3_gAdd_congr h1 (bt3_gEq_trans h4 h5)
  have h7 : gEq (gAdd (gOfRat (a0 cK sK cW sW)) gZero) (gOfRat (a0 cK sK cW sW)) :=
    bt3_gAdd_zero_r _
  exact bt3_gEq_trans h6 h7

theorem Pauli_entry_01 (cK sK cW sW : RatV3) :
    gEq (PauliMat cK sK cW sW 0 1) (a2 cK sK cW sW, a1 cK sK cW sW) := by
  simp (config := { decide := true }) only [PauliMat, mAdd, mScale, I2, sigma1, sigma2, mOne,
    Fin.val_zero, Fin.val_one, ite_true, ite_false]
  have h0 : gEq (gMul (gOfRat (a0 cK sK cW sW)) gZero) gZero := bt3_gMul_zero_r _
  have h1 : gEq (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gOne)
              (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) (gNeg gI)))
            (a2 cK sK cW sW, a1 cK sK cW sW) := gPair_01 _ _
  have h2 : gEq (gAdd (gMul (gOfRat (a0 cK sK cW sW)) gZero)
            (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gOne)
              (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) (gNeg gI))))
            (gAdd gZero (a2 cK sK cW sW, a1 cK sK cW sW)) :=
    bt3_gAdd_congr h0 h1
  have h3 : gEq (gAdd gZero (a2 cK sK cW sW, a1 cK sK cW sW))
      (a2 cK sK cW sW, a1 cK sK cW sW) := bt3_gAdd_zero_l _
  exact bt3_gEq_trans h2 h3

theorem Pauli_entry_10 (cK sK cW sW : RatV3) :
    gEq (PauliMat cK sK cW sW 1 0) (qNeg (a2 cK sK cW sW), a1 cK sK cW sW) := by
  simp (config := { decide := true }) only [PauliMat, mAdd, mScale, I2, sigma1, sigma2, mOne,
    Fin.val_zero, Fin.val_one, ite_true, ite_false]
  have h0 : gEq (gMul (gOfRat (a0 cK sK cW sW)) gZero) gZero := bt3_gMul_zero_r _
  have h1 : gEq (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gOne)
              (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gI))
            (qNeg (a2 cK sK cW sW), a1 cK sK cW sW) := gPair_10 _ _
  have h2 : gEq (gAdd (gMul (gOfRat (a0 cK sK cW sW)) gZero)
            (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gOne)
              (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gI)))
            (gAdd gZero (qNeg (a2 cK sK cW sW), a1 cK sK cW sW)) :=
    bt3_gAdd_congr h0 h1
  have h3 : gEq (gAdd gZero (qNeg (a2 cK sK cW sW), a1 cK sK cW sW))
      (qNeg (a2 cK sK cW sW), a1 cK sK cW sW) := bt3_gAdd_zero_l _
  exact bt3_gEq_trans h2 h3

theorem Pauli_entry_11 (cK sK cW sW : RatV3) :
    gEq (PauliMat cK sK cW sW 1 1) (gOfRat (a0 cK sK cW sW)) := by
  simp (config := { decide := true }) only [PauliMat, mAdd, mScale, I2, sigma1, sigma2, mOne,
    Fin.val_zero, Fin.val_one, ite_true, ite_false]
  have h1 : gEq (gMul (gOfRat (a0 cK sK cW sW)) gOne) (gOfRat (a0 cK sK cW sW)) :=
    bt3_gMul_one_r _
  have h2 : gEq (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gZero) gZero := bt3_gMul_zero_r _
  have h3 : gEq (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gZero) gZero := bt3_gMul_zero_r _
  have h4 : gEq (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gZero)
            (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gZero)) (gAdd gZero gZero) :=
    bt3_gAdd_congr h2 h3
  have h5 : gEq (gAdd gZero gZero) gZero := bt3_gAdd_zero_l gZero
  have h6 : gEq (gAdd (gMul (gOfRat (a0 cK sK cW sW)) gOne)
            (gAdd (gMul (gMul gI (gOfRat (a1 cK sK cW sW))) gZero)
              (gMul (gMul gI (gOfRat (a2 cK sK cW sW))) gZero)))
            (gAdd (gOfRat (a0 cK sK cW sW)) gZero) :=
    bt3_gAdd_congr h1 (bt3_gEq_trans h4 h5)
  have h7 : gEq (gAdd (gOfRat (a0 cK sK cW sW)) gZero) (gOfRat (a0 cK sK cW sW)) :=
    bt3_gAdd_zero_r _
  exact bt3_gEq_trans h6 h7

/-! ### The operator identifications -/

theorem UK_eq_Mdiag (cK sK : RatV3) : mEq (UK cK sK) (Mdiag (gA cK sK) (gB cK sK)) := by
  intro i j
  apply fin2_all (motive := fun i => ∀ j, gEq (UK cK sK i j) (Mdiag (gA cK sK) (gB cK sK) i j))
  · intro j
    apply fin2_all (motive := fun j => gEq (UK cK sK 0 j) (Mdiag (gA cK sK) (gB cK sK) 0 j))
    · simp (config := { decide := true }) only [UK, Mdiag, mSub, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gOne) (gOfRat cK) := bt3_gMul_one_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) gOne) (gMul gI (gOfRat sK)) :=
        bt3_gMul_one_r _
      exact bt3_gEq_trans (gSub_congr h1 h2) (gSub_gI_pair cK sK)
    · simp (config := { decide := true }) only [UK, Mdiag, mSub, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gZero) gZero := bt3_gMul_zero_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) gZero) gZero := bt3_gMul_zero_r _
      have h3 : gEq (gSub (gMul (gOfRat cK) gZero) (gMul (gMul gI (gOfRat sK)) gZero))
          (gSub gZero gZero) := gSub_congr h1 h2
      exact bt3_gEq_trans h3 bt3_gSub_zero
  · intro j
    apply fin2_all (motive := fun j => gEq (UK cK sK 1 j) (Mdiag (gA cK sK) (gB cK sK) 1 j))
    · simp (config := { decide := true }) only [UK, Mdiag, mSub, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gZero) gZero := bt3_gMul_zero_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) gZero) gZero := bt3_gMul_zero_r _
      have h3 : gEq (gSub (gMul (gOfRat cK) gZero) (gMul (gMul gI (gOfRat sK)) gZero))
          (gSub gZero gZero) := gSub_congr h1 h2
      exact bt3_gEq_trans h3 bt3_gSub_zero
    · simp (config := { decide := true }) only [UK, Mdiag, mSub, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gOne) (gOfRat cK) := bt3_gMul_one_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) (gNeg gOne))
          (gNeg (gMul gI (gOfRat sK))) := bt3_gMul_neg_one_r _
      have h3 : gEq (gSub (gMul (gOfRat cK) gOne)
            (gMul (gMul gI (gOfRat sK)) (gNeg gOne)))
          (gSub (gOfRat cK) (gNeg (gMul gI (gOfRat sK)))) := gSub_congr h1 h2
      have h4 : gEq (gSub (gOfRat cK) (gNeg (gMul gI (gOfRat sK))))
          (gAdd (gOfRat cK) (gMul gI (gOfRat sK))) :=
        bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gNeg_neg_l _)
      exact bt3_gEq_trans h3 (bt3_gEq_trans h4 (gAdd_gI_pair cK sK))

theorem UKdag_eq_Mdiag (cK sK : RatV3) :
    mEq (UKdag cK sK) (Mdiag (gB cK sK) (gA cK sK)) := by
  intro i j
  apply fin2_all (motive := fun i => ∀ j, gEq (UKdag cK sK i j) (Mdiag (gB cK sK) (gA cK sK) i j))
  · intro j
    apply fin2_all (motive := fun j => gEq (UKdag cK sK 0 j) (Mdiag (gB cK sK) (gA cK sK) 0 j))
    · simp (config := { decide := true }) only [UKdag, Mdiag, mAdd, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gOne) (gOfRat cK) := bt3_gMul_one_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) gOne) (gMul gI (gOfRat sK)) :=
        bt3_gMul_one_r _
      exact bt3_gEq_trans (bt3_gAdd_congr h1 h2) (gAdd_gI_pair cK sK)
    · simp (config := { decide := true }) only [UKdag, Mdiag, mAdd, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gZero) gZero := bt3_gMul_zero_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) gZero) gZero := bt3_gMul_zero_r _
      have h3 : gEq (gAdd (gMul (gOfRat cK) gZero) (gMul (gMul gI (gOfRat sK)) gZero))
          (gAdd gZero gZero) := bt3_gAdd_congr h1 h2
      exact bt3_gEq_trans h3 (bt3_gAdd_zero_l gZero)
  · intro j
    apply fin2_all (motive := fun j => gEq (UKdag cK sK 1 j) (Mdiag (gB cK sK) (gA cK sK) 1 j))
    · simp (config := { decide := true }) only [UKdag, Mdiag, mAdd, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gZero) gZero := bt3_gMul_zero_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) gZero) gZero := bt3_gMul_zero_r _
      have h3 : gEq (gAdd (gMul (gOfRat cK) gZero) (gMul (gMul gI (gOfRat sK)) gZero))
          (gAdd gZero gZero) := bt3_gAdd_congr h1 h2
      exact bt3_gEq_trans h3 (bt3_gAdd_zero_l gZero)
    · simp (config := { decide := true }) only [UKdag, Mdiag, mAdd, mScale, I2, sigma3, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cK) gOne) (gOfRat cK) := bt3_gMul_one_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sK)) (gNeg gOne))
          (gNeg (gMul gI (gOfRat sK))) := bt3_gMul_neg_one_r _
      have h3 : gEq (gAdd (gMul (gOfRat cK) gOne)
            (gMul (gMul gI (gOfRat sK)) (gNeg gOne)))
          (gAdd (gOfRat cK) (gNeg (gMul gI (gOfRat sK)))) := bt3_gAdd_congr h1 h2
      exact bt3_gEq_trans h3 (gSub_gI_pair cK sK)

theorem UW_eq_Msym (cW sW : RatV3) : mEq (UW cW sW) (Msym (gC cW) (gD sW)) := by
  intro i j
  apply fin2_all (motive := fun i => ∀ j, gEq (UW cW sW i j) (Msym (gC cW) (gD sW) i j))
  · intro j
    apply fin2_all (motive := fun j => gEq (UW cW sW 0 j) (Msym (gC cW) (gD sW) 0 j))
    · simp (config := { decide := true }) only [UW, Msym, mSub, mScale, I2, sigma1, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cW) gOne) (gOfRat cW) := bt3_gMul_one_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sW)) gZero) gZero := bt3_gMul_zero_r _
      have h3 : gEq (gSub (gMul (gOfRat cW) gOne)
            (gMul (gMul gI (gOfRat sW)) gZero)) (gSub (gOfRat cW) gZero) :=
        gSub_congr h1 h2
      exact bt3_gEq_trans h3 (gSub_gZero _)
    · simp (config := { decide := true }) only [UW, Msym, mSub, mScale, I2, sigma1, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cW) gZero) gZero := bt3_gMul_zero_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sW)) gOne) (gMul gI (gOfRat sW)) :=
        bt3_gMul_one_r _
      have h3 : gEq (gSub (gMul (gOfRat cW) gZero)
            (gMul (gMul gI (gOfRat sW)) gOne))
          (gSub gZero (gMul gI (gOfRat sW))) := gSub_congr h1 h2
      have h4 : gEq (gSub gZero (gMul gI (gOfRat sW))) (gNeg (gMul gI (gOfRat sW))) :=
        bt3_gAdd_zero_l _
      exact bt3_gEq_trans h3 (bt3_gEq_trans h4 (gNeg_gI_pair sW))
  · intro j
    apply fin2_all (motive := fun j => gEq (UW cW sW 1 j) (Msym (gC cW) (gD sW) 1 j))
    · simp (config := { decide := true }) only [UW, Msym, mSub, mScale, I2, sigma1, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cW) gZero) gZero := bt3_gMul_zero_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sW)) gOne) (gMul gI (gOfRat sW)) :=
        bt3_gMul_one_r _
      have h3 : gEq (gSub (gMul (gOfRat cW) gZero)
            (gMul (gMul gI (gOfRat sW)) gOne))
          (gSub gZero (gMul gI (gOfRat sW))) := gSub_congr h1 h2
      have h4 : gEq (gSub gZero (gMul gI (gOfRat sW))) (gNeg (gMul gI (gOfRat sW))) :=
        bt3_gAdd_zero_l _
      exact bt3_gEq_trans h3 (bt3_gEq_trans h4 (gNeg_gI_pair sW))
    · simp (config := { decide := true }) only [UW, Msym, mSub, mScale, I2, sigma1, mOne,
        Fin.val_zero, Fin.val_one, ite_true, ite_false]
      have h1 : gEq (gMul (gOfRat cW) gOne) (gOfRat cW) := bt3_gMul_one_r _
      have h2 : gEq (gMul (gMul gI (gOfRat sW)) gZero) gZero := bt3_gMul_zero_r _
      have h3 : gEq (gSub (gMul (gOfRat cW) gOne)
            (gMul (gMul gI (gOfRat sW)) gZero)) (gSub (gOfRat cW) gZero) :=
        gSub_congr h1 h2
      exact bt3_gEq_trans h3 (gSub_gZero _)

theorem Msym_sq (C D : GaussianRat) :
    mEq (m2Mul (Msym C D) (Msym C D)) (Msym (Sval C D) (Tval C D)) := by
  intro i j
  apply fin2_all (motive := fun i => ∀ j, gEq
    (m2Mul (Msym C D) (Msym C D) i j) (Msym (Sval C D) (Tval C D) i j))
  · intro j
    apply fin2_all (motive := fun j => gEq
      (m2Mul (Msym C D) (Msym C D) 0 j) (Msym (Sval C D) (Tval C D) 0 j))
    · simp (config := { decide := true }) only [m2Mul, Msym, Sval, Tval, ite_true, ite_false]
      exact bt3_gEq_refl _
    · simp (config := { decide := true }) only [m2Mul, Msym, Sval, Tval, ite_true, ite_false]
      exact bt3_gEq_refl _
  · intro j
    apply fin2_all (motive := fun j => gEq
      (m2Mul (Msym C D) (Msym C D) 1 j) (Msym (Sval C D) (Tval C D) 1 j))
    · simp (config := { decide := true }) only [m2Mul, Msym, Sval, Tval, ite_true, ite_false]
      exact bt3_gAdd_comm_l _ _
    · simp (config := { decide := true }) only [m2Mul, Msym, Sval, Tval, ite_true, ite_false]
      exact bt3_gAdd_comm_l _ _

/-! ### The abstract product ledger -/

theorem Mtarget_00 (A B S T : GaussianRat) :
    gEq (gAdd (gMul (gAdd (gMul A S) (gMul gZero T)) B)
              (gMul (gAdd (gMul A T) (gMul gZero S)) gZero))
        (gMul (gMul A S) B) := by
  exact RingKit.gRing_eq (genv4 A B S T)
    (ra (rm (ra (rm (rv 0) (rv 2)) (rm rz (rv 3))) (rv 1))
        (rm (ra (rm (rv 0) (rv 3)) (rm rz (rv 2))) rz))
    (rm (rm (rv 0) (rv 2)) (rv 1)) rfl

theorem Mtarget_01 (A B S T : GaussianRat) :
    gEq (gAdd (gMul (gAdd (gMul A S) (gMul gZero T)) gZero)
              (gMul (gAdd (gMul A T) (gMul gZero S)) A))
        (gMul (gMul A T) A) := by
  exact RingKit.gRing_eq (genv4 A B S T)
    (ra (rm (ra (rm (rv 0) (rv 2)) (rm rz (rv 3))) rz)
        (rm (ra (rm (rv 0) (rv 3)) (rm rz (rv 2))) (rv 0)))
    (rm (rm (rv 0) (rv 3)) (rv 0)) rfl

theorem Mtarget_10 (A B S T : GaussianRat) :
    gEq (gAdd (gMul (gAdd (gMul gZero S) (gMul B T)) B)
              (gMul (gAdd (gMul gZero T) (gMul B S)) gZero))
        (gMul (gMul B T) B) := by
  exact RingKit.gRing_eq (genv4 A B S T)
    (ra (rm (ra (rm rz (rv 2)) (rm (rv 1) (rv 3))) (rv 1))
        (rm (ra (rm rz (rv 3)) (rm (rv 1) (rv 2))) rz))
    (rm (rm (rv 1) (rv 3)) (rv 1)) rfl

theorem Mtarget_11 (A B S T : GaussianRat) :
    gEq (gAdd (gMul (gAdd (gMul gZero S) (gMul B T)) gZero)
              (gMul (gAdd (gMul gZero T) (gMul B S)) A))
        (gMul (gMul B S) A) := by
  exact RingKit.gRing_eq (genv4 A B S T)
    (ra (rm (ra (rm rz (rv 2)) (rm (rv 1) (rv 3))) rz)
        (rm (ra (rm rz (rv 3)) (rm (rv 1) (rv 2))) (rv 0)))
    (rm (rm (rv 1) (rv 2)) (rv 0)) rfl

theorem Mdiag_Msym_Mdiag_mEq (A B S T : GaussianRat) :
    mEq (m2Mul (m2Mul (Mdiag A B) (Msym S T)) (Mdiag B A))
        (Mtarget A B S T) := by
  intro i j
  apply fin2_all (motive := fun i => ∀ j, gEq
    (m2Mul (m2Mul (Mdiag A B) (Msym S T)) (Mdiag B A) i j)
    (Mtarget A B S T i j))
  · intro j
    apply fin2_all (motive := fun j => gEq
      (m2Mul (m2Mul (Mdiag A B) (Msym S T)) (Mdiag B A) 0 j)
      (Mtarget A B S T 0 j))
    · simpa (config := { decide := true }) only [m2Mul, Mdiag, Msym, Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
        using Mtarget_00 A B S T
    · simpa (config := { decide := true }) only [m2Mul, Mdiag, Msym, Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
        using Mtarget_01 A B S T
  · intro j
    apply fin2_all (motive := fun j => gEq
      (m2Mul (m2Mul (Mdiag A B) (Msym S T)) (Mdiag B A) 1 j)
      (Mtarget A B S T 1 j))
    · simpa (config := { decide := true }) only [m2Mul, Mdiag, Msym, Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
        using Mtarget_10 A B S T
    · simpa (config := { decide := true }) only [m2Mul, Mdiag, Msym, Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
        using Mtarget_11 A B S T

theorem Mtarget_PauliMat (cK sK cW sW : RatV3) :
    mEq (Mtarget (gA cK sK) (gB cK sK)
          (Sval (gC cW) (gD sW)) (Tval (gC cW) (gD sW)))
        (PauliMat cK sK cW sW) := by
  intro i j
  apply fin2_all (motive := fun i => ∀ j, gEq
    (Mtarget (gA cK sK) (gB cK sK)
      (Sval (gC cW) (gD sW)) (Tval (gC cW) (gD sW)) i j)
    (PauliMat cK sK cW sW i j))
  · intro j
    apply fin2_all (motive := fun j => gEq
      (Mtarget (gA cK sK) (gB cK sK)
        (Sval (gC cW) (gD sW)) (Tval (gC cW) (gD sW)) 0 j)
      (PauliMat cK sK cW sW 0 j))
    · simp (config := { decide := true }) only [Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
      exact bt3_gEq_trans (U00_scalar cK sK cW sW) (bt3_gEq_symm (Pauli_entry_00 cK sK cW sW))
    · simp (config := { decide := true }) only [Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
      exact bt3_gEq_trans (U01_scalar cK sK cW sW) (bt3_gEq_symm (Pauli_entry_01 cK sK cW sW))
  · intro j
    apply fin2_all (motive := fun j => gEq
      (Mtarget (gA cK sK) (gB cK sK)
        (Sval (gC cW) (gD sW)) (Tval (gC cW) (gD sW)) 1 j)
      (PauliMat cK sK cW sW 1 j))
    · simp (config := { decide := true }) only [Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
      exact bt3_gEq_trans (U10_scalar cK sK cW sW) (bt3_gEq_symm (Pauli_entry_10 cK sK cW sW))
    · simp (config := { decide := true }) only [Mtarget, Fin.val_zero, Fin.val_one, ite_true, ite_false]
      exact bt3_gEq_trans (U11_scalar cK sK cW sW) (bt3_gEq_symm (Pauli_entry_11 cK sK cW sW))

/-! ### The scalar norm, the CP guards, and the unit-circle norm -/

theorem normEq (cK sK cW sW : RatV3) :
    qEq (qAdd (qMul (a0 cK sK cW sW) (a0 cK sK cW sW))
          (qAdd (qMul (a1 cK sK cW sW) (a1 cK sK cW sW))
                (qMul (a2 cK sK cW sW) (a2 cK sK cW sW))))
        (qMul (qMul (qAdd (qMul cK cK) (qMul sK sK)) (qAdd (qMul cK cK) (qMul sK sK)))
              (qMul (qAdd (qMul cW cW) (qMul sW sW)) (qAdd (qMul cW cW) (qMul sW sW)))) := by
  unfold a0 a1 a2
  exact RingKit.qRing_eq (qenv4 cK sK cW sW)
    (RingKit.RExpr.add
      (RingKit.RExpr.mul
        (RingKit.RExpr.mul
          (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
            (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
          (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 2))
            (RingKit.RExpr.mul (RingKit.RExpr.var 3) (RingKit.RExpr.var 3))))
        (RingKit.RExpr.mul
          (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
            (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
          (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 2))
            (RingKit.RExpr.mul (RingKit.RExpr.var 3) (RingKit.RExpr.var 3)))))
      (RingKit.RExpr.add
        (RingKit.RExpr.mul
          (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
            (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))
              (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
                (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))))))
          (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 2)
            (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))
              (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
                (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))))))
        (RingKit.RExpr.mul
          (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 4)
            (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
              (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3)))))
          (RingKit.RExpr.neg (RingKit.RExpr.mul (RingKit.RExpr.const 4)
            (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
              (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 3))))))))
    (RingKit.RExpr.mul
      (RingKit.RExpr.mul
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
          (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
          (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))))
      (RingKit.RExpr.mul
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 2))
          (RingKit.RExpr.mul (RingKit.RExpr.var 3) (RingKit.RExpr.var 3)))
        (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 2) (RingKit.RExpr.var 2))
          (RingKit.RExpr.mul (RingKit.RExpr.var 3) (RingKit.RExpr.var 3))))) rfl

theorem qEq_mul_zero_right {a b : RatV3} (h : qEq b qZero) : qEq (qMul a b) qZero :=
  qEq_trans (qEq_congr_mul (qEq_refl a) h) (qMul_zero a)

theorem qEq_mul_zero_left {a b : RatV3} (h : qEq a qZero) : qEq (qMul a b) qZero :=
  qEq_trans (qMul_comm a b) (qEq_mul_zero_right h)

theorem qNeg_zero : qEq (qNeg qZero) qZero := by decide

theorem a2_guard_sK (cK sK cW sW : RatV3) (h : qEq sK qZero) :
    qEq (a2 cK sK cW sW) qZero := by
  unfold a2
  have h1 : qEq (qMul cK sK) qZero := qEq_mul_zero_right h
  have h2 : qEq (qMul (qMul cK sK) (qMul cW sW)) qZero := qEq_mul_zero_left h1
  have h3 : qEq (qMul (qOfInt 4) (qMul (qMul cK sK) (qMul cW sW))) qZero :=
    qEq_mul_zero_right h2
  exact qEq_trans (qEq_congr_neg h3) qNeg_zero

theorem a2_guard_sW (cK sK cW sW : RatV3) (h : qEq sW qZero) :
    qEq (a2 cK sK cW sW) qZero := by
  unfold a2
  have h1 : qEq (qMul cW sW) qZero := qEq_mul_zero_right h
  have h2 : qEq (qMul (qMul cK sK) (qMul cW sW)) qZero := qEq_mul_zero_right h1
  have h3 : qEq (qMul (qOfInt 4) (qMul (qMul cK sK) (qMul cW sW))) qZero :=
    qEq_mul_zero_right h2
  exact qEq_trans (qEq_congr_neg h3) qNeg_zero

theorem norm_on_circle (cK sK cW sW : RatV3)
    (hK : qEq (qAdd (qMul cK cK) (qMul sK sK)) qOne)
    (hW : qEq (qAdd (qMul cW cW) (qMul sW sW)) qOne) :
    qEq (qAdd (qMul (a0 cK sK cW sW) (a0 cK sK cW sW))
          (qAdd (qMul (a1 cK sK cW sW) (a1 cK sK cW sW))
                (qMul (a2 cK sK cW sW) (a2 cK sK cW sW)))) qOne := by
  let U := qAdd (qMul cK cK) (qMul sK sK)
  let V := qAdd (qMul cW cW) (qMul sW sW)
  have hK2 : qEq (qMul U U) qOne :=
    qEq_trans (qEq_congr_mul hK hK) (qMul_one qOne)
  have hW2 : qEq (qMul V V) qOne :=
    qEq_trans (qEq_congr_mul hW hW) (qMul_one qOne)
  have hKV : qEq (qMul (qMul U U) (qMul V V)) qOne :=
    qEq_trans (qEq_congr_mul hK2 hW2) (qMul_one qOne)
  exact qEq_trans (normEq cK sK cW sW) hKV

/-! ### The Kerr ergosphere theorem -/

theorem QB12_kerr_ergosphere_pair_holonomy :
    QB12_kerr_ergosphere_pair_holonomy_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cK sK cW sW
    let A := gA cK sK
    let B := gB cK sK
    let C := gC cW
    let D := gD sW
    have hUK : mEq (UK cK sK) (Mdiag A B) := UK_eq_Mdiag cK sK
    have hUKd : mEq (UKdag cK sK) (Mdiag B A) := UKdag_eq_Mdiag cK sK
    have hUW : mEq (UW cW sW) (Msym C D) := UW_eq_Msym cW sW
    have hUW2 : mEq (mMul (UW cW sW) (UW cW sW))
        (m2Mul (UW cW sW) (UW cW sW)) := mMul_eq_m2Mul _ _
    have hRec1 : mEq (Urec cK sK cW sW)
        (m2Mul (mMul (UK cK sK) (mMul (UW cW sW) (UW cW sW))) (UKdag cK sK)) := by
      unfold Urec
      exact mMul_eq_m2Mul _ _
    have hRec2 : mEq
        (m2Mul (mMul (UK cK sK) (mMul (UW cW sW) (UW cW sW))) (UKdag cK sK))
        (m2Mul (m2Mul (UK cK sK) (mMul (UW cW sW) (UW cW sW))) (UKdag cK sK)) :=
      m2Mul_congr (mMul_eq_m2Mul _ _) (mEq_refl _)
    have hRec3 : mEq
        (m2Mul (m2Mul (UK cK sK) (mMul (UW cW sW) (UW cW sW))) (UKdag cK sK))
        (m2Mul (m2Mul (UK cK sK) (m2Mul (UW cW sW) (UW cW sW))) (UKdag cK sK)) :=
      m2Mul_congr (m2Mul_congr (mEq_refl _) hUW2) (mEq_refl _)
    have hIn : mEq (m2Mul (UW cW sW) (UW cW sW))
        (Msym (Sval C D) (Tval C D)) :=
      mEq_trans (m2Mul_congr hUW hUW) (Msym_sq C D)
    have hRec4 : mEq
        (m2Mul (m2Mul (UK cK sK) (m2Mul (UW cW sW) (UW cW sW))) (UKdag cK sK))
        (m2Mul (m2Mul (Mdiag A B) (Msym (Sval C D) (Tval C D))) (Mdiag B A)) :=
      m2Mul_congr (m2Mul_congr hUK hIn) hUKd
    have hRec5 : mEq
        (m2Mul (m2Mul (Mdiag A B) (Msym (Sval C D) (Tval C D))) (Mdiag B A))
        (Mtarget A B (Sval C D) (Tval C D)) :=
      Mdiag_Msym_Mdiag_mEq A B (Sval C D) (Tval C D)
    have hU : mEq (Urec cK sK cW sW)
        (Mtarget A B (Sval C D) (Tval C D)) :=
      mEq_trans hRec1 (mEq_trans hRec2 (mEq_trans hRec3
        (mEq_trans hRec4 hRec5)))
    exact mEq_trans hU (Mtarget_PauliMat cK sK cW sW)
  · intro cK sK cW sW
    exact normEq cK sK cW sW
  · intro cK sK cW sW h
    exact a2_guard_sK cK sK cW sW h
  · intro cK sK cW sW h
    exact a2_guard_sW cK sK cW sW h
  · intro cK sK cW sW hK hW
    exact norm_on_circle cK sK cW sW hK hW

/-! ## Section 3: the TM1 sum rule and the icosahedral pole -/

theorem qEq_of_add_eq {a b c : RatV3} (h : qEq (qAdd a b) c) : qEq a (qSub c b) := by
  have h1 : qEq (qAdd (qAdd a b) (qNeg b)) (qAdd c (qNeg b)) :=
    qEq_congr_add h (qEq_refl (qNeg b))
  have h2 : qEq (qAdd (qAdd a b) (qNeg b)) a :=
    RingKit.qRing_eq (qenv2 a b)
      (RingKit.RExpr.add (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.neg (RingKit.RExpr.var 1)))
      (RingKit.RExpr.var 0) rfl
  exact qEq_trans (qEq_symm h2) h1

theorem qEq_three_third_mul (a : RatV3) : qEq (qMul (qOfInt 3) (qMul qThird a)) a := by
  have h1 : qEq (qMul (qOfInt 3) (qMul qThird a))
      (qMul (qMul (qOfInt 3) qThird) a) :=
    qEq_symm (qMul_assoc (qOfInt 3) qThird a)
  have h0 : qEq (qMul (qOfInt 3) qThird) qOne := by decide
  have h2 : qEq (qMul (qMul (qOfInt 3) qThird) a) (qMul qOne a) :=
    qEq_congr_mul h0 (qEq_refl a)
  have h3 : qEq (qMul qOne a) a := qEq_trans (qMul_comm qOne a) (qMul_one a)
  exact qEq_trans h1 (qEq_trans h2 h3)

theorem qEq_54_54inv_mul (a : RatV3) : qEq (qMul (qOfInt 54) (qMul q1d54 a)) a := by
  have h1 : qEq (qMul (qOfInt 54) (qMul q1d54 a))
      (qMul (qMul (qOfInt 54) q1d54) a) :=
    qEq_symm (qMul_assoc (qOfInt 54) q1d54 a)
  have h0 : qEq (qMul (qOfInt 54) q1d54) qOne := by decide
  have h2 : qEq (qMul (qMul (qOfInt 54) q1d54) a) (qMul qOne a) :=
    qEq_congr_mul h0 (qEq_refl a)
  have h3 : qEq (qMul qOne a) a := qEq_trans (qMul_comm qOne a) (qMul_one a)
  exact qEq_trans h1 (qEq_trans h2 h3)

theorem QB12_tm1_sum_rule_and_icosahedral_pole :
    QB12_tm1_sum_rule_and_icosahedral_pole_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c s cp sp hc hp
    have hdist : qEq (qMul (qOfInt 3) (qAdd (uE2sq c) (uE3sq s cp sp)))
        (qAdd (qMul (qOfInt 3) (uE2sq c)) (qMul (qOfInt 3) (uE3sq s cp sp))) :=
      qMul_distrib (qOfInt 3) (uE2sq c) (uE3sq s cp sp)
    have h1 : qEq (qMul (qOfInt 3) (uE2sq c)) (qMul c c) := by
      unfold uE2sq
      exact qEq_three_third_mul (qMul c c)
    have h2 : qEq (qMul (qOfInt 3) (uE3sq s cp sp))
        (qMul (qMul s s) (qAdd (qMul cp cp) (qMul sp sp))) := by
      unfold uE3sq
      exact qEq_three_third_mul (qMul (qMul s s) (qAdd (qMul cp cp) (qMul sp sp)))
    have hmid : qEq (qMul (qOfInt 3) (qAdd (uE2sq c) (uE3sq s cp sp)))
        (qAdd (qMul c c) (qMul (qMul s s) (qAdd (qMul cp cp) (qMul sp sp)))) :=
      qEq_trans hdist (qEq_congr_add h1 h2)
    have h3 : qEq (qMul (qMul s s) (qAdd (qMul cp cp) (qMul sp sp))) (qMul s s) :=
      qEq_trans (qEq_congr_mul (qEq_refl (qMul s s)) hp) (qMul_one (qMul s s))
    have h4 : qEq
        (qAdd (qMul c c) (qMul (qMul s s) (qAdd (qMul cp cp) (qMul sp sp))))
        (qAdd (qMul c c) (qMul s s)) :=
      qEq_congr_add (qEq_refl (qMul c c)) h3
    exact qEq_trans hmid (qEq_trans h4 hc)
  · intro c13sq s13sq s12sq h1 h2
    have hA : qEq (qMul (qMul (qOfInt 3) c13sq) s12sq)
        (qSub qOne (qMul (qOfInt 3) s13sq)) := qEq_of_add_eq h2
    have hB : qEq (qMul (qMul (qOfInt 3) (qSub qOne s13sq)) s12sq)
        (qMul (qMul (qOfInt 3) c13sq) s12sq) := by
      have h3 : qEq (qMul (qOfInt 3) (qSub qOne s13sq)) (qMul (qOfInt 3) c13sq) :=
        qEq_congr_mul (qEq_refl (qOfInt 3)) (qEq_symm h1)
      exact qEq_congr_mul h3 (qEq_refl s12sq)
    exact qEq_trans hB hA
  · intro c s sp
    exact qEq_54_54inv_mul (qMul (qMul (qMul c c) (qMul s s)) (qMul sp sp))
  · intro c s hc
    have hc2 : qEq (qMul c c) (qSub qOne (qMul s s)) := qEq_of_add_eq hc
    have h1 : qEq (qMul (qMul c c) (qMul s s))
        (qMul (qSub qOne (qMul s s)) (qMul s s)) :=
      qEq_congr_mul hc2 (qEq_refl (qMul s s))
    exact qEq_trans h1 (qMul_comm _ _)
  · intro x
    exact RingKit.qRing_eq (fun _ => x)
      (RingKit.RExpr.sub (RingKit.RExpr.mul
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.const 12) (RingKit.RExpr.var 0))
          (RingKit.RExpr.const 2))
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.const 12) (RingKit.RExpr.var 0))
          (RingKit.RExpr.const 2))) (RingKit.RExpr.const 3))
      (RingKit.RExpr.add (RingKit.RExpr.sub
        (RingKit.RExpr.mul (RingKit.RExpr.const 144) (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0)))
        (RingKit.RExpr.mul (RingKit.RExpr.const 48) (RingKit.RExpr.var 0))) (RingKit.RExpr.const 1)) rfl
  · decide
  · decide

end QB12

end Qubiticks
