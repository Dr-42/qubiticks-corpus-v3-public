import Qubiticks.Era2.Strata5_Atomic.AT1_BivectorDirac_Part1

/-!
Era 2 • Strata 5 (Atomic) — AT.1 bivector Dirac anatomy, Part 2.

The exact symbolic Weitzenbock identity on the 8x8 tensor product: the
Kronecker product laws, double-sum rearrangement, the Clifford coefficient
identities, the commutator and two-channel forms, and the chiral commutator.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Qubiticks

namespace AT1

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.RingKit

/-! ## Matrix sums and double sums -/

def double4 {n : Nat} (f : Fin 4 -> Fin 4 -> GMat n) : GMat n :=
  msum4 (fun mu => msum4 (fun nu => f mu nu))

theorem at1_msum4_congr {n : Nat} {f g : Fin 4 -> GMat n}
    (h : forall i, mEq (f i) (g i)) : mEq (msum4 f) (msum4 g) := by
  unfold msum4
  exact at1_mAdd_congr (h 0) (at1_mAdd_congr (h 1) (at1_mAdd_congr (h 2) (h 3)))

def at1_radd (a b : RExpr) : RExpr := RExpr.add a b

def at1_rex4 (f : Fin 4 -> RExpr) : RExpr :=
  at1_radd (f 0) (at1_radd (f 1) (at1_radd (f 2) (f 3)))

def at1_rex16 (F : Fin 4 -> Fin 4 -> RExpr) : RExpr :=
  at1_rex4 (fun mu => at1_rex4 (fun nu => F mu nu))

def at1_eAddL : RExpr :=
  at1_rex4 (fun k => at1_radd (at1_rv k.val) (at1_rv (4 + k.val)))

def at1_eAddR : RExpr :=
  at1_radd (at1_rex4 (fun k => at1_rv k.val))
    (at1_rex4 (fun k => at1_rv (4 + k.val)))

def at1_eSwapL : RExpr :=
  at1_rex16 (fun mu nu => at1_rv (4 * mu.val + nu.val))

def at1_eSwapR : RExpr :=
  at1_rex16 (fun mu nu => at1_rv (4 * nu.val + mu.val))

def at1_eDiagL : RExpr :=
  at1_rex4 (fun a => at1_rv (4 * a.val + a.val))

def at1_eDiagR : RExpr :=
  at1_rex16 (fun a b =>
    if a = b then at1_rv (4 * a.val + b.val) else RExpr.const 0)

theorem at1_normR_swap : normR at1_eSwapL = normR at1_eSwapR := by decide

theorem at1_normR_diag : normR at1_eDiagL = normR at1_eDiagR := by decide

theorem at1_msum4_add {n : Nat} (f g : Fin 4 -> GMat n) :
    mEq (msum4 (fun k => mAdd (f k) (g k)))
      (mAdd (msum4 f) (msum4 g)) := by
  intro i j
  have h := gRing_eq (fun k =>
      if h0 : k < 4 then f ⟨k, h0⟩ i j
      else if h1 : k < 8 then g ⟨k - 4, by omega⟩ i j
      else gZero) at1_eAddL at1_eAddR (by decide)
  change gEq
    (evalR gaussRing (fun k =>
      if h0 : k < 4 then f ⟨k, h0⟩ i j
      else if h1 : k < 8 then g ⟨k - 4, by omega⟩ i j
      else gZero) at1_eAddL)
    (evalR gaussRing (fun k =>
      if h0 : k < 4 then f ⟨k, h0⟩ i j
      else if h1 : k < 8 then g ⟨k - 4, by omega⟩ i j
      else gZero) at1_eAddR)
  exact h

def at1_env16 {n : Nat} (h : Fin 4 -> Fin 4 -> GMat n) (i j : Fin n) :
    Nat -> GaussianRat :=
  fun k =>
    if hk : k < 16 then
      h ⟨k / 4, by omega⟩ ⟨k % 4, Nat.mod_lt _ (by decide)⟩ i j
    else gZero

theorem at1_double4_congr {n : Nat} {f g : Fin 4 -> Fin 4 -> GMat n}
    (h : forall mu nu, mEq (f mu nu) (g mu nu)) :
    mEq (double4 f) (double4 g) :=
  at1_msum4_congr (fun mu => at1_msum4_congr (fun nu => h mu nu))

theorem at1_double4_add {n : Nat} (f g : Fin 4 -> Fin 4 -> GMat n) :
    mEq (double4 (fun mu nu => mAdd (f mu nu) (g mu nu)))
      (mAdd (double4 f) (double4 g)) := by
  unfold double4
  have h1 := at1_msum4_congr (fun mu =>
    at1_msum4_add (fun nu => f mu nu) (fun nu => g mu nu))
  refine at1_mEq_trans h1 ?_
  exact at1_msum4_add (fun mu => msum4 (fun nu => f mu nu))
    (fun mu => msum4 (fun nu => g mu nu))

theorem at1_double4_swap {n : Nat} (f : Fin 4 -> Fin 4 -> GMat n) :
    mEq (double4 f) (double4 (fun mu nu => f nu mu)) := by
  intro i j
  have h := gRing_eq (at1_env16 f i j) at1_eSwapL at1_eSwapR at1_normR_swap
  change gEq
    (evalR gaussRing (at1_env16 f i j) at1_eSwapL)
    (evalR gaussRing (at1_env16 f i j) at1_eSwapR)
  exact h

theorem at1_msum4_diag {n : Nat} (h : Fin 4 -> Fin 4 -> GMat n) :
    mEq (msum4 (fun a => h a a))
      (msum4 (fun a => msum4 (fun b =>
        if a = b then h a b else mZero n))) := by
  intro i j
  have g := gRing_eq (at1_env16 h i j) at1_eDiagL at1_eDiagR at1_normR_diag
  change gEq
    (evalR gaussRing (at1_env16 h i j) at1_eDiagL)
    (evalR gaussRing (at1_env16 h i j) at1_eDiagR)
  exact g

/-! ## Further Kronecker and scaling linearity -/

theorem at1_kron42_zero_l (B : Mat2) :
    mEq (kron42 (mZero 4) B) (mZero 8) :=
  fun i j => bt3_gMul_zero_l (B (kj42 i) (kj42 j))

theorem at1_kron42_zero_r (A : Mat4) :
    mEq (kron42 A (mZero 2)) (mZero 8) :=
  fun i j => bt3_gMul_zero_r (A (ki42 i) (ki42 j))

theorem at1_kron42_neg_l (A : Mat4) (B : Mat2) :
    mEq (kron42 (mNeg A) B) (mNeg (kron42 A B)) :=
  fun i j => bt3_gMul_neg_l (A (ki42 i) (ki42 j)) (B (kj42 i) (kj42 j))

theorem at1_kron42_neg_r (A : Mat4) (B : Mat2) :
    mEq (kron42 A (mNeg B)) (mNeg (kron42 A B)) :=
  fun i j => bt3_gMul_neg_r (A (ki42 i) (ki42 j)) (B (kj42 i) (kj42 j))

theorem at1_mNeg_neg {n : Nat} (A : GMat n) :
    mEq (mNeg (mNeg A)) A :=
  fun i j => bt3_gNeg_neg_l (A i j)

theorem at1_mScale_kron42_l (c : GaussianRat) (A : Mat4) (B : Mat2) :
    mEq (mScale c (kron42 A B)) (kron42 (mScale c A) B) :=
  fun i j => bt3_gEq_symm
    (bt3_gMul_assoc_l c (A (ki42 i) (ki42 j)) (B (kj42 i) (kj42 j)))

theorem at1_mScale_msum4 {n : Nat} (c : GaussianRat) (f : Fin 4 -> GMat n) :
    mEq (mScale c (msum4 f)) (msum4 (fun k => mScale c (f k))) := by
  unfold msum4
  have h1 := at1_mScale_add c (f 0) (mAdd (f 1) (mAdd (f 2) (f 3)))
  have h2 := at1_mScale_add c (f 1) (mAdd (f 2) (f 3))
  have h3 := at1_mScale_add c (f 2) (f 3)
  refine at1_mEq_trans h1 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h2 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) h3

theorem at1_mScale_double4 {n : Nat} (c : GaussianRat)
    (f : Fin 4 -> Fin 4 -> GMat n) :
    mEq (mScale c (double4 f))
      (double4 (fun mu nu => mScale c (f mu nu))) := by
  unfold double4
  refine at1_mEq_trans (at1_mScale_msum4 c (fun mu => msum4 (fun nu => f mu nu))) ?_
  refine at1_msum4_congr (fun mu => ?_)
  exact at1_mScale_msum4 c (fun nu => f mu nu)

theorem at1_kron42_msum4_l (f : Fin 4 -> Mat4) (B : Mat2) :
    mEq (kron42 (msum4 f) B) (msum4 (fun k => kron42 (f k) B)) := by
  unfold msum4
  have h1 := at1_kron42_add_l (f 0) (mAdd (f 1) (mAdd (f 2) (f 3))) B
  have h2 := at1_kron42_add_l (f 1) (mAdd (f 2) (f 3)) B
  have h3 := at1_kron42_add_l (f 2) (f 3) B
  refine at1_mEq_trans h1 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h2 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) h3

theorem at1_kron42_msum4_r (A : Mat4) (f : Fin 4 -> Mat2) :
    mEq (kron42 A (msum4 f)) (msum4 (fun k => kron42 A (f k))) := by
  unfold msum4
  have h1 := at1_kron42_add_r A (f 0) (mAdd (f 1) (mAdd (f 2) (f 3)))
  have h2 := at1_kron42_add_r A (f 1) (mAdd (f 2) (f 3))
  have h3 := at1_kron42_add_r A (f 2) (f 3)
  refine at1_mEq_trans h1 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h2 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) h3

theorem at1_mMul_msum4_l {n : Nat} (f : Fin 4 -> GMat n) (X : GMat n) :
    mEq (mMul (msum4 f) X) (msum4 (fun k => mMul (f k) X)) := by
  unfold msum4
  have h1 := at1_mMul_add_l (f 0) (mAdd (f 1) (mAdd (f 2) (f 3))) X
  have h2 := at1_mMul_add_l (f 1) (mAdd (f 2) (f 3)) X
  have h3 := at1_mMul_add_l (f 2) (f 3) X
  refine at1_mEq_trans h1 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h2 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) h3

theorem at1_mMul_msum4_r {n : Nat} (X : GMat n) (f : Fin 4 -> GMat n) :
    mEq (mMul X (msum4 f)) (msum4 (fun k => mMul X (f k))) := by
  unfold msum4
  have h1 := at1_mMul_add_r X (f 0) (mAdd (f 1) (mAdd (f 2) (f 3)))
  have h2 := at1_mMul_add_r X (f 1) (mAdd (f 2) (f 3))
  have h3 := at1_mMul_add_r X (f 2) (f 3)
  refine at1_mEq_trans h1 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h2 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) h3

/-! ## The Clifford coefficient identity and the scalar double -/

def deltaI (a b : Fin 4) : Mat4 :=
  if a = b then I4 else mZero 4

def C0 (a b : Fin 4) : Mat4 :=
  mAdd (deltaI a b) (mScale (gNeg gI) (sigmaBiv a b))

theorem at1_gamma_gamma :
    forall a b : Fin 4, mEq (mMul (gammaDir a) (gammaDir b)) (C0 a b) := by
  unfold gammaDir C0 deltaI sigmaBiv mComm mSub mScale gammaDir
  decide

theorem at1_sigma_antisymm :
    forall mu nu : Fin 4, mEq (sigmaBiv nu mu) (mNeg (sigmaBiv mu nu)) := by
  unfold sigmaBiv mComm mSub mScale gammaDir
  decide

theorem at1_kron42_delta (a b : Fin 4) (X : Mat2) :
    mEq (kron42 (deltaI a b) X)
      (if a = b then kron42 I4 X else mZero 8) := by
  unfold deltaI
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h]
    exact at1_mEq_refl _
  · rw [ite_eq_right h, ite_eq_right h]
    exact at1_kron42_zero_l X

theorem at1_neg_i_half_double (x : GaussianRat) :
    gEq (gAdd (gMul (gNeg (gMul gI gHalf)) x)
              (gMul (gNeg (gMul gI gHalf)) x))
        (gMul (gNeg gI) x) := by
  have h1 := bt3_gAdd_self (gMul (gNeg (gMul gI gHalf)) x)
  have hcoef : gEq (gMul (gOfRat qTwo) (gNeg (gMul gI gHalf))) (gNeg gI) := by
    decide
  have h2 : gEq (gMul (gOfRat qTwo) (gMul (gNeg (gMul gI gHalf)) x))
      (gMul (gNeg gI) x) := by
    refine bt3_gEq_trans (bt3_gEq_symm
      (bt3_gMul_assoc_l (gOfRat qTwo) (gNeg (gMul gI gHalf)) x)) ?_
    exact bt3_gMul_congr hcoef (bt3_gEq_refl x)
  exact bt3_gEq_trans h1 h2


/-! ## The Weitzenbock commutator form -/

theorem at1_mNeg_congr {n : Nat} {A B : GMat n} (h : mEq A B) :
    mEq (mNeg A) (mNeg B) :=
  fun i j => bt3_gNeg_congr (h i j)

theorem at1_neg_kron_sigma_swap (mu nu : Fin 4) (X : Mat2) :
    mEq (mNeg (kron42 (sigmaBiv nu mu) X)) (kron42 (sigmaBiv mu nu) X) := by
  have h1 := at1_kron42_congr_l X (at1_sigma_antisymm mu nu)
  have h2 := at1_kron42_neg_l (sigmaBiv mu nu) X
  have h3 : mEq (kron42 (sigmaBiv nu mu) X)
      (mNeg (kron42 (sigmaBiv mu nu) X)) := at1_mEq_trans h1 h2
  exact at1_mEq_trans (at1_mNeg_congr h3)
    (at1_mNeg_neg (kron42 (sigmaBiv mu nu) X))

def Pterm (T : Fin 4 -> Mat2) (a b : Fin 4) : GMat 8 :=
  kron42 (sigmaBiv a b) (mMul (T a) (T b))

def Qterm (T : Fin 4 -> Mat2) (a b : Fin 4) : GMat 8 :=
  mNeg (kron42 (sigmaBiv a b) (mMul (T b) (T a)))

def commTerm (T : Fin 4 -> Mat2) (a b : Fin 4) : GMat 8 :=
  kron42 (sigmaBiv a b) (mComm (T a) (T b))

theorem at1_commTerm_eq (T : Fin 4 -> Mat2) (a b : Fin 4) :
    mEq (commTerm T a b) (mAdd (Pterm T a b) (Qterm T a b)) := by
  unfold commTerm Pterm Qterm mComm mSub gSub
  refine at1_mEq_trans
    (at1_kron42_add_r (sigmaBiv a b) (mMul (T a) (T b))
      (mNeg (mMul (T b) (T a)))) ?_
  exact at1_mAdd_congr (at1_mEq_refl _)
    (at1_kron42_neg_r (sigmaBiv a b) (mMul (T b) (T a)))

theorem at1_Dirac42_sq (T : Fin 4 -> Mat2) :
    mEq (mMul (Dirac42 T) (Dirac42 T))
      (double4 (fun a b =>
        kron42 (mMul (gammaDir a) (gammaDir b)) (mMul (T a) (T b)))) := by
  unfold Dirac42
  let f : Fin 4 -> GMat 8 := fun a => kron42 (gammaDir a) (T a)
  have h1 : mEq (mMul (msum4 f) (msum4 f))
      (msum4 (fun a => mMul (f a) (msum4 f))) :=
    at1_mMul_msum4_l f (msum4 f)
  have h2 : mEq (msum4 (fun a => mMul (f a) (msum4 f)))
      (double4 (fun a b => mMul (f a) (f b))) :=
    at1_msum4_congr (fun a => at1_mMul_msum4_r (f a) f)
  have h3 : mEq (double4 (fun a b => mMul (f a) (f b)))
      (double4 (fun a b =>
        kron42 (mMul (gammaDir a) (gammaDir b)) (mMul (T a) (T b)))) :=
    at1_double4_congr (fun a b => at1_kron42_mul (gammaDir a) (gammaDir b) (T a) (T b))
  exact at1_mEq_trans h1 (at1_mEq_trans h2 h3)

theorem at1_weitzComm_double4 (T : Fin 4 -> Mat2) :
    mEq (weitzComm T)
      (double4 (fun a b => kron42 (C0 a b) (mMul (T a) (T b)))) := by
  let P : GMat 8 := double4 (fun a b => Pterm T a b)
  let dpart : Fin 4 -> Fin 4 -> GMat 8 := fun a b =>
    kron42 (deltaI a b) (mMul (T a) (T b))
  let opart : Fin 4 -> Fin 4 -> GMat 8 := fun a b =>
    kron42 (mScale (gNeg gI) (sigmaBiv a b)) (mMul (T a) (T b))
  let c : GaussianRat := gNeg (gMul gI gHalf)
  have hdiag : mEq (kron42 I4 (sumT2 T)) (double4 dpart) := by
    have h1 : mEq (kron42 I4 (sumT2 T))
        (msum4 (fun a => kron42 I4 (mMul (T a) (T a)))) :=
      at1_kron42_msum4_r I4 (fun a => mMul (T a) (T a))
    have h2 : mEq (msum4 (fun a => kron42 I4 (mMul (T a) (T a))))
        (msum4 (fun a => msum4 (fun b =>
          if a = b then kron42 I4 (mMul (T a) (T b)) else mZero 8))) :=
      at1_msum4_diag (fun a b => kron42 I4 (mMul (T a) (T b)))
    have h3 : mEq
        (msum4 (fun a => msum4 (fun b =>
          if a = b then kron42 I4 (mMul (T a) (T b)) else mZero 8)))
        (double4 dpart) := by
      refine at1_double4_congr (fun a b => ?_)
      exact at1_mEq_symm (at1_kron42_delta a b (mMul (T a) (T b)))
    exact at1_mEq_trans h1 (at1_mEq_trans h2 h3)
  have hcomm : mEq
      (mScale c (double4 (fun a b => commTerm T a b)))
      (double4 opart) := by
    have hP : mEq (double4 (fun a b => commTerm T a b)) (mAdd P P) := by
      have h1 := at1_double4_congr (fun a b => at1_commTerm_eq T a b)
      have h2 := at1_double4_add (fun a b => Pterm T a b)
        (fun a b => Qterm T a b)
      have hQ : mEq (double4 (fun a b => Qterm T a b)) P := by
        have hsw := at1_double4_swap (fun a b => Qterm T a b)
        refine at1_mEq_trans hsw ?_
        change mEq (double4 (fun a b => Qterm T b a))
          (double4 (fun a b => Pterm T a b))
        refine at1_double4_congr (fun a b => ?_)
        exact at1_neg_kron_sigma_swap a b (mMul (T a) (T b))
      exact at1_mEq_trans h1 (at1_mEq_trans h2
        (at1_mAdd_congr (at1_mEq_refl P) hQ))
    have hs1 := at1_mScale_congr (bt3_gEq_refl c) hP
    have hs2 := at1_mScale_add c P P
    have hs3 : mEq (mAdd (mScale c P) (mScale c P)) (mScale (gNeg gI) P) :=
      fun i j => at1_neg_i_half_double (P i j)
    have hs4 : mEq (mScale (gNeg gI) P) (double4 opart) := by
      have hp : mEq (mScale (gNeg gI) P)
          (double4 (fun a b => mScale (gNeg gI) (Pterm T a b))) :=
        at1_mScale_double4 (gNeg gI) (fun a b => Pterm T a b)
      refine at1_mEq_trans hp ?_
      refine at1_double4_congr (fun a b => ?_)
      exact at1_mScale_kron42_l (gNeg gI) (sigmaBiv a b) (mMul (T a) (T b))
    exact at1_mEq_trans hs1 (at1_mEq_trans hs2 (at1_mEq_trans hs3 hs4))
  have hW : mEq (weitzComm T) (mAdd (double4 dpart) (double4 opart)) := by
    unfold weitzComm
    exact at1_mAdd_congr hdiag hcomm
  have hC : mEq
      (double4 (fun a b => kron42 (C0 a b) (mMul (T a) (T b))))
      (mAdd (double4 dpart) (double4 opart)) := by
    have hC0 : mEq
        (double4 (fun a b => kron42 (C0 a b) (mMul (T a) (T b))))
        (double4 (fun a b => mAdd (dpart a b) (opart a b))) := by
      refine at1_double4_congr (fun a b => ?_)
      unfold C0
      exact at1_kron42_add_l (deltaI a b)
        (mScale (gNeg gI) (sigmaBiv a b)) (mMul (T a) (T b))
    exact at1_mEq_trans hC0 (at1_double4_add dpart opart)
  exact at1_mEq_trans hW (at1_mEq_symm hC)

theorem T_AT1_weitzenbock_comm : T_AT1_weitzenbock_comm_stmt := by
  unfold T_AT1_weitzenbock_comm_stmt
  intro T
  have hcoef : mEq
      (double4 (fun a b =>
        kron42 (mMul (gammaDir a) (gammaDir b)) (mMul (T a) (T b))))
      (double4 (fun a b => kron42 (C0 a b) (mMul (T a) (T b)))) :=
    at1_double4_congr (fun a b =>
      at1_kron42_congr_l (mMul (T a) (T b)) (at1_gamma_gamma a b))
  exact at1_mEq_trans (at1_Dirac42_sq T)
    (at1_mEq_trans hcoef (at1_mEq_symm (at1_weitzComm_double4 T)))


/-! ## Symmetric double sums and the two-channel form -/

def pairL (k : Fin 6) : Fin 4 :=
  if k.val = 0 then 0 else if k.val = 1 then 0 else if k.val = 2 then 1
  else if k.val = 3 then 0 else if k.val = 4 then 1 else 2

def pairR (k : Fin 6) : Fin 4 :=
  if k.val = 0 then 1 else if k.val = 1 then 2 else if k.val = 2 then 2
  else if k.val = 3 then 3 else if k.val = 4 then 3 else 3

def pairIndex (a b : Fin 4) : Fin 6 :=
  if a.val = 0 ∧ b.val = 1 then 0
  else if a.val = 0 ∧ b.val = 2 then 1
  else if a.val = 1 ∧ b.val = 2 then 2
  else if a.val = 0 ∧ b.val = 3 then 3
  else if a.val = 1 ∧ b.val = 3 then 4
  else 5

def upperSum6 {n : Nat} (u : Fin 6 -> GMat n) : GMat n :=
  mAdd (u 0) (mAdd (u 1) (mAdd (u 2) (mAdd (u 3) (mAdd (u 4) (u 5)))))

def K6 {n : Nat} (u : Fin 6 -> GMat n) : Fin 4 -> Fin 4 -> GMat n :=
  fun a b =>
    if a.val < b.val then u (pairIndex a b)
    else if a = b then mZero n
    else u (pairIndex b a)

theorem at1_sym_completion {n : Nat} (K : Fin 4 -> Fin 4 -> GMat n)
    (hdiag : forall a, mEq (K a a) (mZero n))
    (hsym : forall a b, mEq (K a b) (K b a)) :
    forall a b, mEq (K a b) (K6 (fun k => K (pairL k) (pairR k)) a b) := by
  refine at1_fin4_elim (P := fun a => forall b,
    mEq (K a b) (K6 (fun k => K (pairL k) (pairR k)) a b)) ?_ ?_ ?_ ?_
  · intro b
    revert b
    refine at1_fin4_elim (P := fun b =>
      mEq (K 0 b) (K6 (fun k => K (pairL k) (pairR k)) 0 b)) ?_ ?_ ?_ ?_
    all_goals
      dsimp only [K6, pairL, pairR, pairIndex]
      first | exact at1_mEq_refl _ | exact hdiag _ | exact hsym _ _
  · intro b
    revert b
    refine at1_fin4_elim (P := fun b =>
      mEq (K 1 b) (K6 (fun k => K (pairL k) (pairR k)) 1 b)) ?_ ?_ ?_ ?_
    all_goals
      dsimp only [K6, pairL, pairR, pairIndex]
      first | exact at1_mEq_refl _ | exact hdiag _ | exact hsym _ _
  · intro b
    revert b
    refine at1_fin4_elim (P := fun b =>
      mEq (K 2 b) (K6 (fun k => K (pairL k) (pairR k)) 2 b)) ?_ ?_ ?_ ?_
    all_goals
      dsimp only [K6, pairL, pairR, pairIndex]
      first | exact at1_mEq_refl _ | exact hdiag _ | exact hsym _ _
  · intro b
    revert b
    refine at1_fin4_elim (P := fun b =>
      mEq (K 3 b) (K6 (fun k => K (pairL k) (pairR k)) 3 b)) ?_ ?_ ?_ ?_
    all_goals
      dsimp only [K6, pairL, pairR, pairIndex]
      first | exact at1_mEq_refl _ | exact hdiag _ | exact hsym _ _

def at1_k6Var (a b : Fin 4) : RExpr :=
  if a.val < b.val then at1_rv (pairIndex a b).val
  else if a = b then RExpr.const 0
  else at1_rv (pairIndex b a).val

def at1_rex6 (f : Fin 6 -> RExpr) : RExpr :=
  RExpr.add (f 0) (RExpr.add (f 1) (RExpr.add (f 2)
    (RExpr.add (f 3) (RExpr.add (f 4) (f 5)))))

def at1_eK6L : RExpr := at1_rex16 at1_k6Var

def at1_eK6R : RExpr :=
  RExpr.mul (RExpr.const 2) (at1_rex6 (fun k => at1_rv k.val))

theorem at1_normR_K6 : normR at1_eK6L = normR at1_eK6R := by decide

def at1_env6 {n : Nat} (u : Fin 6 -> GMat n) (i j : Fin n) :
    Nat -> GaussianRat :=
  fun k => if hk : k < 6 then u ⟨k, hk⟩ i j else gZero

theorem at1_double4_K6 {n : Nat} (u : Fin 6 -> GMat n) :
    mEq (double4 (K6 u)) (mScale (gOfRat qTwo) (upperSum6 u)) := by
  intro i j
  have h := gRing_eq (at1_env6 u i j) at1_eK6L at1_eK6R at1_normR_K6
  change gEq
    (evalR gaussRing (at1_env6 u i j) at1_eK6L)
    (evalR gaussRing (at1_env6 u i j) at1_eK6R)
  exact h

theorem at1_double4_sym {n : Nat} (K : Fin 4 -> Fin 4 -> GMat n)
    (hdiag : forall a, mEq (K a a) (mZero n))
    (hsym : forall a b, mEq (K a b) (K b a)) :
    mEq (double4 K)
      (mScale (gOfRat qTwo)
        (upperSum6 (fun k => K (pairL k) (pairR k)))) := by
  have h1 := at1_double4_congr (fun a b =>
    at1_sym_completion K hdiag hsym a b)
  exact at1_mEq_trans h1
    (at1_double4_K6 (fun k => K (pairL k) (pairR k)))

theorem at1_mScale_neg_left (c : GaussianRat) {n : Nat} (A : GMat n) :
    mEq (mScale (gNeg c) A) (mNeg (mScale c A)) :=
  fun i j => bt3_gMul_neg_l c (A i j)

theorem at1_mComm_antisymm {n : Nat} (A B : GMat n) :
    mEq (mComm B A) (mNeg (mComm A B)) := by
  intro i j
  change gEq (gSub (mMul B A i j) (mMul A B i j))
    (gNeg (gSub (mMul A B i j) (mMul B A i j)))
  refine gRing_eq (fun k => if k = 0 then mMul B A i j else mMul A B i j)
    (RExpr.sub (RExpr.var 0) (RExpr.var 1))
    (RExpr.neg (RExpr.sub (RExpr.var 1) (RExpr.var 0))) rfl

theorem at1_kron42_neg_both (A : Mat4) (B : Mat2) :
    mEq (kron42 (mNeg A) (mNeg B)) (kron42 A B) := by
  have h1 := at1_kron42_neg_l A (mNeg B)
  have h2 := at1_kron42_neg_r A B
  exact at1_mEq_trans h1
    (at1_mEq_trans (at1_mNeg_congr h2) (at1_mNeg_neg (kron42 A B)))

theorem at1_sigma_diag : forall a : Fin 4, mEq (sigmaBiv a a) (mZero 4) := by
  unfold sigmaBiv mComm mSub mScale gammaDir
  decide

theorem at1_commTerm_diag (T : Fin 4 -> Mat2) (a : Fin 4) :
    mEq (commTerm T a a) (mZero 8) := by
  unfold commTerm
  exact at1_mEq_trans
    (at1_kron42_congr_l (mComm (T a) (T a)) (at1_sigma_diag a))
    (at1_kron42_zero_l (mComm (T a) (T a)))

theorem at1_commTerm_sym (T : Fin 4 -> Mat2) (a b : Fin 4) :
    mEq (commTerm T a b) (commTerm T b a) := by
  unfold commTerm
  have hσ : mEq (sigmaBiv b a) (mNeg (sigmaBiv a b)) :=
    at1_sigma_antisymm a b
  have hC : mEq (mComm (T b) (T a)) (mNeg (mComm (T a) (T b))) :=
    at1_mComm_antisymm (T a) (T b)
  have hk1 : mEq (kron42 (sigmaBiv b a) (mComm (T b) (T a)))
      (kron42 (mNeg (sigmaBiv a b)) (mNeg (mComm (T a) (T b)))) :=
    at1_mEq_trans (at1_kron42_congr_l (mComm (T b) (T a)) hσ)
      (at1_kron42_congr_r (mNeg (sigmaBiv a b)) hC)
  have hk2 : mEq (kron42 (sigmaBiv b a) (mComm (T b) (T a)))
      (kron42 (sigmaBiv a b) (mComm (T a) (T b))) :=
    at1_mEq_trans hk1
      (at1_kron42_neg_both (sigmaBiv a b) (mComm (T a) (T b)))
  exact at1_mEq_symm hk2

theorem at1_commSum_upper (T : Fin 4 -> Mat2) :
    mEq (double4 (fun a b => commTerm T a b))
      (mScale (gOfRat qTwo)
        (upperSum6 (fun k => commTerm T (pairL k) (pairR k)))) :=
  at1_double4_sym (fun a b => commTerm T a b) (at1_commTerm_diag T)
    (at1_commTerm_sym T)

/-! ## The two-channel form of the Weitzenbock identity -/

theorem at1_mScale_neg_i_half_two {n : Nat} (U : GMat n) :
    mEq (mScale (gNeg (gMul gI gHalf)) (mScale (gOfRat qTwo) U))
      (mScale (gNeg gI) U) := by
  have hUU : mEq (mAdd U U) (mScale (gOfRat qTwo) U) :=
    fun i j => bt3_gAdd_self (U i j)
  have h1 : mEq (mScale (gNeg (gMul gI gHalf)) (mScale (gOfRat qTwo) U))
      (mScale (gNeg (gMul gI gHalf)) (mAdd U U)) :=
    at1_mScale_congr (bt3_gEq_refl _) (at1_mEq_symm hUU)
  have h2 : mEq (mScale (gNeg (gMul gI gHalf)) (mAdd U U))
      (mAdd (mScale (gNeg (gMul gI gHalf)) U)
        (mScale (gNeg (gMul gI gHalf)) U)) :=
    at1_mScale_add _ U U
  have h3 : mEq (mAdd (mScale (gNeg (gMul gI gHalf)) U)
        (mScale (gNeg (gMul gI gHalf)) U)) (mScale (gNeg gI) U) :=
    fun i j => at1_neg_i_half_double (U i j)
  exact at1_mEq_trans h1 (at1_mEq_trans h2 h3)

theorem at1_scale_kron42_eq (c d : GaussianRat) (A A' : Mat4) (B : Mat2)
    (h : mEq (mScale c A) (mScale d A')) :
    mEq (mScale c (kron42 A B)) (mScale d (kron42 A' B)) := by
  refine at1_mEq_trans (at1_mScale_kron42_l c A B) ?_
  refine at1_mEq_trans (at1_kron42_congr_l B h) ?_
  exact at1_mEq_symm (at1_mScale_kron42_l d A' B)

theorem at1_coeff_B0 : mEq (mScale (gNeg gI) (sigmaBiv 1 2))
    (mScale (gMul (gOfRat qTwo) gI) (W_ext 0)) := by
  unfold sigmaBiv mComm mSub mScale gammaDir W_ext
  decide

theorem at1_coeff_B1 : mEq (mScale gI (sigmaBiv 0 2))
    (mScale (gMul (gOfRat qTwo) gI) (W_ext 1)) := by
  unfold sigmaBiv mComm mSub mScale gammaDir W_ext
  decide

theorem at1_coeff_B2 : mEq (mScale (gNeg gI) (sigmaBiv 0 1))
    (mScale (gMul (gOfRat qTwo) gI) (W_ext 2)) := by
  unfold sigmaBiv mComm mSub mScale gammaDir W_ext
  decide

theorem at1_sp4_0 : sp4 0 = (0 : Fin 4) := by decide
theorem at1_sp4_1 : sp4 1 = (1 : Fin 4) := by decide
theorem at1_sp4_2 : sp4 2 = (2 : Fin 4) := by decide

theorem at1_sigma_mixed_0 : mEq (sigmaBiv 0 3) (sigmaKappa 0) := by
  have h := T_AT1_bivector_mixed 0
  rw [at1_sp4_0] at h
  exact h

theorem at1_sigma_mixed_1 : mEq (sigmaBiv 1 3) (sigmaKappa 1) := by
  have h := T_AT1_bivector_mixed 1
  rw [at1_sp4_1] at h
  exact h

theorem at1_sigma_mixed_2 : mEq (sigmaBiv 2 3) (sigmaKappa 2) := by
  have h := T_AT1_bivector_mixed 2
  rw [at1_sp4_2] at h
  exact h

theorem at1_term_B0 (T : Fin 4 -> Mat2) :
    mEq (mScale (gNeg gI) (kron42 (sigmaBiv 1 2) (Bop T 0)))
      (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 0) (Bop T 0))) :=
  at1_scale_kron42_eq (gNeg gI) (gMul (gOfRat qTwo) gI)
    (sigmaBiv 1 2) (W_ext 0) (Bop T 0) at1_coeff_B0

theorem at1_term_B1 (T : Fin 4 -> Mat2) :
    mEq (mScale (gNeg gI) (kron42 (sigmaBiv 0 2) (mNeg (Bop T 1))))
      (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 1) (Bop T 1))) := by
  have hneg := at1_kron42_neg_r (sigmaBiv 0 2) (Bop T 1)
  have h1 : mEq (mScale (gNeg gI) (kron42 (sigmaBiv 0 2) (mNeg (Bop T 1))))
      (mScale (gNeg gI) (mNeg (kron42 (sigmaBiv 0 2) (Bop T 1)))) :=
    at1_mScale_congr (bt3_gEq_refl _) hneg
  have h2 : mEq
      (mScale (gNeg gI) (mNeg (kron42 (sigmaBiv 0 2) (Bop T 1))))
      (mScale gI (kron42 (sigmaBiv 0 2) (Bop T 1))) :=
    at1_mScale_neg_neg gI (kron42 (sigmaBiv 0 2) (Bop T 1))
  have h3 := at1_scale_kron42_eq gI (gMul (gOfRat qTwo) gI)
    (sigmaBiv 0 2) (W_ext 1) (Bop T 1) at1_coeff_B1
  exact at1_mEq_trans h1 (at1_mEq_trans h2 h3)

theorem at1_term_B2 (T : Fin 4 -> Mat2) :
    mEq (mScale (gNeg gI) (kron42 (sigmaBiv 0 1) (Bop T 2)))
      (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 2) (Bop T 2))) :=
  at1_scale_kron42_eq (gNeg gI) (gMul (gOfRat qTwo) gI)
    (sigmaBiv 0 1) (W_ext 2) (Bop T 2) at1_coeff_B2

theorem at1_term_eq0 (T : Fin 4 -> Mat2) :
    mEq (commTerm T 0 1) (kron42 (sigmaBiv 0 1) (Bop T 2)) := by
  unfold commTerm Bop
  exact at1_mEq_refl _

theorem at1_term_eq1 (T : Fin 4 -> Mat2) :
    mEq (commTerm T 0 2) (kron42 (sigmaBiv 0 2) (mNeg (Bop T 1))) := by
  unfold commTerm
  refine at1_kron42_congr_r (sigmaBiv 0 2) ?_
  unfold Bop
  exact at1_mEq_symm (at1_mNeg_neg (mComm (T 0) (T 2)))

theorem at1_term_eq2 (T : Fin 4 -> Mat2) :
    mEq (commTerm T 1 2) (kron42 (sigmaBiv 1 2) (Bop T 0)) := by
  unfold commTerm Bop
  exact at1_mEq_refl _

theorem at1_term_eq3 (T : Fin 4 -> Mat2) :
    mEq (commTerm T 0 3) (kron42 (sigmaKappa 0) (Eop T 0)) := by
  unfold commTerm
  dsimp only [Eop]
  exact at1_kron42_congr_l (mComm (T 0) (T 3)) at1_sigma_mixed_0

theorem at1_term_eq4 (T : Fin 4 -> Mat2) :
    mEq (commTerm T 1 3) (kron42 (sigmaKappa 1) (Eop T 1)) := by
  unfold commTerm
  dsimp only [Eop]
  exact at1_kron42_congr_l (mComm (T 1) (T 3)) at1_sigma_mixed_1

theorem at1_term_eq5 (T : Fin 4 -> Mat2) :
    mEq (commTerm T 2 3) (kron42 (sigmaKappa 2) (Eop T 2)) := by
  unfold commTerm
  dsimp only [Eop]
  exact at1_kron42_congr_l (mComm (T 2) (T 3)) at1_sigma_mixed_2

theorem at1_mAdd_rot3 {n : Nat} (x y z : GMat n) :
    mEq (mAdd x (mAdd y z)) (mAdd z (mAdd y x)) := by
  refine at1_mEq_trans (at1_mEq_symm (at1_mAdd_assoc x y z)) ?_
  refine at1_mEq_trans (at1_mAdd_congr (at1_mAdd_comm x y) (at1_mEq_refl z)) ?_
  exact at1_mAdd_comm (mAdd y x) z

theorem at1_mAdd_reorder6 {n : Nat} (a0 a1 a2 b0 b1 b2 : GMat n) :
    mEq (mAdd a2 (mAdd a1 (mAdd a0 (mAdd b0 (mAdd b1 b2)))))
      (mAdd (mAdd a0 (mAdd a1 a2)) (mAdd b0 (mAdd b1 b2))) := by
  let R : GMat n := mAdd b0 (mAdd b1 b2)
  have h1 : mEq (mAdd a2 (mAdd a1 (mAdd a0 R)))
      (mAdd (mAdd a2 (mAdd a1 a0)) R) := by
    have ha := at1_mAdd_congr (at1_mEq_refl a2)
      (at1_mEq_symm (at1_mAdd_assoc a1 a0 R))
    exact at1_mEq_trans ha (at1_mEq_symm (at1_mAdd_assoc a2 (mAdd a1 a0) R))
  have h2 : mEq (mAdd (mAdd a2 (mAdd a1 a0)) R)
      (mAdd (mAdd a0 (mAdd a1 a2)) R) :=
    at1_mAdd_congr (at1_mAdd_rot3 a2 a1 a0) (at1_mEq_refl R)
  exact at1_mEq_trans h1 h2

theorem at1_mScale_six {n : Nat} (c : GaussianRat)
    (A0 A1 A2 A3 A4 A5 : GMat n) :
    mEq (mScale c (mAdd A0 (mAdd A1 (mAdd A2 (mAdd A3 (mAdd A4 A5))))))
      (mAdd (mScale c A0) (mAdd (mScale c A1) (mAdd (mScale c A2)
        (mAdd (mScale c A3) (mAdd (mScale c A4) (mScale c A5)))))) := by
  have h0 := at1_mScale_add c A0 (mAdd A1 (mAdd A2 (mAdd A3 (mAdd A4 A5))))
  have h1 := at1_mScale_add c A1 (mAdd A2 (mAdd A3 (mAdd A4 A5)))
  have h2 := at1_mScale_add c A2 (mAdd A3 (mAdd A4 A5))
  have h3 := at1_mScale_add c A3 (mAdd A4 A5)
  have h4 := at1_mScale_add c A4 A5
  refine at1_mEq_trans h0 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h1 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h2 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  refine at1_mEq_trans h3 ?_
  refine at1_mAdd_congr (at1_mEq_refl _) h4


def commUpper (T : Fin 4 -> Mat2) : GMat 8 :=
  upperSum6 (fun k => commTerm T (pairL k) (pairR k))

theorem at1_channel_off (T : Fin 4 -> Mat2) :
    mEq (mScale (gNeg (gMul gI gHalf)) (double4 (fun a b => commTerm T a b)))
      (mAdd
        (msum3 (fun c : Fin 3 =>
          mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext c) (Bop T c))))
        (msum3 (fun a : Fin 3 =>
          mScale (gNeg gI) (kron42 (sigmaKappa a) (Eop T a))))) := by
  have hscale : mEq
      (mScale (gNeg (gMul gI gHalf)) (double4 (fun a b => commTerm T a b)))
      (mScale (gNeg gI) (commUpper T)) :=
    at1_mEq_trans
      (at1_mScale_congr (bt3_gEq_refl _) (at1_commSum_upper T))
      (at1_mScale_neg_i_half_two (commUpper T))
  have hUU' : mEq (commUpper T)
      (mAdd (kron42 (sigmaBiv 0 1) (Bop T 2))
        (mAdd (kron42 (sigmaBiv 0 2) (mNeg (Bop T 1)))
          (mAdd (kron42 (sigmaBiv 1 2) (Bop T 0))
            (mAdd (kron42 (sigmaKappa 0) (Eop T 0))
              (mAdd (kron42 (sigmaKappa 1) (Eop T 1))
                (kron42 (sigmaKappa 2) (Eop T 2))))))) := by
    unfold commUpper upperSum6
    dsimp only [pairL, pairR]
    refine at1_mAdd_congr (at1_term_eq0 T) ?_
    refine at1_mAdd_congr (at1_term_eq1 T) ?_
    refine at1_mAdd_congr (at1_term_eq2 T) ?_
    refine at1_mAdd_congr (at1_term_eq3 T) ?_
    refine at1_mAdd_congr (at1_term_eq4 T) (at1_term_eq5 T)
  have hS : mEq (mScale (gNeg gI) (commUpper T))
      (mAdd (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 2) (Bop T 2)))
        (mAdd (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 1) (Bop T 1)))
          (mAdd (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 0) (Bop T 0)))
            (mAdd (mScale (gNeg gI) (kron42 (sigmaKappa 0) (Eop T 0)))
              (mAdd (mScale (gNeg gI) (kron42 (sigmaKappa 1) (Eop T 1)))
                (mScale (gNeg gI) (kron42 (sigmaKappa 2) (Eop T 2)))))))) := by
    refine at1_mEq_trans
      (at1_mScale_congr (bt3_gEq_refl _) hUU') ?_
    have hdist := at1_mScale_six (gNeg gI)
      (kron42 (sigmaBiv 0 1) (Bop T 2))
      (kron42 (sigmaBiv 0 2) (mNeg (Bop T 1)))
      (kron42 (sigmaBiv 1 2) (Bop T 0))
      (kron42 (sigmaKappa 0) (Eop T 0))
      (kron42 (sigmaKappa 1) (Eop T 1))
      (kron42 (sigmaKappa 2) (Eop T 2))
    refine at1_mEq_trans hdist ?_
    refine at1_mAdd_congr (at1_term_B2 T) ?_
    refine at1_mAdd_congr (at1_term_B1 T) ?_
    refine at1_mAdd_congr (at1_term_B0 T) ?_
    refine at1_mAdd_congr (at1_mEq_refl _) ?_
    refine at1_mAdd_congr (at1_mEq_refl _) (at1_mEq_refl _)
  have hreorder : mEq
      (mAdd (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 2) (Bop T 2)))
        (mAdd (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 1) (Bop T 1)))
          (mAdd (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 0) (Bop T 0)))
            (mAdd (mScale (gNeg gI) (kron42 (sigmaKappa 0) (Eop T 0)))
              (mAdd (mScale (gNeg gI) (kron42 (sigmaKappa 1) (Eop T 1)))
                (mScale (gNeg gI) (kron42 (sigmaKappa 2) (Eop T 2))))))))
      (mAdd
        (msum3 (fun c : Fin 3 =>
          mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext c) (Bop T c))))
        (msum3 (fun a : Fin 3 =>
          mScale (gNeg gI) (kron42 (sigmaKappa a) (Eop T a))))) := by
    unfold msum3
    exact at1_mAdd_reorder6
      (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 0) (Bop T 0)))
      (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 1) (Bop T 1)))
      (mScale (gMul (gOfRat qTwo) gI) (kron42 (W_ext 2) (Bop T 2)))
      (mScale (gNeg gI) (kron42 (sigmaKappa 0) (Eop T 0)))
      (mScale (gNeg gI) (kron42 (sigmaKappa 1) (Eop T 1)))
      (mScale (gNeg gI) (kron42 (sigmaKappa 2) (Eop T 2)))
  exact at1_mEq_trans hscale (at1_mEq_trans hS hreorder)

theorem T_AT1_weitzenbock_channels : T_AT1_weitzenbock_channels_stmt := by
  unfold T_AT1_weitzenbock_channels_stmt
  intro T
  unfold weitzComm weitzChannels
  refine at1_mAdd_congr (at1_mEq_refl _) ?_
  exact at1_channel_off T


/-! ## Its commutator with the chirality operator -/

theorem at1_finRange2 : List.finRange 2 = [0, 1] := by decide

def at1_eOneR0 : RExpr :=
  RExpr.add (RExpr.mul (at1_rv 0) (RExpr.const 1))
    (RExpr.add (RExpr.mul (at1_rv 1) (RExpr.const 0)) (RExpr.const 0))

def at1_eOneR1 : RExpr :=
  RExpr.add (RExpr.mul (at1_rv 0) (RExpr.const 0))
    (RExpr.add (RExpr.mul (at1_rv 1) (RExpr.const 1)) (RExpr.const 0))

def at1_eOneL0 : RExpr :=
  RExpr.add (RExpr.mul (RExpr.const 1) (at1_rv 0))
    (RExpr.add (RExpr.mul (RExpr.const 0) (at1_rv 1)) (RExpr.const 0))

def at1_eOneL1 : RExpr :=
  RExpr.add (RExpr.mul (RExpr.const 0) (at1_rv 0))
    (RExpr.add (RExpr.mul (RExpr.const 1) (at1_rv 1)) (RExpr.const 0))

theorem at1_normR_oneR0 : normR at1_eOneR0 = normR (at1_rv 0) := by decide
theorem at1_normR_oneR1 : normR at1_eOneR1 = normR (at1_rv 1) := by decide
theorem at1_normR_oneL0 : normR at1_eOneL0 = normR (at1_rv 0) := by decide
theorem at1_normR_oneL1 : normR at1_eOneL1 = normR (at1_rv 1) := by decide

theorem at1_mMul_one2_r (X : Mat2) : mEq (mMul X I2) X := by
  intro i j
  refine Fin.cases ?_ (fun j1 => ?_) j
  · rw [at1_mMul_entry X I2 i 0, at1_finRange2]
    dsimp only [qb1_gsum, List.map, List.foldr]
    have h := gRing_eq
      (fun k => if k = 0 then X i 0 else if k = 1 then X i 1 else gZero)
      at1_eOneR0 (at1_rv 0) at1_normR_oneR0
    change gEq
      (evalR gaussRing (fun k => if k = 0 then X i 0 else if k = 1 then X i 1 else gZero)
        at1_eOneR0)
      (evalR gaussRing (fun k => if k = 0 then X i 0 else if k = 1 then X i 1 else gZero)
        (at1_rv 0))
    exact h
  · refine Fin.cases ?_ (fun j2 => Fin.elim0 j2) j1
    change gEq (mMul X I2 i (1 : Fin 2)) (X i (1 : Fin 2))
    rw [at1_mMul_entry X I2 i 1, at1_finRange2]
    dsimp only [qb1_gsum, List.map, List.foldr]
    have h := gRing_eq
      (fun k => if k = 0 then X i 0 else if k = 1 then X i 1 else gZero)
      at1_eOneR1 (at1_rv 1) at1_normR_oneR1
    change gEq
      (evalR gaussRing (fun k => if k = 0 then X i 0 else if k = 1 then X i 1 else gZero)
        at1_eOneR1)
      (evalR gaussRing (fun k => if k = 0 then X i 0 else if k = 1 then X i 1 else gZero)
        (at1_rv 1))
    exact h

theorem at1_mMul_one2_l (X : Mat2) : mEq (mMul I2 X) X := by
  intro i j
  refine Fin.cases ?_ (fun i1 => ?_) i
  · rw [at1_mMul_entry I2 X 0 j, at1_finRange2]
    dsimp only [qb1_gsum, List.map, List.foldr]
    have h := gRing_eq
      (fun k => if k = 0 then X 0 j else if k = 1 then X 1 j else gZero)
      at1_eOneL0 (at1_rv 0) at1_normR_oneL0
    change gEq
      (evalR gaussRing (fun k => if k = 0 then X 0 j else if k = 1 then X 1 j else gZero)
        at1_eOneL0)
      (evalR gaussRing (fun k => if k = 0 then X 0 j else if k = 1 then X 1 j else gZero)
        (at1_rv 0))
    exact h
  · refine Fin.cases ?_ (fun i2 => Fin.elim0 i2) i1
    change gEq (mMul I2 X (1 : Fin 2) j) (X (1 : Fin 2) j)
    rw [at1_mMul_entry I2 X 1 j, at1_finRange2]
    dsimp only [qb1_gsum, List.map, List.foldr]
    have h := gRing_eq
      (fun k => if k = 0 then X 0 j else if k = 1 then X 1 j else gZero)
      at1_eOneL1 (at1_rv 1) at1_normR_oneL1
    change gEq
      (evalR gaussRing (fun k => if k = 0 then X 0 j else if k = 1 then X 1 j else gZero)
        at1_eOneL1)
      (evalR gaussRing (fun k => if k = 0 then X 0 j else if k = 1 then X 1 j else gZero)
        (at1_rv 1))
    exact h

theorem at1_mMul_double4_l {n : Nat} (F : Fin 4 -> Fin 4 -> GMat n) (Y : GMat n) :
    mEq (mMul (double4 F) Y)
      (double4 (fun a b => mMul (F a b) Y)) := by
  unfold double4
  refine at1_mEq_trans (at1_mMul_msum4_l (fun a => msum4 (fun b => F a b)) Y) ?_
  refine at1_msum4_congr (fun a => ?_)
  exact at1_mMul_msum4_l (fun b => F a b) Y

theorem at1_mMul_double4_r {n : Nat} (Y : GMat n) (F : Fin 4 -> Fin 4 -> GMat n) :
    mEq (mMul Y (double4 F))
      (double4 (fun a b => mMul Y (F a b))) := by
  unfold double4
  refine at1_mEq_trans (at1_mMul_msum4_r Y (fun a => msum4 (fun b => F a b))) ?_
  refine at1_msum4_congr (fun a => ?_)
  exact at1_mMul_msum4_r Y (fun b => F a b)

theorem at1_C0_comm_gamma :
    forall a b : Fin 4, mEq (mMul (C0 a b) gammaF0) (mMul gammaF0 (C0 a b)) := by
  unfold C0 deltaI sigmaBiv mComm mSub mScale gammaDir gammaF0 F0dir
  decide

theorem at1_kron_chiral_term_comm (T : Fin 4 -> Mat2) (a b : Fin 4) :
    mEq (mMul (kron42 (C0 a b) (mMul (T a) (T b))) (kron42 gammaF0 I2))
      (mMul (kron42 gammaF0 I2) (kron42 (C0 a b) (mMul (T a) (T b)))) := by
  let X : Mat2 := mMul (T a) (T b)
  have h1 : mEq (mMul (kron42 (C0 a b) X) (kron42 gammaF0 I2))
      (kron42 (mMul (C0 a b) gammaF0) X) := by
    refine at1_mEq_trans (at1_kron42_mul (C0 a b) gammaF0 X I2) ?_
    exact at1_kron42_congr_r _ (at1_mMul_one2_r X)
  have h2 : mEq (mMul (kron42 gammaF0 I2) (kron42 (C0 a b) X))
      (kron42 (mMul gammaF0 (C0 a b)) X) := by
    refine at1_mEq_trans (at1_kron42_mul gammaF0 (C0 a b) I2 X) ?_
    exact at1_kron42_congr_r _ (at1_mMul_one2_l X)
  have h3 : mEq (kron42 (mMul gammaF0 (C0 a b)) X)
      (kron42 (mMul (C0 a b) gammaF0) X) :=
    at1_kron42_congr_l X (at1_mEq_symm (at1_C0_comm_gamma a b))
  exact at1_mEq_trans h1 (at1_mEq_trans (at1_mEq_symm h3) (at1_mEq_symm h2))

theorem at1_gSub_congr {a a' b b' : GaussianRat}
    (h1 : gEq a a') (h2 : gEq b b') : gEq (gSub a b) (gSub a' b') :=
  bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

theorem T_AT1_weitzenbock_chiral : T_AT1_weitzenbock_chiral_stmt := by
  unfold T_AT1_weitzenbock_chiral_stmt
  intro T
  let Y : GMat 8 := kron42 gammaF0 I2
  let F : Fin 4 -> Fin 4 -> GMat 8 := fun a b =>
    kron42 (C0 a b) (mMul (T a) (T b))
  have hw := at1_weitzComm_double4 T
  have hpoint : mEq (double4 (fun a b => mMul (F a b) Y))
      (double4 (fun a b => mMul Y (F a b))) :=
    at1_double4_congr (fun a b => at1_kron_chiral_term_comm T a b)
  have hL : mEq (mMul (weitzComm T) Y) (double4 (fun a b => mMul (F a b) Y)) :=
    at1_mEq_trans (at1_mMul_congr hw (at1_mEq_refl Y))
      (at1_mMul_double4_l F Y)
  have hR : mEq (mMul Y (double4 F))
      (double4 (fun a b => mMul Y (F a b))) :=
    at1_mMul_double4_r Y F
  have hcomm : mEq (mMul (weitzComm T) Y) (mMul Y (weitzComm T)) := by
    have h1 : mEq (mMul Y (weitzComm T)) (mMul Y (double4 F)) :=
      at1_mMul_congr (at1_mEq_refl Y) hw
    exact at1_mEq_trans hL (at1_mEq_trans hpoint
      (at1_mEq_trans (at1_mEq_symm hR) (at1_mEq_symm h1)))
  unfold mComm
  intro i j
  exact bt3_gEq_trans
    (at1_gSub_congr (hcomm i j) (bt3_gEq_refl _))
    (bt3_gSub_self (mMul Y (weitzComm T) i j))

end AT1

end Qubiticks
