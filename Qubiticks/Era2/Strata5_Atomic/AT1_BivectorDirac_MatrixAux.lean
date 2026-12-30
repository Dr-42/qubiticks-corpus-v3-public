import Qubiticks.Era2.Strata5_Atomic.AT1_BivectorDirac_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 5 (Atomic) — AT.1 auxiliary matrix algebra.

Generic square-matrix algebra over GaussianRat, the exact 8x8 and 32D
Kronecker product laws, and the linearity lemmas used by the bivector Dirac
proofs.  All matrix identities are finite sum rearrangements over the exact
Gaussian shares; the Kronecker product laws are closed by polynomial
reflection (RingKit.gRing_eq).
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Qubiticks

namespace AT1

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.RingKit

/-! ## Elementary finite case elimination -/

theorem at1_fin3_elim {P : Fin 3 -> Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    forall i : Fin 3, P i := by
  intro i
  refine Fin.cases h0 (fun i1 => ?_) i
  refine Fin.cases h1 (fun i2 => ?_) i1
  refine Fin.cases h2 (fun i3 => Fin.elim0 i3) i2

theorem at1_fin4_elim {P : Fin 4 -> Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    forall i : Fin 4, P i := by
  intro i
  refine Fin.cases h0 (fun i1 => ?_) i
  refine Fin.cases h1 (fun i2 => ?_) i1
  refine Fin.cases h2 (fun i3 => ?_) i2
  refine Fin.cases h3 (fun i4 => Fin.elim0 i4) i3

/-! ## Generic square-matrix algebra over GaussianRat -/

theorem at1_mEq_refl {n : Nat} (A : GMat n) : mEq A A :=
  fun _ _ => bt3_gEq_refl _

theorem at1_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem at1_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) :
    mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem at1_mAdd_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mAdd A B) (mAdd A' B') :=
  fun i j => bt3_gAdd_congr (hA i j) (hB i j)

theorem at1_mAdd_comm {n : Nat} (A B : GMat n) : mEq (mAdd A B) (mAdd B A) :=
  fun i j => bt3_gAdd_comm_l (A i j) (B i j)

theorem at1_mAdd_assoc {n : Nat} (A B C : GMat n) :
    mEq (mAdd (mAdd A B) C) (mAdd A (mAdd B C)) :=
  fun i j => bt3_gAdd_assoc_l (A i j) (B i j) (C i j)

theorem at1_mAdd_zero_l {n : Nat} (A : GMat n) : mEq (mAdd (mZero n) A) A :=
  fun i j => bt3_gAdd_zero_l (A i j)

theorem at1_mAdd_zero_r {n : Nat} (A : GMat n) : mEq (mAdd A (mZero n)) A :=
  fun i j => bt3_gAdd_zero_r (A i j)

theorem at1_mScale_congr {n : Nat} {c c' : GaussianRat} {A A' : GMat n}
    (hc : gEq c c') (hA : mEq A A') : mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

theorem at1_mScale_add {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mScale c (mAdd A B)) (mAdd (mScale c A) (mScale c B)) :=
  fun i j => bt3_gMul_distrib_l c (A i j) (B i j)

theorem at1_mScale_assoc {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mScale (gMul a b) A) (mScale a (mScale b A)) :=
  fun i j => bt3_gMul_assoc_l a b (A i j)

theorem at1_gMul_swap3 (a b c : GaussianRat) :
    gEq (gMul a (gMul b c)) (gMul b (gMul a c)) := by
  refine gRing_eq (fun k => if k = 0 then a else if k = 1 then b else c)
    (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
    (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl

theorem at1_mMul_entry {n : Nat} (A B : GMat n) (i j : Fin n) :
    mMul A B i j = qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) (B k j))) := by
  dsimp only [mMul, qb1_gsum]
  exact (List.foldr_map).symm

theorem at1_mMul_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mMul A B) (mMul A' B') := by
  intro i j
  rw [at1_mMul_entry A B i j, at1_mMul_entry A' B' i j]
  exact qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_congr (hA i k) (hB k j))

theorem at1_mMul_add_r {n : Nat} (A B C : GMat n) :
    mEq (mMul A (mAdd B C)) (mAdd (mMul A B) (mMul A C)) := by
  intro i j
  change gEq (mMul A (mAdd B C) i j) (gAdd (mMul A B i j) (mMul A C i j))
  rw [at1_mMul_entry A (mAdd B C) i j, at1_mMul_entry A B i j,
    at1_mMul_entry A C i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) (mAdd B C k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (B k j)) (gMul (A i k) (C k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => bt3_gMul_distrib_l (A i k) (B k j) (C k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (B k j)) (gMul (A i k) (C k j)))))
      (gAdd (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (B k j))))
        (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (C k j))))) :=
    qb1_gsum_map_add (fun k => gMul (A i k) (B k j))
      (fun k => gMul (A i k) (C k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem at1_gMul_distrib_r (u v w : GaussianRat) :
    gEq (gMul (gAdd u v) w) (gAdd (gMul u w) (gMul v w)) :=
  qb0_gMul_distrib_r u v w

theorem at1_mMul_add_l {n : Nat} (A B C : GMat n) :
    mEq (mMul (mAdd A B) C) (mAdd (mMul A C) (mMul B C)) := by
  intro i j
  change gEq (mMul (mAdd A B) C i j) (gAdd (mMul A C i j) (mMul B C i j))
  rw [at1_mMul_entry (mAdd A B) C i j, at1_mMul_entry A C i j,
    at1_mMul_entry B C i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (mAdd A B i k) (C k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => at1_gMul_distrib_r (A i k) (B i k) (C k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j)))))
      (gAdd (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (C k j))))
        (qb1_gsum ((List.finRange n).map (fun k => gMul (B i k) (C k j))))) :=
    qb1_gsum_map_add (fun k => gMul (A i k) (C k j))
      (fun k => gMul (B i k) (C k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem at1_mMul_scale_l {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mMul (mScale c A) B) (mScale c (mMul A B)) := by
  intro i j
  change gEq (mMul (mScale c A) B i j) (gMul c (mMul A B i j))
  rw [at1_mMul_entry (mScale c A) B i j, at1_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (mScale c A i k) (B k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => bt3_gMul_assoc_l c (A i k) (B k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j)))))
      (gMul c (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) (B k j))))) :=
    qb1_gsum_distrib_left c (fun k => gMul (A i k) (B k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem at1_mMul_scale_r {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mMul A (mScale c B)) (mScale c (mMul A B)) := by
  intro i j
  change gEq (mMul A (mScale c B) i j) (gMul c (mMul A B i j))
  rw [at1_mMul_entry A (mScale c B) i j, at1_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) (mScale c B k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => at1_gMul_swap3 (A i k) c (B k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j)))))
      (gMul c (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) (B k j))))) :=
    qb1_gsum_distrib_left c (fun k => gMul (A i k) (B k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem at1_mMul_zero_r {n : Nat} (A : GMat n) :
    mEq (mMul A (mZero n)) (mZero n) := by
  intro i j
  change gEq (mMul A (mZero n) i j) gZero
  rw [at1_mMul_entry A (mZero n) i j]
  have hzero : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) gZero))) gZero := by
    have h1 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) gZero)))
        (qb1_gsum ((List.finRange n).map (fun _ => gZero))) :=
      qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_zero_r (A i k))
    have h2 : gEq (qb1_gsum ((List.finRange n).map (fun _ => gZero))) gZero :=
      qb1_gsum_zero (List.finRange n)
    exact bt3_gEq_trans h1 h2
  exact hzero

theorem at1_mMul_zero_l {n : Nat} (A : GMat n) :
    mEq (mMul (mZero n) A) (mZero n) := by
  intro i j
  change gEq (mMul (mZero n) A i j) gZero
  rw [at1_mMul_entry (mZero n) A i j]
  have hzero : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul gZero (A k j)))) gZero := by
    have h1 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul gZero (A k j))))
        (qb1_gsum ((List.finRange n).map (fun _ => gZero))) :=
      qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_zero_l (A k j))
    have h2 : gEq (qb1_gsum ((List.finRange n).map (fun _ => gZero))) gZero :=
      qb1_gsum_zero (List.finRange n)
    exact bt3_gEq_trans h1 h2
  exact hzero

theorem at1_mMul_assoc {n : Nat} (A B C : GMat n) :
    mEq (mMul (mMul A B) C) (mMul A (mMul B C)) := by
  intro i j
  rw [at1_mMul_entry (mMul A B) C i j, at1_mMul_entry A (mMul B C) i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun l => gMul ((mMul A B) i l) (C l j))))
      (qb1_gsum ((List.finRange n).map
        (fun l => gMul (qb1_gsum ((List.finRange n).map
          (fun k => gMul (A i k) (B k l)))) (C l j)))) :=
    qb1_gsum_congr _ _ _ (fun l _ => by
      rw [at1_mMul_entry A B i l]
      exact bt3_gEq_refl _)
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun l => gMul (qb1_gsum ((List.finRange n).map
          (fun k => gMul (A i k) (B k l)))) (C l j))))
      (qb1_gsum ((List.finRange n).map (fun l => qb1_gsum ((List.finRange n).map
        (fun k => gMul (gMul (A i k) (B k l)) (C l j)))))) :=
    qb1_gsum_congr _ _ _ (fun l _ =>
      bt3_gEq_symm (qb1_gsum_distrib_right (C l j)
        (fun k => gMul (A i k) (B k l)) (List.finRange n)))
  have h3 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) ((mMul B C) k j))))
      (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k)
        (qb1_gsum ((List.finRange n).map
          (fun l => gMul (B k l) (C l j))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ => by
      rw [at1_mMul_entry B C k j]
      exact bt3_gEq_refl _)
  have h4 : gEq (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k)
        (qb1_gsum ((List.finRange n).map
          (fun l => gMul (B k l) (C l j)))))))
      (qb1_gsum ((List.finRange n).map (fun k => qb1_gsum ((List.finRange n).map
        (fun l => gMul (A i k) (gMul (B k l) (C l j))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      bt3_gEq_symm (qb1_gsum_distrib_left (A i k)
        (fun l => gMul (B k l) (C l j)) (List.finRange n)))
  have h5 : gEq (qb1_gsum ((List.finRange n).map (fun l => qb1_gsum ((List.finRange n).map
        (fun k => gMul (gMul (A i k) (B k l)) (C l j))))))
      (qb1_gsum ((List.finRange n).map (fun k => qb1_gsum ((List.finRange n).map
        (fun l => gMul (gMul (A i k) (B k l)) (C l j)))))) :=
    qb1_gsum_swap (List.finRange n)
      (fun l k => gMul (gMul (A i k) (B k l)) (C l j)) (List.finRange n)
  have h6 : gEq (qb1_gsum ((List.finRange n).map (fun k => qb1_gsum ((List.finRange n).map
        (fun l => gMul (gMul (A i k) (B k l)) (C l j))))))
      (qb1_gsum ((List.finRange n).map (fun k => qb1_gsum ((List.finRange n).map
        (fun l => gMul (A i k) (gMul (B k l) (C l j))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ => qb1_gsum_congr _ _ _
      (fun l _ => bt3_gMul_assoc_l (A i k) (B k l) (C l j)))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h5
    (bt3_gEq_trans h6 (bt3_gEq_trans (bt3_gEq_symm h4) (bt3_gEq_symm h3)))))

theorem at1_mScale_mAdd {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mScale c (mAdd A B)) (mAdd (mScale c A) (mScale c B)) :=
  fun i j => bt3_gMul_distrib_l c (A i j) (B i j)

theorem at1_mEq_zero_iff {n : Nat} {A : GMat n} (h : mEq A (mZero n)) :
    forall i j, gEq (A i j) gZero := fun i j => h i j

/-! ## Linearity of the 4 x 2 Kronecker product -/

theorem at1_kron42_add_l (A A' : Mat4) (B : Mat2) :
    mEq (kron42 (mAdd A A') B) (mAdd (kron42 A B) (kron42 A' B)) :=
  fun i j => qb0_gMul_distrib_r (A (ki42 i) (ki42 j)) (A' (ki42 i) (ki42 j))
    (B (kj42 i) (kj42 j))

theorem at1_kron42_add_r (A : Mat4) (B B' : Mat2) :
    mEq (kron42 A (mAdd B B')) (mAdd (kron42 A B) (kron42 A B')) :=
  fun i j => bt3_gMul_distrib_l (A (ki42 i) (ki42 j))
    (B (kj42 i) (kj42 j)) (B' (kj42 i) (kj42 j))

theorem at1_kron42_scale_l (c : GaussianRat) (A : Mat4) (B : Mat2) :
    mEq (kron42 (mScale c A) B) (mScale c (kron42 A B)) :=
  fun i j => bt3_gMul_assoc_l c (A (ki42 i) (ki42 j)) (B (kj42 i) (kj42 j))

theorem at1_kron42_scale_r (c : GaussianRat) (A : Mat4) (B : Mat2) :
    mEq (kron42 A (mScale c B)) (mScale c (kron42 A B)) :=
  fun i j => at1_gMul_swap3 (A (ki42 i) (ki42 j)) c (B (kj42 i) (kj42 j))

theorem at1_kron42_congr_l {A A' : Mat4} (B : Mat2) (h : mEq A A') :
    mEq (kron42 A B) (kron42 A' B) :=
  fun i j => bt3_gMul_congr (h (ki42 i) (ki42 j)) (bt3_gEq_refl _)

theorem at1_kron42_congr_r (A : Mat4) {B B' : Mat2} (h : mEq B B') :
    mEq (kron42 A B) (kron42 A B') :=
  fun i j => bt3_gMul_congr (bt3_gEq_refl _) (h (kj42 i) (kj42 j))

/-! ## The 8x8 Kronecker product law -/

def at1_rv (i : Nat) : RExpr := RExpr.var i
def at1_rm (a b : RExpr) : RExpr := RExpr.mul a b
def at1_ra (a b : RExpr) : RExpr := RExpr.add a b

def at1_term42 (l m : Nat) : RExpr :=
  at1_rm (at1_rm (at1_rv l) (at1_rv (8 + m)))
    (at1_rm (at1_rv (4 + l)) (at1_rv (10 + m)))

def at1_eL42 : RExpr :=
  at1_ra (at1_term42 0 0)
    (at1_ra (at1_term42 0 1)
      (at1_ra (at1_term42 1 0)
        (at1_ra (at1_term42 1 1)
          (at1_ra (at1_term42 2 0)
            (at1_ra (at1_term42 2 1)
              (at1_ra (at1_term42 3 0)
                (at1_ra (at1_term42 3 1) (RExpr.const 0))))))))

def at1_eR42 : RExpr :=
  at1_rm
    (at1_ra (at1_rm (at1_rv 0) (at1_rv 4))
      (at1_ra (at1_rm (at1_rv 1) (at1_rv 5))
        (at1_ra (at1_rm (at1_rv 2) (at1_rv 6))
          (at1_ra (at1_rm (at1_rv 3) (at1_rv 7)) (RExpr.const 0)))))
    (at1_ra (at1_rm (at1_rv 8) (at1_rv 10))
      (at1_ra (at1_rm (at1_rv 9) (at1_rv 11)) (RExpr.const 0)))

theorem at1_normR_kron42 : normR at1_eL42 = normR at1_eR42 := by
  decide

def at1_env42 (A C : Mat4) (B D : Mat2) (i j : Fin 8) : Nat -> GaussianRat :=
  fun k =>
    if h0 : k < 4 then A (ki42 i) ⟨k, h0⟩
    else if h1 : k < 8 then C ⟨k - 4, by omega⟩ (ki42 j)
    else if h2 : k < 10 then B (kj42 i) ⟨k - 8, by omega⟩
    else if h3 : k < 12 then D ⟨k - 10, by omega⟩ (kj42 j)
    else gZero

theorem at1_kron42_mul (A C : Mat4) (B D : Mat2) :
    mEq (mMul (kron42 A B) (kron42 C D))
      (kron42 (mMul A C) (mMul B D)) := by
  intro i j
  have h := gRing_eq (at1_env42 A C B D i j) at1_eL42 at1_eR42
    at1_normR_kron42
  change gEq (evalR gaussRing (at1_env42 A C B D i j) at1_eL42)
    (evalR gaussRing (at1_env42 A C B D i j) at1_eR42)
  exact h

end AT1

end Qubiticks
