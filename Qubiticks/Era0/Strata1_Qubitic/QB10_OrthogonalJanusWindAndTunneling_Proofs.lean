import Qubiticks.Era0.Strata1_Qubitic.QB10_OrthogonalJanusWindAndTunneling_Spec
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Core.RingKit

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks
namespace QB10

open Qubiticks
open Qubiticks.QB0PT
open Qubiticks.RingKit
open Qubiticks.QB0

def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a
def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b
def qenv3 (a b c : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else c
def qenv4 (a b c d : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
def qenv5 (a b c d e : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
def qenv6 (a b c d e f : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else f
def qenv7 (a b c d e f g : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else g
def qenv8 (a b c d e f g h : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else if i = 6 then g else h



/-! ## Section A: the real-matrix embedding -/

theorem gOfRat_add (a b : RatV3) :
    gEq (gAdd (gOfRat a) (gOfRat b)) (gOfRat (qAdd a b)) := by
  refine ⟨qEq_refl _, ?_⟩
  exact qZero_add qZero

theorem gOfRat_mul (a b : RatV3) :
    gEq (gMul (gOfRat a) (gOfRat b)) (gOfRat (qMul a b)) := by
  refine ⟨?_, ?_⟩
  · have h1 : qEq (qMul qZero qZero) qZero := qMul_zero qZero
    have h2 : qEq (qSub (qMul a b) (qMul qZero qZero)) (qSub (qMul a b) qZero) :=
      qEq_congr_sub (qEq_refl (qMul a b)) h1
    have h3 : qEq (qSub (qMul a b) qZero) (qMul a b) := by
      have e : qSub (qMul a b) qZero = qAdd (qMul a b) qZero := rfl
      rw [e]
      exact qAdd_zero (qMul a b)
    exact qEq_trans h2 h3
  · have ha : qEq (qMul a qZero) qZero := qMul_zero a
    have hb : qEq (qMul qZero b) qZero :=
      qEq_trans (qMul_comm qZero b) (qMul_zero b)
    have hab : qEq (qAdd (qMul a qZero) (qMul qZero b)) (qAdd qZero qZero) :=
      qEq_congr_add ha hb
    exact qEq_trans hab (qZero_add qZero)

theorem gOfRat_congr {a b : RatV3} (h : qEq a b) : gEq (gOfRat a) (gOfRat b) :=
  ⟨h, qEq_refl qZero⟩

theorem gConj_gOfRat (a : RatV3) : gEq (gConj (gOfRat a)) (gOfRat a) := by
  refine ⟨qEq_refl _, ?_⟩
  exact qEq_refl qZero

theorem rtm_add (A B : Fin 4 → Fin 4 → RatV3) :
    mEq (mAdd (rtm A) (rtm B)) (rtm (fun i j => qAdd (A i j) (B i j))) := by
  intro i j
  exact gOfRat_add (A i j) (B i j)

theorem rtm_scale (k : RatV3) (A : Fin 4 → Fin 4 → RatV3) :
    mEq (mScale (gOfRat k) (rtm A)) (rtm (fun i j => qMul k (A i j))) := by
  intro i j
  exact gOfRat_mul k (A i j)

theorem rtm_dagger (A : Fin 4 → Fin 4 → RatV3) :
    mEq (dagger (rtm A)) (rtm (fun i j => A j i)) := by
  intro i j
  exact gConj_gOfRat (A j i)

theorem rtm_mul (A B : Fin 4 → Fin 4 → RatV3) :
    mEq (mMul (rtm A) (rtm B))
      (rtm (fun i j => qAdd (qMul (A i 0) (B 0 j))
        (qAdd (qMul (A i 1) (B 1 j))
          (qAdd (qMul (A i 2) (B 2 j)) (qMul (A i 3) (B 3 j)))))) := by
  intro i j
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (rtm A i 0) (rtm B 0 j)) (gOfRat (qMul (A i 0) (B 0 j))) :=
    gOfRat_mul (A i 0) (B 0 j)
  have h1 : gEq (gMul (rtm A i 1) (rtm B 1 j)) (gOfRat (qMul (A i 1) (B 1 j))) :=
    gOfRat_mul (A i 1) (B 1 j)
  have h2 : gEq (gMul (rtm A i 2) (rtm B 2 j)) (gOfRat (qMul (A i 2) (B 2 j))) :=
    gOfRat_mul (A i 2) (B 2 j)
  have h3 : gEq (gMul (rtm A i 3) (rtm B 3 j)) (gOfRat (qMul (A i 3) (B 3 j))) :=
    gOfRat_mul (A i 3) (B 3 j)
  have hz : gEq gZero (gOfRat qZero) := ⟨qEq_refl _, qEq_refl _⟩
  have h34 : gEq (gAdd (gMul (rtm A i 3) (rtm B 3 j)) gZero)
      (gOfRat (qAdd (qMul (A i 3) (B 3 j)) qZero)) :=
    bt3_gEq_trans (bt3_gAdd_congr h3 hz) (gOfRat_add _ qZero)
  have h234 : gEq (gAdd (gMul (rtm A i 2) (rtm B 2 j))
        (gAdd (gMul (rtm A i 3) (rtm B 3 j)) gZero))
      (gOfRat (qAdd (qMul (A i 2) (B 2 j)) (qAdd (qMul (A i 3) (B 3 j)) qZero))) :=
    bt3_gEq_trans (bt3_gAdd_congr h2 h34) (gOfRat_add _ _)
  have h1234 : gEq (gAdd (gMul (rtm A i 1) (rtm B 1 j))
        (gAdd (gMul (rtm A i 2) (rtm B 2 j))
          (gAdd (gMul (rtm A i 3) (rtm B 3 j)) gZero)))
      (gOfRat (qAdd (qMul (A i 1) (B 1 j))
        (qAdd (qMul (A i 2) (B 2 j)) (qAdd (qMul (A i 3) (B 3 j)) qZero)))) :=
    bt3_gEq_trans (bt3_gAdd_congr h1 h234) (gOfRat_add _ _)
  have h01234 : gEq (gAdd (gMul (rtm A i 0) (rtm B 0 j))
        (gAdd (gMul (rtm A i 1) (rtm B 1 j))
          (gAdd (gMul (rtm A i 2) (rtm B 2 j))
            (gAdd (gMul (rtm A i 3) (rtm B 3 j)) gZero))))
      (gOfRat (qAdd (qMul (A i 0) (B 0 j))
        (qAdd (qMul (A i 1) (B 1 j))
          (qAdd (qMul (A i 2) (B 2 j)) (qAdd (qMul (A i 3) (B 3 j)) qZero))))) :=
    bt3_gEq_trans (bt3_gAdd_congr h0 h1234) (gOfRat_add _ _)
  have hstrip : gEq
      (gOfRat (qAdd (qMul (A i 0) (B 0 j))
        (qAdd (qMul (A i 1) (B 1 j))
          (qAdd (qMul (A i 2) (B 2 j)) (qAdd (qMul (A i 3) (B 3 j)) qZero)))))
      (gOfRat (qAdd (qMul (A i 0) (B 0 j))
        (qAdd (qMul (A i 1) (B 1 j))
          (qAdd (qMul (A i 2) (B 2 j)) (qMul (A i 3) (B 3 j)))))) :=
    gOfRat_congr (qEq_congr_add (qEq_refl _)
      (qEq_congr_add (qEq_refl _)
        (qEq_congr_add (qEq_refl _) (qAdd_zero (qMul (A i 3) (B 3 j))))))
  exact bt3_gEq_trans h01234 hstrip

theorem tr4_rtm (A : Fin 4 → Fin 4 → RatV3) :
    gEq (tr4 (rtm A))
      (gOfRat (qAdd (A 0 0)
        (qAdd (A 1 1) (qAdd (A 2 2) (qAdd (A 3 3) qZero))))) := by
  unfold tr4 mTr rtm
  simp only [bt3_finRange4, List.foldr]
  have h : gEq (gAdd (gOfRat (A 0 0))
        (gAdd (gOfRat (A 1 1)) (gAdd (gOfRat (A 2 2)) (gAdd (gOfRat (A 3 3)) gZero))))
      (gOfRat (qAdd (A 0 0)
        (qAdd (A 1 1) (qAdd (A 2 2) (qAdd (A 3 3) qZero))))) := by
    have hz : gEq gZero (gOfRat qZero) := ⟨qEq_refl _, qEq_refl _⟩
    have h3 : gEq (gAdd (gOfRat (A 3 3)) gZero) (gOfRat (qAdd (A 3 3) qZero)) :=
      bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) hz) (gOfRat_add _ qZero)
    have h23 : gEq (gAdd (gOfRat (A 2 2)) (gAdd (gOfRat (A 3 3)) gZero))
        (gOfRat (qAdd (A 2 2) (qAdd (A 3 3) qZero))) :=
      bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) h3) (gOfRat_add _ _)
    have h123 : gEq (gAdd (gOfRat (A 1 1)) (gAdd (gOfRat (A 2 2)) (gAdd (gOfRat (A 3 3)) gZero)))
        (gOfRat (qAdd (A 1 1) (qAdd (A 2 2) (qAdd (A 3 3) qZero)))) :=
      bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) h23) (gOfRat_add _ _)
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) h123) (gOfRat_add _ _)
  exact h

theorem fin4_all {motive : Fin 4 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) :
    ∀ i : Fin 4, motive i :=
  fun i => Fin.cases h0
    (fun i1 => Fin.cases h1
      (fun i2 => Fin.cases h2
        (fun i3 => Fin.cases h3 (fun i4 => Fin.elim0 i4) i3) i2) i1) i



theorem fin2_all {motive : Fin 2 → Prop}
    (h0 : motive 0) (h1 : motive 1) : ∀ i : Fin 2, motive i :=
  fun i => Fin.cases h0 (fun i1 => Fin.cases h1 (fun i2 => Fin.elim0 i2) i1) i



theorem finRange2 : List.finRange 2 = [0, 1] := by decide

theorem mTr_congr2 {A B : Mat2} (h : mEq A B) : gEq (mTr A) (mTr B) := by
  unfold mTr
  rw [finRange2]
  simp only [List.foldr]
  exact bt3_gAdd_congr (h 0 0) (bt3_gAdd_congr (h 1 1) (bt3_gEq_refl gZero))

theorem mTr_rtm2 (A : Fin 2 → Fin 2 → RatV3) :
    gEq (mTr (rtm2 A)) (gOfRat (qAdd (A 0 0) (qAdd (A 1 1) qZero))) := by
  unfold mTr rtm2
  rw [finRange2]
  simp only [List.foldr]
  have hz : gEq gZero (gOfRat qZero) := ⟨qEq_refl _, qEq_refl _⟩
  have h1 : gEq (gAdd (gOfRat (A 1 1)) gZero) (gOfRat (qAdd (A 1 1) qZero)) :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) hz) (gOfRat_add _ qZero)
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) h1) (gOfRat_add _ _)

theorem m2_expand (X Y : Mat2) (i j : Fin 2) :
    mMul X Y i j = gAdd (gMul (X i 0) (Y 0 j)) (gAdd (gMul (X i 1) (Y 1 j)) gZero) := by
  simp only [mMul, finRange2, List.foldr]

theorem rtm2_mul (A B : Fin 2 → Fin 2 → RatV3) :
    mEq (mMul (rtm2 A) (rtm2 B)) (rtm2 (mulF2 A B)) := by
  intro i j
  rw [m2_expand]
  unfold rtm2
  have ha : gEq (gMul (gOfRat (A i 0)) (gOfRat (B 0 j))) (gOfRat (qMul (A i 0) (B 0 j))) :=
    gOfRat_mul (A i 0) (B 0 j)
  have hb : gEq (gMul (gOfRat (A i 1)) (gOfRat (B 1 j))) (gOfRat (qMul (A i 1) (B 1 j))) :=
    gOfRat_mul (A i 1) (B 1 j)
  have hz : gEq gZero (gOfRat qZero) := ⟨qEq_refl _, qEq_refl _⟩
  have h1 : gEq (gAdd (gMul (gOfRat (A i 1)) (gOfRat (B 1 j))) gZero)
      (gOfRat (qAdd (qMul (A i 1) (B 1 j)) qZero)) :=
    bt3_gEq_trans (bt3_gAdd_congr hb hz) (gOfRat_add _ qZero)
  have h2 : gEq (gAdd (gMul (gOfRat (A i 0)) (gOfRat (B 0 j)))
        (gAdd (gMul (gOfRat (A i 1)) (gOfRat (B 1 j))) gZero))
      (gOfRat (qAdd (qMul (A i 0) (B 0 j)) (qAdd (qMul (A i 1) (B 1 j)) qZero))) :=
    bt3_gEq_trans (bt3_gAdd_congr ha h1) (gOfRat_add _ _)
  have hstrip : gEq
      (gOfRat (qAdd (qMul (A i 0) (B 0 j)) (qAdd (qMul (A i 1) (B 1 j)) qZero)))
      (gOfRat (qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j)))) :=
    gOfRat_congr (qEq_congr_add (qEq_refl _) (qAdd_zero (qMul (A i 1) (B 1 j))))
  exact bt3_gEq_trans h2 hstrip



theorem pTrace2_rtm (M : Fin 4 → Fin 4 → RatV3) :
    mEq (pTrace2 (rtm M))
      (rtm2 (fun i j => qAdd (M (tensorIdx2 i 0) (tensorIdx2 j 0))
        (M (tensorIdx2 i 1) (tensorIdx2 j 1)))) := by
  intro i j
  unfold pTrace2 rtm rtm2
  exact gOfRat_add (M (tensorIdx2 i 0) (tensorIdx2 j 0))
    (M (tensorIdx2 i 1) (tensorIdx2 j 1))

theorem pTrace1_rtm (M : Fin 4 → Fin 4 → RatV3) :
    mEq (pTrace1 (rtm M))
      (rtm2 (fun i j => qAdd (M (tensorIdx2 0 i) (tensorIdx2 0 j))
        (M (tensorIdx2 1 i) (tensorIdx2 1 j)))) := by
  intro i j
  unfold pTrace1 rtm rtm2
  exact gOfRat_add (M (tensorIdx2 0 i) (tensorIdx2 0 j))
    (M (tensorIdx2 1 i) (tensorIdx2 1 j))

theorem m2_mul_congr {A A' B B' : Mat2} (hA : mEq A A') (hB : mEq B B') :
    mEq (mMul A B) (mMul A' B') := by
  intro i j
  simp only [m2_expand]
  exact bt3_gAdd_congr (bt3_gMul_congr (hA i 0) (hB 0 j))
    (bt3_gAdd_congr (bt3_gMul_congr (hA i 1) (hB 1 j)) (bt3_gEq_refl gZero))



theorem mEq_refl_g {n : Nat} (A : GMat n) : mEq A A := fun _ _ => bt3_gEq_refl _
theorem mEq_symm_g {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A := fun i j => bt3_gEq_symm (h i j)
theorem mEq_trans_g {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)




@[simp] theorem u2e00 (C s : RatV3) : u2 C s 0 0 = qOfInt 2 := by rfl
@[simp] theorem u2e01 (C s : RatV3) : u2 C s 0 1 = qZero := by rfl
@[simp] theorem u2e02 (C s : RatV3) : u2 C s 0 2 = qZero := by rfl
@[simp] theorem u2e03 (C s : RatV3) : u2 C s 0 3 = qZero := by rfl
@[simp] theorem u2e10 (C s : RatV3) : u2 C s 1 0 = qZero := by rfl
@[simp] theorem u2e11 (C s : RatV3) : u2 C s 1 1 = qAdd C qOne := by rfl
@[simp] theorem u2e12 (C s : RatV3) : u2 C s 1 2 = qSub qOne C := by rfl
@[simp] theorem u2e13 (C s : RatV3) : u2 C s 1 3 = qMul (qOfInt 2) s := by rfl
@[simp] theorem u2e20 (C s : RatV3) : u2 C s 2 0 = qZero := by rfl
@[simp] theorem u2e21 (C s : RatV3) : u2 C s 2 1 = qSub qOne C := by rfl
@[simp] theorem u2e22 (C s : RatV3) : u2 C s 2 2 = qAdd C qOne := by rfl
@[simp] theorem u2e23 (C s : RatV3) : u2 C s 2 3 = qNeg (qMul (qOfInt 2) s) := by rfl
@[simp] theorem u2e30 (C s : RatV3) : u2 C s 3 0 = qZero := by rfl
@[simp] theorem u2e31 (C s : RatV3) : u2 C s 3 1 = qNeg (qMul (qOfInt 2) s) := by rfl
@[simp] theorem u2e32 (C s : RatV3) : u2 C s 3 2 = qMul (qOfInt 2) s := by rfl
@[simp] theorem u2e33 (C s : RatV3) : u2 C s 3 3 = qMul (qOfInt 2) C := by rfl

@[simp] theorem idme00 : idm (0 : Fin 4) 0 = qOne := by rfl
@[simp] theorem idme01 : idm (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem idme02 : idm (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem idme03 : idm (0 : Fin 4) 3 = qZero := by rfl
@[simp] theorem idme10 : idm (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem idme11 : idm (1 : Fin 4) 1 = qOne := by rfl
@[simp] theorem idme12 : idm (1 : Fin 4) 2 = qZero := by rfl
@[simp] theorem idme13 : idm (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem idme20 : idm (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem idme21 : idm (2 : Fin 4) 1 = qZero := by rfl
@[simp] theorem idme22 : idm (2 : Fin 4) 2 = qOne := by rfl
@[simp] theorem idme23 : idm (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem idme30 : idm (3 : Fin 4) 0 = qZero := by rfl
@[simp] theorem idme31 : idm (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem idme32 : idm (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem idme33 : idm (3 : Fin 4) 3 = qOne := by rfl

@[simp] theorem xw2me00 : xw2m (0 : Fin 4) 0 = qZero := by rfl
@[simp] theorem xw2me01 : xw2m (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem xw2me02 : xw2m (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem xw2me03 : xw2m (0 : Fin 4) 3 = qZero := by rfl
@[simp] theorem xw2me10 : xw2m (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem xw2me11 : xw2m (1 : Fin 4) 1 = qOne := by rfl
@[simp] theorem xw2me12 : xw2m (1 : Fin 4) 2 = qNeg qOne := by rfl
@[simp] theorem xw2me13 : xw2m (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem xw2me20 : xw2m (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem xw2me21 : xw2m (2 : Fin 4) 1 = qNeg qOne := by rfl
@[simp] theorem xw2me22 : xw2m (2 : Fin 4) 2 = qOne := by rfl
@[simp] theorem xw2me23 : xw2m (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem xw2me30 : xw2m (3 : Fin 4) 0 = qZero := by rfl
@[simp] theorem xw2me31 : xw2m (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem xw2me32 : xw2m (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem xw2me33 : xw2m (3 : Fin 4) 3 = qOfInt 2 := by rfl

@[simp] theorem e00me00 : e00m (0 : Fin 4) 0 = qOne := by rfl
@[simp] theorem e00me01 : e00m (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem e00me02 : e00m (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem e00me03 : e00m (0 : Fin 4) 3 = qZero := by rfl
@[simp] theorem e00me10 : e00m (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem e00me11 : e00m (1 : Fin 4) 1 = qZero := by rfl
@[simp] theorem e00me12 : e00m (1 : Fin 4) 2 = qZero := by rfl
@[simp] theorem e00me13 : e00m (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem e00me20 : e00m (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem e00me21 : e00m (2 : Fin 4) 1 = qZero := by rfl
@[simp] theorem e00me22 : e00m (2 : Fin 4) 2 = qZero := by rfl
@[simp] theorem e00me23 : e00m (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem e00me30 : e00m (3 : Fin 4) 0 = qZero := by rfl
@[simp] theorem e00me31 : e00m (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem e00me32 : e00m (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem e00me33 : e00m (3 : Fin 4) 3 = qZero := by rfl

@[simp] theorem dme00 : dm (0 : Fin 4) 0 = qOne := by rfl
@[simp] theorem dme01 : dm (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem dme02 : dm (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem dme03 : dm (0 : Fin 4) 3 = qZero := by rfl
@[simp] theorem dme10 : dm (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem dme11 : dm (1 : Fin 4) 1 = qZero := by rfl
@[simp] theorem dme12 : dm (1 : Fin 4) 2 = qZero := by rfl
@[simp] theorem dme13 : dm (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem dme20 : dm (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem dme21 : dm (2 : Fin 4) 1 = qZero := by rfl
@[simp] theorem dme22 : dm (2 : Fin 4) 2 = qZero := by rfl
@[simp] theorem dme23 : dm (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem dme30 : dm (3 : Fin 4) 0 = qZero := by rfl
@[simp] theorem dme31 : dm (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem dme32 : dm (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem dme33 : dm (3 : Fin 4) 3 = qOne := by rfl

@[simp] theorem uj1e00 (C S : RatV3) : uj1 C S 0 0 = qAdd C qOne := by rfl
@[simp] theorem uj1e01 (C S : RatV3) : uj1 C S 0 1 = S := by rfl
@[simp] theorem uj1e02 (C S : RatV3) : uj1 C S 0 2 = qNeg S := by rfl
@[simp] theorem uj1e03 (C S : RatV3) : uj1 C S 0 3 = qSub qOne C := by rfl
@[simp] theorem uj1e10 (C S : RatV3) : uj1 C S 1 0 = qNeg S := by rfl
@[simp] theorem uj1e11 (C S : RatV3) : uj1 C S 1 1 = qAdd C qOne := by rfl
@[simp] theorem uj1e12 (C S : RatV3) : uj1 C S 1 2 = qSub qOne C := by rfl
@[simp] theorem uj1e13 (C S : RatV3) : uj1 C S 1 3 = S := by rfl
@[simp] theorem uj1e20 (C S : RatV3) : uj1 C S 2 0 = S := by rfl
@[simp] theorem uj1e21 (C S : RatV3) : uj1 C S 2 1 = qSub qOne C := by rfl
@[simp] theorem uj1e22 (C S : RatV3) : uj1 C S 2 2 = qAdd C qOne := by rfl
@[simp] theorem uj1e23 (C S : RatV3) : uj1 C S 2 3 = qNeg S := by rfl
@[simp] theorem uj1e30 (C S : RatV3) : uj1 C S 3 0 = qSub qOne C := by rfl
@[simp] theorem uj1e31 (C S : RatV3) : uj1 C S 3 1 = S := by rfl
@[simp] theorem uj1e32 (C S : RatV3) : uj1 C S 3 2 = qNeg S := by rfl
@[simp] theorem uj1e33 (C S : RatV3) : uj1 C S 3 3 = qAdd C qOne := by rfl

@[simp] theorem leg1me00 (C s : RatV3) : leg1m C s 0 0 = qMul (qOfInt 4) (qAdd qOne (qMul s s)) := by rfl
@[simp] theorem leg1me01 (C s : RatV3) : leg1m C s 0 1 = qMul (qOfInt 4) (qMul C s) := by rfl
@[simp] theorem leg1me10 (C s : RatV3) : leg1m C s 1 0 = qMul (qOfInt 4) (qMul C s) := by rfl
@[simp] theorem leg1me11 (C s : RatV3) : leg1m C s 1 1 = qMul (qOfInt 4) (qSub qOne (qMul s s)) := by rfl

@[simp] theorem leg2me00 (C s : RatV3) : leg2m C s 0 0 = qMul (qOfInt 4) (qAdd qOne (qMul s s)) := by rfl
@[simp] theorem leg2me01 (C s : RatV3) : leg2m C s 0 1 = qNeg (qMul (qOfInt 4) (qMul C s)) := by rfl
@[simp] theorem leg2me10 (C s : RatV3) : leg2m C s 1 0 = qNeg (qMul (qOfInt 4) (qMul C s)) := by rfl
@[simp] theorem leg2me11 (C s : RatV3) : leg2m C s 1 1 = qMul (qOfInt 4) (qSub qOne (qMul s s)) := by rfl

@[simp] theorem legRme00 (C S : RatV3) : legRm C S 0 0 = qMul (qOfInt 2) (qAdd qOne C) := by rfl
@[simp] theorem legRme01 (C S : RatV3) : legRm C S 0 1 = qMul (qOfInt 2) (qMul C S) := by rfl
@[simp] theorem legRme10 (C S : RatV3) : legRm C S 1 0 = qMul (qOfInt 2) (qMul C S) := by rfl
@[simp] theorem legRme11 (C S : RatV3) : legRm C S 1 1 = qMul (qOfInt 2) (qSub qOne C) := by rfl

@[simp] theorem w3me00 : w3m (0 : Fin 4) 0 = qOne := by rfl
@[simp] theorem w3me01 : w3m (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem w3me02 : w3m (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem w3me03 : w3m (0 : Fin 4) 3 = qZero := by rfl
@[simp] theorem w3me10 : w3m (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem w3me11 : w3m (1 : Fin 4) 1 = qZero := by rfl
@[simp] theorem w3me12 : w3m (1 : Fin 4) 2 = qZero := by rfl
@[simp] theorem w3me13 : w3m (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem w3me20 : w3m (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem w3me21 : w3m (2 : Fin 4) 1 = qZero := by rfl
@[simp] theorem w3me22 : w3m (2 : Fin 4) 2 = qZero := by rfl
@[simp] theorem w3me23 : w3m (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem w3me30 : w3m (3 : Fin 4) 0 = qZero := by rfl
@[simp] theorem w3me31 : w3m (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem w3me32 : w3m (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem w3me33 : w3m (3 : Fin 4) 3 = qNeg qOne := by rfl

@[simp] theorem g1me00 : g1m (0 : Fin 4) 0 = qZero := by rfl
@[simp] theorem g1me01 : g1m (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem g1me02 : g1m (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem g1me03 : g1m (0 : Fin 4) 3 = qOfInt 2 := by rfl
@[simp] theorem g1me10 : g1m (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem g1me11 : g1m (1 : Fin 4) 1 = qZero := by rfl
@[simp] theorem g1me12 : g1m (1 : Fin 4) 2 = qZero := by rfl
@[simp] theorem g1me13 : g1m (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem g1me20 : g1m (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem g1me21 : g1m (2 : Fin 4) 1 = qZero := by rfl
@[simp] theorem g1me22 : g1m (2 : Fin 4) 2 = qZero := by rfl
@[simp] theorem g1me23 : g1m (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem g1me30 : g1m (3 : Fin 4) 0 = qOfInt 2 := by rfl
@[simp] theorem g1me31 : g1m (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem g1me32 : g1m (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem g1me33 : g1m (3 : Fin 4) 3 = qZero := by rfl

@[simp] theorem piV2me00 : piV2m (0 : Fin 4) 0 = qZero := by rfl
@[simp] theorem piV2me01 : piV2m (0 : Fin 4) 1 = qZero := by rfl
@[simp] theorem piV2me02 : piV2m (0 : Fin 4) 2 = qZero := by rfl
@[simp] theorem piV2me03 : piV2m (0 : Fin 4) 3 = qZero := by rfl
@[simp] theorem piV2me10 : piV2m (1 : Fin 4) 0 = qZero := by rfl
@[simp] theorem piV2me11 : piV2m (1 : Fin 4) 1 = qOne := by rfl
@[simp] theorem piV2me12 : piV2m (1 : Fin 4) 2 = qNeg qOne := by rfl
@[simp] theorem piV2me13 : piV2m (1 : Fin 4) 3 = qZero := by rfl
@[simp] theorem piV2me20 : piV2m (2 : Fin 4) 0 = qZero := by rfl
@[simp] theorem piV2me21 : piV2m (2 : Fin 4) 1 = qNeg qOne := by rfl
@[simp] theorem piV2me22 : piV2m (2 : Fin 4) 2 = qOne := by rfl
@[simp] theorem piV2me23 : piV2m (2 : Fin 4) 3 = qZero := by rfl
@[simp] theorem piV2me30 : piV2m (3 : Fin 4) 0 = qZero := by rfl
@[simp] theorem piV2me31 : piV2m (3 : Fin 4) 1 = qZero := by rfl
@[simp] theorem piV2me32 : piV2m (3 : Fin 4) 2 = qZero := by rfl
@[simp] theorem piV2me33 : piV2m (3 : Fin 4) 3 = qZero := by rfl

@[simp] theorem ti00 : tensorIdx2 (0 : Fin 2) 0 = (0 : Fin 4) := by rfl
@[simp] theorem ti01 : tensorIdx2 (0 : Fin 2) 1 = (1 : Fin 4) := by rfl
@[simp] theorem ti10 : tensorIdx2 (1 : Fin 2) 0 = (2 : Fin 4) := by rfl
@[simp] theorem ti11 : tensorIdx2 (1 : Fin 2) 1 = (3 : Fin 4) := by rfl





theorem gen_unit_pdot (C s : RatV3) : mEq (rtm (pdot (u2 C s))) (rtm (rhsM C s)) := by
  intro i j
  simp only [rtm]
  apply gOfRat_congr
  revert i j
  refine fin4_all (motive := fun i => ∀ j : Fin 4, qEq (pdot (u2 C s) i j) (rhsM C s i j)) ?_ ?_ ?_ ?_
  · intro j
    refine fin4_all (motive := fun j => qEq (pdot (u2 C s) 0 j) (rhsM C s 0 j)) ?_ ?_ ?_ ?_ j
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (pdot (u2 C s) 1 j) (rhsM C s 1 j)) ?_ ?_ ?_ ?_ j
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 1))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.neg (RExpr.const 1)))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (pdot (u2 C s) 2 j) (rhsM C s 2 j)) ?_ ?_ ?_ ?_ j
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.neg (RExpr.const 1)))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 1))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (pdot (u2 C s) 3 j) (rhsM C s 3 j)) ?_ ?_ ?_ ?_ j
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [pdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 2))) rfl

theorem gen_unit_qdot (C s : RatV3) : mEq (rtm (qdot (u2 C s))) (rtm (rhsM C s)) := by
  intro i j
  simp only [rtm]
  apply gOfRat_congr
  revert i j
  refine fin4_all (motive := fun i => ∀ j : Fin 4, qEq (qdot (u2 C s) i j) (rhsM C s i j)) ?_ ?_ ?_ ?_
  · intro j
    refine fin4_all (motive := fun j => qEq (qdot (u2 C s) 0 j) (rhsM C s 0 j)) ?_ ?_ ?_ ?_ j
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (qdot (u2 C s) 1 j) (rhsM C s 1 j)) ?_ ?_ ?_ ?_ j
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 1))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.neg (RExpr.const 1)))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (qdot (u2 C s) 2 j) (rhsM C s 2 j)) ?_ ?_ ?_ ?_ j
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.neg (RExpr.const 1)))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 1))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (qdot (u2 C s) 3 j) (rhsM C s 3 j)) ?_ ?_ ?_ ?_ j
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 0))) rfl
    · simp only [qdot, rhsM, Kc]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 4) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) (RExpr.const 2))) rfl

theorem gen_rhoT (C s : RatV3) : mEq (rtm (G4 C s)) (rtm (rhoTsimple C s)) := by
  intro i j
  simp only [rtm]
  apply gOfRat_congr
  revert i j
  refine fin4_all (motive := fun i => ∀ j : Fin 4, qEq (G4 C s i j) (rhoTsimple C s i j)) ?_ ?_ ?_ ?_
  · intro j
    refine fin4_all (motive := fun j => qEq (G4 C s 0 j) (rhoTsimple C s 0 j)) ?_ ?_ ?_ ?_ j
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 1))))) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 1))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (G4 C s 1 j) (rhoTsimple C s 1 j)) ?_ ?_ ?_ ?_ j
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1))))) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (G4 C s 2 j) (rhoTsimple C s 2 j)) ?_ ?_ ?_ ?_ j
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 1))))) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 1))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (G4 C s 3 j) (rhoTsimple C s 3 j)) ?_ ?_ ?_ ?_ j
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.const 2)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))))) (RExpr.const 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) rfl
    · simp only [G4, F1, mulF, transp, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))))) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))) rfl


theorem gen_leg1_00 (C s : RatV3) : qEq (leg1src C s 0 0) (leg1m C s 0 0) := by
  simp only [leg1src, rhoTsimple, leg1m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

theorem gen_leg1_01 (C s : RatV3) : qEq (leg1src C s 0 1) (leg1m C s 0 1) := by
  simp only [leg1src, rhoTsimple, leg1m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl

theorem gen_leg1_10 (C s : RatV3) : qEq (leg1src C s 1 0) (leg1m C s 1 0) := by
  simp only [leg1src, rhoTsimple, leg1m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl

theorem gen_leg1_11 (C s : RatV3) : qEq (leg1src C s 1 1) (qMul (qOfInt 4) (qAdd (qMul s s) (qMul C C))) := by
  simp only [leg1src, rhoTsimple]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) rfl

theorem gen_leg2_00 (C s : RatV3) : qEq (leg2src C s 0 0) (leg2m C s 0 0) := by
  simp only [leg2src, rhoTsimple, leg2m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

theorem gen_leg2_01 (C s : RatV3) : qEq (leg2src C s 0 1) (leg2m C s 0 1) := by
  simp only [leg2src, rhoTsimple, leg2m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) rfl

theorem gen_leg2_10 (C s : RatV3) : qEq (leg2src C s 1 0) (leg2m C s 1 0) := by
  simp only [leg2src, rhoTsimple, leg2m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) rfl

theorem gen_leg2_11 (C s : RatV3) : qEq (leg2src C s 1 1) (qMul (qOfInt 4) (qAdd (qMul s s) (qMul C C))) := by
  simp only [leg2src, rhoTsimple]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) rfl

theorem gen_purdiff1 (C s : RatV3) : qEq (qSub (qAdd (mulF2 (leg1m C s) (leg1m C s) 0 0) (qAdd (mulF2 (leg1m C s) (leg1m C s) 1 1) qZero)) (qMul (qOfInt 32) (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s))))) (qMul (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) (qMul (qOfInt 32) (qMul s s))) := by
  simp only [mulF2, leg1m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.sub (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) (RExpr.const 0))) (RExpr.mul (RExpr.const 32) (RExpr.sub (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) (RExpr.mul (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1)) (RExpr.mul (RExpr.const 32) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

theorem gen_purdiff2 (C s : RatV3) : qEq (qSub (qAdd (mulF2 (leg2m C s) (leg2m C s) 0 0) (qAdd (mulF2 (leg2m C s) (leg2m C s) 1 1) qZero)) (qMul (qOfInt 32) (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s))))) (qMul (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) (qMul (qOfInt 32) (qMul s s))) := by
  simp only [mulF2, leg2m]
  simp
  exact qRing_eq (qenv2 C s) (RExpr.sub (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) (RExpr.const 0))) (RExpr.mul (RExpr.const 32) (RExpr.sub (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) (RExpr.mul (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1)) (RExpr.mul (RExpr.const 32) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl


theorem gen_trRT (C s : RatV3) : qEq (qAdd (rhoTsimple C s 0 0) (qAdd (rhoTsimple C s 1 1) (qAdd (rhoTsimple C s 2 2) (qAdd (rhoTsimple C s 3 3) qZero)))) (qMul (qOfInt 4) (qAdd (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne)) := by
  simp only [rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 4) (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1))) rfl

theorem gen_trPiVT (C s : RatV3) : qEq (qAdd (mulF piV2m (rhoTsimple C s) 0 0) (qAdd (mulF piV2m (rhoTsimple C s) 1 1) (qAdd (mulF piV2m (rhoTsimple C s) 2 2) (qAdd (mulF piV2m (rhoTsimple C s) 3 3) qZero)))) (qMul (qOfInt 16) (qMul s s)) := by
  simp only [mulF, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl

theorem gen_trW3T (C s : RatV3) : qEq (qAdd (mulF w3m (rhoTsimple C s) 0 0) (qAdd (mulF w3m (rhoTsimple C s) 1 1) (qAdd (mulF w3m (rhoTsimple C s) 2 2) (qAdd (mulF w3m (rhoTsimple C s) 3 3) qZero)))) (qMul (qOfInt 4) (qSub qOne (qMul C C))) := by
  simp only [mulF, rhoTsimple]; simp; exact qRing_eq (qenv2 C s) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 2)) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.const 0)))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 2)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 0))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 1))))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))) (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))) (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))))))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) rfl

theorem gen_leg11_diff (C s : RatV3) : qEq (qSub (qAdd (qMul s s) (qMul C C)) (qSub qOne (qMul s s))) (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) := by
  exact qRing_eq (qenv2 C s) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 1)) rfl

theorem gen_ring42 (s : RatV3) : qEq (qMul (qOfInt 4) (qMul (qOfInt 2) (qMul s s))) (qMul (qOfInt 8) (qMul s s)) := by
  exact qRing_eq (qenv1 s) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 8) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl

theorem gen_trPiV2 (C S : RatV3) : qEq (qAdd (mulF piV2m (rho00Tsimple C S) 0 0) (qAdd (mulF piV2m (rho00Tsimple C S) 1 1) (qAdd (mulF piV2m (rho00Tsimple C S) 2 2) (qAdd (mulF piV2m (rho00Tsimple C S) 3 3) qZero)))) (qMul (qOfInt 4) (qMul S S)) := by
  simp only [mulF, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.var 1))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.var 1)))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))))))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl

theorem gen_trW3_2 (C S : RatV3) : qEq (qAdd (mulF w3m (rho00Tsimple C S) 0 0) (qAdd (mulF w3m (rho00Tsimple C S) 1 1) (qAdd (mulF w3m (rho00Tsimple C S) 2 2) (qAdd (mulF w3m (rho00Tsimple C S) 3 3) qZero)))) (qMul (qOfInt 4) C) := by
  simp only [mulF, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.var 1))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.var 1)))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))))))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 4) (RExpr.var 0)) rfl

theorem gen_trG1_2 (C S : RatV3) : qEq (qAdd (mulF g1m (rho00Tsimple C S) 0 0) (qAdd (mulF g1m (rho00Tsimple C S) 1 1) (qAdd (mulF g1m (rho00Tsimple C S) 2 2) (qAdd (mulF g1m (rho00Tsimple C S) 3 3) qZero)))) (qMul (qOfInt 4) (qSub qOne (qMul C C))) := by
  simp only [mulF, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 0) (RExpr.const 1)))) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.var 1))))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.var 1)))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))))))) (RExpr.const 0))))) (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) rfl

theorem gen_ring22 (S : RatV3) : qEq (qMul (qOfInt 2) (qMul (qOfInt 2) (qMul S S))) (qMul (qOfInt 4) (qMul S S)) := by exact qRing_eq (qenv1 S) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl

theorem gen_cons (C : RatV3) : qEq (qAdd (qMul (qMul (qOfInt 4) C) (qMul (qOfInt 4) C)) (qMul (qOfInt 4) (qMul (qOfInt 4) (qSub qOne (qMul C C))))) (qOfInt 16) := by
  exact qRing_eq (qenv1 C) (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))))) (RExpr.const 16) rfl

theorem gen_tangleB (C S : RatV3) : qEq (qSub (qSub (qOfInt 32) (qMul (qOfInt 2) (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))))) (qMul (qOfInt 4) (qMul (qMul (qOfInt 2) (qMul S S)) (qMul (qOfInt 2) (qMul S S))))) qZero := by
  exact qRing_eq (qenv2 C S) (RExpr.sub (RExpr.sub (RExpr.const 32) (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.const 16) (RExpr.mul (RExpr.const 8) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))))) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) (RExpr.const 0) rfl

theorem gen_tangleA (C S : RatV3) : qEq (qSub (qSub (qOfInt 32) (qMul (qOfInt 2) (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))))) (qMul (qMul (qOfInt 4) (qSub qOne (qMul C C))) (qMul (qOfInt 4) (qSub qOne (qMul C C))))) (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne) (qMul (qOfInt 16) (qAdd (qMul S S) (qSub qOne (qMul C C))))) := by
  exact qRing_eq (qenv2 C S) (RExpr.sub (RExpr.sub (RExpr.const 32) (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.const 16) (RExpr.mul (RExpr.const 8) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))))) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))))) (RExpr.mul (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) (RExpr.mul (RExpr.const 16) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))))) rfl

theorem gen_rho00T (C S : RatV3) : mEq (rtm (H2 C S)) (rtm (rho00Tsimple C S)) := by
  intro i j
  simp only [rtm]
  apply gOfRat_congr
  revert i j
  refine fin4_all (motive := fun i => ∀ j : Fin 4, qEq (H2 C S i j) (rho00Tsimple C S i j)) ?_ ?_ ?_ ?_
  · intro j
    refine fin4_all (motive := fun j => qEq (H2 C S 0 j) (rho00Tsimple C S 0 j)) ?_ ?_ ?_ ?_ j
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))))) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.var 1))))) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.neg (RExpr.var 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1)))))) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.var 1)) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1)))))) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (H2 C S 1 j) (rho00Tsimple C S 1 j)) ?_ ?_ ?_ ?_ j
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))))) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.var 1))))) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1)))))) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 1)) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1)))))) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (H2 C S 2 j) (rho00Tsimple C S 2 j)) ?_ ?_ ?_ ?_ j
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))))) (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 0) (RExpr.const 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.var 1))))) (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1)))))) (RExpr.mul (RExpr.var 1) (RExpr.var 1)) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1)))))) (RExpr.mul (RExpr.var 1) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) rfl
  · intro j
    refine fin4_all (motive := fun j => qEq (H2 C S 3 j) (rho00Tsimple C S 3 j)) ?_ ?_ ?_ ?_ j
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))))) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.var 1))))) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1)))))) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.var 1)) rfl
    · simp only [H2, H1, mulF, transp, rho00Tsimple]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 1)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.var 1)) (RExpr.add (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.neg (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0)) (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0))))) (RExpr.add (RExpr.var 0) (RExpr.const 1)))))) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) rfl

theorem gen_legR_01 (C S : RatV3) : qEq (legRsrc C S 0 1) (legRm C S 0 1) := by
  simp only [legRsrc, rho00Tsimple, legRm]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.var 1)) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl

theorem gen_legR_10 (C S : RatV3) : qEq (legRsrc C S 1 0) (legRm C S 1 0) := by
  simp only [legRsrc, rho00Tsimple, legRm]; simp; exact qRing_eq (qenv2 C S) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.neg (RExpr.var 1)))) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl

theorem gen_legR_00diff (C S : RatV3) : qEq (qSub (legRsrc C S 0 0) (legRm C S 0 0)) (qSub (qAdd (qMul C C) (qMul S S)) qOne) := by
  simp only [legRsrc, rho00Tsimple, legRm]; simp; exact qRing_eq (qenv2 C S) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.add (RExpr.var 0) (RExpr.const 1))) (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))) (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.const 1) (RExpr.var 0)))) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) rfl

theorem gen_legR_11diff (C S : RatV3) : qEq (qSub (legRsrc C S 1 1) (legRm C S 1 1)) (qSub (qAdd (qMul C C) (qMul S S)) qOne) := by
  simp only [legRsrc, rho00Tsimple, legRm]; simp; exact qRing_eq (qenv2 C S) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))) (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) rfl

theorem gen_purRdiff (C S : RatV3) : qEq (qSub (qAdd (mulF2 (legRm C S) (legRm C S) 0 0) (qAdd (mulF2 (legRm C S) (legRm C S) 1 1) qZero)) (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S))))) (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne) (qMul (qOfInt 8) (qAdd qOne (qMul S S)))) := by
  simp only [mulF2, legRm]; simp; exact qRing_eq (qenv2 C S) (RExpr.sub (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.const 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))) (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.const 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.const 1) (RExpr.var 0))))) (RExpr.const 0))) (RExpr.sub (RExpr.const 16) (RExpr.mul (RExpr.const 8) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) (RExpr.mul (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) (RExpr.mul (RExpr.const 8) (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) rfl






theorem gen_trG1_ratio_diff (C S : RatV3) :
    qEq (qSub (qMul (qOfInt 4) (qSub qOne (qMul C C)))
              (qMul (qOfInt 2) (qAdd (qSub qOne (qMul C C)) (qMul S S))))
        (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne) (qNeg (qOfInt 2))) := by
  exact qRing_eq (qenv2 C S) (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) (RExpr.mul (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) (RExpr.neg (RExpr.const 2))) rfl

theorem gen_cert_a (eps cE sE chK shK : RatV3) :
    qEq (qSub (qMul sE sE)
          (qSub (qMul (qOfInt 4) eps)
            (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK))))
        (qSub (qSub (qSub (qAdd (qMul cE cE) (qMul sE sE)) qOne)
                (qMul (qSub qOne (qMul (qOfInt 4) eps))
                  (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)))
              (qSub (qMul cE cE)
                (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)))) := by
  exact qRing_eq (qenv5 eps cE sE chK shK) (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 2)) (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.mul (RExpr.var 4) (RExpr.var 4))))) (RExpr.sub (RExpr.sub (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2))) (RExpr.const 1)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.var 3) (RExpr.var 3)) (RExpr.mul (RExpr.var 4) (RExpr.var 4))) (RExpr.const 1)))) (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))) rfl

theorem gen_cert_b1 (eps chK shK : RatV3) :
    qEq (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK))
          (qMul (qOfInt 4) eps))
        (qSub (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne)
              (qMul (qSub qOne (qMul (qOfInt 4) eps))
                (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne))) := by
  exact qRing_eq (qenv3 eps chK shK) (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.mul (RExpr.var 2) (RExpr.var 2))) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2))) (RExpr.const 1)))) rfl

theorem gen_cert_b2 (eps chK shK : RatV3) :
    qEq (qSub (qMul shK shK) (qMul (qMul (qOfInt 4) eps) (qMul chK chK)))
        (qSub (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne)
              (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)) := by
  exact qRing_eq (qenv3 eps chK shK) (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 2)) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2))) (RExpr.const 1))) rfl

theorem gen_cert_c (eps : RatV3) :
    qEq (qSub qOne (qMul (qOfInt 4) (wPair eps)))
        (qMul (qSub qOne (qMul (qOfInt 8) eps))
              (qSub qOne (qMul (qOfInt 8) eps))) := by
  unfold wPair
  exact qRing_eq (qenv1 eps) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))))) (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 8) (RExpr.var 0))) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 8) (RExpr.var 0)))) rfl

theorem gen_cert_d1 (eps muB : RatV3) :
    qEq (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qAdd qOne muB)) qOne)
        (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)) := by
  exact qRing_eq (qenv2 eps muB) (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.add (RExpr.const 1) (RExpr.var 1))) (RExpr.const 1)) (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.var 1)) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) rfl

theorem gen_cert_d2 (eps muB : RatV3) :
    qEq (qSub (qMul (qMul (qAdd qOne muB) (qAdd qOne muB)) (wPair eps)) muB)
        (qMul (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps))
          (qSub (qSub muB qOne)
            (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)))) := by
  unfold wPair
  exact qRing_eq (qenv2 eps muB) (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.add (RExpr.const 1) (RExpr.var 1)) (RExpr.add (RExpr.const 1) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))) (RExpr.var 1)) (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.var 1)) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.sub (RExpr.sub (RExpr.var 1) (RExpr.const 1)) (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) (RExpr.var 1)) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))) rfl





/-! ## qEq algebra helpers -/

theorem qEq_sub_zero_of_qEq {a b : RatV3} (h : qEq a b) : qEq (qSub a b) qZero :=
  qEq_trans (qEq_congr_sub h (qEq_refl b)) (qSub_self b)

theorem qEq_of_sub_zero {a b : RatV3} (h : qEq (qSub a b) qZero) : qEq a b :=
  qEq_trans (qEq_symm (qAdd_sub_cancel a b))
    (qEq_trans (qEq_congr_add h (qEq_refl b)) (qZero_add b))

theorem qEq_sub_of_add {a b c : RatV3} (h : qEq (qAdd a b) c) : qEq (qSub c a) b := by
  have h1 : qEq (qAdd c (qNeg a)) (qAdd (qAdd a b) (qNeg a)) :=
    qEq_congr_add (qEq_symm h) (qEq_refl (qNeg a))
  have h2 : qEq (qAdd (qAdd a b) (qNeg a)) b := by
    exact qRing_eq (fun i => if i = 0 then a else b)
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))
      (RExpr.var 1) rfl
  exact qEq_trans h1 h2

theorem qZero_mul (a : RatV3) : qEq (qMul qZero a) qZero :=
  qEq_trans (qMul_comm qZero a) (qMul_zero a)

theorem qEq_mul_of_sub_zero (k : RatV3) {a b : RatV3} (h : qEq (qSub a b) qZero) :
    qEq (qMul k (qSub a b)) qZero :=
  qEq_trans (qEq_congr_mul (qEq_refl k) h) (qMul_zero k)

theorem mScale_of_qEq_zero (k : RatV3) (h : qEq k qZero) (X : Mat4) :
    mEq (mScale (gOfRat k) X) (mZero 4) := by
  intro i j
  show gEq (gMul (gOfRat k) (X i j)) gZero
  exact bt3_gEq_trans (bt3_gMul_congr (gOfRat_congr h) (bt3_gEq_refl (X i j)))
    (bt3_gMul_zero_l (X i j))

/-! ## Section: the orthogonal Janus wind -/

theorem id4_rtm : mEq I4 (rtm idm) := by decide
theorem xw2_rtm : mEq (mMul Xw Xw) (rtm xw2m) := by decide
theorem piV2_rtm : mEq (mSub I4 S_mat) (rtm piV2m) := by decide
theorem w3_rtm : mEq (QB3.Wv 2) (rtm w3m) := by decide
theorem g1_rtm : mEq G1 (rtm g1m) := by decide

theorem umul_dagger (C s : RatV3) :
    mEq (mMul (Uw C s) (dagger (Uw C s))) (rtm (pdot (u2 C s))) := by
  have hdg : mEq (dagger (Uw C s)) (rtm (transp (u2 C s))) := rtm_dagger (u2 C s)
  have h2 : mEq (mMul (rtm (u2 C s)) (rtm (transp (u2 C s)))) (rtm (pdot (u2 C s))) :=
    rtm_mul (u2 C s) (transp (u2 C s))
  exact bt3_mEq_trans (qb0_mMul_congr (bt3_mEq_refl (rtm (u2 C s))) hdg) h2

theorem udagger_mul (C s : RatV3) :
    mEq (mMul (dagger (Uw C s)) (Uw C s)) (rtm (qdot (u2 C s))) := by
  have hdg : mEq (dagger (Uw C s)) (rtm (transp (u2 C s))) := rtm_dagger (u2 C s)
  have h2 : mEq (mMul (rtm (transp (u2 C s))) (rtm (u2 C s))) (rtm (qdot (u2 C s))) :=
    rtm_mul (transp (u2 C s)) (u2 C s)
  exact bt3_mEq_trans (qb0_mMul_congr hdg (bt3_mEq_refl (rtm (u2 C s)))) h2

theorem rhs_bridge (C s : RatV3) :
    mEq (rtm (rhsM C s))
      (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mScale (gOfRat (Kc C s)) (mMul Xw Xw))) := by
  have h1 : mEq I4 (rtm idm) := id4_rtm
  have h2 : mEq (mMul Xw Xw) (rtm xw2m) := xw2_rtm
  have hA : mEq (mScale (gOfRat (qOfInt 4)) I4) (rtm (fun i j => qMul (qOfInt 4) (idm i j))) :=
    bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) h1) (rtm_scale (qOfInt 4) idm)
  have hB : mEq (mScale (gOfRat (Kc C s)) (mMul Xw Xw))
      (rtm (fun i j => qMul (Kc C s) (xw2m i j))) :=
    bt3_mEq_trans (qb0_mScale_congr (bt3_gEq_refl _) h2) (rtm_scale (Kc C s) xw2m)
  have hAB : mEq (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mScale (gOfRat (Kc C s)) (mMul Xw Xw)))
      (mAdd (rtm (fun i j => qMul (qOfInt 4) (idm i j)))
            (rtm (fun i j => qMul (Kc C s) (xw2m i j)))) :=
    qb0_mAdd_congr hA hB
  have hC : mEq (mAdd (rtm (fun i j => qMul (qOfInt 4) (idm i j)))
            (rtm (fun i j => qMul (Kc C s) (xw2m i j)))) (rtm (rhsM C s)) :=
    rtm_add (fun i j => qMul (qOfInt 4) (idm i j)) (fun i j => qMul (Kc C s) (xw2m i j))
  exact bt3_mEq_trans (bt3_mEq_symm hC) (bt3_mEq_symm hAB)

theorem unitarity (C s : RatV3) :
    mEq (mMul (Uw C s) (dagger (Uw C s)))
      (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mScale (gOfRat (Kc C s)) (mMul Xw Xw))) :=
  bt3_mEq_trans (umul_dagger C s) (bt3_mEq_trans (gen_unit_pdot C s) (rhs_bridge C s))

theorem unitarity2 (C s : RatV3) :
    mEq (mMul (dagger (Uw C s)) (Uw C s))
      (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mScale (gOfRat (Kc C s)) (mMul Xw Xw))) :=
  bt3_mEq_trans (udagger_mul C s) (bt3_mEq_trans (gen_unit_qdot C s) (rhs_bridge C s))

theorem Kc_zero_of_pell (C s : RatV3) (h : pell C s) : qEq (Kc C s) qZero := by
  have hp : qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne := by
    unfold pell at h; exact h
  have h1 : qEq (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) qZero :=
    qEq_sub_zero_of_qEq hp
  unfold Kc
  exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 2)) h1) (qMul_zero (qOfInt 2))

theorem unitarity_pell (C s : RatV3) (h : pell C s) :
    mEq (mMul (Uw C s) (dagger (Uw C s))) (mScale (gOfRat (qOfInt 4)) I4) := by
  have hk := Kc_zero_of_pell C s h
  have hzero : mEq (mScale (gOfRat (Kc C s)) (mMul Xw Xw)) (mZero 4) :=
    mScale_of_qEq_zero (Kc C s) hk (mMul Xw Xw)
  have h1 : mEq (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mScale (gOfRat (Kc C s)) (mMul Xw Xw)))
      (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mZero 4)) :=
    qb0_mAdd_congr (bt3_mEq_refl _) hzero
  exact bt3_mEq_trans (unitarity C s)
    (bt3_mEq_trans h1 (qb0_mAdd_m_zero (mScale (gOfRat (qOfInt 4)) I4)))

theorem unitarity2_pell (C s : RatV3) (h : pell C s) :
    mEq (mMul (dagger (Uw C s)) (Uw C s)) (mScale (gOfRat (qOfInt 4)) I4) := by
  have hk := Kc_zero_of_pell C s h
  have hzero : mEq (mScale (gOfRat (Kc C s)) (mMul Xw Xw)) (mZero 4) :=
    mScale_of_qEq_zero (Kc C s) hk (mMul Xw Xw)
  have h1 : mEq (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mScale (gOfRat (Kc C s)) (mMul Xw Xw)))
      (mAdd (mScale (gOfRat (qOfInt 4)) I4) (mZero 4)) :=
    qb0_mAdd_congr (bt3_mEq_refl _) hzero
  exact bt3_mEq_trans (unitarity2 C s)
    (bt3_mEq_trans h1 (qb0_mAdd_m_zero (mScale (gOfRat (qOfInt 4)) I4)))

theorem rhoT_mEq (C s : RatV3) :
    mEq (rhoT C s) (rtm (rhoTsimple C s)) := by
  have h1 : mEq (mMul (Uw C s) rhoM) (rtm (F1 C s)) := rtm_mul (u2 C s) dm
  have h2 : mEq (dagger (Uw C s)) (rtm (transp (u2 C s))) := rtm_dagger (u2 C s)
  have h3 : mEq (rhoT C s) (mMul (rtm (F1 C s)) (rtm (transp (u2 C s)))) := by
    unfold rhoT
    exact qb0_mMul_congr h1 h2
  have h4 : mEq (mMul (rtm (F1 C s)) (rtm (transp (u2 C s)))) (rtm (G4 C s)) :=
    rtm_mul (F1 C s) (transp (u2 C s))
  have h5 : mEq (rtm (G4 C s)) (rtm (rhoTsimple C s)) := gen_rhoT C s
  exact bt3_mEq_trans h3 (bt3_mEq_trans h4 h5)

theorem trRT_gEq (C s : RatV3) :
    gEq (tr4 (rhoT C s))
      (gOfRat (qMul (qOfInt 4)
        (qAdd (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne))) := by
  have h1 : gEq (tr4 (rhoT C s)) (tr4 (rtm (rhoTsimple C s))) := qb0_mTr_congr (rhoT_mEq C s)
  have h2 : gEq (tr4 (rtm (rhoTsimple C s)))
      (gOfRat (qAdd (rhoTsimple C s 0 0)
        (qAdd (rhoTsimple C s 1 1)
          (qAdd (rhoTsimple C s 2 2) (qAdd (rhoTsimple C s 3 3) qZero))))) :=
    tr4_rtm (rhoTsimple C s)
  exact bt3_gEq_trans (bt3_gEq_trans h1 h2) (gOfRat_congr (gen_trRT C s))

theorem qhalf16 (s : RatV3) :
    qEq (qMul qHalf (qMul (qOfInt 16) (qMul s s))) (qMul (qOfInt 8) (qMul s s)) := by
  have h1 : qEq (qMul (qMul qHalf (qOfInt 16)) (qMul s s)) (qMul (qOfInt 8) (qMul s s)) :=
    qEq_congr_mul (by decide) (qEq_refl (qMul s s))
  exact qEq_trans (qEq_symm (qMul_assoc qHalf (qOfInt 16) (qMul s s))) h1

theorem trPiVT_gEq (C s : RatV3) :
    gEq (tr4 (mMul PiV (rhoT C s))) (gOfRat (qMul (qOfInt 8) (qMul s s))) := by
  have hA : mEq (mMul PiV (rhoT C s))
      (mScale gHalf (mMul (mSub I4 S_mat) (rhoT C s))) :=
    qb0_mMul_scale_m_l gHalf (mSub I4 S_mat) (rhoT C s)
  have hB : gEq (tr4 (mMul PiV (rhoT C s)))
      (gMul gHalf (tr4 (mMul (mSub I4 S_mat) (rhoT C s)))) :=
    bt3_gEq_trans (qb0_mTr_congr hA) (qb0_mTr_scale gHalf (mMul (mSub I4 S_mat) (rhoT C s)))
  have hY : mEq (mSub I4 S_mat) (rtm piV2m) := piV2_rtm
  have hC : mEq (mMul (mSub I4 S_mat) (rhoT C s))
      (mMul (rtm piV2m) (rtm (rhoTsimple C s))) :=
    qb0_mMul_congr hY (rhoT_mEq C s)
  have hD : mEq (mMul (rtm piV2m) (rtm (rhoTsimple C s)))
      (rtm (mulF piV2m (rhoTsimple C s))) :=
    rtm_mul piV2m (rhoTsimple C s)
  have hE : gEq (tr4 (mMul (mSub I4 S_mat) (rhoT C s)))
      (tr4 (rtm (mulF piV2m (rhoTsimple C s)))) :=
    bt3_gEq_trans (qb0_mTr_congr hC) (qb0_mTr_congr hD)
  have hF : gEq (tr4 (rtm (mulF piV2m (rhoTsimple C s))))
      (gOfRat (qAdd (mulF piV2m (rhoTsimple C s) 0 0)
        (qAdd (mulF piV2m (rhoTsimple C s) 1 1)
          (qAdd (mulF piV2m (rhoTsimple C s) 2 2)
            (qAdd (mulF piV2m (rhoTsimple C s) 3 3) qZero))))) :=
    tr4_rtm (mulF piV2m (rhoTsimple C s))
  exact bt3_gEq_trans hB
    (bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl gHalf)
        (bt3_gEq_trans (bt3_gEq_trans hE hF) (gOfRat_congr (gen_trPiVT C s))))
      (bt3_gEq_trans (gOfRat_mul qHalf (qMul (qOfInt 16) (qMul s s)))
        (gOfRat_congr (qhalf16 s))))

theorem trW3T_gEq (C s : RatV3) :
    gEq (tr4 (mMul (QB3.Wv 2) (rhoT C s)))
      (gOfRat (qMul (qOfInt 4) (qSub qOne (qMul C C)))) := by
  have hW : mEq (QB3.Wv 2) (rtm w3m) := w3_rtm
  have hC : mEq (mMul (QB3.Wv 2) (rhoT C s)) (mMul (rtm w3m) (rtm (rhoTsimple C s))) :=
    qb0_mMul_congr hW (rhoT_mEq C s)
  have hD : mEq (mMul (rtm w3m) (rtm (rhoTsimple C s)))
      (rtm (mulF w3m (rhoTsimple C s))) :=
    rtm_mul w3m (rhoTsimple C s)
  have hE : gEq (tr4 (mMul (QB3.Wv 2) (rhoT C s)))
      (gOfRat (qAdd (mulF w3m (rhoTsimple C s) 0 0)
        (qAdd (mulF w3m (rhoTsimple C s) 1 1)
          (qAdd (mulF w3m (rhoTsimple C s) 2 2)
            (qAdd (mulF w3m (rhoTsimple C s) 3 3) qZero))))) :=
    bt3_gEq_trans (qb0_mTr_congr hC)
      (bt3_gEq_trans (qb0_mTr_congr hD) (tr4_rtm (mulF w3m (rhoTsimple C s))))
  exact bt3_gEq_trans hE (gOfRat_congr (gen_trW3T C s))


theorem leg11_base (C s : RatV3) (h : pell C s) :
    qEq (qAdd (qMul s s) (qMul C C)) (qSub qOne (qMul s s)) := by
  have hd := gen_leg11_diff C s
  have hp : qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne := by
    unfold pell at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) qZero :=
    qEq_sub_zero_of_qEq hp
  exact qEq_of_sub_zero (qEq_trans hd hz)

theorem leg1_entry (C s : RatV3) (h : pell C s) :
    ∀ i j : Fin 2, qEq (leg1src C s i j) (leg1m C s i j) := by
  intro i j
  revert i j
  refine fin2_all (motive := fun i => ∀ j : Fin 2, qEq (leg1src C s i j) (leg1m C s i j)) ?_ ?_
  · intro j
    refine fin2_all (motive := fun j => qEq (leg1src C s 0 j) (leg1m C s 0 j)) ?_ ?_ j
    · exact gen_leg1_00 C s
    · exact gen_leg1_01 C s
  · intro j
    refine fin2_all (motive := fun j => qEq (leg1src C s 1 j) (leg1m C s 1 j)) ?_ ?_ j
    · exact gen_leg1_10 C s
    · rw [leg1me11]
      exact qEq_trans (gen_leg1_11 C s)
        (qEq_congr_mul (qEq_refl (qOfInt 4)) (leg11_base C s h))

theorem leg2_entry (C s : RatV3) (h : pell C s) :
    ∀ i j : Fin 2, qEq (leg2src C s i j) (leg2m C s i j) := by
  intro i j
  revert i j
  refine fin2_all (motive := fun i => ∀ j : Fin 2, qEq (leg2src C s i j) (leg2m C s i j)) ?_ ?_
  · intro j
    refine fin2_all (motive := fun j => qEq (leg2src C s 0 j) (leg2m C s 0 j)) ?_ ?_ j
    · exact gen_leg2_00 C s
    · exact gen_leg2_01 C s
  · intro j
    refine fin2_all (motive := fun j => qEq (leg2src C s 1 j) (leg2m C s 1 j)) ?_ ?_ j
    · exact gen_leg2_10 C s
    · rw [leg2me11]
      exact qEq_trans (gen_leg2_11 C s)
        (qEq_congr_mul (qEq_refl (qOfInt 4)) (leg11_base C s h))

theorem leg1_mEq (C s : RatV3) (h : pell C s) :
    mEq (pTrace2 (rhoT C s)) (leg1 C s) := by
  have hA : mEq (pTrace2 (rhoT C s)) (pTrace2 (rtm (rhoTsimple C s))) := by
    intro i j
    exact bt3_gAdd_congr (rhoT_mEq C s (tensorIdx2 i 0) (tensorIdx2 j 0))
      (rhoT_mEq C s (tensorIdx2 i 1) (tensorIdx2 j 1))
  have hB : mEq (pTrace2 (rtm (rhoTsimple C s))) (rtm2 (leg1src C s)) :=
    pTrace2_rtm (rhoTsimple C s)
  have hC : mEq (rtm2 (leg1src C s)) (leg1 C s) := by
    intro i j
    show gEq (gOfRat (leg1src C s i j)) (gOfRat (leg1m C s i j))
    exact gOfRat_congr (leg1_entry C s h i j)
  exact mEq_trans_g hA (mEq_trans_g hB hC)

theorem leg2_mEq (C s : RatV3) (h : pell C s) :
    mEq (pTrace1 (rhoT C s)) (leg2 C s) := by
  have hA : mEq (pTrace1 (rhoT C s)) (pTrace1 (rtm (rhoTsimple C s))) := by
    intro i j
    exact bt3_gAdd_congr (rhoT_mEq C s (tensorIdx2 0 i) (tensorIdx2 0 j))
      (rhoT_mEq C s (tensorIdx2 1 i) (tensorIdx2 1 j))
  have hB : mEq (pTrace1 (rtm (rhoTsimple C s))) (rtm2 (leg2src C s)) :=
    pTrace1_rtm (rhoTsimple C s)
  have hC : mEq (rtm2 (leg2src C s)) (leg2 C s) := by
    intro i j
    show gEq (gOfRat (leg2src C s i j)) (gOfRat (leg2m C s i j))
    exact gOfRat_congr (leg2_entry C s h i j)
  exact mEq_trans_g hA (mEq_trans_g hB hC)

theorem purity1 (C s : RatV3) (h : pell C s) :
    gEq (mTr (mMul (pTrace2 (rhoT C s)) (pTrace2 (rhoT C s))))
      (gOfRat (qMul (qOfInt 32)
        (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s))))) := by
  have hm : mEq (mMul (pTrace2 (rhoT C s)) (pTrace2 (rhoT C s)))
      (mMul (leg1 C s) (leg1 C s)) := m2_mul_congr (leg1_mEq C s h) (leg1_mEq C s h)
  have h1 : gEq (mTr (mMul (pTrace2 (rhoT C s)) (pTrace2 (rhoT C s))))
      (mTr (mMul (leg1 C s) (leg1 C s))) := mTr_congr2 hm
  have h2 : mEq (mMul (leg1 C s) (leg1 C s))
      (rtm2 (mulF2 (leg1m C s) (leg1m C s))) :=
    rtm2_mul (leg1m C s) (leg1m C s)
  have h3 : gEq (mTr (mMul (leg1 C s) (leg1 C s)))
      (gOfRat (qAdd (mulF2 (leg1m C s) (leg1m C s) 0 0)
        (qAdd (mulF2 (leg1m C s) (leg1m C s) 1 1) qZero))) :=
    bt3_gEq_trans (mTr_congr2 h2) (mTr_rtm2 (mulF2 (leg1m C s) (leg1m C s)))
  have hp : qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne := by
    unfold pell at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) qZero :=
    qEq_sub_zero_of_qEq hp
  have hD : qEq (qMul (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne)
        (qMul (qOfInt 32) (qMul s s))) qZero :=
    qEq_trans (qEq_congr_mul hz (qEq_refl (qMul (qOfInt 32) (qMul s s)))) (qZero_mul _)
  have hPUR : qEq (qAdd (mulF2 (leg1m C s) (leg1m C s) 0 0)
        (qAdd (mulF2 (leg1m C s) (leg1m C s) 1 1) qZero))
      (qMul (qOfInt 32) (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s)))) :=
    qEq_of_sub_zero (qEq_trans (gen_purdiff1 C s) hD)
  exact bt3_gEq_trans (bt3_gEq_trans h1 h3) (gOfRat_congr hPUR)

theorem purity2 (C s : RatV3) (h : pell C s) :
    gEq (mTr (mMul (pTrace1 (rhoT C s)) (pTrace1 (rhoT C s))))
      (gOfRat (qMul (qOfInt 32)
        (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s))))) := by
  have hm : mEq (mMul (pTrace1 (rhoT C s)) (pTrace1 (rhoT C s)))
      (mMul (leg2 C s) (leg2 C s)) := m2_mul_congr (leg2_mEq C s h) (leg2_mEq C s h)
  have h1 : gEq (mTr (mMul (pTrace1 (rhoT C s)) (pTrace1 (rhoT C s))))
      (mTr (mMul (leg2 C s) (leg2 C s))) := mTr_congr2 hm
  have h2 : mEq (mMul (leg2 C s) (leg2 C s))
      (rtm2 (mulF2 (leg2m C s) (leg2m C s))) :=
    rtm2_mul (leg2m C s) (leg2m C s)
  have h3 : gEq (mTr (mMul (leg2 C s) (leg2 C s)))
      (gOfRat (qAdd (mulF2 (leg2m C s) (leg2m C s) 0 0)
        (qAdd (mulF2 (leg2m C s) (leg2m C s) 1 1) qZero))) :=
    bt3_gEq_trans (mTr_congr2 h2) (mTr_rtm2 (mulF2 (leg2m C s) (leg2m C s)))
  have hp : qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne := by
    unfold pell at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne) qZero :=
    qEq_sub_zero_of_qEq hp
  have hD : qEq (qMul (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne)
        (qMul (qOfInt 32) (qMul s s))) qZero :=
    qEq_trans (qEq_congr_mul hz (qEq_refl (qMul (qOfInt 32) (qMul s s)))) (qZero_mul _)
  have hPUR : qEq (qAdd (mulF2 (leg2m C s) (leg2m C s) 0 0)
        (qAdd (mulF2 (leg2m C s) (leg2m C s) 1 1) qZero))
      (qMul (qOfInt 32) (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s)))) :=
    qEq_of_sub_zero (qEq_trans (gen_purdiff2 C s) hD)
  exact bt3_gEq_trans (bt3_gEq_trans h1 h3) (gOfRat_congr hPUR)

theorem trRT_pell (C s : RatV3) (h : pell C s) :
    gEq (tr4 (rhoT C s)) (gOfRat (qOfInt 8)) := by
  have hp : qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne := by
    unfold pell at h; exact h
  have h1 : qEq (qAdd (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne)
      (qAdd qOne qOne) := qEq_congr_add hp (qEq_refl qOne)
  have h2 : qEq (qAdd qOne qOne) (qOfInt 2) := by decide
  have h3 : qEq (qMul (qOfInt 4)
        (qAdd (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne))
      (qMul (qOfInt 4) (qOfInt 2)) :=
    qEq_congr_mul (qEq_refl (qOfInt 4)) (qEq_trans h1 h2)
  have h4 : qEq (qMul (qOfInt 4) (qOfInt 2)) (qOfInt 8) := by decide
  exact bt3_gEq_trans (trRT_gEq C s) (gOfRat_congr (qEq_trans h3 h4))

theorem trW3_eq_trPiV_pell (C s : RatV3) (h : pell C s) :
    gEq (tr4 (mMul PiV (rhoT C s))) (tr4 (mMul (QB3.Wv 2) (rhoT C s))) := by
  have hp : qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne := by
    unfold pell at h; exact h
  have hsub : qEq (qSub qOne (qMul C C)) (qMul (qOfInt 2) (qMul s s)) := qEq_sub_of_add hp
  have hc : qEq (qMul (qOfInt 4) (qSub qOne (qMul C C))) (qMul (qOfInt 8) (qMul s s)) :=
    qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 4)) hsub) (gen_ring42 s)
  exact bt3_gEq_trans (trPiVT_gEq C s)
    (bt3_gEq_trans (gOfRat_congr (qEq_symm hc)) (bt3_gEq_symm (trW3T_gEq C s)))

theorem pell_10 : pell qOne qZero := by unfold pell; decide
theorem pell_7_4 : pell q7d9 q4d9 := by unfold pell; decide
theorem pell_1_2 : pell q1d3 q2d3 := by unfold pell; decide
theorem witPiV_10 : qEq (tr4R (mMul PiV (rhoT qOne qZero))) qZero := by decide
theorem witPiV_7_4 : qEq (tr4R (mMul PiV (rhoT q7d9 q4d9))) (⟨128, 81, by decide⟩ : RatV3) := by decide
theorem witPiV_1_2 : qEq (tr4R (mMul PiV (rhoT q1d3 q2d3))) (⟨32, 9, by decide⟩ : RatV3) := by decide

theorem gen_xw_dagger : mEq (dagger Xw) Xw := by decide
theorem gen_xw_cube : mEq (mMul Xw (mMul Xw Xw)) (mScale (gOfRat (qOfInt 2)) Xw) := by decide
theorem gen_xw_tr : gEq (tr4 (mMul Xw Xw)) (gOfRat (qOfInt 4)) := by decide

theorem QB10_orthogonal_janus_wind_kerr_lock :
    QB10_orthogonal_janus_wind_kerr_lock_stmt := by
  unfold QB10_orthogonal_janus_wind_kerr_lock_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gen_xw_dagger
  · exact gen_xw_cube
  · exact gen_xw_tr
  · intro C s; exact unitarity C s
  · intro C s h; exact unitarity_pell C s h
  · intro C s h; exact unitarity2_pell C s h
  · intro C s; exact trRT_gEq C s
  · intro C s; exact trPiVT_gEq C s
  · intro C s; exact trW3T_gEq C s
  · intro C s h; exact trRT_pell C s h
  · intro C s h; exact trW3_eq_trPiV_pell C s h
  · intro C s h; exact leg1_mEq C s h
  · intro C s h; exact leg2_mEq C s h
  · intro C s h; exact purity1 C s h
  · intro C s h; exact purity2 C s h
  · exact pell_10
  · exact pell_7_4
  · exact pell_1_2
  · exact witPiV_10
  · exact witPiV_7_4
  · exact witPiV_1_2

/-! ## Section: the Kerr-to-shear state -/

theorem rho00T_mEq (C S : RatV3) :
    mEq (rho00T C S) (rtm (rho00Tsimple C S)) := by
  have h1 : mEq (mMul (UJ1c C S) rho00) (rtm (H1 C S)) := rtm_mul (uj1 C S) e00m
  have h2 : mEq (dagger (UJ1c C S)) (rtm (transp (uj1 C S))) := rtm_dagger (uj1 C S)
  have h3 : mEq (rho00T C S) (mMul (rtm (H1 C S)) (rtm (transp (uj1 C S)))) := by
    unfold rho00T
    exact qb0_mMul_congr h1 h2
  have h4 : mEq (mMul (rtm (H1 C S)) (rtm (transp (uj1 C S)))) (rtm (H2 C S)) :=
    rtm_mul (H1 C S) (transp (uj1 C S))
  have h5 : mEq (rtm (H2 C S)) (rtm (rho00Tsimple C S)) := gen_rho00T C S
  exact bt3_mEq_trans h3 (bt3_mEq_trans h4 h5)

theorem qhalf4 (S : RatV3) :
    qEq (qMul qHalf (qMul (qOfInt 4) (qMul S S))) (qMul (qOfInt 2) (qMul S S)) := by
  have h1 : qEq (qMul (qMul qHalf (qOfInt 4)) (qMul S S)) (qMul (qOfInt 2) (qMul S S)) :=
    qEq_congr_mul (by decide) (qEq_refl (qMul S S))
  exact qEq_trans (qEq_symm (qMul_assoc qHalf (qOfInt 4) (qMul S S))) h1

theorem trPiV2_gEq (C S : RatV3) :
    gEq (tr4 (mMul PiV (rho00T C S))) (gOfRat (qMul (qOfInt 2) (qMul S S))) := by
  have hA : mEq (mMul PiV (rho00T C S))
      (mScale gHalf (mMul (mSub I4 S_mat) (rho00T C S))) :=
    qb0_mMul_scale_m_l gHalf (mSub I4 S_mat) (rho00T C S)
  have hB : gEq (tr4 (mMul PiV (rho00T C S)))
      (gMul gHalf (tr4 (mMul (mSub I4 S_mat) (rho00T C S)))) :=
    bt3_gEq_trans (qb0_mTr_congr hA) (qb0_mTr_scale gHalf (mMul (mSub I4 S_mat) (rho00T C S)))
  have hC : mEq (mMul (mSub I4 S_mat) (rho00T C S))
      (mMul (rtm piV2m) (rtm (rho00Tsimple C S))) :=
    qb0_mMul_congr piV2_rtm (rho00T_mEq C S)
  have hD : mEq (mMul (rtm piV2m) (rtm (rho00Tsimple C S)))
      (rtm (mulF piV2m (rho00Tsimple C S))) :=
    rtm_mul piV2m (rho00Tsimple C S)
  have hE : gEq (tr4 (mMul (mSub I4 S_mat) (rho00T C S)))
      (tr4 (rtm (mulF piV2m (rho00Tsimple C S)))) :=
    bt3_gEq_trans (qb0_mTr_congr hC) (qb0_mTr_congr hD)
  have hF : gEq (tr4 (rtm (mulF piV2m (rho00Tsimple C S))))
      (gOfRat (qAdd (mulF piV2m (rho00Tsimple C S) 0 0)
        (qAdd (mulF piV2m (rho00Tsimple C S) 1 1)
          (qAdd (mulF piV2m (rho00Tsimple C S) 2 2)
            (qAdd (mulF piV2m (rho00Tsimple C S) 3 3) qZero))))) :=
    tr4_rtm (mulF piV2m (rho00Tsimple C S))
  have hM : gEq (tr4 (mMul (mSub I4 S_mat) (rho00T C S)))
      (gOfRat (qMul (qOfInt 4) (qMul S S))) :=
    bt3_gEq_trans (bt3_gEq_trans hE hF) (gOfRat_congr (gen_trPiV2 C S))
  exact bt3_gEq_trans hB
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gHalf) hM)
      (bt3_gEq_trans (gOfRat_mul qHalf (qMul (qOfInt 4) (qMul S S)))
        (gOfRat_congr (qhalf4 S))))

theorem trW3_2_gEq (C S : RatV3) :
    gEq (tr4 (mMul (QB3.Wv 2) (rho00T C S))) (gOfRat (qMul (qOfInt 4) C)) := by
  have hC : mEq (mMul (QB3.Wv 2) (rho00T C S)) (mMul (rtm w3m) (rtm (rho00Tsimple C S))) :=
    qb0_mMul_congr w3_rtm (rho00T_mEq C S)
  have hD : mEq (mMul (rtm w3m) (rtm (rho00Tsimple C S)))
      (rtm (mulF w3m (rho00Tsimple C S))) :=
    rtm_mul w3m (rho00Tsimple C S)
  have hE : gEq (tr4 (mMul (QB3.Wv 2) (rho00T C S)))
      (gOfRat (qAdd (mulF w3m (rho00Tsimple C S) 0 0)
        (qAdd (mulF w3m (rho00Tsimple C S) 1 1)
          (qAdd (mulF w3m (rho00Tsimple C S) 2 2)
            (qAdd (mulF w3m (rho00Tsimple C S) 3 3) qZero))))) :=
    bt3_gEq_trans (qb0_mTr_congr hC)
      (bt3_gEq_trans (qb0_mTr_congr hD) (tr4_rtm (mulF w3m (rho00Tsimple C S))))
  exact bt3_gEq_trans hE (gOfRat_congr (gen_trW3_2 C S))

theorem trG1_2_gEq (C S : RatV3) :
    gEq (tr4 (mMul G1 (rho00T C S)))
      (gOfRat (qMul (qOfInt 4) (qSub qOne (qMul C C)))) := by
  have hC : mEq (mMul G1 (rho00T C S)) (mMul (rtm g1m) (rtm (rho00Tsimple C S))) :=
    qb0_mMul_congr g1_rtm (rho00T_mEq C S)
  have hD : mEq (mMul (rtm g1m) (rtm (rho00Tsimple C S)))
      (rtm (mulF g1m (rho00Tsimple C S))) :=
    rtm_mul g1m (rho00Tsimple C S)
  have hE : gEq (tr4 (mMul G1 (rho00T C S)))
      (gOfRat (qAdd (mulF g1m (rho00Tsimple C S) 0 0)
        (qAdd (mulF g1m (rho00Tsimple C S) 1 1)
          (qAdd (mulF g1m (rho00Tsimple C S) 2 2)
            (qAdd (mulF g1m (rho00Tsimple C S) 3 3) qZero))))) :=
    bt3_gEq_trans (qb0_mTr_congr hC)
      (bt3_gEq_trans (qb0_mTr_congr hD) (tr4_rtm (mulF g1m (rho00Tsimple C S))))
  exact bt3_gEq_trans hE (gOfRat_congr (gen_trG1_2 C S))

theorem unit_sub (C S : RatV3) (h : unit C S) : qEq (qSub qOne (qMul C C)) (qMul S S) := by
  have hu : qEq (qAdd (qMul C C) (qMul S S)) qOne := by unfold unit at h; exact h
  exact qEq_sub_of_add hu

theorem trG1_2_pell (C S : RatV3) (h : unit C S) :
    gEq (tr4 (mMul G1 (rho00T C S))) (gOfRat (qMul (qOfInt 4) (qMul S S))) := by
  have hs := unit_sub C S h
  have hc : qEq (qMul (qOfInt 4) (qSub qOne (qMul C C))) (qMul (qOfInt 4) (qMul S S)) :=
    qEq_congr_mul (qEq_refl (qOfInt 4)) hs
  exact bt3_gEq_trans (trG1_2_gEq C S) (gOfRat_congr hc)

theorem trG1_ratio_diff (C S : RatV3) :
    qEq (qSub (qMul (qOfInt 4) (qSub qOne (qMul C C)))
              (qMul (qOfInt 2) (qAdd (qSub qOne (qMul C C)) (qMul S S))))
        (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne) (qNeg (qOfInt 2))) := by
  exact gen_trG1_ratio_diff C S

theorem trG1_eq_2trPiV_pell (C S : RatV3) (h : unit C S) :
    gEq (tr4 (mMul G1 (rho00T C S)))
      (gOfRat (qMul (qOfInt 2) (qAdd (qSub qOne (qMul C C)) (qMul S S)))) := by
  have hu : qEq (qAdd (qMul C C) (qMul S S)) qOne := by unfold unit at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul S S)) qOne) qZero := qEq_sub_zero_of_qEq hu
  have hd := trG1_ratio_diff C S
  have hD : qEq (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne) (qNeg (qOfInt 2))) qZero :=
    qEq_trans (qEq_congr_mul hz (qEq_refl (qNeg (qOfInt 2)))) (qZero_mul _)
  have heq : qEq (qMul (qOfInt 4) (qSub qOne (qMul C C)))
      (qMul (qOfInt 2) (qAdd (qSub qOne (qMul C C)) (qMul S S))) :=
    qEq_of_sub_zero (qEq_trans hd hD)
  exact bt3_gEq_trans (trG1_2_gEq C S) (gOfRat_congr heq)

theorem cons_pell (C S : RatV3) :
    qEq (qAdd (qMul (tr4R (mMul (QB3.Wv 2) (rho00T C S)))
                    (tr4R (mMul (QB3.Wv 2) (rho00T C S))))
              (qMul (qOfInt 4) (tr4R (mMul G1 (rho00T C S)))))
        (qOfInt 16) := by
  have hw : qEq (tr4R (mMul (QB3.Wv 2) (rho00T C S))) (qMul (qOfInt 4) C) :=
    (trW3_2_gEq C S).1
  have hg : qEq (tr4R (mMul G1 (rho00T C S)))
      (qMul (qOfInt 4) (qSub qOne (qMul C C))) := (trG1_2_gEq C S).1
  have h1 : qEq (qAdd (qMul (tr4R (mMul (QB3.Wv 2) (rho00T C S)))
                    (tr4R (mMul (QB3.Wv 2) (rho00T C S))))
              (qMul (qOfInt 4) (tr4R (mMul G1 (rho00T C S)))))
        (qAdd (qMul (qMul (qOfInt 4) C) (qMul (qOfInt 4) C))
              (qMul (qOfInt 4) (qMul (qOfInt 4) (qSub qOne (qMul C C))))) :=
    qEq_congr_add (qEq_congr_mul hw hw) (qEq_congr_mul (qEq_refl (qOfInt 4)) hg)
  exact qEq_trans h1 (gen_cons C)

theorem legR_entry (C S : RatV3) (h : unit C S) :
    ∀ i j : Fin 2, qEq (legRsrc C S i j) (legRm C S i j) := by
  have hu : qEq (qAdd (qMul C C) (qMul S S)) qOne := by unfold unit at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul S S)) qOne) qZero := qEq_sub_zero_of_qEq hu
  have h00 : qEq (legRsrc C S 0 0) (legRm C S 0 0) :=
    qEq_of_sub_zero (qEq_trans (gen_legR_00diff C S) hz)
  have h11 : qEq (legRsrc C S 1 1) (legRm C S 1 1) :=
    qEq_of_sub_zero (qEq_trans (gen_legR_11diff C S) hz)
  intro i j
  revert i j
  refine fin2_all (motive := fun i => ∀ j : Fin 2, qEq (legRsrc C S i j) (legRm C S i j)) ?_ ?_
  · intro j
    refine fin2_all (motive := fun j => qEq (legRsrc C S 0 j) (legRm C S 0 j)) ?_ ?_ j
    · exact h00
    · exact gen_legR_01 C S
  · intro j
    refine fin2_all (motive := fun j => qEq (legRsrc C S 1 j) (legRm C S 1 j)) ?_ ?_ j
    · exact gen_legR_10 C S
    · exact h11

theorem legR_mEq (C S : RatV3) (h : unit C S) :
    mEq (pTrace2 (rho00T C S)) (legR C S) := by
  have hA : mEq (pTrace2 (rho00T C S)) (pTrace2 (rtm (rho00Tsimple C S))) := by
    intro i j
    exact bt3_gAdd_congr (rho00T_mEq C S (tensorIdx2 i 0) (tensorIdx2 j 0))
      (rho00T_mEq C S (tensorIdx2 i 1) (tensorIdx2 j 1))
  have hB : mEq (pTrace2 (rtm (rho00Tsimple C S))) (rtm2 (legRsrc C S)) :=
    pTrace2_rtm (rho00Tsimple C S)
  have hC : mEq (rtm2 (legRsrc C S)) (legR C S) := by
    intro i j
    show gEq (gOfRat (legRsrc C S i j)) (gOfRat (legRm C S i j))
    exact gOfRat_congr (legR_entry C S h i j)
  exact mEq_trans_g hA (mEq_trans_g hB hC)

theorem purityR (C S : RatV3) (h : unit C S) :
    gEq (mTr (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))
      (gOfRat (qSub (qOfInt 16)
        (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S))))) := by
  have hm : mEq (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S)))
      (mMul (legR C S) (legR C S)) := m2_mul_congr (legR_mEq C S h) (legR_mEq C S h)
  have h1 : gEq (mTr (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))
      (mTr (mMul (legR C S) (legR C S))) := mTr_congr2 hm
  have h2 : mEq (mMul (legR C S) (legR C S))
      (rtm2 (mulF2 (legRm C S) (legRm C S))) :=
    rtm2_mul (legRm C S) (legRm C S)
  have h3 : gEq (mTr (mMul (legR C S) (legR C S)))
      (gOfRat (qAdd (mulF2 (legRm C S) (legRm C S) 0 0)
        (qAdd (mulF2 (legRm C S) (legRm C S) 1 1) qZero))) :=
    bt3_gEq_trans (mTr_congr2 h2) (mTr_rtm2 (mulF2 (legRm C S) (legRm C S)))
  have hu : qEq (qAdd (qMul C C) (qMul S S)) qOne := by unfold unit at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul S S)) qOne) qZero := qEq_sub_zero_of_qEq hu
  have hD : qEq (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne)
        (qMul (qOfInt 8) (qAdd qOne (qMul S S)))) qZero :=
    qEq_trans (qEq_congr_mul hz (qEq_refl (qMul (qOfInt 8) (qAdd qOne (qMul S S)))))
      (qZero_mul _)
  have hPUR : qEq (qAdd (mulF2 (legRm C S) (legRm C S) 0 0)
        (qAdd (mulF2 (legRm C S) (legRm C S) 1 1) qZero))
      (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))) :=
    qEq_of_sub_zero (qEq_trans (gen_purRdiff C S) hD)
  exact bt3_gEq_trans (bt3_gEq_trans h1 h3) (gOfRat_congr hPUR)

theorem tangle1 (C S : RatV3) (h : unit C S) :
    qEq (qSub (qOfInt 32)
          (qMul (qOfInt 2)
            (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (tr4R (mMul G1 (rho00T C S)))
              (tr4R (mMul G1 (rho00T C S)))) := by
  have hp : qEq (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))
      (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))) :=
    (purityR C S h).1
  have hg : qEq (tr4R (mMul G1 (rho00T C S)))
      (qMul (qOfInt 4) (qSub qOne (qMul C C))) := (trG1_2_gEq C S).1
  have hL : qEq
      (qSub (qOfInt 32) (qMul (qOfInt 2)
        (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
      (qSub (qOfInt 32) (qMul (qOfInt 2)
        (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))))) :=
    qEq_congr_sub (qEq_refl (qOfInt 32)) (qEq_congr_mul (qEq_refl (qOfInt 2)) hp)
  have hR : qEq
      (qMul (tr4R (mMul G1 (rho00T C S))) (tr4R (mMul G1 (rho00T C S))))
      (qMul (qMul (qOfInt 4) (qSub qOne (qMul C C)))
            (qMul (qOfInt 4) (qSub qOne (qMul C C)))) :=
    qEq_congr_mul hg hg
  have hsub : qEq
      (qSub
        (qSub (qOfInt 32) (qMul (qOfInt 2)
          (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (tr4R (mMul G1 (rho00T C S))) (tr4R (mMul G1 (rho00T C S)))))
      (qSub
        (qSub (qOfInt 32) (qMul (qOfInt 2)
          (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S))))))
        (qMul (qMul (qOfInt 4) (qSub qOne (qMul C C)))
              (qMul (qOfInt 4) (qSub qOne (qMul C C))))) :=
    qEq_congr_sub hL hR
  have hu : qEq (qAdd (qMul C C) (qMul S S)) qOne := by unfold unit at h; exact h
  have hz : qEq (qSub (qAdd (qMul C C) (qMul S S)) qOne) qZero := qEq_sub_zero_of_qEq hu
  have hD0 : qEq (qMul (qSub (qAdd (qMul C C) (qMul S S)) qOne)
        (qMul (qOfInt 16) (qAdd (qMul S S) (qSub qOne (qMul C C))))) qZero :=
    qEq_trans (qEq_congr_mul hz (qEq_refl (qMul (qOfInt 16)
      (qAdd (qMul S S) (qSub qOne (qMul C C)))))) (qZero_mul _)
  have hmain := gen_tangleA C S
  have hz2 : qEq
      (qSub
        (qSub (qOfInt 32) (qMul (qOfInt 2)
          (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (tr4R (mMul G1 (rho00T C S))) (tr4R (mMul G1 (rho00T C S))))) qZero :=
    qEq_trans (qEq_trans hsub hmain) hD0
  exact qEq_of_sub_zero hz2

theorem tangle2 (C S : RatV3) (h : unit C S) :
    qEq (qSub (qOfInt 32)
          (qMul (qOfInt 2)
            (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (qOfInt 4)
          (qMul (tr4R (mMul PiV (rho00T C S)))
                (tr4R (mMul PiV (rho00T C S))))) := by
  have hp : qEq (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))
      (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))) :=
    (purityR C S h).1
  have hpi : qEq (tr4R (mMul PiV (rho00T C S))) (qMul (qOfInt 2) (qMul S S)) :=
    (trPiV2_gEq C S).1
  have hL : qEq
      (qSub (qOfInt 32) (qMul (qOfInt 2)
        (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
      (qSub (qOfInt 32) (qMul (qOfInt 2)
        (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))))) :=
    qEq_congr_sub (qEq_refl (qOfInt 32)) (qEq_congr_mul (qEq_refl (qOfInt 2)) hp)
  have hR : qEq
      (qMul (qOfInt 4) (qMul (tr4R (mMul PiV (rho00T C S))) (tr4R (mMul PiV (rho00T C S)))))
      (qMul (qOfInt 4)
        (qMul (qMul (qOfInt 2) (qMul S S)) (qMul (qOfInt 2) (qMul S S)))) :=
    qEq_congr_mul (qEq_refl (qOfInt 4)) (qEq_congr_mul hpi hpi)
  have hsub : qEq
      (qSub
        (qSub (qOfInt 32) (qMul (qOfInt 2)
          (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (qOfInt 4) (qMul (tr4R (mMul PiV (rho00T C S))) (tr4R (mMul PiV (rho00T C S))))))
      (qSub
        (qSub (qOfInt 32) (qMul (qOfInt 2)
          (qSub (qOfInt 16) (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S))))))
        (qMul (qOfInt 4) (qMul (qMul (qOfInt 2) (qMul S S)) (qMul (qOfInt 2) (qMul S S))))) :=
    qEq_congr_sub hL hR
  have hmain := gen_tangleB C S
  have hz2 : qEq
      (qSub
        (qSub (qOfInt 32) (qMul (qOfInt 2)
          (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (qOfInt 4) (qMul (tr4R (mMul PiV (rho00T C S))) (tr4R (mMul PiV (rho00T C S)))))) qZero :=
    qEq_trans hsub hmain
  exact qEq_of_sub_zero hz2

theorem wit2_10 : qEq (tr4R (mMul PiV (rho00T qOne qZero))) qZero ∧
   qEq (tr4R (mMul (QB3.Wv 2) (rho00T qOne qZero))) (qOfInt 4) ∧
   qEq (tr4R (mMul G1 (rho00T qOne qZero))) qZero := by decide

theorem wit2_35 : qEq (tr4R (mMul PiV (rho00T (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))))
       (⟨32, 25, by decide⟩ : RatV3) ∧
   qEq (tr4R (mMul (QB3.Wv 2) (rho00T (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))))
       (⟨12, 5, by decide⟩ : RatV3) ∧
   qEq (tr4R (mMul G1 (rho00T (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))))
       (⟨64, 25, by decide⟩ : RatV3) := by decide

theorem wit2_01 : qEq (tr4R (mMul PiV (rho00T qZero qOne))) (qOfInt 2) ∧
   qEq (tr4R (mMul (QB3.Wv 2) (rho00T qZero qOne))) qZero ∧
   qEq (tr4R (mMul G1 (rho00T qZero qOne))) (qOfInt 4) := by decide

theorem QB10_kerr_to_graviton_shear_and_tangle :
    QB10_kerr_to_graviton_shear_and_tangle_stmt := by
  unfold QB10_kerr_to_graviton_shear_and_tangle_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C S; exact trPiV2_gEq C S
  · intro C S; exact trW3_2_gEq C S
  · intro C S; exact trG1_2_gEq C S
  · intro C S h; exact trG1_2_pell C S h
  · intro C S h; exact trG1_eq_2trPiV_pell C S h
  · intro C S h; exact cons_pell C S
  · intro C S h; exact legR_mEq C S h
  · intro C S h; exact purityR C S h
  · intro C S h; exact tangle1 C S h
  · intro C S h; exact tangle2 C S h
  · exact wit2_10
  · exact wit2_35
  · exact wit2_01

/-! ## Section: the evanescent tunneling dispersion -/

theorem zero_sub_zero : qEq (qSub qZero qZero) qZero := qEq_sub_zero_of_qEq (qEq_refl qZero)

theorem evan_a (eps cE sE chK shK : RatV3)
    (h1 : qEq (qAdd (qMul cE cE) (qMul sE sE)) qOne)
    (h2 : qEq (qSub (qMul chK chK) (qMul shK shK)) qOne)
    (h3 : qEq (qMul cE cE)
      (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK))) :
    qEq (qMul sE sE)
      (qSub (qMul (qOfInt 4) eps)
        (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK))) := by
  have hD1 : qEq (qSub (qAdd (qMul cE cE) (qMul sE sE)) qOne) qZero :=
    qEq_sub_zero_of_qEq h1
  have hD2 : qEq (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne) qZero :=
    qEq_sub_zero_of_qEq h2
  have hD3 : qEq (qSub (qMul cE cE)
      (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK))) qZero :=
    qEq_sub_zero_of_qEq h3
  have hz2 : qEq (qMul (qSub qOne (qMul (qOfInt 4) eps))
        (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (qSub qOne (qMul (qOfInt 4) eps))) hD2)
      (qMul_zero _)
  have hA : qEq
      (qSub (qSub (qAdd (qMul cE cE) (qMul sE sE)) qOne)
        (qMul (qSub qOne (qMul (qOfInt 4) eps))
          (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)))
      (qSub qZero qZero) := qEq_congr_sub hD1 hz2
  have hC : qEq
      (qSub (qSub (qAdd (qMul cE cE) (qMul sE sE)) qOne)
        (qMul (qSub qOne (qMul (qOfInt 4) eps))
          (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne))) qZero :=
    qEq_trans hA zero_sub_zero
  have hE : qEq
      (qSub (qSub (qSub (qAdd (qMul cE cE) (qMul sE sE)) qOne)
          (qMul (qSub qOne (qMul (qOfInt 4) eps))
            (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)))
        (qSub (qMul cE cE)
          (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK))))
      (qSub qZero qZero) := qEq_congr_sub hC hD3
  have hzR : qEq
      (qSub (qSub (qSub (qAdd (qMul cE cE) (qMul sE sE)) qOne)
          (qMul (qSub qOne (qMul (qOfInt 4) eps))
            (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)))
        (qSub (qMul cE cE)
          (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)))) qZero :=
    qEq_trans hE zero_sub_zero
  exact qEq_of_sub_zero (qEq_trans (gen_cert_a eps cE sE chK shK) hzR)

theorem evan_b1 (eps chK shK : RatV3)
    (h2 : qEq (qSub (qMul chK chK) (qMul shK shK)) qOne)
    (h3 : qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne) :
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK))
      (qMul (qOfInt 4) eps) := by
  have hD2 : qEq (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne) qZero :=
    qEq_sub_zero_of_qEq h2
  have hD3 : qEq (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne) qZero :=
    qEq_sub_zero_of_qEq h3
  have hz2 : qEq (qMul (qSub qOne (qMul (qOfInt 4) eps))
        (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (qSub qOne (qMul (qOfInt 4) eps))) hD2)
      (qMul_zero _)
  have hE : qEq
      (qSub (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne)
        (qMul (qSub qOne (qMul (qOfInt 4) eps))
          (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)))
      (qSub qZero qZero) := qEq_congr_sub hD3 hz2
  have hzR : qEq
      (qSub (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne)
        (qMul (qSub qOne (qMul (qOfInt 4) eps))
          (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne))) qZero :=
    qEq_trans hE zero_sub_zero
  exact qEq_of_sub_zero (qEq_trans (gen_cert_b1 eps chK shK) hzR)

theorem evan_b2 (eps chK shK : RatV3)
    (h2 : qEq (qSub (qMul chK chK) (qMul shK shK)) qOne)
    (h3 : qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne) :
    qEq (qMul shK shK) (qMul (qMul (qOfInt 4) eps) (qMul chK chK)) := by
  have hD2 : qEq (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne) qZero :=
    qEq_sub_zero_of_qEq h2
  have hD3 : qEq (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne) qZero :=
    qEq_sub_zero_of_qEq h3
  have hE : qEq
      (qSub (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne)
        (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne))
      (qSub qZero qZero) := qEq_congr_sub hD3 hD2
  have hzR : qEq
      (qSub (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne)
        (qSub (qSub (qMul chK chK) (qMul shK shK)) qOne)) qZero :=
    qEq_trans hE zero_sub_zero
  exact qEq_of_sub_zero (qEq_trans (gen_cert_b2 eps chK shK) hzR)

theorem evan_b (eps chK shK : RatV3)
    (h2 : qEq (qSub (qMul chK chK) (qMul shK shK)) qOne)
    (h3 : qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne) :
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK))
        (qMul (qOfInt 4) eps) ∧
    qEq (qMul shK shK) (qMul (qMul (qOfInt 4) eps) (qMul chK chK)) :=
  ⟨evan_b1 eps chK shK h2 h3, evan_b2 eps chK shK h2 h3⟩

theorem evan_d (eps muB : RatV3)
    (h : qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)) :
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qAdd qOne muB)) qOne ∧
    qEq (qMul (qMul (qAdd qOne muB) (qAdd qOne muB)) (wPair eps)) muB := by
  have hD4 : qEq (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)) qZero :=
    qEq_sub_zero_of_qEq h
  constructor
  · have hD : qEq
        (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qAdd qOne muB)) qOne)
        (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)) :=
      gen_cert_d1 eps muB
    exact qEq_of_sub_zero (qEq_trans hD hD4)
  · have hD : qEq
        (qSub (qMul (qMul (qAdd qOne muB) (qAdd qOne muB)) (wPair eps)) muB)
        (qMul (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps))
          (qSub (qSub muB qOne)
            (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)))) :=
      gen_cert_d2 eps muB
    have hz : qEq
        (qMul (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps))
          (qSub (qSub muB qOne)
            (qSub (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps)))) qZero :=
      qEq_trans (qEq_congr_mul hD4 (qEq_refl _)) (qZero_mul _)
    exact qEq_of_sub_zero (qEq_trans hD hz)

theorem landmark_0 : landmark qZero qZero qOne qZero := by unfold landmark wPair; decide
theorem landmark_born :
    landmark (⟨3, 28, by decide⟩ : RatV3) (⟨3, 4, by decide⟩ : RatV3)
      (⟨7, 4, by decide⟩ : RatV3) (⟨12, 49, by decide⟩ : RatV3) := by
  unfold landmark wPair; decide
theorem landmark_janus :
    landmark (⟨1, 8, by decide⟩ : RatV3) qOne qTwo qQuarter := by
  unfold landmark wPair; decide
theorem landmark_buch :
    landmark (⟨2, 9, by decide⟩ : RatV3) (qOfInt 8) (qOfInt 9)
      (⟨8, 81, by decide⟩ : RatV3) := by
  unfold landmark wPair; decide

theorem QB10_evanescent_tunneling_and_beltrami_return :
    QB10_evanescent_tunneling_and_beltrami_return_stmt := by
  unfold QB10_evanescent_tunneling_and_beltrami_return_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps cE sE chK shK h1 h2 h3
    exact evan_a eps cE sE chK shK h1 h2 h3
  · intro eps chK shK h2 h3
    exact evan_b eps chK shK h2 h3
  · intro eps
    exact gen_cert_c eps
  · intro eps muB h
    exact evan_d eps muB h
  · exact landmark_0
  · exact landmark_born
  · exact landmark_janus
  · exact landmark_buch

end QB10

end Qubiticks
