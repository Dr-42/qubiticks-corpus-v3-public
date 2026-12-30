import Qubiticks.Era0.Strata1_Qubitic.QB15_UnifiedMetricKerrAndCoreDuality_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks
namespace QB15
open Qubiticks

private def qenvOf (l : List RatV3) : Nat → RatV3 := fun i => l.getD i qZero

private abbrev GRExpr := RingKit.RExpr × RingKit.RExpr

private def grZero : GRExpr := (RingKit.RExpr.const 0, RingKit.RExpr.const 0)
private def grOne : GRExpr := (RingKit.RExpr.const 1, RingKit.RExpr.const 0)
private def grI : GRExpr := (RingKit.RExpr.const 0, RingKit.RExpr.const 1)
private def grAdd (z w : GRExpr) : GRExpr :=
  (RingKit.RExpr.add z.1 w.1, RingKit.RExpr.add z.2 w.2)
private def grNeg (z : GRExpr) : GRExpr :=
  (RingKit.RExpr.neg z.1, RingKit.RExpr.neg z.2)
private def grSub (z w : GRExpr) : GRExpr := grAdd z (grNeg w)
private def grMul (z w : GRExpr) : GRExpr :=
  (RingKit.RExpr.sub (RingKit.RExpr.mul z.1 w.1) (RingKit.RExpr.mul z.2 w.2),
   RingKit.RExpr.add (RingKit.RExpr.mul z.1 w.2) (RingKit.RExpr.mul z.2 w.1))
private def grOfRat (r : RingKit.RExpr) : GRExpr := (r, RingKit.RExpr.const 0)
private def grConj (z : GRExpr) : GRExpr := (z.1, RingKit.RExpr.neg z.2)

private abbrev RMat4 := Fin 4 → Fin 4 → GRExpr

private def rmOne : RMat4 := fun i j => if i = j then grOne else grZero
private def rmAdd (A B : RMat4) : RMat4 := fun i j => grAdd (A i j) (B i j)
private def rmSub (A B : RMat4) : RMat4 := fun i j => grSub (A i j) (B i j)
private def rmScale (c : GRExpr) (A : RMat4) : RMat4 := fun i j => grMul c (A i j)
private def rmMul (A B : RMat4) : RMat4 := fun i j =>
  grAdd (grMul (A i 0) (B 0 j))
    (grAdd (grMul (A i 1) (B 1 j))
      (grAdd (grMul (A i 2) (B 2 j))
        (grAdd (grMul (A i 3) (B 3 j)) grZero)))
private def rmTranspose (A : RMat4) : RMat4 := fun i j => A j i
private def rmDagger (A : RMat4) : RMat4 := fun i j => grConj (A j i)

private def rvar (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i

private def rN2 (rO rX rY rZ : RingKit.RExpr) : RingKit.RExpr :=
  RingKit.RExpr.add
    (RingKit.RExpr.add
      (RingKit.RExpr.add rO (RingKit.RExpr.mul rX rX))
      (RingKit.RExpr.mul rY rY))
    (RingKit.RExpr.mul rZ rZ)

private def rADM (rO rX rY rZ : RingKit.RExpr) : RMat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then grOne else if j.val = 3 then grOfRat rX else grZero)
  else if i.val = 1 then (if j.val = 1 then grOne else if j.val = 3 then grOfRat rY else grZero)
  else if i.val = 2 then (if j.val = 2 then grOne else if j.val = 3 then grOfRat rZ else grZero)
  else (if j.val = 0 then grOfRat rX else if j.val = 1 then grOfRat rY else if j.val = 2 then grOfRat rZ else grNeg (grOfRat rO))

private def rInvN2 (rO rX rY rZ : RingKit.RExpr) : RMat4 := fun i j =>
  if i.val = 0 then
    (if j.val = 0 then grOfRat (RingKit.RExpr.sub (rN2 rO rX rY rZ) (RingKit.RExpr.mul rX rX))
     else if j.val = 1 then grNeg (grOfRat (RingKit.RExpr.mul rX rY))
     else if j.val = 2 then grNeg (grOfRat (RingKit.RExpr.mul rX rZ))
     else grOfRat rX)
  else if i.val = 1 then
    (if j.val = 0 then grNeg (grOfRat (RingKit.RExpr.mul rX rY))
     else if j.val = 1 then grOfRat (RingKit.RExpr.sub (rN2 rO rX rY rZ) (RingKit.RExpr.mul rY rY))
     else if j.val = 2 then grNeg (grOfRat (RingKit.RExpr.mul rY rZ))
     else grOfRat rY)
  else if i.val = 2 then
    (if j.val = 0 then grNeg (grOfRat (RingKit.RExpr.mul rX rZ))
     else if j.val = 1 then grNeg (grOfRat (RingKit.RExpr.mul rY rZ))
     else if j.val = 2 then grOfRat (RingKit.RExpr.sub (rN2 rO rX rY rZ) (RingKit.RExpr.mul rZ rZ))
     else grOfRat rZ)
  else
    (if j.val = 0 then grOfRat rX else if j.val = 1 then grOfRat rY else if j.val = 2 then grOfRat rZ else grNeg grOne)

private def rDiag4 (a b c d : GRExpr) : RMat4 := fun i j =>
  if i = j then (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d) else grZero

private def rPIRE : RMat4 := rDiag4 grOne grOne grOne grZero
private def rPIVE : RMat4 := rDiag4 grZero grZero grZero grOne

private def rJME0 : RMat4 := fun i j =>
  if i.val = 1 ∧ j.val = 3 then grOne
  else if i.val = 3 ∧ j.val = 1 then grOne else grZero
private def rJME1 : RMat4 := fun i j =>
  if i.val = 0 ∧ j.val = 3 then grOne
  else if i.val = 3 ∧ j.val = 0 then grOne else grZero
private def rJME2 : RMat4 := fun i j =>
  if i.val = 2 ∧ j.val = 3 then grNeg grOne
  else if i.val = 3 ∧ j.val = 2 then grNeg grOne else grZero
private def rKME0 : RMat4 := fun i j =>
  if i.val = 1 ∧ j.val = 3 then grNeg grI
  else if i.val = 3 ∧ j.val = 1 then grI else grZero

private def rO : RingKit.RExpr := rvar 0
private def rX : RingKit.RExpr := rvar 1
private def rY : RingKit.RExpr := rvar 2
private def rZ : RingKit.RExpr := rvar 3
private def rN2' : RingKit.RExpr := rN2 rO rX rY rZ
private def radm : RMat4 := rADM rO rX rY rZ
private def rinv : RMat4 := rInvN2 rO rX rY rZ
private def admL (i j : Fin 4) : GRExpr := rmMul radm rinv i j
private def admR (i j : Fin 4) : GRExpr := rmScale (grOfRat rN2') rmOne i j
private def rinvAdmL (i j : Fin 4) : GRExpr := rmMul rinv radm i j

private def KME0 : Mat4 := fun i j =>
  if i.val = 1 ∧ j.val = 3 then gNeg gI
  else if i.val = 3 ∧ j.val = 1 then gI else gZero
private def JME0 : Mat4 := fun i j =>
  if i.val = 1 ∧ j.val = 3 then gOne
  else if i.val = 3 ∧ j.val = 1 then gOne else gZero
private def JME1 : Mat4 := fun i j =>
  if i.val = 0 ∧ j.val = 3 then gOne
  else if i.val = 3 ∧ j.val = 0 then gOne else gZero
private def JME2 : Mat4 := fun i j =>
  if i.val = 2 ∧ j.val = 3 then gNeg gOne
  else if i.val = 3 ∧ j.val = 2 then gNeg gOne else gZero
private def PIRE : Mat4 := diag4 gOne gOne gOne gZero
private def PIVE : Mat4 := diag4 gZero gZero gZero gOne

private def UKE (C S : RatV3) : Mat4 :=
  mAdd (mSub I4 (mScale (gMul gI (gOfRat S)) KME0))
    (mScale (gOfRat (qSub C qOne)) (mMul KME0 KME0))
private def UJE (C S : RatV3) : Mat4 :=
  mAdd (mSub I4 (mScale (gMul gI (gOfRat S)) JME0))
    (mScale (gOfRat (qSub C qOne)) (mMul JME0 JME0))
private def UKES (C S : RatV3) : Mat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then gOne else gZero)
  else if i.val = 1 then
    (if j.val = 1 then gOfRat C else if j.val = 3 then gNeg (gOfRat S) else gZero)
  else if i.val = 2 then (if j.val = 2 then gOne else gZero)
  else (if j.val = 1 then gOfRat S else if j.val = 3 then gOfRat C else gZero)
private def UJES (C S : RatV3) : Mat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then gOne else gZero)
  else if i.val = 1 then
    (if j.val = 1 then gOfRat C
     else if j.val = 3 then gNeg (gMul gI (gOfRat S)) else gZero)
  else if i.val = 2 then (if j.val = 2 then gOne else gZero)
  else (if j.val = 1 then gNeg (gMul gI (gOfRat S))
        else if j.val = 3 then gOfRat C else gZero)

private def rEtaM : RMat4 := rDiag4 grOne grOne grOne (grNeg grOne)
private def rC2mS2 (rC rS : RingKit.RExpr) : RingKit.RExpr :=
  RingKit.RExpr.sub (RingKit.RExpr.mul rC rC) (RingKit.RExpr.mul rS rS)
private def rTwoCS (rC rS : RingKit.RExpr) : RingKit.RExpr :=
  RingKit.RExpr.mul (RingKit.RExpr.const 2) (RingKit.RExpr.mul rC rS)
private def rUKE (rC rS : RingKit.RExpr) : RMat4 :=
  rmAdd (rmSub rmOne (rmScale (grMul grI (grOfRat rS)) rKME0))
    (rmScale (grOfRat (RingKit.RExpr.sub rC (RingKit.RExpr.const 1))) (rmMul rKME0 rKME0))
private def rUJE (rC rS : RingKit.RExpr) : RMat4 :=
  rmAdd (rmSub rmOne (rmScale (grMul grI (grOfRat rS)) rJME0))
    (rmScale (grOfRat (RingKit.RExpr.sub rC (RingKit.RExpr.const 1))) (rmMul rJME0 rJME0))
private def rUKES (rC rS : RingKit.RExpr) : RMat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then grOne else grZero)
  else if i.val = 1 then
    (if j.val = 1 then grOfRat rC else if j.val = 3 then grNeg (grOfRat rS) else grZero)
  else if i.val = 2 then (if j.val = 2 then grOne else grZero)
  else (if j.val = 1 then grOfRat rS else if j.val = 3 then grOfRat rC else grZero)
private def rUJES (rC rS : RingKit.RExpr) : RMat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then grOne else grZero)
  else if i.val = 1 then
    (if j.val = 1 then grOfRat rC
     else if j.val = 3 then grNeg (grMul grI (grOfRat rS)) else grZero)
  else if i.val = 2 then (if j.val = 2 then grOne else grZero)
  else (if j.val = 1 then grNeg (grMul grI (grOfRat rS))
        else if j.val = 3 then grOfRat rC else grZero)
private def rTwist5L (rC rS : RingKit.RExpr) : RMat4 :=
  rmMul (rmMul (rUKES rC rS) rEtaM) (rmDagger (rUKES rC rS))
private def rTwist5R (rC rS : RingKit.RExpr) : RMat4 :=
  rmAdd (rDiag4 grOne (grOfRat (rC2mS2 rC rS)) grOne (grNeg (grOfRat (rC2mS2 rC rS))))
    (rmScale (grOfRat (rTwoCS rC rS)) rJME0)
private def rTwist6L (rC rS : RingKit.RExpr) : RMat4 :=
  rmMul (rmMul (rUJES rC rS) rEtaM) (rmDagger (rUJES rC rS))
private def rTwist6R (rC rS : RingKit.RExpr) : RMat4 :=
  rmSub (rDiag4 grOne (grOfRat (rC2mS2 rC rS)) grOne (grNeg (grOfRat (rC2mS2 rC rS))))
    (rmScale (grOfRat (rTwoCS rC rS)) rKME0)

private theorem gConj_congr {z w : GaussianRat} (h : gEq z w) :
    gEq (gConj z) (gConj w) :=
  ⟨h.1, qEq_congr_neg h.2⟩

private theorem mAdd_mEq_congr {A A' B B' : Mat4} (hA : mEq A A') (hB : mEq B B') :
    mEq (mAdd A B) (mAdd A' B') := by
  intro i j
  exact bt3_gAdd_congr (hA i j) (hB i j)

private theorem mSub_mEq_congr {A A' B B' : Mat4} (hA : mEq A A') (hB : mEq B B') :
    mEq (mSub A B) (mSub A' B') := by
  intro i j
  exact bt3_gAdd_congr (hA i j) (bt3_gNeg_congr (hB i j))

private theorem mScale_mEq_congr {c d : GaussianRat} (hcd : gEq c d) {A A' : Mat4}
    (hA : mEq A A') : mEq (mScale c A) (mScale d A') := by
  intro i j
  exact bt3_gMul_congr hcd (hA i j)

private theorem mDagger_mEq_congr {A A' : Mat4} (hA : mEq A A') :
    mEq (dagger A) (dagger A') := by
  intro i j
  exact gConj_congr (hA j i)

private theorem bt3_gs_perm {L M : List GaussianRat} (h : L.Perm M) :
    gEq (bt3_gs L) (bt3_gs M) := by
  induction h with
  | nil => exact bt3_gEq_refl gZero
  | cons x h ih =>
      show gEq (gAdd x (bt3_gs _)) (gAdd x (bt3_gs _))
      exact bt3_gAdd_congr (bt3_gEq_refl x) ih
  | swap x y l =>
      show gEq (gAdd y (gAdd x (bt3_gs l))) (gAdd x (gAdd y (bt3_gs l)))
      exact bt3_gEq_trans
        (bt3_gEq_symm (bt3_gAdd_assoc_l y x (bt3_gs l)))
        (bt3_gEq_trans
          (bt3_gAdd_congr (bt3_gAdd_comm_l y x) (bt3_gEq_refl (bt3_gs l)))
          (bt3_gAdd_assoc_l x y (bt3_gs l)))
  | trans h1 h2 ih1 ih2 => exact bt3_gEq_trans ih1 ih2

private theorem bt3_gs_map_congr {α : Type} {L : List α} {f g : α → GaussianRat}
    (h : ∀ z, gEq (f z) (g z)) :
    gEq (bt3_gs (L.map f)) (bt3_gs (L.map g)) := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons z L ih =>
      show gEq (gAdd (f z) (bt3_gs (L.map f))) (gAdd (g z) (bt3_gs (L.map g)))
      exact bt3_gAdd_congr (h z) ih

private theorem bt3_gs_flatMap {α : Type} (L : List α) (F : α → List GaussianRat) :
    gEq (bt3_gs (L.map (fun x => bt3_gs (F x)))) (bt3_gs (L.flatMap F)) := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih =>
      show gEq (gAdd (bt3_gs (F x)) (bt3_gs (xs.map (fun x => bt3_gs (F x)))))
        (bt3_gs (F x ++ xs.flatMap F))
      exact bt3_gEq_trans
        (bt3_gAdd_congr (bt3_gEq_refl (bt3_gs (F x))) ih)
        (bt3_gEq_symm (bt3_gs_cat (F x) (xs.flatMap F)))

private theorem bt3_gs_fac_right (c : GaussianRat) (L : List GaussianRat) :
    gEq (bt3_gs (L.map (fun z => gMul z c))) (gMul (bt3_gs L) c) := by
  have h1 : gEq (bt3_gs (L.map (fun z => gMul z c)))
      (bt3_gs (L.map (fun z => gMul c z))) :=
    bt3_gs_map_congr (fun z => bt3_gMul_comm_l z c)
  have h2 := bt3_gs_fac c L
  have h3 : gEq (gMul c (bt3_gs L)) (gMul (bt3_gs L) c) :=
    bt3_gMul_comm_l c (bt3_gs L)
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

private theorem bt3_gAdd4_comm (A B C D : GaussianRat) :
    gEq (gAdd (gAdd A B) (gAdd C D)) (gAdd (gAdd A C) (gAdd B D)) := by
  have h1 : gEq (gAdd (gAdd A B) (gAdd C D)) (gAdd A (gAdd B (gAdd C D))) :=
    bt3_gAdd_assoc_l A B (gAdd C D)
  have h2 : gEq (gAdd A (gAdd B (gAdd C D))) (gAdd A (gAdd (gAdd B C) D)) :=
    bt3_gAdd_congr (bt3_gEq_refl A) (bt3_gEq_symm (bt3_gAdd_assoc_l B C D))
  have h3 : gEq (gAdd A (gAdd (gAdd B C) D)) (gAdd A (gAdd (gAdd C B) D)) :=
    bt3_gAdd_congr (bt3_gEq_refl A)
      (bt3_gAdd_congr (bt3_gAdd_comm_l B C) (bt3_gEq_refl D))
  have h4 : gEq (gAdd A (gAdd (gAdd C B) D)) (gAdd A (gAdd C (gAdd B D))) :=
    bt3_gAdd_congr (bt3_gEq_refl A) (bt3_gAdd_assoc_l C B D)
  have h5 : gEq (gAdd A (gAdd C (gAdd B D))) (gAdd (gAdd A C) (gAdd B D)) :=
    bt3_gEq_symm (bt3_gAdd_assoc_l A C (gAdd B D))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 (bt3_gEq_trans h4 h5)))

private theorem bt3_gs_map_gZero {α : Type} (L : List α) :
    gEq (bt3_gs (L.map (fun _ => gZero))) gZero := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih =>
      show gEq (gAdd gZero (bt3_gs (xs.map (fun _ => gZero)))) gZero
      exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl gZero) ih) (bt3_gAdd_zero_l gZero)

private theorem bt3_gs_add_map {α : Type} (L : List α) (f g : α → GaussianRat) :
    gEq (bt3_gs (L.map (fun x => gAdd (f x) (g x))))
        (gAdd (bt3_gs (L.map f)) (bt3_gs (L.map g))) := by
  induction L with
  | nil =>
      show gEq gZero (gAdd gZero gZero)
      exact bt3_gEq_symm (bt3_gAdd_zero_l gZero)
  | cons x xs ih =>
      show gEq
        (gAdd (gAdd (f x) (g x)) (bt3_gs (xs.map (fun x => gAdd (f x) (g x)))))
        (gAdd (gAdd (f x) (bt3_gs (xs.map f))) (gAdd (g x) (bt3_gs (xs.map g))))
      have htail : gEq
          (gAdd (gAdd (f x) (g x)) (bt3_gs (xs.map (fun x => gAdd (f x) (g x)))))
          (gAdd (gAdd (f x) (g x)) (gAdd (bt3_gs (xs.map f)) (bt3_gs (xs.map g)))) :=
        bt3_gAdd_congr (bt3_gEq_refl _) ih
      have hcomm : gEq
          (gAdd (gAdd (f x) (g x)) (gAdd (bt3_gs (xs.map f)) (bt3_gs (xs.map g))))
          (gAdd (gAdd (f x) (bt3_gs (xs.map f))) (gAdd (g x) (bt3_gs (xs.map g)))) :=
        bt3_gAdd4_comm (f x) (g x) (bt3_gs (xs.map f)) (bt3_gs (xs.map g))
      exact bt3_gEq_trans htail hcomm

private theorem bt3_gs_double_swap_gen {α β : Type} (L : List α) (M : List β)
    (F : α → β → GaussianRat) :
    gEq (bt3_gs (L.flatMap (fun a => M.map (fun b => F a b))))
        (bt3_gs (M.flatMap (fun b => L.map (fun a => F a b)))) := by
  have hN : gEq (bt3_gs (L.map (fun a => bt3_gs (M.map (fun b => F a b)))))
      (bt3_gs (M.map (fun b => bt3_gs (L.map (fun a => F a b))))) := by
    induction L with
    | nil =>
        show gEq gZero (bt3_gs (M.map (fun b => bt3_gs (List.map (fun a => F a b) []))))
        have hzero : gEq (bt3_gs (M.map (fun b => bt3_gs (List.map (fun a => F a b) [])))) gZero :=
          bt3_gs_map_gZero M
        exact bt3_gEq_symm hzero
    | cons a L' ih =>
        show gEq
          (gAdd (bt3_gs (M.map (fun b => F a b)))
            (bt3_gs (L'.map (fun a' => bt3_gs (M.map (fun b => F a' b))))))
          (bt3_gs (M.map (fun b => bt3_gs ((a :: L').map (fun a' => F a' b)))))
        have hsplit : gEq
            (bt3_gs (M.map (fun b => bt3_gs ((a :: L').map (fun a' => F a' b)))))
            (gAdd (bt3_gs (M.map (fun b => F a b)))
              (bt3_gs (M.map (fun b => bt3_gs (L'.map (fun a' => F a' b)))))) := by
          have hfun : (fun b => bt3_gs ((a :: L').map (fun a' => F a' b)))
              = (fun b => gAdd (F a b) (bt3_gs (L'.map (fun a' => F a' b)))) := by
            funext b
            rfl
          rw [hfun]
          exact bt3_gs_add_map M (fun b => F a b)
            (fun b => bt3_gs (L'.map (fun a' => F a' b)))
        have htail : gEq
            (gAdd (bt3_gs (M.map (fun b => F a b)))
              (bt3_gs (L'.map (fun a' => bt3_gs (M.map (fun b => F a' b))))))
            (gAdd (bt3_gs (M.map (fun b => F a b)))
              (bt3_gs (M.map (fun b => bt3_gs (L'.map (fun a' => F a' b)))))) :=
          bt3_gAdd_congr (bt3_gEq_refl _) ih
        exact bt3_gEq_trans htail (bt3_gEq_symm hsplit)
  have hL : gEq (bt3_gs (L.flatMap (fun a => M.map (fun b => F a b))))
      (bt3_gs (L.map (fun a => bt3_gs (M.map (fun b => F a b))))) :=
    bt3_gEq_symm (bt3_gs_flatMap L (fun a => M.map (fun b => F a b)))
  have hR : gEq (bt3_gs (M.flatMap (fun b => L.map (fun a => F a b))))
      (bt3_gs (M.map (fun b => bt3_gs (L.map (fun a => F a b))))) :=
    bt3_gEq_symm (bt3_gs_flatMap M (fun b => L.map (fun a => F a b)))
  exact bt3_gEq_trans hL (bt3_gEq_trans hN (bt3_gEq_symm hR))

private theorem bt3_gs_double_swap (G : Fin 4 → Fin 4 → GaussianRat) :
    gEq (bt3_gs ((List.finRange 4).flatMap (fun k => (List.finRange 4).map (fun l => G k l))))
        (bt3_gs ((List.finRange 4).flatMap (fun l => (List.finRange 4).map (fun k => G k l)))) :=
  bt3_gs_double_swap_gen (List.finRange 4) (List.finRange 4) G

private theorem bt3_gMul_neg_l (a b : GaussianRat) :
    gEq (gMul (gNeg a) b) (gNeg (gMul a b)) := by
  have h1 : gEq (gMul (gNeg a) b) (gMul (gMul (gNeg gOne) a) b) :=
    bt3_gMul_congr (bt3_gEq_symm (bt3_gMul_neg_one_l a)) (bt3_gEq_refl b)
  have h2 : gEq (gMul (gMul (gNeg gOne) a) b) (gMul (gNeg gOne) (gMul a b)) :=
    bt3_gMul_assoc_l (gNeg gOne) a b
  have h3 : gEq (gMul (gNeg gOne) (gMul a b)) (gNeg (gMul a b)) :=
    bt3_gMul_neg_one_l (gMul a b)
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

private theorem bt3_gMul_neg_r (a b : GaussianRat) :
    gEq (gMul a (gNeg b)) (gNeg (gMul a b)) := by
  have h1 : gEq (gMul a (gNeg b)) (gMul (gNeg b) a) := bt3_gMul_comm_l a (gNeg b)
  have h2 : gEq (gMul (gNeg b) a) (gNeg (gMul b a)) := bt3_gMul_neg_l b a
  have h3 : gEq (gNeg (gMul b a)) (gNeg (gMul a b)) :=
    bt3_gNeg_congr (bt3_gMul_comm_l b a)
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

private theorem bt3_gAdd_neg (a b : GaussianRat) :
    gEq (gAdd (gNeg a) (gNeg b)) (gNeg (gAdd a b)) := by
  have h1 : gEq (gAdd (gNeg a) (gNeg b))
      (gAdd (gMul (gNeg gOne) a) (gMul (gNeg gOne) b)) :=
    bt3_gAdd_congr (bt3_gEq_symm (bt3_gMul_neg_one_l a))
      (bt3_gEq_symm (bt3_gMul_neg_one_l b))
  have h2 : gEq (gAdd (gMul (gNeg gOne) a) (gMul (gNeg gOne) b))
      (gMul (gNeg gOne) (gAdd a b)) :=
    bt3_gEq_symm (bt3_gMul_distrib_l (gNeg gOne) a b)
  have h3 : gEq (gMul (gNeg gOne) (gAdd a b)) (gNeg (gAdd a b)) :=
    bt3_gMul_neg_one_l (gAdd a b)
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

private theorem bt3_gs_neg (L : List GaussianRat) :
    gEq (bt3_gs (L.map gNeg)) (gNeg (bt3_gs L)) := by
  induction L with
  | nil => exact bt3_gEq_symm bt3_gNeg_zero
  | cons z L ih =>
      show gEq (gAdd (gNeg z) (bt3_gs (L.map gNeg))) (gNeg (gAdd z (bt3_gs L)))
      exact bt3_gEq_trans
        (bt3_gAdd_congr (bt3_gEq_refl (gNeg z)) ih)
        (bt3_gAdd_neg z (bt3_gs L))

private def sum4 (f : Fin 4 → GaussianRat) : GaussianRat :=
  (List.finRange 4).foldr (fun k acc => gAdd (f k) acc) gZero

private theorem sum4_eq_bt3_gs (f : Fin 4 → GaussianRat) :
    sum4 f = bt3_gs ((List.finRange 4).map f) := by
  unfold sum4 bt3_gs
  simp only [List.foldr_map]

private theorem mMul_neg_left (A B : Mat4) : mEq (mMul (mNeg A) B) (mNeg (mMul A B)) := by
  intro i j
  have hsum : mMul (mNeg A) B i j = sum4 (fun k => gMul (gNeg (A i k)) (B k j)) := rfl
  have hsum2 : mMul A B i j = sum4 (fun k => gMul (A i k) (B k j)) := rfl
  change gEq (sum4 (fun k => gMul (gNeg (A i k)) (B k j))) (gNeg (mMul A B i j))
  rw [hsum2, sum4_eq_bt3_gs, sum4_eq_bt3_gs]
  have hmap : gEq
      (bt3_gs ((List.finRange 4).map (fun k => gMul (gNeg (A i k)) (B k j))))
      (bt3_gs ((List.finRange 4).map (fun k => gNeg (gMul (A i k) (B k j))))) :=
    bt3_gs_map_congr (L := List.finRange 4)
      (f := fun k => gMul (gNeg (A i k)) (B k j))
      (g := fun k => gNeg (gMul (A i k) (B k j)))
      (fun k => bt3_gMul_neg_l (A i k) (B k j))
  have hneg := bt3_gs_neg ((List.finRange 4).map (fun k => gMul (A i k) (B k j)))
  rw [List.map_map] at hneg
  exact bt3_gEq_trans hmap hneg

private theorem mMul_neg_right (A B : Mat4) : mEq (mMul A (mNeg B)) (mNeg (mMul A B)) := by
  intro i j
  have hsum : mMul A (mNeg B) i j = sum4 (fun k => gMul (A i k) (gNeg (B k j))) := rfl
  have hsum2 : mMul A B i j = sum4 (fun k => gMul (A i k) (B k j)) := rfl
  change gEq (sum4 (fun k => gMul (A i k) (gNeg (B k j)))) (gNeg (mMul A B i j))
  rw [hsum2, sum4_eq_bt3_gs, sum4_eq_bt3_gs]
  have hmap : gEq
      (bt3_gs ((List.finRange 4).map (fun k => gMul (A i k) (gNeg (B k j)))))
      (bt3_gs ((List.finRange 4).map (fun k => gNeg (gMul (A i k) (B k j))))) :=
    bt3_gs_map_congr (L := List.finRange 4)
      (f := fun k => gMul (A i k) (gNeg (B k j)))
      (g := fun k => gNeg (gMul (A i k) (B k j)))
      (fun k => bt3_gMul_neg_r (A i k) (B k j))
  have hneg := bt3_gs_neg ((List.finRange 4).map (fun k => gMul (A i k) (B k j)))
  rw [List.map_map] at hneg
  exact bt3_gEq_trans hmap hneg

private theorem mNeg_neg_mat (A : Mat4) : mEq (mNeg (mNeg A)) A := by
  intro i j
  exact bt3_gNeg_neg_l (A i j)


private theorem bt3_gEq_of_eq {a b : GaussianRat} (h : a = b) : gEq a b := by
  rw [h]
  exact bt3_gEq_refl b

private theorem mMul_entry_eq (A B : Mat4) (i j : Fin 4) :
    mMul A B i j = bt3_gs ((List.finRange 4).map (fun k => gMul (A i k) (B k j))) := by
  change sum4 (fun k => gMul (A i k) (B k j)) = _
  rw [sum4_eq_bt3_gs]

private theorem mMul_assoc (A B C : Mat4) :
    mEq (mMul (mMul A B) C) (mMul A (mMul B C)) := by
  intro i j
  let L : List (Fin 4) := List.finRange 4
  let F3 : Fin 4 → Fin 4 → GaussianRat :=
    fun k l => gMul (A i l) (gMul (B l k) (C k j))
  have hL0 : gEq (mMul (mMul A B) C i j)
      (bt3_gs (L.map (fun k => gMul (mMul A B i k) (C k j)))) :=
    bt3_gEq_of_eq (mMul_entry_eq (mMul A B) C i j)
  have hL1 : gEq
      (bt3_gs (L.map (fun k => gMul (mMul A B i k) (C k j))))
      (bt3_gs (L.map (fun k => gMul (bt3_gs (L.map (fun l => gMul (A i l) (B l k)))) (C k j)))) :=
    bt3_gs_map_congr (L := L)
      (f := fun k => gMul (mMul A B i k) (C k j))
      (g := fun k => gMul (bt3_gs (L.map (fun l => gMul (A i l) (B l k)))) (C k j))
      (fun k => bt3_gMul_congr (bt3_gEq_of_eq (mMul_entry_eq A B i k)) (bt3_gEq_refl (C k j)))
  have hptL : ∀ k : Fin 4,
      gEq (gMul (bt3_gs (L.map (fun l => gMul (A i l) (B l k)))) (C k j))
          (bt3_gs (L.map (fun l => F3 k l))) := by
    intro k
    have hfac := bt3_gEq_symm
      (bt3_gs_fac_right (C k j) (L.map (fun l => gMul (A i l) (B l k))))
    have hlist : (L.map (fun l => gMul (A i l) (B l k))).map (fun z => gMul z (C k j))
        = L.map (fun l => gMul (gMul (A i l) (B l k)) (C k j)) := by
      rw [List.map_map]
      rfl
    have hfac' : gEq
        (gMul (bt3_gs (L.map (fun l => gMul (A i l) (B l k)))) (C k j))
        (bt3_gs (L.map (fun l => gMul (gMul (A i l) (B l k)) (C k j)))) := by
      rw [hlist] at hfac
      exact hfac
    have hassoc : gEq
        (bt3_gs (L.map (fun l => gMul (gMul (A i l) (B l k)) (C k j))))
        (bt3_gs (L.map (fun l => F3 k l))) :=
      bt3_gs_map_congr (L := L)
        (f := fun l => gMul (gMul (A i l) (B l k)) (C k j))
        (g := fun l => F3 k l)
        (fun l => bt3_gMul_assoc_l (A i l) (B l k) (C k j))
    exact bt3_gEq_trans hfac' hassoc
  have hL2a : gEq
      (bt3_gs (L.map (fun k => gMul (bt3_gs (L.map (fun l => gMul (A i l) (B l k)))) (C k j))))
      (bt3_gs (L.map (fun k => bt3_gs (L.map (fun l => F3 k l))))) :=
    bt3_gs_map_congr (L := L)
      (f := fun k => gMul (bt3_gs (L.map (fun l => gMul (A i l) (B l k)))) (C k j))
      (g := fun k => bt3_gs (L.map (fun l => F3 k l)))
      hptL
  have hL2b : gEq
      (bt3_gs (L.map (fun k => bt3_gs (L.map (fun l => F3 k l)))))
      (bt3_gs (L.flatMap (fun k => L.map (fun l => F3 k l)))) :=
    bt3_gs_flatMap L (fun k => L.map (fun l => F3 k l))
  have hswap : gEq
      (bt3_gs (L.flatMap (fun k => L.map (fun l => F3 k l))))
      (bt3_gs (L.flatMap (fun l => L.map (fun k => F3 k l)))) :=
    bt3_gs_double_swap F3
  have hR0 : gEq (mMul A (mMul B C) i j)
      (bt3_gs (L.map (fun l => gMul (A i l) (mMul B C l j)))) :=
    bt3_gEq_of_eq (mMul_entry_eq A (mMul B C) i j)
  have hR1 : gEq
      (bt3_gs (L.map (fun l => gMul (A i l) (mMul B C l j))))
      (bt3_gs (L.map (fun l => gMul (A i l) (bt3_gs (L.map (fun k => gMul (B l k) (C k j))))))) :=
    bt3_gs_map_congr (L := L)
      (f := fun l => gMul (A i l) (mMul B C l j))
      (g := fun l => gMul (A i l) (bt3_gs (L.map (fun k => gMul (B l k) (C k j)))))
      (fun l => bt3_gMul_congr (bt3_gEq_refl (A i l)) (bt3_gEq_of_eq (mMul_entry_eq B C l j)))
  have hptR : ∀ l : Fin 4,
      gEq (gMul (A i l) (bt3_gs (L.map (fun k => gMul (B l k) (C k j)))))
          (bt3_gs (L.map (fun k => F3 k l))) := by
    intro l
    have hfac := bt3_gs_fac (A i l) (L.map (fun k => gMul (B l k) (C k j)))
    have h := bt3_gEq_symm hfac
    have hlist : (L.map (fun k => gMul (B l k) (C k j))).map (fun z => gMul (A i l) z)
        = L.map (fun k => gMul (A i l) (gMul (B l k) (C k j))) := by
      rw [List.map_map]
      rfl
    rw [hlist] at h
    exact h
  have hR2a : gEq
      (bt3_gs (L.map (fun l => gMul (A i l) (bt3_gs (L.map (fun k => gMul (B l k) (C k j)))))))
      (bt3_gs (L.map (fun l => bt3_gs (L.map (fun k => F3 k l))))) :=
    bt3_gs_map_congr (L := L)
      (f := fun l => gMul (A i l) (bt3_gs (L.map (fun k => gMul (B l k) (C k j)))))
      (g := fun l => bt3_gs (L.map (fun k => F3 k l)))
      hptR
  have hR2b : gEq
      (bt3_gs (L.map (fun l => bt3_gs (L.map (fun k => F3 k l)))))
      (bt3_gs (L.flatMap (fun l => L.map (fun k => F3 k l)))) :=
    bt3_gs_flatMap L (fun l => L.map (fun k => F3 k l))
  exact bt3_gEq_trans hL0
    (bt3_gEq_trans hL1
      (bt3_gEq_trans hL2a
        (bt3_gEq_trans hL2b
          (bt3_gEq_trans hswap
            (bt3_gEq_trans (bt3_gEq_symm hR2b)
              (bt3_gEq_trans (bt3_gEq_symm hR2a)
                (bt3_gEq_trans (bt3_gEq_symm hR1) (bt3_gEq_symm hR0))))))))


private theorem mMul_mEq_congr {A A' B B' : Mat4} (hA : mEq A A') (hB : mEq B B') :
    mEq (mMul A B) (mMul A' B') := by
  intro i j
  show gEq (sum4 (fun k => gMul (A i k) (B k j)))
           (sum4 (fun k => gMul (A' i k) (B' k j)))
  rw [sum4_eq_bt3_gs, sum4_eq_bt3_gs]
  exact bt3_gs_map_congr (L := List.finRange 4)
    (f := fun k => gMul (A i k) (B k j))
    (g := fun k => gMul (A' i k) (B' k j))
    (fun k => bt3_gMul_congr (hA i k) (hB k j))

private theorem mNeg_mEq_congr {A A' : Mat4} (h : mEq A A') : mEq (mNeg A) (mNeg A') := by
  intro i j
  exact bt3_gNeg_congr (h i j)

private theorem mTranspose_mMul (A B : Mat4) :
    mEq (mTranspose (mMul A B)) (mMul (mTranspose B) (mTranspose A)) := by
  intro i j
  let L : List (Fin 4) := List.finRange 4
  have hL : gEq (mTranspose (mMul A B) i j)
      (bt3_gs (L.map (fun k => gMul (A j k) (B k i)))) :=
    bt3_gEq_of_eq (mMul_entry_eq A B j i)
  have hR : gEq (mMul (mTranspose B) (mTranspose A) i j)
      (bt3_gs (L.map (fun k => gMul (B k i) (A j k)))) :=
    bt3_gEq_of_eq (mMul_entry_eq (mTranspose B) (mTranspose A) i j)
  have hmap : gEq
      (bt3_gs (L.map (fun k => gMul (A j k) (B k i))))
      (bt3_gs (L.map (fun k => gMul (B k i) (A j k)))) :=
    bt3_gs_map_congr (L := L)
      (f := fun k => gMul (A j k) (B k i))
      (g := fun k => gMul (B k i) (A j k))
      (fun k => bt3_gMul_comm_l (A j k) (B k i))
  exact bt3_gEq_trans hL (bt3_gEq_trans hmap (bt3_gEq_symm hR))

private theorem mTranspose_dagger_M2 : mEq (mTranspose (dagger M2)) (mConjE M2) := by
  intro i j
  refine ⟨?_, ?_⟩ <;> rfl

private theorem mMul_neg_cancel (A B C : Mat4) :
    mEq (mMul (mMul (mNeg A) B) (mNeg C)) (mMul (mMul A B) C) := by
  have h1 := mMul_assoc (mNeg A) B (mNeg C)
  have h2 := mMul_neg_left A (mMul B (mNeg C))
  have hstep : mEq (mMul A (mMul B (mNeg C))) (mNeg (mMul A (mMul B C))) :=
    bt3_mEq_trans
      (mMul_mEq_congr (bt3_mEq_refl A) (mMul_neg_right B C))
      (mMul_neg_right A (mMul B C))
  have h3 : mEq (mNeg (mMul A (mMul B (mNeg C))))
      (mNeg (mNeg (mMul A (mMul B C)))) :=
    mNeg_mEq_congr hstep
  have h4 := mNeg_neg_mat (mMul A (mMul B C))
  have h5 := bt3_mEq_symm (mMul_assoc A B C)
  exact bt3_mEq_trans h1 (bt3_mEq_trans h2 (bt3_mEq_trans h3 (bt3_mEq_trans h4 h5)))

private theorem mMul_daggerM2_qTwist4 :
    mEq (mMul (dagger M2) qTwist4) (mNeg (mTranspose M2)) := by
  decide

private theorem mMul_qTwist4_M2 :
    mEq (mMul qTwist4 M2) (mNeg (mConjE M2)) := by
  decide


private theorem qb15_transpose_bridge (X : Mat4) :
    mEq (mMul (mMul (dagger M2) (T_op X)) M2)
        (mTranspose (mMul (mMul (dagger M2) X) M2)) := by
  let A : Mat4 := dagger M2
  let B : Mat4 := M2
  let q : Mat4 := qTwist4
  let X' : Mat4 := mTranspose X
  change mEq (mMul (mMul A (mMul (mMul q X') q)) B)
            (mTranspose (mMul (mMul A X) B))
  have hL1 : mEq (mMul (mMul A (mMul (mMul q X') q)) B)
                    (mMul (mMul (mMul A (mMul q X')) q) B) :=
    mMul_mEq_congr
      (bt3_mEq_symm (mMul_assoc A (mMul q X') q))
      (bt3_mEq_refl B)
  have hL2 : mEq (mMul (mMul (mMul A (mMul q X')) q) B)
                    (mMul (mMul (mMul (mMul A q) X') q) B) :=
    mMul_mEq_congr
      (mMul_mEq_congr
        (bt3_mEq_symm (mMul_assoc A q X'))
        (bt3_mEq_refl q))
      (bt3_mEq_refl B)
  have hL3 : mEq (mMul (mMul (mMul (mMul A q) X') q) B)
                    (mMul (mMul (mMul A q) X') (mMul q B)) :=
    mMul_assoc (mMul (mMul A q) X') q B
  have hAq : mEq (mMul A q) (mNeg (mTranspose M2)) := mMul_daggerM2_qTwist4
  have hqB : mEq (mMul q B) (mNeg (mConjE M2)) := mMul_qTwist4_M2
  have hD : mEq (mMul (mMul A q) X') (mMul (mNeg (mTranspose M2)) X') :=
    mMul_mEq_congr hAq (bt3_mEq_refl X')
  have hL4 : mEq (mMul (mMul (mMul A q) X') (mMul q B))
                    (mMul (mMul (mNeg (mTranspose M2)) X') (mNeg (mConjE M2))) :=
    bt3_mEq_trans
      (mMul_mEq_congr hD (bt3_mEq_refl (mMul q B)))
      (mMul_mEq_congr (bt3_mEq_refl (mMul (mNeg (mTranspose M2)) X')) hqB)
  have hCancel := mMul_neg_cancel (mTranspose M2) X' (mConjE M2)
  have hL : mEq (mMul (mMul A (mMul (mMul q X') q)) B)
                  (mMul (mMul (mTranspose M2) X') (mConjE M2)) :=
    bt3_mEq_trans hL1
      (bt3_mEq_trans hL2
        (bt3_mEq_trans hL3
          (bt3_mEq_trans hL4 hCancel)))
  have hT1 := mTranspose_mMul (mMul A X) B
  have hT2 := mTranspose_mMul A X
  have hT2' : mEq (mMul (mTranspose B) (mTranspose (mMul A X)))
                    (mMul (mTranspose B) (mMul X' (mTranspose A))) :=
    mMul_mEq_congr (bt3_mEq_refl (mTranspose B)) hT2
  have hT3 : mEq (mMul (mTranspose B) (mMul X' (mTranspose A)))
                    (mMul (mTranspose B) (mMul X' (mConjE M2))) :=
    mMul_mEq_congr (bt3_mEq_refl (mTranspose B))
      (mMul_mEq_congr (bt3_mEq_refl X') mTranspose_dagger_M2)
  have hT4 : mEq (mMul (mTranspose B) (mMul X' (mConjE M2)))
                    (mMul (mMul (mTranspose B) X') (mConjE M2)) :=
    bt3_mEq_symm (mMul_assoc (mTranspose B) X' (mConjE M2))
  have hR : mEq (mTranspose (mMul (mMul A X) B))
                  (mMul (mMul (mTranspose B) X') (mConjE M2)) :=
    bt3_mEq_trans hT1 (bt3_mEq_trans hT2' (bt3_mEq_trans hT3 hT4))
  exact bt3_mEq_trans hL (bt3_mEq_symm hR)


private def rDet3c (a b c d e f g h i : GRExpr) : GRExpr :=
  grAdd
    (grSub (grMul a (grSub (grMul e i) (grMul f h)))
           (grMul b (grSub (grMul d i) (grMul f g))))
    (grMul c (grSub (grMul d h) (grMul e g)))

private def rDet4 (M : RMat4) : GRExpr :=
  grAdd
    (grSub (grMul (M 0 0) (rDet3c (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)))
          (grMul (M 0 1) (rDet3c (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3))))
    (grSub (grMul (M 0 2) (rDet3c (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)))
          (grMul (M 0 3) (rDet3c (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2))))

private def rPcov (rp1 rp2 rp3 rE : RingKit.RExpr) : Fin 4 → RingKit.RExpr := fun i =>
  if i.val = 0 then rp1 else if i.val = 1 then rp2 else if i.val = 2 then rp3 else RingKit.RExpr.neg rE

private def rsum4 (f : Fin 4 → GRExpr) : GRExpr :=
  grAdd (f 0) (grAdd (f 1) (grAdd (f 2) (grAdd (f 3) grZero)))

private def rContractADM (rO rX rY rZ rp1 rp2 rp3 rE : RingKit.RExpr) : GRExpr :=
  rsum4 (fun i => rsum4 (fun j =>
    grMul (grOfRat (rPcov rp1 rp2 rp3 rE i))
      (grMul (rInvN2 rO rX rY rZ i j) (grOfRat (rPcov rp1 rp2 rp3 rE j)))))

private def rContractRHS (rO rX rY rZ rp1 rp2 rp3 rE : RingKit.RExpr) : GRExpr :=
  let n2 := rN2 rO rX rY rZ
  let p2 := RingKit.RExpr.add
    (RingKit.RExpr.add (RingKit.RExpr.mul rp1 rp1) (RingKit.RExpr.mul rp2 rp2))
    (RingKit.RExpr.mul rp3 rp3)
  let ep := RingKit.RExpr.add rE
    (RingKit.RExpr.add
      (RingKit.RExpr.add (RingKit.RExpr.mul rX rp1) (RingKit.RExpr.mul rY rp2))
      (RingKit.RExpr.mul rZ rp3))
  grOfRat (RingKit.RExpr.sub (RingKit.RExpr.mul n2 p2) (RingKit.RExpr.mul ep ep))

private def radmR (i j : Fin 4) : GRExpr :=
  rmAdd (rmSub rPIRE (rmScale (grOfRat rO) rPIVE))
    (rmAdd (rmAdd (rmScale (grOfRat rY) rJME0) (rmScale (grOfRat rX) rJME1))
      (rmScale (grNeg (grOfRat rZ)) rJME2)) i j

private theorem qb15_gadm_explicit (Om2 sx sy sz : RatV3) :
    mEq (gADM Om2 sx sy sz)
      (mAdd (mSub PIRE (mScale (gOfRat Om2) PIVE))
        (mAdd (mAdd (mScale (gOfRat sy) JME0) (mScale (gOfRat sx) JME1))
          (mScale (gNeg (gOfRat sz)) JME2))) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [gADM, mAdd, mSub, mScale, PIRE, PIVE, JME0, JME1, JME2, diag4]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 0).1 (radmR 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 0).2 (radmR 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 1).1 (radmR 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 1).2 (radmR 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 2).1 (radmR 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 2).2 (radmR 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 3).1 (radmR 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 0 3).2 (radmR 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 0).1 (radmR 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 0).2 (radmR 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 1).1 (radmR 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 1).2 (radmR 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 2).1 (radmR 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 2).2 (radmR 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 3).1 (radmR 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 1 3).2 (radmR 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 0).1 (radmR 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 0).2 (radmR 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 1).1 (radmR 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 1).2 (radmR 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 2).1 (radmR 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 2).2 (radmR 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 3).1 (radmR 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 2 3).2 (radmR 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 0).1 (radmR 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 0).2 (radmR 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 1).1 (radmR 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 1).2 (radmR 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 2).1 (radmR 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 2).2 (radmR 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 3).1 (radmR 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (radm 3 3).2 (radmR 3 3).2 rfl

private theorem qb15_adm_mul_left (Om2 sx sy sz : RatV3) :
    mEq (mMul (gADM Om2 sx sy sz) (gInvN2 Om2 sx sy sz))
        (mScale (gOfRat (N2 Om2 sx sy sz)) I4) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [mMul, bt3_finRange4, List.foldr, gADM, gInvN2, N2, mScale, I4, mOne]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 0).1 (admR 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 0).2 (admR 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 1).1 (admR 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 1).2 (admR 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 2).1 (admR 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 2).2 (admR 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 3).1 (admR 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 0 3).2 (admR 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 0).1 (admR 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 0).2 (admR 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 1).1 (admR 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 1).2 (admR 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 2).1 (admR 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 2).2 (admR 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 3).1 (admR 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 1 3).2 (admR 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 0).1 (admR 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 0).2 (admR 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 1).1 (admR 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 1).2 (admR 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 2).1 (admR 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 2).2 (admR 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 3).1 (admR 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 2 3).2 (admR 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 0).1 (admR 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 0).2 (admR 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 1).1 (admR 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 1).2 (admR 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 2).1 (admR 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 2).2 (admR 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 3).1 (admR 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (admL 3 3).2 (admR 3 3).2 rfl

private theorem qb15_adm_mul_right (Om2 sx sy sz : RatV3) :
    mEq (mMul (gInvN2 Om2 sx sy sz) (gADM Om2 sx sy sz))
        (mScale (gOfRat (N2 Om2 sx sy sz)) I4) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [mMul, bt3_finRange4, List.foldr, gADM, gInvN2, N2, mScale, I4, mOne]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 0).1 (admR 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 0).2 (admR 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 1).1 (admR 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 1).2 (admR 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 2).1 (admR 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 2).2 (admR 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 3).1 (admR 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 0 3).2 (admR 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 0).1 (admR 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 0).2 (admR 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 1).1 (admR 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 1).2 (admR 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 2).1 (admR 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 2).2 (admR 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 3).1 (admR 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 1 3).2 (admR 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 0).1 (admR 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 0).2 (admR 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 1).1 (admR 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 1).2 (admR 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 2).1 (admR 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 2).2 (admR 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 3).1 (admR 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 2 3).2 (admR 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 0).1 (admR 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 0).2 (admR 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 1).1 (admR 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 1).2 (admR 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 2).1 (admR 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 2).2 (admR 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 3).1 (admR 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rinvAdmL 3 3).2 (admR 3 3).2 rfl

private theorem qb15_det_gadm (Om2 sx sy sz : RatV3) :
    gEq (det4 (gADM Om2 sx sy sz)) (gNeg (gOfRat (N2 Om2 sx sy sz))) := by
  simp only [det4, det3c, gADM, N2]
  refine ⟨?_, ?_⟩
  · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rDet4 radm).1 (grNeg (grOfRat rN2')).1 rfl
  · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz]) (rDet4 radm).2 (grNeg (grOfRat rN2')).2 rfl

private theorem qb15_contract_gadm (Om2 sx sy sz p1 p2 p3 E : RatV3) :
    gEq (contractADM Om2 sx sy sz p1 p2 p3 E)
        (gOfRat (qSub (qMul (N2 Om2 sx sy sz) (qAdd (qAdd (qMul p1 p1) (qMul p2 p2)) (qMul p3 p3)))
                      (qMul (qAdd E (qAdd (qAdd (qMul sx p1) (qMul sy p2)) (qMul sz p3)))
                            (qAdd E (qAdd (qAdd (qMul sx p1) (qMul sy p2)) (qMul sz p3)))))) := by
  simp only [contractADM, gsumL, pCov, gInvN2, N2, bt3_finRange4, List.map, List.foldr]
  refine ⟨?_, ?_⟩
  · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz, p1, p2, p3, E])
      (rContractADM rO rX rY rZ (rvar 4) (rvar 5) (rvar 6) (rvar 7)).1
      (rContractRHS rO rX rY rZ (rvar 4) (rvar 5) (rvar 6) (rvar 7)).1 rfl
  · exact RingKit.qRing_eq (qenvOf [Om2, sx, sy, sz, p1, p2, p3, E])
      (rContractADM rO rX rY rZ (rvar 4) (rvar 5) (rvar 6) (rvar 7)).2
      (rContractRHS rO rX rY rZ (rvar 4) (rvar 5) (rvar 6) (rvar 7)).2 rfl

private theorem qb15_hUKEs (C S : RatV3) :
    mEq (UKE C S) (UKES C S) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [UKE, UKES, mAdd, mSub, mScale, mMul, I4, mOne, KME0, bt3_finRange4, List.foldr]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 0).1 (rUKES (rvar 0) (rvar 1) 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 0).2 (rUKES (rvar 0) (rvar 1) 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 1).1 (rUKES (rvar 0) (rvar 1) 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 1).2 (rUKES (rvar 0) (rvar 1) 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 2).1 (rUKES (rvar 0) (rvar 1) 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 2).2 (rUKES (rvar 0) (rvar 1) 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 3).1 (rUKES (rvar 0) (rvar 1) 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 0 3).2 (rUKES (rvar 0) (rvar 1) 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 0).1 (rUKES (rvar 0) (rvar 1) 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 0).2 (rUKES (rvar 0) (rvar 1) 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 1).1 (rUKES (rvar 0) (rvar 1) 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 1).2 (rUKES (rvar 0) (rvar 1) 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 2).1 (rUKES (rvar 0) (rvar 1) 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 2).2 (rUKES (rvar 0) (rvar 1) 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 3).1 (rUKES (rvar 0) (rvar 1) 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 1 3).2 (rUKES (rvar 0) (rvar 1) 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 0).1 (rUKES (rvar 0) (rvar 1) 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 0).2 (rUKES (rvar 0) (rvar 1) 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 1).1 (rUKES (rvar 0) (rvar 1) 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 1).2 (rUKES (rvar 0) (rvar 1) 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 2).1 (rUKES (rvar 0) (rvar 1) 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 2).2 (rUKES (rvar 0) (rvar 1) 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 3).1 (rUKES (rvar 0) (rvar 1) 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 2 3).2 (rUKES (rvar 0) (rvar 1) 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 0).1 (rUKES (rvar 0) (rvar 1) 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 0).2 (rUKES (rvar 0) (rvar 1) 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 1).1 (rUKES (rvar 0) (rvar 1) 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 1).2 (rUKES (rvar 0) (rvar 1) 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 2).1 (rUKES (rvar 0) (rvar 1) 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 2).2 (rUKES (rvar 0) (rvar 1) 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 3).1 (rUKES (rvar 0) (rvar 1) 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUKE (rvar 0) (rvar 1) 3 3).2 (rUKES (rvar 0) (rvar 1) 3 3).2 rfl

private theorem qb15_hUJEs (C S : RatV3) :
    mEq (UJE C S) (UJES C S) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [UJE, UJES, mAdd, mSub, mScale, mMul, I4, mOne, JME0, bt3_finRange4, List.foldr]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 0).1 (rUJES (rvar 0) (rvar 1) 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 0).2 (rUJES (rvar 0) (rvar 1) 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 1).1 (rUJES (rvar 0) (rvar 1) 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 1).2 (rUJES (rvar 0) (rvar 1) 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 2).1 (rUJES (rvar 0) (rvar 1) 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 2).2 (rUJES (rvar 0) (rvar 1) 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 3).1 (rUJES (rvar 0) (rvar 1) 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 0 3).2 (rUJES (rvar 0) (rvar 1) 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 0).1 (rUJES (rvar 0) (rvar 1) 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 0).2 (rUJES (rvar 0) (rvar 1) 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 1).1 (rUJES (rvar 0) (rvar 1) 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 1).2 (rUJES (rvar 0) (rvar 1) 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 2).1 (rUJES (rvar 0) (rvar 1) 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 2).2 (rUJES (rvar 0) (rvar 1) 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 3).1 (rUJES (rvar 0) (rvar 1) 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 1 3).2 (rUJES (rvar 0) (rvar 1) 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 0).1 (rUJES (rvar 0) (rvar 1) 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 0).2 (rUJES (rvar 0) (rvar 1) 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 1).1 (rUJES (rvar 0) (rvar 1) 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 1).2 (rUJES (rvar 0) (rvar 1) 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 2).1 (rUJES (rvar 0) (rvar 1) 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 2).2 (rUJES (rvar 0) (rvar 1) 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 3).1 (rUJES (rvar 0) (rvar 1) 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 2 3).2 (rUJES (rvar 0) (rvar 1) 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 0).1 (rUJES (rvar 0) (rvar 1) 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 0).2 (rUJES (rvar 0) (rvar 1) 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 1).1 (rUJES (rvar 0) (rvar 1) 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 1).2 (rUJES (rvar 0) (rvar 1) 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 2).1 (rUJES (rvar 0) (rvar 1) 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 2).2 (rUJES (rvar 0) (rvar 1) 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 3).1 (rUJES (rvar 0) (rvar 1) 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rUJE (rvar 0) (rvar 1) 3 3).2 (rUJES (rvar 0) (rvar 1) 3 3).2 rfl

private theorem qb15_twist5_exp (C S : RatV3) :
    mEq (mMul (mMul (UKES C S) etaM) (dagger (UKES C S)))
        (mAdd (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
              (mScale (gOfRat (twoCS C S)) JME0)) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [UKES, mAdd, mSub, mScale, mMul, dagger, I4, mOne, etaM, diag4, JME0, bt3_finRange4, List.foldr, c2mS2, twoCS]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 0).1 (rTwist5R (rvar 0) (rvar 1) 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 0).2 (rTwist5R (rvar 0) (rvar 1) 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 1).1 (rTwist5R (rvar 0) (rvar 1) 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 1).2 (rTwist5R (rvar 0) (rvar 1) 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 2).1 (rTwist5R (rvar 0) (rvar 1) 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 2).2 (rTwist5R (rvar 0) (rvar 1) 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 3).1 (rTwist5R (rvar 0) (rvar 1) 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 0 3).2 (rTwist5R (rvar 0) (rvar 1) 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 0).1 (rTwist5R (rvar 0) (rvar 1) 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 0).2 (rTwist5R (rvar 0) (rvar 1) 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 1).1 (rTwist5R (rvar 0) (rvar 1) 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 1).2 (rTwist5R (rvar 0) (rvar 1) 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 2).1 (rTwist5R (rvar 0) (rvar 1) 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 2).2 (rTwist5R (rvar 0) (rvar 1) 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 3).1 (rTwist5R (rvar 0) (rvar 1) 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 1 3).2 (rTwist5R (rvar 0) (rvar 1) 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 0).1 (rTwist5R (rvar 0) (rvar 1) 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 0).2 (rTwist5R (rvar 0) (rvar 1) 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 1).1 (rTwist5R (rvar 0) (rvar 1) 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 1).2 (rTwist5R (rvar 0) (rvar 1) 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 2).1 (rTwist5R (rvar 0) (rvar 1) 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 2).2 (rTwist5R (rvar 0) (rvar 1) 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 3).1 (rTwist5R (rvar 0) (rvar 1) 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 2 3).2 (rTwist5R (rvar 0) (rvar 1) 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 0).1 (rTwist5R (rvar 0) (rvar 1) 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 0).2 (rTwist5R (rvar 0) (rvar 1) 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 1).1 (rTwist5R (rvar 0) (rvar 1) 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 1).2 (rTwist5R (rvar 0) (rvar 1) 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 2).1 (rTwist5R (rvar 0) (rvar 1) 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 2).2 (rTwist5R (rvar 0) (rvar 1) 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 3).1 (rTwist5R (rvar 0) (rvar 1) 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist5L (rvar 0) (rvar 1) 3 3).2 (rTwist5R (rvar 0) (rvar 1) 3 3).2 rfl

private theorem qb15_twist6_exp (C S : RatV3) :
    mEq (mMul (mMul (UJES C S) etaM) (dagger (UJES C S)))
        (mSub (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
              (mScale (gOfRat (twoCS C S)) KME0)) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 => Fin.cases ?_ (fun j4 => Fin.elim0 j4) j3) j2) j1) j <;>
    simp only [UJES, mAdd, mSub, mScale, mMul, dagger, I4, mOne, etaM, diag4, KME0, bt3_finRange4, List.foldr, c2mS2, twoCS]
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 0).1 (rTwist6R (rvar 0) (rvar 1) 0 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 0).2 (rTwist6R (rvar 0) (rvar 1) 0 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 1).1 (rTwist6R (rvar 0) (rvar 1) 0 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 1).2 (rTwist6R (rvar 0) (rvar 1) 0 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 2).1 (rTwist6R (rvar 0) (rvar 1) 0 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 2).2 (rTwist6R (rvar 0) (rvar 1) 0 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 3).1 (rTwist6R (rvar 0) (rvar 1) 0 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 0 3).2 (rTwist6R (rvar 0) (rvar 1) 0 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 0).1 (rTwist6R (rvar 0) (rvar 1) 1 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 0).2 (rTwist6R (rvar 0) (rvar 1) 1 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 1).1 (rTwist6R (rvar 0) (rvar 1) 1 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 1).2 (rTwist6R (rvar 0) (rvar 1) 1 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 2).1 (rTwist6R (rvar 0) (rvar 1) 1 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 2).2 (rTwist6R (rvar 0) (rvar 1) 1 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 3).1 (rTwist6R (rvar 0) (rvar 1) 1 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 1 3).2 (rTwist6R (rvar 0) (rvar 1) 1 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 0).1 (rTwist6R (rvar 0) (rvar 1) 2 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 0).2 (rTwist6R (rvar 0) (rvar 1) 2 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 1).1 (rTwist6R (rvar 0) (rvar 1) 2 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 1).2 (rTwist6R (rvar 0) (rvar 1) 2 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 2).1 (rTwist6R (rvar 0) (rvar 1) 2 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 2).2 (rTwist6R (rvar 0) (rvar 1) 2 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 3).1 (rTwist6R (rvar 0) (rvar 1) 2 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 2 3).2 (rTwist6R (rvar 0) (rvar 1) 2 3).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 0).1 (rTwist6R (rvar 0) (rvar 1) 3 0).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 0).2 (rTwist6R (rvar 0) (rvar 1) 3 0).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 1).1 (rTwist6R (rvar 0) (rvar 1) 3 1).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 1).2 (rTwist6R (rvar 0) (rvar 1) 3 1).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 2).1 (rTwist6R (rvar 0) (rvar 1) 3 2).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 2).2 (rTwist6R (rvar 0) (rvar 1) 3 2).2 rfl
  · refine ⟨?_, ?_⟩
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 3).1 (rTwist6R (rvar 0) (rvar 1) 3 3).1 rfl
    · exact RingKit.qRing_eq (qenvOf [C, S]) (rTwist6L (rvar 0) (rvar 1) 3 3).2 (rTwist6R (rvar 0) (rvar 1) 3 3).2 rfl


private theorem qb15_hPiR : mEq (toMagic PiR) PIRE := by decide
private theorem qb15_hPiV : mEq (toMagic PiV) PIVE := by decide
private theorem qb15_hJM0 : mEq (JM 0) JME0 := by decide
private theorem qb15_hJM1 : mEq (JM 1) JME1 := by decide
private theorem qb15_hJM2 : mEq (JM 2) JME2 := by decide
private theorem qb15_hKM0 : mEq (KM 0) KME0 := by decide

private theorem qb15_hUK (C S : RatV3) : mEq (UK0 C S) (UKE C S) := by
  unfold UK0 UKE
  exact mAdd_mEq_congr
    (mSub_mEq_congr (bt3_mEq_refl I4)
      (mScale_mEq_congr (bt3_gEq_refl (gMul gI (gOfRat S))) qb15_hKM0))
    (mScale_mEq_congr (bt3_gEq_refl (gOfRat (qSub C qOne)))
      (mMul_mEq_congr qb15_hKM0 qb15_hKM0))

private theorem qb15_hUJ (C S : RatV3) : mEq (UJ0 C S) (UJE C S) := by
  unfold UJ0 UJE
  exact mAdd_mEq_congr
    (mSub_mEq_congr (bt3_mEq_refl I4)
      (mScale_mEq_congr (bt3_gEq_refl (gMul gI (gOfRat S))) qb15_hJM0))
    (mScale_mEq_congr (bt3_gEq_refl (gOfRat (qSub C qOne)))
      (mMul_mEq_congr qb15_hJM0 qb15_hJM0))

private theorem qb15_hUKES (C S : RatV3) : mEq (UK0 C S) (UKES C S) :=
  bt3_mEq_trans (qb15_hUK C S) (qb15_hUKEs C S)

private theorem qb15_hUJES (C S : RatV3) : mEq (UJ0 C S) (UJES C S) :=
  bt3_mEq_trans (qb15_hUJ C S) (qb15_hUJEs C S)

private theorem qb15_gadm_magic (Om2 sx sy sz : RatV3) :
    mEq (gADM Om2 sx sy sz)
      (mAdd (mSub (toMagic PiR) (mScale (gOfRat Om2) (toMagic PiV)))
        (mAdd (mAdd (mScale (gOfRat sy) (JM 0)) (mScale (gOfRat sx) (JM 1)))
          (mScale (gNeg (gOfRat sz)) (JM 2)))) := by
  have hL := qb15_gadm_explicit Om2 sx sy sz
  have h1 : mEq (mSub PIRE (mScale (gOfRat Om2) PIVE))
      (mSub (toMagic PiR) (mScale (gOfRat Om2) (toMagic PiV))) :=
    mSub_mEq_congr (bt3_mEq_symm qb15_hPiR)
      (mScale_mEq_congr (bt3_gEq_refl (gOfRat Om2)) (bt3_mEq_symm qb15_hPiV))
  have h2 : mEq (mScale (gOfRat sy) JME0) (mScale (gOfRat sy) (JM 0)) :=
    mScale_mEq_congr (bt3_gEq_refl (gOfRat sy)) (bt3_mEq_symm qb15_hJM0)
  have h3 : mEq (mScale (gOfRat sx) JME1) (mScale (gOfRat sx) (JM 1)) :=
    mScale_mEq_congr (bt3_gEq_refl (gOfRat sx)) (bt3_mEq_symm qb15_hJM1)
  have h4 : mEq (mScale (gNeg (gOfRat sz)) JME2)
                (mScale (gNeg (gOfRat sz)) (JM 2)) :=
    mScale_mEq_congr (bt3_gEq_refl (gNeg (gOfRat sz))) (bt3_mEq_symm qb15_hJM2)
  have hInner : mEq
      (mAdd (mAdd (mScale (gOfRat sy) JME0) (mScale (gOfRat sx) JME1))
        (mScale (gNeg (gOfRat sz)) JME2))
      (mAdd (mAdd (mScale (gOfRat sy) (JM 0)) (mScale (gOfRat sx) (JM 1)))
        (mScale (gNeg (gOfRat sz)) (JM 2))) :=
    mAdd_mEq_congr (mAdd_mEq_congr h2 h3) h4
  exact bt3_mEq_trans hL (mAdd_mEq_congr h1 hInner)

private theorem qb15_twist5 (C S : RatV3) :
    mEq (mMul (mMul (UK0 C S) etaM) (dagger (UK0 C S)))
        (mAdd (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
              (mScale (gOfRat (twoCS C S)) (JM 0))) := by
  have hUKES := qb15_hUKES C S
  have hL : mEq (mMul (mMul (UK0 C S) etaM) (dagger (UK0 C S)))
                   (mMul (mMul (UKES C S) etaM) (dagger (UKES C S))) :=
    mMul_mEq_congr
      (mMul_mEq_congr hUKES (bt3_mEq_refl etaM))
      (mDagger_mEq_congr hUKES)
  have hR : mEq
      (mAdd (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
        (mScale (gOfRat (twoCS C S)) JME0))
      (mAdd (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
        (mScale (gOfRat (twoCS C S)) (JM 0))) :=
    mAdd_mEq_congr
      (bt3_mEq_refl (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S)))))
      (mScale_mEq_congr (bt3_gEq_refl (gOfRat (twoCS C S))) (bt3_mEq_symm qb15_hJM0))
  exact bt3_mEq_trans hL (bt3_mEq_trans (qb15_twist5_exp C S) hR)

private theorem qb15_twist6 (C S : RatV3) :
    mEq (mMul (mMul (UJ0 C S) etaM) (dagger (UJ0 C S)))
        (mSub (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
              (mScale (gOfRat (twoCS C S)) (KM 0))) := by
  have hUJES := qb15_hUJES C S
  have hL : mEq (mMul (mMul (UJ0 C S) etaM) (dagger (UJ0 C S)))
                   (mMul (mMul (UJES C S) etaM) (dagger (UJES C S))) :=
    mMul_mEq_congr
      (mMul_mEq_congr hUJES (bt3_mEq_refl etaM))
      (mDagger_mEq_congr hUJES)
  have hR : mEq
      (mSub (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
        (mScale (gOfRat (twoCS C S)) KME0))
      (mSub (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
        (mScale (gOfRat (twoCS C S)) (KM 0))) :=
    mSub_mEq_congr
      (bt3_mEq_refl (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S)))))
      (mScale_mEq_congr (bt3_gEq_refl (gOfRat (twoCS C S))) (bt3_mEq_symm qb15_hKM0))
  exact bt3_mEq_trans hL (bt3_mEq_trans (qb15_twist6_exp C S) hR)


theorem QB15_magic_basis_metric_and_lorentz_split :
    QB15_magic_basis_metric_and_lorentz_split_stmt := by
  unfold QB15_magic_basis_metric_and_lorentz_split_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact qb15_transpose_bridge
  · unfold IsRealMat IsSymmMat; decide
  · unfold IsRealMat IsSymmMat; decide
  · unfold IsRealMat IsSymmMat; decide
  · unfold IsRealMat IsSymmMat; decide
  · unfold IsRealMat IsSymmMat; decide
  · unfold IsRealMat IsSymmMat; decide
  · unfold IsImagMat IsSkewMat; decide
  · unfold IsImagMat IsSkewMat; decide
  · unfold IsRealMat IsSkewMat; decide
  · unfold IsRealMat IsSkewMat; decide
  · unfold IsLorentzMat; decide
  · unfold IsLorentzMat; decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem QB15_kerr_adm_metric_shell_and_janus_twist :
    QB15_kerr_adm_metric_shell_and_janus_twist_stmt := by
  unfold QB15_kerr_adm_metric_shell_and_janus_twist_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Om2 sx sy sz
    exact qb15_gadm_magic Om2 sx sy sz
  · intro Om2 sx sy sz
    exact qb15_adm_mul_left Om2 sx sy sz
  · intro Om2 sx sy sz
    exact qb15_adm_mul_right Om2 sx sy sz
  · intro Om2 sx sy sz
    exact qb15_det_gadm Om2 sx sy sz
  · intro Om2 sx sy sz p1 p2 p3 E
    exact qb15_contract_gadm Om2 sx sy sz p1 p2 p3 E
  · intro C S
    exact qb15_twist5 C S
  · intro C S
    exact qb15_twist6 C S

theorem QB15_hermitian_core_shear_wind_and_zero_mode :
    QB15_hermitian_core_shear_wind_and_zero_mode_stmt := by
  unfold QB15_hermitian_core_shear_wind_and_zero_mode_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end QB15
end Qubiticks
