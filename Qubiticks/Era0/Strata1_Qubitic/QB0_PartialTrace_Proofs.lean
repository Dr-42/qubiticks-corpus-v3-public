import Qubiticks.Era0.Strata1_Qubitic.QB0_PartialTrace_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 two-qubit partial-trace split: proofs.

The module works over the exact Gaussian matrix algebra and the committed
sixteen-generator decomposition.  All basis identities are closed by kernel
decision; the only symbolic layer is linearity of the second partial trace and
the finitely many block computations that reduce a general gen16Comb to the
six W/K coordinates.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Qubiticks
namespace QB0PT
open Qubiticks
open Qubiticks.QB0
open Qubiticks.QB2

theorem pt_mEq_refl {n : Nat} (A : GMat n) : mEq A A :=
  fun _ _ => bt3_gEq_refl _

theorem pt_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem pt_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) :
    mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem pt_mAdd_comm {n : Nat} (A B : GMat n) : mEq (mAdd A B) (mAdd B A) :=
  fun i j => bt3_gAdd_comm_l (A i j) (B i j)

theorem pt_mAdd_assoc {n : Nat} (A B C : GMat n) :
    mEq (mAdd (mAdd A B) C) (mAdd A (mAdd B C)) :=
  fun i j => bt3_gAdd_assoc_l (A i j) (B i j) (C i j)

theorem pt_mAdd_zero_left {n : Nat} (A : GMat n) : mEq (mAdd (mZero n) A) A :=
  fun i j => bt3_gAdd_zero_l (A i j)

theorem pt_mAdd_zero_right {n : Nat} (A : GMat n) : mEq (mAdd A (mZero n)) A :=
  fun i j => bt3_gAdd_zero_r (A i j)

theorem pt_mAdd_congr {n : Nat} {A A' B B' : GMat n}
    (h1 : mEq A A') (h2 : mEq B B') : mEq (mAdd A B) (mAdd A' B') :=
  fun i j => bt3_gAdd_congr (h1 i j) (h2 i j)

theorem pt_mScale_congr {n : Nat} {c c' : GaussianRat} {A A' : GMat n}
    (hc : gEq c c') (hA : mEq A A') : mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

theorem pt_mScale_zero_left {n : Nat} (A : GMat n) :
    mEq (mScale gZero A) (mZero n) :=
  fun i j => bt3_gMul_zero_l (A i j)

theorem pt_mScale_zero_right {n : Nat} (c : GaussianRat) :
    mEq (mScale c (mZero n)) (mZero n) :=
  fun i j => bt3_gMul_zero_r c

theorem pt_gAdd_quad (a b c d : GaussianRat) :
    gEq (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd a c) (gAdd b d)) :=
  ⟨bt3_qAdd_quad a.1 b.1 c.1 d.1, bt3_qAdd_quad a.2 b.2 c.2 d.2⟩

theorem pTrace2_zero4 : mEq (pTrace2 (mZero 4)) (mZero 2) :=
  fun _ _ => bt3_gAdd_zero_l gZero

theorem pTrace2_add (A B : Mat4) :
    mEq (pTrace2 (mAdd A B)) (mAdd (pTrace2 A) (pTrace2 B)) := by
  intro i j
  exact pt_gAdd_quad
    (A (tensorIdx2 i 0) (tensorIdx2 j 0)) (B (tensorIdx2 i 0) (tensorIdx2 j 0))
    (A (tensorIdx2 i 1) (tensorIdx2 j 1)) (B (tensorIdx2 i 1) (tensorIdx2 j 1))

theorem pTrace2_scale (c : GaussianRat) (A : Mat4) :
    mEq (pTrace2 (mScale c A)) (mScale c (pTrace2 A)) := by
  intro i j
  exact bt3_gEq_symm (bt3_gMul_distrib_l c
    (A (tensorIdx2 i 0) (tensorIdx2 j 0))
    (A (tensorIdx2 i 1) (tensorIdx2 j 1)))

theorem pTrace2_congr {A B : Mat4} (h : mEq A B) :
    mEq (pTrace2 A) (pTrace2 B) :=
  fun i j => bt3_gAdd_congr
    (h (tensorIdx2 i 0) (tensorIdx2 j 0))
    (h (tensorIdx2 i 1) (tensorIdx2 j 1))

theorem pTrace2_mSum_map {a : Type} (L : List a) (F : a -> Mat4) :
    mEq (pTrace2 (mSum 4 (L.map F)))
      (mSum 2 (L.map (fun x => pTrace2 (F x)))) := by
  induction L with
  | nil => exact pTrace2_zero4
  | cons x xs ih =>
    exact pt_mEq_trans (pTrace2_add (F x) (mSum 4 (xs.map F)))
      (pt_mAdd_congr (pt_mEq_refl _) ih)

theorem pt_mSum2_3 (A B C : Mat2) :
    mEq (mSum 2 [A, B, C]) (mAdd A (mAdd B C)) := by
  change mEq (mAdd A (mAdd B (mAdd C (mZero 2)))) (mAdd A (mAdd B C))
  exact pt_mAdd_congr (pt_mEq_refl A)
    (pt_mAdd_congr (pt_mEq_refl B) (pt_mAdd_zero_right C))

theorem pt_mSum2_map3 (x y z : Nat) (F : Nat -> Mat2) :
    mEq (mSum 2 ([x, y, z].map F))
      (mAdd (F x) (mAdd (F y) (F z))) := by
  have hmap : [x, y, z].map F = [F x, F y, F z] := by simp only [List.map]
  rw [hmap]
  exact pt_mSum2_3 _ _ _

theorem pt_mSum_map_zero {a : Type} (L : List a) (F : a -> Mat2)
    (h : ∀ x ∈ L, mEq (F x) (mZero 2)) :
    mEq (mSum 2 (L.map F)) (mZero 2) := by
  induction L with
  | nil => exact pt_mEq_refl _
  | cons x xs ih =>
    have hx : mEq (F x) (mZero 2) := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, mEq (F y) (mZero 2) :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    exact pt_mEq_trans (pt_mAdd_congr hx (ih hxs)) (pt_mAdd_zero_left (mZero 2))

theorem pt_mSum_append (L M : List Mat2) :
    mEq (mSum 2 (L ++ M)) (mAdd (mSum 2 L) (mSum 2 M)) := by
  induction L with
  | nil => exact pt_mEq_symm (pt_mAdd_zero_left (mSum 2 M))
  | cons x xs ih =>
    change mEq (mAdd x (mSum 2 (xs ++ M))) (mAdd (mAdd x (mSum 2 xs)) (mSum 2 M))
    refine pt_mEq_trans (pt_mAdd_congr (pt_mEq_refl x) ih) ?_
    exact pt_mEq_symm (pt_mAdd_assoc x (mSum 2 xs) (mSum 2 M))

theorem pt_mSum_map_append {a : Type} (L M : List a) (F : a -> Mat2) :
    mEq (mSum 2 ((L ++ M).map F))
      (mAdd (mSum 2 (L.map F)) (mSum 2 (M.map F))) := by
  have hmap : (L ++ M).map F = L.map F ++ M.map F := List.map_append ..
  rw [hmap]
  exact pt_mSum_append _ _

-- Basis-term partial traces.

theorem pt_term_1 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 1)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 1 = (1 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (1 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (1 : Fin 16))) (gen16 (1 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_2 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 2)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 2 = (2 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (2 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (2 : Fin 16))) (gen16 (2 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_3 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 3)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 3 = (3 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (3 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (3 : Fin 16))) (gen16 (3 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_4 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 4)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 4 = (4 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (4 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (4 : Fin 16))) (gen16 (4 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_5 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 5)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 5 = (5 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (5 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (5 : Fin 16))) (gen16 (5 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_6 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 6)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 6 = (6 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (6 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (6 : Fin 16))) (gen16 (6 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_10 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 10)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 10 = (10 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (10 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (10 : Fin 16))) (gen16 (10 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_11 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 11)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 11 = (11 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (11 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (11 : Fin 16))) (gen16 (11 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_12 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 12)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 12 = (12 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (12 : Fin 16))) (mZero 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (12 : Fin 16))) (gen16 (12 : Fin 16)))
    (pt_mEq_trans (pt_mScale_congr (bt3_gEq_refl _) hgen) (pt_mScale_zero_right _))

theorem pt_term_7 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 7)) (mScale (gOfRat (c (7 : Fin 16))) (sigma 1)) := by
  unfold gen16TermOf
  have hfin : finOf 7 = (7 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (7 : Fin 16))) (sigma 1) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (7 : Fin 16))) (gen16 (7 : Fin 16)))
    (pt_mScale_congr (bt3_gEq_refl _) hgen)

theorem pt_term_8 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 8)) (mScale (gOfRat (c (8 : Fin 16))) (sigma 2)) := by
  unfold gen16TermOf
  have hfin : finOf 8 = (8 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (8 : Fin 16))) (sigma 2) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (8 : Fin 16))) (gen16 (8 : Fin 16)))
    (pt_mScale_congr (bt3_gEq_refl _) hgen)

theorem pt_term_9 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 9)) (mScale (gOfRat (c (9 : Fin 16))) (sigma 3)) := by
  unfold gen16TermOf
  have hfin : finOf 9 = (9 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (9 : Fin 16))) (sigma 3) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (9 : Fin 16))) (gen16 (9 : Fin 16)))
    (pt_mScale_congr (bt3_gEq_refl _) hgen)

theorem pt_term_13 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 13)) (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1))) := by
  unfold gen16TermOf
  have hfin : finOf 13 = (13 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (13 : Fin 16))) (mNeg (sigma 1)) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (13 : Fin 16))) (gen16 (13 : Fin 16)))
    (pt_mScale_congr (bt3_gEq_refl _) hgen)

theorem pt_term_14 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 14)) (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2))) := by
  unfold gen16TermOf
  have hfin : finOf 14 = (14 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (14 : Fin 16))) (mNeg (sigma 2)) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (14 : Fin 16))) (gen16 (14 : Fin 16)))
    (pt_mScale_congr (bt3_gEq_refl _) hgen)

theorem pt_term_15 (c : Fin 16 → RatV3) :
    mEq (pTrace2 (gen16TermOf c 15)) (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3))) := by
  unfold gen16TermOf
  have hfin : finOf 15 = (15 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (15 : Fin 16))) (mNeg (sigma 3)) := by decide
  exact pt_mEq_trans (pTrace2_scale (gOfRat (c (15 : Fin 16))) (gen16 (15 : Fin 16)))
    (pt_mScale_congr (bt3_gEq_refl _) hgen)

theorem pt_term_0 (c : Fin 16 → RatV3) (h0 : qEq (c 0) qZero) :
    mEq (pTrace2 (gen16TermOf c 0)) (mZero 2) := by
  unfold gen16TermOf
  have hfin : finOf 0 = (0 : Fin 16) := by decide
  rw [hfin]
  have hgen : mEq (pTrace2 (gen16 (0 : Fin 16))) (mScale (gOfRat qTwo) I2) := by decide
  have hscale : mEq (pTrace2 (gen16TermOf c 0))
      (mScale (gOfRat (c (0 : Fin 16))) (mScale (gOfRat qTwo) I2)) := by
    exact pt_mEq_trans (pTrace2_scale (gOfRat (c (0 : Fin 16))) (gen16 (0 : Fin 16)))
      (pt_mScale_congr (bt3_gEq_refl _) hgen)
  have hc : gEq (gOfRat (c (0 : Fin 16))) gZero := by
    have h := gOfRat_congr h0
    exact bt3_gEq_trans h (bt3_gEq_refl gZero)
  exact pt_mEq_trans hscale
    (pt_mEq_trans (pt_mScale_congr hc (pt_mEq_refl _)) (pt_mScale_zero_left _))

def ptBlockA : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptBlockB : List Nat := [7, 8, 9]
def ptBlockC : List Nat := [10, 11, 12]
def ptBlockD : List Nat := [13, 14, 15]

theorem ptBlockA_sum (c : Fin 16 → RatV3) (h0 : qEq (c 0) qZero) :
    mEq (mSum 2 (ptBlockA.map (fun j => pTrace2 (gen16TermOf c j)))) (mZero 2) := by
  refine pt_mSum_map_zero ptBlockA (fun j => pTrace2 (gen16TermOf c j)) ?_
  intro x hx
  unfold ptBlockA at hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pt_term_0 c h0
  · exact pt_term_1 c
  · exact pt_term_2 c
  · exact pt_term_3 c
  · exact pt_term_4 c
  · exact pt_term_5 c
  · exact pt_term_6 c

theorem ptBlockC_sum (c : Fin 16 → RatV3) :
    mEq (mSum 2 (ptBlockC.map (fun j => pTrace2 (gen16TermOf c j)))) (mZero 2) := by
  refine pt_mSum_map_zero ptBlockC (fun j => pTrace2 (gen16TermOf c j)) ?_
  intro x hx
  unfold ptBlockC at hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pt_term_10 c
  · exact pt_term_11 c
  · exact pt_term_12 c

theorem ptBlockB_sum (c : Fin 16 → RatV3) :
    mEq (mSum 2 (ptBlockB.map (fun j => pTrace2 (gen16TermOf c j))))
      (mAdd (mScale (gOfRat (c (7 : Fin 16))) (sigma 1))
        (mAdd (mScale (gOfRat (c (8 : Fin 16))) (sigma 2))
          (mScale (gOfRat (c (9 : Fin 16))) (sigma 3)))) := by
  unfold ptBlockB
  have h := pt_mSum2_map3 7 8 9 (fun j => pTrace2 (gen16TermOf c j))
  exact pt_mEq_trans h
    (pt_mAdd_congr (pt_term_7 c) (pt_mAdd_congr (pt_term_8 c) (pt_term_9 c)))

theorem ptBlockD_sum (c : Fin 16 → RatV3) :
    mEq (mSum 2 (ptBlockD.map (fun j => pTrace2 (gen16TermOf c j))))
      (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
        (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
          (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3))))) := by
  unfold ptBlockD
  have h := pt_mSum2_map3 13 14 15 (fun j => pTrace2 (gen16TermOf c j))
  exact pt_mEq_trans h
    (pt_mAdd_congr (pt_term_13 c) (pt_mAdd_congr (pt_term_14 c) (pt_term_15 c)))

theorem fromTo16_decomp :
    fromTo 0 16 = ptBlockA ++ (ptBlockB ++ (ptBlockC ++ ptBlockD)) := by decide

theorem pTrace2_gen16Comb_normal (c : Fin 16 → RatV3) (h0 : qEq (c 0) qZero) :
    mEq (pTrace2 (gen16Comb c)) (wkReduced c) := by
  let F : Nat -> Mat2 := fun j => pTrace2 (gen16TermOf c j)
  have hgen : mEq (pTrace2 (gen16Comb c)) (mSum 2 ((fromTo 0 16).map F)) := by
    have h1 : mEq (pTrace2 (gen16Comb c))
        (pTrace2 (mSum 4 ((fromTo 0 16).map (gen16TermOf c)))) :=
      pTrace2_congr (gen16Comb_eq_of c)
    have h2 : mEq (pTrace2 (mSum 4 ((fromTo 0 16).map (gen16TermOf c))))
        (mSum 2 ((fromTo 0 16).map (fun j => pTrace2 (gen16TermOf c j)))) :=
      pTrace2_mSum_map (fromTo 0 16) (gen16TermOf c)
    exact pt_mEq_trans h1 h2
  have hsplit : mEq (mSum 2 ((fromTo 0 16).map F))
      (mAdd (mSum 2 (ptBlockA.map F))
        (mAdd (mSum 2 (ptBlockB.map F))
          (mAdd (mSum 2 (ptBlockC.map F)) (mSum 2 (ptBlockD.map F))))) := by
    rw [fromTo16_decomp]
    have h1 := pt_mSum_map_append ptBlockA (ptBlockB ++ (ptBlockC ++ ptBlockD)) F
    have h2 := pt_mSum_map_append ptBlockB (ptBlockC ++ ptBlockD) F
    have h3 := pt_mSum_map_append ptBlockC ptBlockD F
    exact pt_mEq_trans h1 (pt_mAdd_congr (pt_mEq_refl _)
      (pt_mEq_trans h2 (pt_mAdd_congr (pt_mEq_refl _) h3)))
  have hA := ptBlockA_sum c h0
  have hB := ptBlockB_sum c
  have hC := ptBlockC_sum c
  have hD := ptBlockD_sum c
  have hblocks : mEq
      (mAdd (mSum 2 (ptBlockA.map F))
        (mAdd (mSum 2 (ptBlockB.map F))
          (mAdd (mSum 2 (ptBlockC.map F)) (mSum 2 (ptBlockD.map F)))))
      (mAdd (mZero 2)
        (mAdd (mAdd (mScale (gOfRat (c (7 : Fin 16))) (sigma 1))
            (mAdd (mScale (gOfRat (c (8 : Fin 16))) (sigma 2))
              (mScale (gOfRat (c (9 : Fin 16))) (sigma 3))))
          (mAdd (mZero 2)
            (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
              (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
                (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3)))))))) := by
    exact pt_mAdd_congr hA (pt_mAdd_congr hB (pt_mAdd_congr hC hD))
  have hz1 : mEq
      (mAdd (mZero 2)
        (mAdd (mAdd (mScale (gOfRat (c (7 : Fin 16))) (sigma 1))
            (mAdd (mScale (gOfRat (c (8 : Fin 16))) (sigma 2))
              (mScale (gOfRat (c (9 : Fin 16))) (sigma 3))))
          (mAdd (mZero 2)
            (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
              (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
                (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3))))))))
      (mAdd (mAdd (mScale (gOfRat (c (7 : Fin 16))) (sigma 1))
          (mAdd (mScale (gOfRat (c (8 : Fin 16))) (sigma 2))
            (mScale (gOfRat (c (9 : Fin 16))) (sigma 3))))
        (mAdd (mZero 2)
          (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
            (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
              (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3))))))) :=
    pt_mAdd_zero_left _
  have hz2 : mEq
      (mAdd (mAdd (mScale (gOfRat (c (7 : Fin 16))) (sigma 1))
          (mAdd (mScale (gOfRat (c (8 : Fin 16))) (sigma 2))
            (mScale (gOfRat (c (9 : Fin 16))) (sigma 3))))
        (mAdd (mZero 2)
          (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
            (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
              (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3)))))))
      (wkReduced c) := by
    have hinner : mEq
        (mAdd (mZero 2)
          (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
            (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
              (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3))))))
        (mAdd (mScale (gOfRat (c (13 : Fin 16))) (mNeg (sigma 1)))
          (mAdd (mScale (gOfRat (c (14 : Fin 16))) (mNeg (sigma 2)))
            (mScale (gOfRat (c (15 : Fin 16))) (mNeg (sigma 3))))) :=
      pt_mAdd_zero_left _
    exact pt_mAdd_congr (pt_mEq_refl _) hinner
  exact pt_mEq_trans hgen (pt_mEq_trans hsplit (pt_mEq_trans hblocks (pt_mEq_trans hz1 hz2)))

theorem partialTrace_basis : partialTraceBasisPart := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem partialTrace_density : partialTraceDensityPart := by
  intro rho hHerm hTrace
  let drho : Mat4 := mSub rho (mScale gQuarter I4)
  have hI4 : IsHerm4 I4 := by decide
  have hScaleHerm : IsHerm4 (mScale gQuarter I4) :=
    qb2_herm_scale_real qQuarter hI4
  have hHermD : IsHerm4 drho := qb2_herm_sub hHerm hScaleHerm
  have hTraceD : gEq (tr4 drho) gZero := by
    have hsub := qb2_mTr_sub rho (mScale gQuarter I4)
    have hScaleTrace : gEq (tr4 (mScale gQuarter I4)) gOne := by decide
    have hAdd : gEq (gAdd (tr4 rho) (gNeg (tr4 (mScale gQuarter I4))))
        (gAdd gOne (gNeg gOne)) :=
      bt3_gAdd_congr hTrace (bt3_gNeg_congr hScaleTrace)
    have hZero : gEq (gAdd gOne (gNeg gOne)) gZero := bt3_gSub_self gOne
    exact bt3_gEq_trans hsub (bt3_gEq_trans hAdd hZero)
  obtain ⟨c, hc0, hcomb⟩ := T_QB_0_2_traceless drho hHermD hTraceD
  have hpt : mEq (pTrace2 drho) (wkReduced c) :=
    pt_mEq_trans (pTrace2_congr hcomb) (pTrace2_gen16Comb_normal c hc0)
  exact ⟨c, hc0, hcomb, hpt⟩

theorem T_QB0_partialTrace_split : T_QB0_partialTrace_split_stmt :=
  ⟨partialTrace_basis, partialTrace_density⟩

end QB0PT
end Qubiticks
