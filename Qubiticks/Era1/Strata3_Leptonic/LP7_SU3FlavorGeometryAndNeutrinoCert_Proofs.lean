import Qubiticks.Era1.Strata3_Leptonic.LP7_SU3FlavorGeometryAndNeutrinoCert_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_LinAlg_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks

namespace LP7

open Qubiticks
open Qubiticks.RingKit

private def gsumList : List GaussianRat → GaussianRat
  | [] => gZero
  | x :: xs => gAdd x (gsumList xs)

private theorem gAdd_head_swap (a b rest : GaussianRat) :
    gEq (gAdd a (gAdd b rest)) (gAdd b (gAdd a rest)) := by
  have h1 : gEq (gAdd a (gAdd b rest)) (gAdd (gAdd a b) rest) :=
    bt3_gEq_symm (bt3_gAdd_assoc_l a b rest)
  have h2 : gEq (gAdd (gAdd a b) rest) (gAdd (gAdd b a) rest) :=
    bt3_gAdd_congr (bt3_gAdd_comm_l a b) (bt3_gEq_refl rest)
  have h3 : gEq (gAdd (gAdd b a) rest) (gAdd b (gAdd a rest)) :=
    bt3_gAdd_assoc_l b a rest
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

private theorem gsumList_append (L1 L2 : List GaussianRat) :
    gEq (gsumList (L1 ++ L2)) (gAdd (gsumList L1) (gsumList L2)) := by
  induction L1 with
  | nil =>
      exact bt3_gEq_symm (bt3_gAdd_zero_l (gsumList L2))
  | cons x xs ih =>
      have h1 : gEq (gsumList ((x :: xs) ++ L2))
          (gAdd x (gAdd (gsumList xs) (gsumList L2))) :=
        bt3_gAdd_congr (bt3_gEq_refl x) ih
      have h2 : gEq (gAdd x (gAdd (gsumList xs) (gsumList L2)))
          (gAdd (gAdd x (gsumList xs)) (gsumList L2)) :=
        bt3_gEq_symm (bt3_gAdd_assoc_l x (gsumList xs) (gsumList L2))
      exact bt3_gEq_trans h1 h2

private theorem gsumList_swap (pre suf : List GaussianRat) (a b : GaussianRat) :
    gEq (gsumList (pre ++ a :: b :: suf))
        (gsumList (pre ++ b :: a :: suf)) := by
  induction pre with
  | nil => exact gAdd_head_swap a b (gsumList suf)
  | cons x xs ih =>
      exact bt3_gAdd_congr (bt3_gEq_refl x) ih

private theorem gsumList_transpose (f : Fin 3 → Fin 3 → GaussianRat) :
    gEq (gsumList [f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2])
        (gsumList [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1, f 2 1, f 0 2, f 1 2, f 2 2]) := by
  let L0 : List GaussianRat := [f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2]
  let L1 : List GaussianRat := [f 0 0, f 0 1, f 1 0, f 0 2, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2]
  let L2 : List GaussianRat := [f 0 0, f 1 0, f 0 1, f 0 2, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2]
  let L3 : List GaussianRat := [f 0 0, f 1 0, f 0 1, f 0 2, f 1 1, f 2 0, f 1 2, f 2 1, f 2 2]
  let L4 : List GaussianRat := [f 0 0, f 1 0, f 0 1, f 0 2, f 2 0, f 1 1, f 1 2, f 2 1, f 2 2]
  let L5 : List GaussianRat := [f 0 0, f 1 0, f 0 1, f 2 0, f 0 2, f 1 1, f 1 2, f 2 1, f 2 2]
  let L6 : List GaussianRat := [f 0 0, f 1 0, f 2 0, f 0 1, f 0 2, f 1 1, f 1 2, f 2 1, f 2 2]
  let L7 : List GaussianRat := [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1, f 0 2, f 1 2, f 2 1, f 2 2]
  let L8 : List GaussianRat := [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1, f 0 2, f 2 1, f 1 2, f 2 2]
  let L9 : List GaussianRat := [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1, f 2 1, f 0 2, f 1 2, f 2 2]
  have s0 : gEq (gsumList L0) (gsumList L1) := gsumList_swap [f 0 0, f 0 1] [f 1 1, f 1 2, f 2 0, f 2 1, f 2 2] (f 0 2) (f 1 0)
  have s1 : gEq (gsumList L1) (gsumList L2) := gsumList_swap [f 0 0] [f 0 2, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2] (f 0 1) (f 1 0)
  have s2 : gEq (gsumList L2) (gsumList L3) := gsumList_swap [f 0 0, f 1 0, f 0 1, f 0 2, f 1 1] [f 2 1, f 2 2] (f 1 2) (f 2 0)
  have s3 : gEq (gsumList L3) (gsumList L4) := gsumList_swap [f 0 0, f 1 0, f 0 1, f 0 2] [f 1 2, f 2 1, f 2 2] (f 1 1) (f 2 0)
  have s4 : gEq (gsumList L4) (gsumList L5) := gsumList_swap [f 0 0, f 1 0, f 0 1] [f 1 1, f 1 2, f 2 1, f 2 2] (f 0 2) (f 2 0)
  have s5 : gEq (gsumList L5) (gsumList L6) := gsumList_swap [f 0 0, f 1 0] [f 0 2, f 1 1, f 1 2, f 2 1, f 2 2] (f 0 1) (f 2 0)
  have s6 : gEq (gsumList L6) (gsumList L7) := gsumList_swap [f 0 0, f 1 0, f 2 0, f 0 1] [f 1 2, f 2 1, f 2 2] (f 0 2) (f 1 1)
  have s7 : gEq (gsumList L7) (gsumList L8) := gsumList_swap [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1, f 0 2] [f 2 2] (f 1 2) (f 2 1)
  have s8 : gEq (gsumList L8) (gsumList L9) := gsumList_swap [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1] [f 1 2, f 2 2] (f 0 2) (f 2 1)
  have hchain : gEq (gsumList L0) (gsumList L9) := bt3_gEq_trans s0 (bt3_gEq_trans s1 (bt3_gEq_trans s2 (bt3_gEq_trans s3 (bt3_gEq_trans s4 (bt3_gEq_trans s5 (bt3_gEq_trans s6 (bt3_gEq_trans s7 (s8))))))))
  exact hchain

private def gsum3 (f : Fin 3 → GaussianRat) : GaussianRat :=
  gAdd (f 0) (gAdd (f 1) (gAdd (f 2) gZero))

private theorem gsum3_eq_gsumList (f : Fin 3 → GaussianRat) :
    gEq (gsum3 f) (gsumList [f 0, f 1, f 2]) := by
  unfold gsum3 gsumList
  exact bt3_gEq_refl _

private theorem gsum3_congr {f g : Fin 3 → GaussianRat}
    (h : ∀ k, gEq (f k) (g k)) : gEq (gsum3 f) (gsum3 g) := by
  unfold gsum3
  exact bt3_gAdd_congr (h 0)
    (bt3_gAdd_congr (h 1) (bt3_gAdd_congr (h 2) (bt3_gEq_refl gZero)))

private theorem gsum3_list3 (A B C : List GaussianRat) :
    gEq (gAdd (gsumList A) (gAdd (gsumList B) (gAdd (gsumList C) gZero)))
        (gsumList (A ++ (B ++ C))) := by
  have hA : gEq (gsumList (A ++ (B ++ C))) (gAdd (gsumList A) (gsumList (B ++ C))) :=
    gsumList_append A (B ++ C)
  have hB : gEq (gsumList (B ++ C)) (gAdd (gsumList B) (gsumList C)) :=
    gsumList_append B C
  have hR : gEq (gsumList (A ++ (B ++ C)))
      (gAdd (gsumList A) (gAdd (gsumList B) (gsumList C))) :=
    bt3_gEq_trans hA (bt3_gAdd_congr (bt3_gEq_refl (gsumList A)) hB)
  have hL : gEq (gAdd (gsumList A) (gAdd (gsumList B) (gAdd (gsumList C) gZero)))
      (gAdd (gsumList A) (gAdd (gsumList B) (gsumList C))) :=
    bt3_gAdd_congr (bt3_gEq_refl (gsumList A))
      (bt3_gAdd_congr (bt3_gEq_refl (gsumList B)) (bt3_gAdd_zero_r (gsumList C)))
  exact bt3_gEq_trans hL (bt3_gEq_symm hR)

private theorem gsum3_swap (f : Fin 3 → Fin 3 → GaussianRat) :
    gEq (gsum3 (fun k => gsum3 (fun l => f k l)))
        (gsum3 (fun l => gsum3 (fun k => f k l))) := by
  let R0 : List GaussianRat := [f 0 0, f 0 1, f 0 2]
  let R1 : List GaussianRat := [f 1 0, f 1 1, f 1 2]
  let R2 : List GaussianRat := [f 2 0, f 2 1, f 2 2]
  let C0 : List GaussianRat := [f 0 0, f 1 0, f 2 0]
  let C1 : List GaussianRat := [f 0 1, f 1 1, f 2 1]
  let C2 : List GaussianRat := [f 0 2, f 1 2, f 2 2]
  have hrow : gEq (gsum3 (fun k => gsum3 (fun l => f k l)))
      (gsumList [f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2]) := by
    have h1 : gEq (gsum3 (fun k => gsum3 (fun l => f k l)))
        (gsum3 (fun k => gsumList [f k 0, f k 1, f k 2])) :=
      gsum3_congr (fun k => gsum3_eq_gsumList (fun l => f k l))
    have h2 : gEq (gAdd (gsumList R0) (gAdd (gsumList R1) (gAdd (gsumList R2) gZero)))
        (gsumList (R0 ++ (R1 ++ R2))) := gsum3_list3 R0 R1 R2
    exact bt3_gEq_trans h1 h2
  have hcol : gEq (gsum3 (fun l => gsum3 (fun k => f k l)))
      (gsumList [f 0 0, f 1 0, f 2 0, f 0 1, f 1 1, f 2 1, f 0 2, f 1 2, f 2 2]) := by
    have h1 : gEq (gsum3 (fun l => gsum3 (fun k => f k l)))
        (gsum3 (fun l => gsumList [f 0 l, f 1 l, f 2 l])) :=
      gsum3_congr (fun l => gsum3_eq_gsumList (fun k => f k l))
    have h2 : gEq (gAdd (gsumList C0) (gAdd (gsumList C1) (gAdd (gsumList C2) gZero)))
        (gsumList (C0 ++ (C1 ++ C2))) := gsum3_list3 C0 C1 C2
    exact bt3_gEq_trans h1 h2
  exact bt3_gEq_trans hrow (bt3_gEq_trans (gsumList_transpose f) (bt3_gEq_symm hcol))

private theorem gMul_gsum3 (a : GaussianRat) (f : Fin 3 → GaussianRat) :
    gEq (gMul a (gsum3 f)) (gsum3 (fun k => gMul a (f k))) := by
  unfold gsum3
  have h1 := bt3_gMul_distrib_l a (f 0) (gAdd (f 1) (gAdd (f 2) gZero))
  have h2 := bt3_gMul_distrib_l a (f 1) (gAdd (f 2) gZero)
  have h3 := bt3_gMul_distrib_l a (f 2) gZero
  have h4 : gEq (gMul a gZero) gZero := bt3_gMul_zero_r a
  have h3' : gEq (gMul a (gAdd (f 2) gZero)) (gAdd (gMul a (f 2)) gZero) :=
    bt3_gEq_trans h3 (bt3_gAdd_congr (bt3_gEq_refl (gMul a (f 2))) h4)
  have h23 : gEq (gMul a (gAdd (f 1) (gAdd (f 2) gZero)))
      (gAdd (gMul a (f 1)) (gAdd (gMul a (f 2)) gZero)) :=
    bt3_gEq_trans h2 (bt3_gAdd_congr (bt3_gEq_refl (gMul a (f 1))) h3')
  exact bt3_gEq_trans h1 (bt3_gAdd_congr (bt3_gEq_refl (gMul a (f 0))) h23)

private theorem gsum3_mul_right (f : Fin 3 → GaussianRat) (a : GaussianRat) :
    gEq (gMul (gsum3 f) a) (gsum3 (fun k => gMul (f k) a)) := by
  have h1 : gEq (gMul (gsum3 f) a) (gMul a (gsum3 f)) := bt3_gMul_comm_l (gsum3 f) a
  have h2 : gEq (gMul a (gsum3 f)) (gsum3 (fun k => gMul a (f k))) := gMul_gsum3 a f
  have h3 : gEq (gsum3 (fun k => gMul a (f k))) (gsum3 (fun k => gMul (f k) a)) :=
    gsum3_congr (fun k => bt3_gMul_comm_l a (f k))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

private theorem mMul3_entry (A B : GMat 3) (i j : Fin 3) :
    mMul A B i j =
      gAdd (gMul (A i 0) (B 0 j))
        (gAdd (gMul (A i 1) (B 1 j))
          (gAdd (gMul (A i 2) (B 2 j)) gZero)) := by
  simp [mMul, List.finRange, List.foldr]

private theorem mMul_eq_gsum3 (A B : GMat 3) (i j : Fin 3) :
    gEq (mMul A B i j) (gsum3 (fun k => gMul (A i k) (B k j))) := by
  rw [mMul3_entry A B i j]
  unfold gsum3
  exact bt3_gEq_refl _

private theorem mMul_assoc3 (A B C : GMat 3) :
    mEq (mMul (mMul A B) C) (mMul A (mMul B C)) := by
  intro i j
  have hL1 : gEq ((mMul (mMul A B) C) i j)
      (gsum3 (fun k => gMul (gsum3 (fun l => gMul (A i l) (B l k))) (C k j))) := by
    have h0 := mMul_eq_gsum3 (mMul A B) C i j
    have h1 : gEq (gsum3 (fun k => gMul (mMul A B i k) (C k j)))
        (gsum3 (fun k => gMul (gsum3 (fun l => gMul (A i l) (B l k))) (C k j))) :=
      gsum3_congr (fun k => bt3_gMul_congr (mMul_eq_gsum3 A B i k) (bt3_gEq_refl (C k j)))
    exact bt3_gEq_trans h0 h1
  have hL2 : gEq (gsum3 (fun k => gMul (gsum3 (fun l => gMul (A i l) (B l k))) (C k j)))
      (gsum3 (fun k => gsum3 (fun l => gMul (gMul (A i l) (B l k)) (C k j)))) :=
    gsum3_congr (fun k => gsum3_mul_right (fun l => gMul (A i l) (B l k)) (C k j))
  have hL3 : gEq (gsum3 (fun k => gsum3 (fun l => gMul (gMul (A i l) (B l k)) (C k j))))
      (gsum3 (fun l => gsum3 (fun k => gMul (gMul (A i l) (B l k)) (C k j)))) :=
    gsum3_swap (fun k l => gMul (gMul (A i l) (B l k)) (C k j))
  have hL4 : gEq (gsum3 (fun l => gsum3 (fun k => gMul (gMul (A i l) (B l k)) (C k j))))
      (gsum3 (fun l => gsum3 (fun k => gMul (A i l) (gMul (B l k) (C k j))))) :=
    gsum3_congr (fun l => gsum3_congr (fun k => bt3_gMul_assoc_l (A i l) (B l k) (C k j)))
  have hL5 : gEq (gsum3 (fun l => gsum3 (fun k => gMul (A i l) (gMul (B l k) (C k j)))))
      (gsum3 (fun l => gMul (A i l) (gsum3 (fun k => gMul (B l k) (C k j))))) :=
    gsum3_congr (fun l => bt3_gEq_symm (gMul_gsum3 (A i l) (fun k => gMul (B l k) (C k j))))
  have hR : gEq (mMul A (mMul B C) i j)
      (gsum3 (fun l => gMul (A i l) (mMul B C l j))) :=
    mMul_eq_gsum3 A (mMul B C) i j
  have hR2 : gEq (gsum3 (fun l => gMul (A i l) (mMul B C l j)))
      (gsum3 (fun l => gMul (A i l) (gsum3 (fun k => gMul (B l k) (C k j))))) :=
    gsum3_congr (fun l => bt3_gMul_congr (bt3_gEq_refl (A i l)) (mMul_eq_gsum3 B C l j))
  exact bt3_gEq_trans hL1 (bt3_gEq_trans hL2 (bt3_gEq_trans hL3
    (bt3_gEq_trans hL4 (bt3_gEq_trans hL5 (bt3_gEq_symm (bt3_gEq_trans hR hR2))))))

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro i
  match i with
  | ⟨0, hp⟩ => exact h0
  | ⟨1, hp⟩ => exact h1
  | ⟨2, hp⟩ => exact h2

private theorem gAdd_zero_products (a b : GaussianRat) :
    gEq (gAdd (gMul gZero a) (gAdd (gMul gZero b) gZero)) gZero := by
  have h1 : gEq (gMul gZero a) gZero := bt3_gMul_zero_l a
  have h2 : gEq (gMul gZero b) gZero := bt3_gMul_zero_l b
  have hinner : gEq (gAdd (gMul gZero b) gZero) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr h2 (bt3_gEq_refl gZero)) (bt3_gAdd_zero_l gZero)
  exact bt3_gEq_trans (bt3_gAdd_congr h1 hinner) (bt3_gAdd_zero_l gZero)

private theorem gAdd_zero_products_r (a b : GaussianRat) :
    gEq (gAdd (gMul a gZero) (gAdd (gMul b gZero) gZero)) gZero := by
  have h1 : gEq (gMul a gZero) gZero := bt3_gMul_zero_r a
  have h2 : gEq (gMul b gZero) gZero := bt3_gMul_zero_r b
  have hinner : gEq (gAdd (gMul b gZero) gZero) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr h2 (bt3_gEq_refl gZero)) (bt3_gAdd_zero_l gZero)
  exact bt3_gEq_trans (bt3_gAdd_congr h1 hinner) (bt3_gAdd_zero_l gZero)

private theorem gsum3_one_left0 (a0 a1 a2 : GaussianRat) :
    gEq (gAdd (gMul gOne a0) (gAdd (gMul gZero a1) (gAdd (gMul gZero a2) gZero))) a0 :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_one_l a0) (gAdd_zero_products a1 a2))
    (bt3_gAdd_zero_r a0)

private theorem gsum3_one_left1 (a0 a1 a2 : GaussianRat) :
    gEq (gAdd (gMul gZero a0) (gAdd (gMul gOne a1) (gAdd (gMul gZero a2) gZero))) a1 := by
  have htail : gEq (gAdd (gMul gOne a1) (gAdd (gMul gZero a2) gZero)) a1 :=
    bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gMul_one_l a1)
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l a2) (bt3_gEq_refl gZero))
          (bt3_gAdd_zero_l gZero)))
      (bt3_gAdd_zero_r a1)
  exact bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gMul_zero_l a0) htail)
    (bt3_gAdd_zero_l a1)

private theorem gsum3_one_left2 (a0 a1 a2 : GaussianRat) :
    gEq (gAdd (gMul gZero a0) (gAdd (gMul gZero a1) (gAdd (gMul gOne a2) gZero))) a2 := by
  have h2 : gEq (gAdd (gMul gOne a2) gZero) a2 :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_one_l a2) (bt3_gEq_refl gZero)) (bt3_gAdd_zero_r a2)
  have h12 : gEq (gAdd (gMul gZero a1) (gAdd (gMul gOne a2) gZero)) a2 :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l a1) h2) (bt3_gAdd_zero_l a2)
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l a0) h12) (bt3_gAdd_zero_l a2)

private theorem gsum3_one_right0 (a0 a1 a2 : GaussianRat) :
    gEq (gAdd (gMul a0 gOne) (gAdd (gMul a1 gZero) (gAdd (gMul a2 gZero) gZero))) a0 := by
  have h : gEq
      (gAdd (gMul a0 gOne) (gAdd (gMul a1 gZero) (gAdd (gMul a2 gZero) gZero)))
      (gAdd (gMul gOne a0) (gAdd (gMul gZero a1) (gAdd (gMul gZero a2) gZero))) :=
    bt3_gAdd_congr (bt3_gMul_comm_l a0 gOne)
      (bt3_gAdd_congr (bt3_gMul_comm_l a1 gZero)
        (bt3_gAdd_congr (bt3_gMul_comm_l a2 gZero) (bt3_gEq_refl gZero)))
  exact bt3_gEq_trans h (gsum3_one_left0 a0 a1 a2)

private theorem gsum3_one_right1 (a0 a1 a2 : GaussianRat) :
    gEq (gAdd (gMul a0 gZero) (gAdd (gMul a1 gOne) (gAdd (gMul a2 gZero) gZero))) a1 := by
  have h : gEq
      (gAdd (gMul a0 gZero) (gAdd (gMul a1 gOne) (gAdd (gMul a2 gZero) gZero)))
      (gAdd (gMul gZero a0) (gAdd (gMul gOne a1) (gAdd (gMul gZero a2) gZero))) :=
    bt3_gAdd_congr (bt3_gMul_comm_l a0 gZero)
      (bt3_gAdd_congr (bt3_gMul_comm_l a1 gOne)
        (bt3_gAdd_congr (bt3_gMul_comm_l a2 gZero) (bt3_gEq_refl gZero)))
  exact bt3_gEq_trans h (gsum3_one_left1 a0 a1 a2)

private theorem gsum3_one_right2 (a0 a1 a2 : GaussianRat) :
    gEq (gAdd (gMul a0 gZero) (gAdd (gMul a1 gZero) (gAdd (gMul a2 gOne) gZero))) a2 := by
  have h : gEq
      (gAdd (gMul a0 gZero) (gAdd (gMul a1 gZero) (gAdd (gMul a2 gOne) gZero)))
      (gAdd (gMul gZero a0) (gAdd (gMul gZero a1) (gAdd (gMul gOne a2) gZero))) :=
    bt3_gAdd_congr (bt3_gMul_comm_l a0 gZero)
      (bt3_gAdd_congr (bt3_gMul_comm_l a1 gZero)
        (bt3_gAdd_congr (bt3_gMul_comm_l a2 gOne) (bt3_gEq_refl gZero)))
  exact bt3_gEq_trans h (gsum3_one_left2 a0 a1 a2)

private theorem mMul_one_left3_row0 (A : GMat 3) (j : Fin 3) :
    gEq (mMul (mOne 3) A 0 j) (A 0 j) := by
  rw [mMul3_entry (mOne 3) A 0 j]
  exact gsum3_one_left0 (A 0 j) (A 1 j) (A 2 j)

private theorem mMul_one_left3_row1 (A : GMat 3) (j : Fin 3) :
    gEq (mMul (mOne 3) A 1 j) (A 1 j) := by
  rw [mMul3_entry (mOne 3) A 1 j]
  exact gsum3_one_left1 (A 0 j) (A 1 j) (A 2 j)

private theorem mMul_one_left3_row2 (A : GMat 3) (j : Fin 3) :
    gEq (mMul (mOne 3) A 2 j) (A 2 j) := by
  rw [mMul3_entry (mOne 3) A 2 j]
  exact gsum3_one_left2 (A 0 j) (A 1 j) (A 2 j)

private theorem mMul_one_right3_col0 (A : GMat 3) (i : Fin 3) :
    gEq (mMul A (mOne 3) i 0) (A i 0) := by
  rw [mMul3_entry A (mOne 3) i 0]
  exact gsum3_one_right0 (A i 0) (A i 1) (A i 2)

private theorem mMul_one_right3_col1 (A : GMat 3) (i : Fin 3) :
    gEq (mMul A (mOne 3) i 1) (A i 1) := by
  rw [mMul3_entry A (mOne 3) i 1]
  exact gsum3_one_right1 (A i 0) (A i 1) (A i 2)

private theorem mMul_one_right3_col2 (A : GMat 3) (i : Fin 3) :
    gEq (mMul A (mOne 3) i 2) (A i 2) := by
  rw [mMul3_entry A (mOne 3) i 2]
  exact gsum3_one_right2 (A i 0) (A i 1) (A i 2)

private theorem mMul_one_left3 (A : GMat 3) : mEq (mMul (mOne 3) A) A := by
  intro i j
  refine fin3_cases (P := fun i' => gEq (mMul (mOne 3) A i' j) (A i' j)) ?_ ?_ ?_ i
  · exact mMul_one_left3_row0 A j
  · exact mMul_one_left3_row1 A j
  · exact mMul_one_left3_row2 A j

private theorem mMul_one_right3 (A : GMat 3) : mEq (mMul A (mOne 3)) A := by
  intro i j
  refine fin3_cases (P := fun j' => gEq (mMul A (mOne 3) i j') (A i j')) ?_ ?_ ?_ j
  · exact mMul_one_right3_col0 A i
  · exact mMul_one_right3_col1 A i
  · exact mMul_one_right3_col2 A i


private theorem gMul3_congr_left (a0 a1 a2 b0 b1 b2 c0 c1 c2 : GaussianRat)
    (h0 : gEq a0 b0) (h1 : gEq a1 b1) (h2 : gEq a2 b2) :
    gEq (gAdd (gMul a0 c0) (gAdd (gMul a1 c1) (gAdd (gMul a2 c2) gZero)))
        (gAdd (gMul b0 c0) (gAdd (gMul b1 c1) (gAdd (gMul b2 c2) gZero))) :=
  bt3_gAdd_congr (bt3_gMul_congr h0 (bt3_gEq_refl c0))
    (bt3_gAdd_congr (bt3_gMul_congr h1 (bt3_gEq_refl c1))
      (bt3_gAdd_congr (bt3_gMul_congr h2 (bt3_gEq_refl c2)) (bt3_gEq_refl gZero)))

private theorem gMul3_congr_right (a0 a1 a2 c0 c1 c2 d0 d1 d2 : GaussianRat)
    (h0 : gEq c0 d0) (h1 : gEq c1 d1) (h2 : gEq c2 d2) :
    gEq (gAdd (gMul a0 c0) (gAdd (gMul a1 c1) (gAdd (gMul a2 c2) gZero)))
        (gAdd (gMul a0 d0) (gAdd (gMul a1 d1) (gAdd (gMul a2 d2) gZero))) :=
  bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl a0) h0)
    (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl a1) h1)
      (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl a2) h2) (bt3_gEq_refl gZero)))

private theorem mMul_congr_left {A B C : GMat 3} (h : mEq A B) :
    mEq (mMul A C) (mMul B C) := by
  intro i j
  rw [mMul3_entry A C i j, mMul3_entry B C i j]
  exact gMul3_congr_left (A i 0) (A i 1) (A i 2) (B i 0) (B i 1) (B i 2)
    (C 0 j) (C 1 j) (C 2 j) (h i 0) (h i 1) (h i 2)

private theorem mMul_congr_right {A B C : GMat 3} (h : mEq B C) :
    mEq (mMul A B) (mMul A C) := by
  intro i j
  rw [mMul3_entry A B i j, mMul3_entry A C i j]
  exact gMul3_congr_right (A i 0) (A i 1) (A i 2)
    (B 0 j) (B 1 j) (B 2 j) (C 0 j) (C 1 j) (C 2 j) (h 0 j) (h 1 j) (h 2 j)

private theorem mEq_trans3 {A B C : GMat 3} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

private theorem mEq_symm3 {A B : GMat 3} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

private theorem dagger_congr {A B : GMat 3} (h : mEq A B) : mEq (dagger A) (dagger B) :=
  fun i j => QB0.qb0_gConj_congr (h j i)

private theorem gConj_gAdd3 (x0 x1 x2 : GaussianRat) :
    gEq (gConj (gAdd x0 (gAdd x1 (gAdd x2 gZero))))
        (gAdd (gConj x0) (gAdd (gConj x1) (gAdd (gConj x2) gZero))) := by
  have h0 := QB0.qb0_gConj_add x0 (gAdd x1 (gAdd x2 gZero))
  have h1 := QB0.qb0_gConj_add x1 (gAdd x2 gZero)
  have h2 := QB0.qb0_gConj_add x2 gZero
  have h2' : gEq (gConj (gAdd x2 gZero)) (gAdd (gConj x2) gZero) :=
    bt3_gEq_trans h2 (bt3_gAdd_congr (bt3_gEq_refl (gConj x2)) QB0.qb0_gConj_gZero)
  have h1' : gEq (gConj (gAdd x1 (gAdd x2 gZero)))
      (gAdd (gConj x1) (gAdd (gConj x2) gZero)) :=
    bt3_gEq_trans h1 (bt3_gAdd_congr (bt3_gEq_refl (gConj x1)) h2')
  exact bt3_gEq_trans h0 (bt3_gAdd_congr (bt3_gEq_refl (gConj x0)) h1')

private theorem gConj_mul_swap (a b : GaussianRat) :
    gEq (gConj (gMul a b)) (gMul (gConj b) (gConj a)) :=
  bt3_gEq_trans (QB0.qb0_gConj_mul a b) (bt3_gMul_comm_l (gConj a) (gConj b))

private theorem gConj_mul3 (a0 a1 a2 b0 b1 b2 : GaussianRat) :
    gEq (gConj (gAdd (gMul a0 b0) (gAdd (gMul a1 b1) (gAdd (gMul a2 b2) gZero))))
        (gAdd (gMul (gConj b0) (gConj a0))
          (gAdd (gMul (gConj b1) (gConj a1))
            (gAdd (gMul (gConj b2) (gConj a2)) gZero))) := by
  have h0 := gConj_gAdd3 (gMul a0 b0) (gMul a1 b1) (gMul a2 b2)
  exact bt3_gEq_trans h0
    (bt3_gAdd_congr (gConj_mul_swap a0 b0)
      (bt3_gAdd_congr (gConj_mul_swap a1 b1)
        (bt3_gAdd_congr (gConj_mul_swap a2 b2) (bt3_gEq_refl gZero))))

private theorem dagger_mMul3 (A B : GMat 3) :
    mEq (dagger (mMul A B)) (mMul (dagger B) (dagger A)) := by
  intro i j
  have hLM : gEq (dagger (mMul A B) i j)
      (gAdd (gMul (gConj (B 0 i)) (gConj (A j 0)))
        (gAdd (gMul (gConj (B 1 i)) (gConj (A j 1)))
          (gAdd (gMul (gConj (B 2 i)) (gConj (A j 2))) gZero))) := by
    unfold dagger
    rw [mMul3_entry A B j i]
    exact gConj_mul3 (A j 0) (A j 1) (A j 2) (B 0 i) (B 1 i) (B 2 i)
  have hR : gEq (mMul (dagger B) (dagger A) i j)
      (gAdd (gMul (gConj (B 0 i)) (gConj (A j 0)))
        (gAdd (gMul (gConj (B 1 i)) (gConj (A j 1)))
          (gAdd (gMul (gConj (B 2 i)) (gConj (A j 2))) gZero))) := by
    rw [mMul3_entry (dagger B) (dagger A) i j]
    exact bt3_gEq_refl _
  exact bt3_gEq_trans hLM (bt3_gEq_symm hR)

private theorem unitary_mul3 {A B : GMat 3}
    (hA : mEq (mMul (dagger A) A) (mOne 3))
    (hB : mEq (mMul (dagger B) B) (mOne 3)) :
    mEq (mMul (dagger (mMul A B)) (mMul A B)) (mOne 3) := by
  have hd : mEq (dagger (mMul A B)) (mMul (dagger B) (dagger A)) := dagger_mMul3 A B
  have h1 : mEq (mMul (dagger (mMul A B)) (mMul A B))
      (mMul (mMul (dagger B) (dagger A)) (mMul A B)) := mMul_congr_left hd
  have h2 : mEq (mMul (mMul (dagger B) (dagger A)) (mMul A B))
      (mMul (dagger B) (mMul (dagger A) (mMul A B))) :=
    mMul_assoc3 (dagger B) (dagger A) (mMul A B)
  have hXY : mEq (mMul (dagger A) (mMul A B)) (mMul (mMul (dagger A) A) B) :=
    mEq_symm3 (mMul_assoc3 (dagger A) A B)
  have h3 : mEq (mMul (dagger B) (mMul (dagger A) (mMul A B)))
      (mMul (dagger B) (mMul (mMul (dagger A) A) B)) :=
    mMul_congr_right hXY
  have hA' : mEq (mMul (mMul (dagger A) A) B) (mMul (mOne 3) B) :=
    mMul_congr_left hA
  have h4 : mEq (mMul (dagger B) (mMul (mMul (dagger A) A) B))
      (mMul (dagger B) (mMul (mOne 3) B)) :=
    mMul_congr_right hA'
  have h5 : mEq (mMul (dagger B) (mMul (mOne 3) B)) (mMul (dagger B) B) :=
    mMul_congr_right (mMul_one_left3 B)
  exact mEq_trans3 h1 (mEq_trans3 h2 (mEq_trans3 h3 (mEq_trans3 h4 (mEq_trans3 h5 hB))))

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun k => if k = 0 then a else b

private theorem gSqSum_eq_pair (c s : RatV3) :
    gEq (gSqSum c s) (qAdd (qMul c c) (qMul s s), qZero) := by
  refine ⟨?_, ?_⟩
  · unfold gSqSum gSq gAdd gMul gOfRat
    exact qRing_eq (qenv2 c s)
      (RExpr.add
        (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1))
          (RExpr.mul (RExpr.const 0) (RExpr.const 0))))
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      rfl
  · unfold gSqSum gSq gAdd gMul gOfRat
    exact qRing_eq (qenv2 c s)
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0))
          (RExpr.mul (RExpr.const 0) (RExpr.var 0)))
        (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.const 0))
          (RExpr.mul (RExpr.const 0) (RExpr.var 1))))
      (RExpr.const 0)
      rfl

private theorem gMul_phase_phaseConj (c s : RatV3) :
    gEq (gMul (gPhase c s) (gPhaseConj c s))
        (qAdd (qMul c c) (qMul s s), qZero) := by
  refine ⟨?_, ?_⟩
  · unfold gPhase gPhaseConj gMul
    exact qRing_eq (qenv2 c s)
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 1)))
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      rfl
  · unfold gPhase gPhaseConj gMul
    exact qRing_eq (qenv2 c s)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 0)))
      (RExpr.const 0)
      rfl

private theorem gMul_phase_phaseConj_gSqSum (c s : RatV3) :
    gEq (gMul (gPhase c s) (gPhaseConj c s)) (gSqSum c s) :=
  bt3_gEq_trans (gMul_phase_phaseConj c s) (bt3_gEq_symm (gSqSum_eq_pair c s))

private theorem gMul_phaseConj_phase_gSqSum (c s : RatV3) :
    gEq (gMul (gPhaseConj c s) (gPhase c s)) (gSqSum c s) :=
  bt3_gEq_trans (bt3_gMul_comm_l (gPhaseConj c s) (gPhase c s))
    (gMul_phase_phaseConj_gSqSum c s)

private theorem gConj_gPhase (c s : RatV3) :
    gEq (gConj (gPhase c s)) (gPhaseConj c s) :=
  ⟨qEq_refl _, bt2_qNeg_neg s⟩

private theorem gConj_gPhaseConj (c s : RatV3) :
    gEq (gConj (gPhaseConj c s)) (gPhase c s) :=
  ⟨qEq_refl _, qEq_refl _⟩

private theorem gSqSum_eq_one {c s : RatV3}
    (h : qEq (qAdd (qMul c c) (qMul s s)) qOne) : gEq (gSqSum c s) gOne := by
  have hp : gEq (gSqSum c s) (qOne, qZero) :=
    bt3_gEq_trans (gSqSum_eq_pair c s) ⟨h, qEq_refl qZero⟩
  exact hp

private theorem gU13Diag_eq_one {c13 s13 cd sd : RatV3}
    (h13 : qEq (qAdd (qMul c13 c13) (qMul s13 s13)) qOne)
    (hcd : qEq (qAdd (qMul cd cd) (qMul sd sd)) qOne) :
    gEq (gU13Diag c13 s13 cd sd) gOne := by
  have hcdg : gEq (gSqSum cd sd) gOne := gSqSum_eq_one hcd
  have h13g : gEq (gSqSum c13 s13) gOne := gSqSum_eq_one h13
  unfold gU13Diag
  have h1 : gEq (gMul (gSq s13) (gSqSum cd sd)) (gMul (gSq s13) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gSq s13)) hcdg
  have h2 : gEq (gMul (gSq s13) gOne) (gSq s13) := bt3_gMul_one_r (gSq s13)
  have h3 : gEq (gAdd (gSq c13) (gMul (gSq s13) (gSqSum cd sd)))
      (gAdd (gSq c13) (gSq s13)) :=
    bt3_gAdd_congr (bt3_gEq_refl (gSq c13)) (bt3_gEq_trans h1 h2)
  have h4 : gEq (gAdd (gSq c13) (gSq s13)) (gSqSum c13 s13) := bt3_gEq_refl _
  exact bt3_gEq_trans h3 (bt3_gEq_trans h4 h13g)

private def rV (i : Nat) : RExpr := RExpr.var i
private def rC (k : Int) : RExpr := RExpr.const k
private def gSqSumR (i j : Nat) : RExpr :=
  RExpr.add (RExpr.mul (rV i) (rV i)) (RExpr.mul (rV j) (rV j))
private def diagG3R (a b c : RExpr) : Fin 3 → Fin 3 → RExpr :=
  fun i j => if i = j then (if i.val = 0 then a else if i.val = 1 then b else c) else rC 0
private def mulEntryR (A B : Fin 3 → Fin 3 → RExpr) (i j : Fin 3) : RExpr :=
  RExpr.add (RExpr.mul (A i 0) (B 0 j))
    (RExpr.add (RExpr.mul (A i 1) (B 1 j))
      (RExpr.add (RExpr.mul (A i 2) (B 2 j)) (rC 0)))

private def genv8 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) : Nat → GaussianRat :=
  fun k =>
    if k = 0 then gOfRat c12
    else if k = 1 then gOfRat s12
    else if k = 2 then gOfRat c23
    else if k = 3 then gOfRat s23
    else if k = 4 then gOfRat c13
    else if k = 5 then gOfRat s13
    else if k = 6 then gPhase cd sd
    else gPhaseConj cd sd

private def R12R : Fin 3 → Fin 3 → RExpr :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then rV 0 else if j.val = 1 then rV 1 else rC 0)
    else if i.val = 1 then
      (if j.val = 0 then RExpr.neg (rV 1) else if j.val = 1 then rV 0 else rC 0)
    else
      (if j.val = 2 then rC 1 else rC 0)

private def R12TR : Fin 3 → Fin 3 → RExpr := fun i j => R12R j i

private def R23R : Fin 3 → Fin 3 → RExpr :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then rC 1 else rC 0)
    else if i.val = 1 then
      (if j.val = 1 then rV 2 else if j.val = 2 then rV 3 else rC 0)
    else
      (if j.val = 1 then RExpr.neg (rV 3) else if j.val = 2 then rV 2 else rC 0)

private def R23TR : Fin 3 → Fin 3 → RExpr := fun i j => R23R j i

private def U13R : Fin 3 → Fin 3 → RExpr :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then rV 4 else if j.val = 2 then RExpr.mul (rV 5) (rV 6) else rC 0)
    else if i.val = 1 then
      (if j.val = 1 then rC 1 else rC 0)
    else
      (if j.val = 0 then RExpr.neg (RExpr.mul (rV 5) (rV 7))
       else if j.val = 2 then rV 4 else rC 0)

private def U13dagR : Fin 3 → Fin 3 → RExpr :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then rV 4
       else if j.val = 2 then RExpr.neg (RExpr.mul (rV 5) (rV 6)) else rC 0)
    else if i.val = 1 then
      (if j.val = 1 then rC 1 else rC 0)
    else
      (if j.val = 0 then RExpr.mul (rV 5) (rV 7)
       else if j.val = 2 then rV 4 else rC 0)

private def U13TgtR : Fin 3 → Fin 3 → RExpr :=
  fun i j =>
    if i = j then
      (if i.val = 0 then
        RExpr.add (RExpr.mul (rV 4) (rV 4))
          (RExpr.mul (RExpr.mul (rV 5) (rV 5)) (RExpr.mul (rV 6) (rV 7)))
       else if i.val = 1 then rC 1
       else
        RExpr.add (RExpr.mul (rV 4) (rV 4))
          (RExpr.mul (RExpr.mul (rV 5) (rV 5)) (RExpr.mul (rV 7) (rV 6))))
    else rC 0

private theorem fin3_cases2 {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) :
    ∀ i j : Fin 3, P i j := by
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨2, _⟩, ⟨0, _⟩ => exact h20
  | ⟨2, _⟩, ⟨1, _⟩ => exact h21
  | ⟨2, _⟩, ⟨2, _⟩ => exact h22

private theorem gConj_gNeg_real (a : RatV3) :
    gEq (gConj (gNeg (gOfRat a))) (gNeg (gOfRat a)) :=
  bt3_gEq_trans (QB0.qb0_gConj_neg (gOfRat a)) (bt3_gNeg_congr (QB2.qb2_gConj_gOfRat a))

private theorem dagger_R12 (c12 s12 : RatV3) :
    mEq (dagger (R12 c12 s12)) (mTranspose (R12 c12 s12)) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold dagger mTranspose R12
  · exact QB2.qb2_gConj_gOfRat c12
  · exact gConj_gNeg_real s12
  · exact QB0.qb0_gConj_gZero
  · exact QB2.qb2_gConj_gOfRat s12
  · exact QB2.qb2_gConj_gOfRat c12
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gOne

private theorem dagger_R23 (c23 s23 : RatV3) :
    mEq (dagger (R23 c23 s23)) (mTranspose (R23 c23 s23)) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold dagger mTranspose R23
  · exact QB0.qb0_gConj_gOne
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact QB2.qb2_gConj_gOfRat c23
  · exact gConj_gNeg_real s23
  · exact QB0.qb0_gConj_gZero
  · exact QB2.qb2_gConj_gOfRat s23
  · exact QB2.qb2_gConj_gOfRat c23

private def U13dag (c13 s13 cd sd : RatV3) : GMat 3 :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then gOfRat c13
       else if j.val = 2 then gNeg (gMul (gOfRat s13) (gPhase cd sd))
       else gZero)
    else if i.val = 1 then
      (if j.val = 1 then gOne else gZero)
    else
      (if j.val = 0 then gMul (gOfRat s13) (gPhaseConj cd sd)
       else if j.val = 2 then gOfRat c13 else gZero)

private theorem dagger_U13 (c13 s13 cd sd : RatV3) :
    mEq (dagger (U13 c13 s13 cd sd)) (U13dag c13 s13 cd sd) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold dagger U13 U13dag
  · exact QB2.qb2_gConj_gOfRat c13
  · exact QB0.qb0_gConj_gZero
  · exact bt3_gEq_trans
      (QB0.qb0_gConj_neg (gMul (gOfRat s13) (gPhaseConj cd sd)))
      (bt3_gNeg_congr
        (bt3_gEq_trans (QB0.qb0_gConj_mul (gOfRat s13) (gPhaseConj cd sd))
          (bt3_gMul_congr (QB2.qb2_gConj_gOfRat s13) (gConj_gPhaseConj cd sd))))
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gOne
  · exact QB0.qb0_gConj_gZero
  · exact bt3_gEq_trans
      (QB0.qb0_gConj_mul (gOfRat s13) (gPhase cd sd))
      (bt3_gMul_congr (QB2.qb2_gConj_gOfRat s13) (gConj_gPhase cd sd))
  · exact QB0.qb0_gConj_gZero
  · exact QB2.qb2_gConj_gOfRat c13

private theorem U13Tgt00_diag (c13 s13 cd sd : RatV3) :
    gEq (gAdd (gSq c13) (gMul (gSq s13) (gMul (gPhase cd sd) (gPhaseConj cd sd))))
        (gU13Diag c13 s13 cd sd) := by
  unfold gU13Diag
  exact bt3_gAdd_congr (bt3_gEq_refl (gSq c13))
    (bt3_gMul_congr (bt3_gEq_refl (gSq s13)) (gMul_phase_phaseConj_gSqSum cd sd))

private theorem U13Tgt22_diag (c13 s13 cd sd : RatV3) :
    gEq (gAdd (gSq c13) (gMul (gSq s13) (gMul (gPhaseConj cd sd) (gPhase cd sd))))
        (gU13Diag c13 s13 cd sd) := by
  unfold gU13Diag
  exact bt3_gAdd_congr (bt3_gEq_refl (gSq c13))
    (bt3_gMul_congr (bt3_gEq_refl (gSq s13)) (gMul_phaseConj_phase_gSqSum cd sd))

private theorem R12_dag_mul (c12 s12 : RatV3) :
    mEq (mMul (dagger (R12 c12 s12)) (R12 c12 s12))
        (diagG3 (gSqSum c12 s12) (gSqSum c12 s12) gOne) := by
  have hd : mEq (dagger (R12 c12 s12)) (mTranspose (R12 c12 s12)) := dagger_R12 c12 s12
  have h1 : mEq (mMul (dagger (R12 c12 s12)) (R12 c12 s12))
      (mMul (mTranspose (R12 c12 s12)) (R12 c12 s12)) := mMul_congr_left hd
  have h2 : mEq (mMul (mTranspose (R12 c12 s12)) (R12 c12 s12))
      (diagG3 (gSqSum c12 s12) (gSqSum c12 s12) gOne) := by
    unfold mEq
    refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 0 0]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 0 0) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 0 0) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 0 1]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 0 1) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 0 1) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 0 2]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 0 2) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 0 2) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 1 0]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 1 0) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 1 0) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 1 1]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 1 1) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 1 1) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 1 2]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 1 2) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 1 2) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 2 0]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 2 0) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 2 0) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 2 1]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 2 1) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 2 1) rfl
    · rw [mMul3_entry (mTranspose (R12 c12 s12)) (R12 c12 s12) 2 2]
      exact RingKit.gRing_eq (genv8 c12 s12 qZero qZero qZero qZero qZero qZero)
        (mulEntryR R12TR R12R 2 2) (diagG3R (gSqSumR 0 1) (gSqSumR 0 1) (rC 1) 2 2) rfl
  exact mEq_trans3 h1 h2

private theorem R23_dag_mul (c23 s23 : RatV3) :
    mEq (mMul (dagger (R23 c23 s23)) (R23 c23 s23))
        (diagG3 gOne (gSqSum c23 s23) (gSqSum c23 s23)) := by
  have hd : mEq (dagger (R23 c23 s23)) (mTranspose (R23 c23 s23)) := dagger_R23 c23 s23
  have h1 : mEq (mMul (dagger (R23 c23 s23)) (R23 c23 s23))
      (mMul (mTranspose (R23 c23 s23)) (R23 c23 s23)) := mMul_congr_left hd
  have h2 : mEq (mMul (mTranspose (R23 c23 s23)) (R23 c23 s23))
      (diagG3 gOne (gSqSum c23 s23) (gSqSum c23 s23)) := by
    unfold mEq
    refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 0 0]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 0 0) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 0 0) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 0 1]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 0 1) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 0 1) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 0 2]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 0 2) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 0 2) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 1 0]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 1 0) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 1 0) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 1 1]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 1 1) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 1 1) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 1 2]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 1 2) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 1 2) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 2 0]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 2 0) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 2 0) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 2 1]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 2 1) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 2 1) rfl
    · rw [mMul3_entry (mTranspose (R23 c23 s23)) (R23 c23 s23) 2 2]
      exact RingKit.gRing_eq (genv8 qZero qZero c23 s23 qZero qZero qZero qZero)
        (mulEntryR R23TR R23R 2 2) (diagG3R (rC 1) (gSqSumR 2 3) (gSqSumR 2 3) 2 2) rfl
  exact mEq_trans3 h1 h2

private theorem U13_dag_mul (c13 s13 cd sd : RatV3) :
    mEq (mMul (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd))
        (diagG3 (gU13Diag c13 s13 cd sd) gOne (gU13Diag c13 s13 cd sd)) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 0 0]
    exact bt3_gEq_trans
      (RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
        (mulEntryR U13dagR U13R 0 0) (U13TgtR 0 0) rfl)
      (U13Tgt00_diag c13 s13 cd sd)
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 0 1]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 0 1) (U13TgtR 0 1) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 0 2]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 0 2) (U13TgtR 0 2) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 1 0]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 1 0) (U13TgtR 1 0) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 1 1]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 1 1) (U13TgtR 1 1) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 1 2]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 1 2) (U13TgtR 1 2) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 2 0]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 2 0) (U13TgtR 2 0) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 2 1]
    exact RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
      (mulEntryR U13dagR U13R 2 1) (U13TgtR 2 1) rfl
  · rw [mMul3_entry (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd) 2 2]
    exact bt3_gEq_trans
      (RingKit.gRing_eq (genv8 qZero qZero qZero qZero c13 s13 cd sd)
        (mulEntryR U13dagR U13R 2 2) (U13TgtR 2 2) rfl)
      (U13Tgt22_diag c13 s13 cd sd)


private theorem diagG3_eq_one {a b c : GaussianRat}
    (ha : gEq a gOne) (hb : gEq b gOne) (hc : gEq c gOne) :
    mEq (diagG3 a b c) (mOne 3) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold diagG3 mOne
  · exact ha
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact hb
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact hc

private theorem R12_on_circle (c12 s12 : RatV3)
    (h12 : qEq (qAdd (qMul c12 c12) (qMul s12 s12)) qOne) :
    mEq (mMul (dagger (R12 c12 s12)) (R12 c12 s12)) (mOne 3) :=
  mEq_trans3 (R12_dag_mul c12 s12)
    (diagG3_eq_one (gSqSum_eq_one h12) (gSqSum_eq_one h12) (bt3_gEq_refl gOne))

private theorem R23_on_circle (c23 s23 : RatV3)
    (h23 : qEq (qAdd (qMul c23 c23) (qMul s23 s23)) qOne) :
    mEq (mMul (dagger (R23 c23 s23)) (R23 c23 s23)) (mOne 3) :=
  mEq_trans3 (R23_dag_mul c23 s23)
    (diagG3_eq_one (bt3_gEq_refl gOne) (gSqSum_eq_one h23) (gSqSum_eq_one h23))

private theorem U13_on_circle (c13 s13 cd sd : RatV3)
    (h13 : qEq (qAdd (qMul c13 c13) (qMul s13 s13)) qOne)
    (hcd : qEq (qAdd (qMul cd cd) (qMul sd sd)) qOne) :
    mEq (mMul (dagger (U13 c13 s13 cd sd)) (U13 c13 s13 cd sd)) (mOne 3) := by
  have h1 : mEq (mMul (dagger (U13 c13 s13 cd sd)) (U13 c13 s13 cd sd))
      (mMul (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd)) :=
    mMul_congr_left (dagger_U13 c13 s13 cd sd)
  have hdiag : gEq (gU13Diag c13 s13 cd sd) gOne := gU13Diag_eq_one h13 hcd
  have h2 : mEq (mMul (U13dag c13 s13 cd sd) (U13 c13 s13 cd sd)) (mOne 3) :=
    mEq_trans3 (U13_dag_mul c13 s13 cd sd)
      (diagG3_eq_one hdiag (bt3_gEq_refl gOne) hdiag)
  exact mEq_trans3 h1 h2

private theorem VSU3_on_circle (c12 s12 c23 s23 c13 s13 cd sd : RatV3)
    (h12 : qEq (qAdd (qMul c12 c12) (qMul s12 s12)) qOne)
    (h23 : qEq (qAdd (qMul c23 c23) (qMul s23 s23)) qOne)
    (h13 : qEq (qAdd (qMul c13 c13) (qMul s13 s13)) qOne)
    (hcd : qEq (qAdd (qMul cd cd) (qMul sd sd)) qOne) :
    mEq (mMul (dagger (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
              (VSU3 c12 s12 c23 s23 c13 s13 cd sd)) (mOne 3) := by
  have hR12 : mEq (mMul (dagger (R12 c12 s12)) (R12 c12 s12)) (mOne 3) :=
    R12_on_circle c12 s12 h12
  have hR23 : mEq (mMul (dagger (R23 c23 s23)) (R23 c23 s23)) (mOne 3) :=
    R23_on_circle c23 s23 h23
  have hU13 : mEq (mMul (dagger (U13 c13 s13 cd sd)) (U13 c13 s13 cd sd)) (mOne 3) :=
    U13_on_circle c13 s13 cd sd h13 hcd
  have hUR : mEq
      (mMul (dagger (mMul (U13 c13 s13 cd sd) (R12 c12 s12)))
            (mMul (U13 c13 s13 cd sd) (R12 c12 s12))) (mOne 3) :=
    unitary_mul3 hU13 hR12
  exact unitary_mul3 hR23 hUR

private theorem columnOrth_of_unitary {V : GMat 3}
    (hV : mEq (mMul (dagger V) V) (mOne 3)) : columnOrth V := by
  have h20 : gEq
      (gAdd (gMul (gConj (V 0 2)) (V 0 0))
        (gAdd (gMul (gConj (V 1 2)) (V 1 0))
          (gAdd (gMul (gConj (V 2 2)) (V 2 0)) gZero))) gZero := by
    have h := hV 2 0
    rw [mMul3_entry (dagger V) V 2 0] at h
    exact h
  have hswap : gEq
      (gAdd (gMul (V 0 0) (gConj (V 0 2)))
        (gAdd (gMul (V 1 0) (gConj (V 1 2)))
          (gMul (V 2 0) (gConj (V 2 2)))))
      (gAdd (gMul (gConj (V 0 2)) (V 0 0))
        (gAdd (gMul (gConj (V 1 2)) (V 1 0))
          (gMul (gConj (V 2 2)) (V 2 0)))) :=
    bt3_gAdd_congr (bt3_gMul_comm_l (V 0 0) (gConj (V 0 2)))
      (bt3_gAdd_congr (bt3_gMul_comm_l (V 1 0) (gConj (V 1 2)))
        (bt3_gMul_comm_l (V 2 0) (gConj (V 2 2))))
  have hzero : gEq
      (gAdd (gMul (gConj (V 0 2)) (V 0 0))
        (gAdd (gMul (gConj (V 1 2)) (V 1 0))
          (gMul (gConj (V 2 2)) (V 2 0))))
      (gAdd (gMul (gConj (V 0 2)) (V 0 0))
        (gAdd (gMul (gConj (V 1 2)) (V 1 0))
          (gAdd (gMul (gConj (V 2 2)) (V 2 0)) gZero))) :=
    bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gEq_symm (bt3_gAdd_zero_r (gMul (gConj (V 2 2)) (V 2 0)))))
  exact bt3_gEq_trans (bt3_gEq_trans hswap hzero) h20


private theorem gSub_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gSub a b) (gSub a' b') :=
  bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

private theorem gConj_gOfRat_mul2 (a b : RatV3) :
    gEq (gConj (gMul (gOfRat a) (gOfRat b))) (gMul (gOfRat a) (gOfRat b)) :=
  bt3_gEq_trans (QB0.qb0_gConj_mul (gOfRat a) (gOfRat b))
    (bt3_gMul_congr (QB2.qb2_gConj_gOfRat a) (QB2.qb2_gConj_gOfRat b))

private theorem gConj_gOfRat_mul3 (a b c : RatV3) :
    gEq (gConj (gMul (gMul (gOfRat a) (gOfRat b)) (gOfRat c)))
        (gMul (gMul (gOfRat a) (gOfRat b)) (gOfRat c)) :=
  bt3_gEq_trans (QB0.qb0_gConj_mul (gMul (gOfRat a) (gOfRat b)) (gOfRat c))
    (bt3_gMul_congr (gConj_gOfRat_mul2 a b) (QB2.qb2_gConj_gOfRat c))

private def VSU3R : Fin 3 → Fin 3 → RExpr :=
  fun i j => mulEntryR R23R (mulEntryR U13R R12R) i j

private theorem VSU3_entry01 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    gEq (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 1)
        (gMul (gOfRat c13) (gOfRat s12)) := by
  exact RingKit.gRing_eq (genv8 c12 s12 c23 s23 c13 s13 cd sd)
    (VSU3R 0 1) (RExpr.mul (rV 4) (rV 1)) rfl

private theorem VSU3_entry02 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    gEq (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 2)
        (gMul (gOfRat s13) (gPhase cd sd)) := by
  exact RingKit.gRing_eq (genv8 c12 s12 c23 s23 c13 s13 cd sd)
    (VSU3R 0 2) (RExpr.mul (rV 5) (rV 6)) rfl

private theorem VSU3_entry12 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    gEq (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 2)
        (gMul (gOfRat s23) (gOfRat c13)) := by
  exact RingKit.gRing_eq (genv8 c12 s12 c23 s23 c13 s13 cd sd)
    (VSU3R 1 2) (RExpr.mul (rV 3) (rV 4)) rfl

private theorem VSU3_entry11 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    gEq (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 1)
        (gSub (gMul (gOfRat c23) (gOfRat c12))
          (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhaseConj cd sd))) := by
  exact RingKit.gRing_eq (genv8 c12 s12 c23 s23 c13 s13 cd sd)
    (VSU3R 1 1)
    (RExpr.sub (RExpr.mul (rV 2) (rV 0))
      (RExpr.mul (RExpr.mul (RExpr.mul (rV 3) (rV 5)) (rV 1)) (rV 7)))
    rfl

private theorem gConj_V02 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    gEq (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 2))
        (gMul (gOfRat s13) (gPhaseConj cd sd)) := by
  have h := VSU3_entry02 c12 s12 c23 s23 c13 s13 cd sd
  exact bt3_gEq_trans (QB0.qb0_gConj_congr h)
    (bt3_gEq_trans (QB0.qb0_gConj_mul (gOfRat s13) (gPhase cd sd))
      (bt3_gMul_congr (QB2.qb2_gConj_gOfRat s13) (gConj_gPhase cd sd)))

private theorem gConj_V11 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    gEq (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 1))
        (gSub (gMul (gOfRat c23) (gOfRat c12))
          (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhase cd sd))) := by
  have h := VSU3_entry11 c12 s12 c23 s23 c13 s13 cd sd
  have hconj := QB0.qb0_gConj_congr h
  have hR3 : gEq (gConj (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)))
      (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) :=
    gConj_gOfRat_mul3 s23 s13 s12
  have hB : gEq
      (gConj (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhaseConj cd sd)))
      (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhase cd sd)) :=
    bt3_gEq_trans
      (QB0.qb0_gConj_mul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12))
        (gPhaseConj cd sd))
      (bt3_gMul_congr hR3 (gConj_gPhaseConj cd sd))
  have hSub : gEq
      (gConj (gSub (gMul (gOfRat c23) (gOfRat c12))
        (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhaseConj cd sd))))
      (gSub (gMul (gOfRat c23) (gOfRat c12))
        (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhase cd sd))) :=
    bt3_gEq_trans (QB0.qb0_gConj_sub _ _)
      (bt3_gEq_trans
        (gSub_congr (gConj_gOfRat_mul2 c23 c12) hB)
        (bt3_gEq_refl _))
  exact bt3_gEq_trans hconj hSub


private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun k => if k = 0 then a else if k = 1 then b else c

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else d

private theorem gIm_gOfRat_mul (x : RatV3) (z : GaussianRat) :
    qEq (gIm (gMul (gOfRat x) z)) (qMul x (gIm z)) := by
  unfold gIm gMul gOfRat
  exact qRing_eq (qenv3 x z.1 z.2)
    (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
      (RExpr.mul (RExpr.const 0) (RExpr.var 1)))
    (RExpr.mul (RExpr.var 0) (RExpr.var 2)) rfl

private theorem gIm_gOfRat_mul_real (x : RatV3) {z : GaussianRat}
    (hz : qEq (gIm z) qZero) : qEq (gIm (gMul (gOfRat x) z)) qZero := by
  have h := gIm_gOfRat_mul x z
  have h2 : qEq (qMul x (gIm z)) (qMul x qZero) :=
    qEq_congr_mul (qEq_refl x) hz
  exact qEq_trans h (qEq_trans h2 (qMul_zero x))

private theorem gIm_phaseConj_D0 (X Y cd sd : RatV3) :
    qEq (gIm (gMul (gPhaseConj cd sd)
      (gSub (gOfRat X) (gMul (gOfRat Y) (gPhase cd sd))))) (qMul X sd) := by
  unfold gIm gMul gSub gOfRat gPhase gPhaseConj
  exact qRing_eq (qenv4 X Y cd sd)
    (RExpr.add
      (RExpr.mul (RExpr.var 2)
        (RExpr.sub (RExpr.const 0)
          (RExpr.add
            (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 3)))
            (RExpr.mul (RExpr.const 0) (RExpr.var 2)))))
      (RExpr.mul (RExpr.var 3)
        (RExpr.sub (RExpr.var 0)
          (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 2))
            (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 3)))))))
    (RExpr.mul (RExpr.var 0) (RExpr.var 3)) rfl


private def qenv7 (a b c d e f g : RatV3) : Nat → RatV3 :=
  fun k =>
    if k = 0 then a else if k = 1 then b else if k = 2 then c else
      if k = 3 then d else if k = 4 then e else if k = 5 then f else g

private theorem jarlskogProduct_eq (c12 s12 c23 s23 c13 s13 sd : RatV3) :
    qEq (qMul (qMul (qMul (qMul c13 s12) (qMul s23 c13)) s13)
              (qMul (qMul c23 c12) sd))
        (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd) := by
  unfold qJarlskogRHS qSq
  exact qRing_eq (qenv7 c12 s12 c23 s23 c13 s13 sd)
    (RExpr.mul
      (RExpr.mul
        (RExpr.mul (RExpr.mul (rV 4) (rV 1)) (RExpr.mul (rV 3) (rV 4)))
        (rV 5))
      (RExpr.mul (RExpr.mul (rV 2) (rV 0)) (rV 6)))
    (RExpr.mul
      (RExpr.mul
        (RExpr.mul
          (RExpr.mul
            (RExpr.mul (RExpr.mul (rV 0) (rV 1)) (rV 2)) (rV 3))
          (RExpr.mul (rV 4) (rV 4)))
        (rV 5))
      (rV 6))
    rfl

private theorem jarlskog_VSU3 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) :
    qEq (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
        (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd) := by
  let X : RatV3 := qMul c23 c12
  let Y : RatV3 := qMul (qMul s23 s13) s12
  let X1 : RatV3 := qMul (qMul c13 s12) (qMul s23 c13)
  let X2 : RatV3 := qMul X1 s13
  let A0 : GaussianRat := gMul (gOfRat c13) (gOfRat s12)
  let B0 : GaussianRat := gMul (gOfRat s23) (gOfRat c13)
  let C0 : GaussianRat := gMul (gOfRat s13) (gPhaseConj cd sd)
  let D0 : GaussianRat := gSub (gOfRat X) (gMul (gOfRat Y) (gPhase cd sd))
  have hD0 : gEq (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 1)) D0 := by
    have h := gConj_V11 c12 s12 c23 s23 c13 s13 cd sd
    have hA : gEq (gMul (gOfRat c23) (gOfRat c12)) (gOfRat X) :=
      QB2.qb2_gMul_gOfRat c23 c12
    have hR1 : gEq (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12))
        (gMul (gOfRat (qMul s23 s13)) (gOfRat s12)) :=
      bt3_gMul_congr (QB2.qb2_gMul_gOfRat s23 s13) (bt3_gEq_refl (gOfRat s12))
    have hR2 : gEq (gMul (gOfRat (qMul s23 s13)) (gOfRat s12))
        (gOfRat (qMul (qMul s23 s13) s12)) :=
      QB2.qb2_gMul_gOfRat (qMul s23 s13) s12
    have hR : gEq (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gOfRat Y) :=
      bt3_gEq_trans hR1 hR2
    have hB : gEq (gMul (gMul (gMul (gOfRat s23) (gOfRat s13)) (gOfRat s12)) (gPhase cd sd))
        (gMul (gOfRat Y) (gPhase cd sd)) :=
      bt3_gMul_congr hR (bt3_gEq_refl (gPhase cd sd))
    exact bt3_gEq_trans h (gSub_congr hA hB)
  have hA0 : gEq (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 1) A0 :=
    VSU3_entry01 c12 s12 c23 s23 c13 s13 cd sd
  have hB0 : gEq (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 2) B0 :=
    VSU3_entry12 c12 s12 c23 s23 c13 s13 cd sd
  have hC0 : gEq (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 2)) C0 :=
    gConj_V02 c12 s12 c23 s23 c13 s13 cd sd
  have hP1 : gEq
      (gMul (gMul (gMul (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 1)
        (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 2))
        (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 2)))
        (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 1)))
      (gMul (gMul (gMul A0 B0) C0) D0) := by
    have hAB : gEq (gMul (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 1)
        (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 2)) (gMul A0 B0) :=
      bt3_gMul_congr hA0 hB0
    have hABC : gEq
        (gMul (gMul (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 1)
          (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 2))
          (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 2)))
        (gMul (gMul A0 B0) C0) :=
      bt3_gMul_congr hAB hC0
    exact bt3_gMul_congr hABC hD0
  have hA0' : gEq A0 (gOfRat (qMul c13 s12)) := QB2.qb2_gMul_gOfRat c13 s12
  have hB0' : gEq B0 (gOfRat (qMul s23 c13)) := QB2.qb2_gMul_gOfRat s23 c13
  have hAB1 : gEq (gMul A0 B0) (gOfRat X1) := by
    have h1 : gEq (gMul A0 B0)
        (gMul (gOfRat (qMul c13 s12)) (gOfRat (qMul s23 c13))) :=
      bt3_gMul_congr hA0' hB0'
    have h2 : gEq (gMul (gOfRat (qMul c13 s12)) (gOfRat (qMul s23 c13)))
        (gOfRat X1) :=
      QB2.qb2_gMul_gOfRat (qMul c13 s12) (qMul s23 c13)
    exact bt3_gEq_trans h1 h2
  have hC1 : gEq (gMul (gOfRat X1) C0) (gMul (gOfRat X2) (gPhaseConj cd sd)) := by
    change gEq (gMul (gOfRat X1) (gMul (gOfRat s13) (gPhaseConj cd sd)))
      (gMul (gOfRat X2) (gPhaseConj cd sd))
    have hassoc : gEq (gMul (gOfRat X1) (gMul (gOfRat s13) (gPhaseConj cd sd)))
        (gMul (gMul (gOfRat X1) (gOfRat s13)) (gPhaseConj cd sd)) :=
      bt3_gEq_symm (bt3_gMul_assoc_l (gOfRat X1) (gOfRat s13) (gPhaseConj cd sd))
    have hprod : gEq (gMul (gOfRat X1) (gOfRat s13)) (gOfRat X2) :=
      QB2.qb2_gMul_gOfRat X1 s13
    have hcongr : gEq
        (gMul (gMul (gOfRat X1) (gOfRat s13)) (gPhaseConj cd sd))
        (gMul (gOfRat X2) (gPhaseConj cd sd)) :=
      bt3_gMul_congr hprod (bt3_gEq_refl (gPhaseConj cd sd))
    exact bt3_gEq_trans hassoc hcongr
  have hABC1 : gEq (gMul (gMul A0 B0) C0)
      (gMul (gOfRat X2) (gPhaseConj cd sd)) :=
    bt3_gEq_trans (bt3_gMul_congr hAB1 (bt3_gEq_refl C0)) hC1
  have hP2 : gEq (gMul (gMul (gMul A0 B0) C0) D0)
      (gMul (gOfRat X2) (gMul (gPhaseConj cd sd) D0)) := by
    have hleft : gEq (gMul (gMul (gMul A0 B0) C0) D0)
        (gMul (gMul (gOfRat X2) (gPhaseConj cd sd)) D0) :=
      bt3_gMul_congr hABC1 (bt3_gEq_refl D0)
    have hassoc : gEq (gMul (gMul (gOfRat X2) (gPhaseConj cd sd)) D0)
        (gMul (gOfRat X2) (gMul (gPhaseConj cd sd) D0)) :=
      bt3_gMul_assoc_l (gOfRat X2) (gPhaseConj cd sd) D0
    exact bt3_gEq_trans hleft hassoc
  have hP : gEq
      (gMul (gMul (gMul (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 1)
        (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 2))
        (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 0 2)))
        (gConj (VSU3 c12 s12 c23 s23 c13 s13 cd sd 1 1)))
      (gMul (gOfRat X2) (gMul (gPhaseConj cd sd) D0)) :=
    bt3_gEq_trans hP1 hP2
  have hJ1 : qEq (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
      (gIm (gMul (gOfRat X2) (gMul (gPhaseConj cd sd) D0))) := hP.2
  have hJ2 : qEq (gIm (gMul (gOfRat X2) (gMul (gPhaseConj cd sd) D0)))
      (qMul X2 (gIm (gMul (gPhaseConj cd sd) D0))) :=
    gIm_gOfRat_mul X2 (gMul (gPhaseConj cd sd) D0)
  have hJ3 : qEq (gIm (gMul (gPhaseConj cd sd) D0)) (qMul X sd) :=
    gIm_phaseConj_D0 X Y cd sd
  have hJ4 : qEq (qMul X2 (gIm (gMul (gPhaseConj cd sd) D0)))
      (qMul X2 (qMul X sd)) :=
    qEq_congr_mul (qEq_refl X2) hJ3
  have hJ5 : qEq (qMul X2 (qMul X sd))
      (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd) :=
    jarlskogProduct_eq c12 s12 c23 s23 c13 s13 sd
  exact qEq_trans hJ1 (qEq_trans hJ2 (qEq_trans hJ4 hJ5))


private theorem qSub_of_add_eq_one {a b : RatV3} (h : qEq (qAdd a b) qOne) :
    qEq a (qSub qOne b) := by
  have h1 : qEq (qAdd (qAdd a b) (qNeg b)) (qAdd qOne (qNeg b)) :=
    qEq_congr_add h (qEq_refl (qNeg b))
  have h2 : qEq (qAdd (qAdd a b) (qNeg b)) a :=
    qEq_trans (qAdd_assoc a b (qNeg b))
      (qEq_trans (qEq_congr_add (qEq_refl a) (qAdd_neg b)) (qAdd_zero a))
  exact qEq_trans (qEq_symm h2) h1

private theorem jarlskog_sq_reorg (c12 s12 c23 s23 c13 s13 sd : RatV3) :
    qEq (qMul (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd)
              (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd))
        (qMul
          (qMul (qMul (qMul (qMul (qSq s12) (qSq c12)) (qSq s23)) (qSq c23)) (qSq s13))
          (qMul (qMul (qSq c13) (qSq c13)) (qSq sd))) := by
  unfold qJarlskogRHS qSq
  exact qRing_eq (qenv7 c12 s12 c23 s23 c13 s13 sd)
    (RExpr.mul
      (RExpr.mul
      (RExpr.mul
        (RExpr.mul
          (RExpr.mul
            (RExpr.mul (RExpr.mul (rV 0) (rV 1)) (rV 2)) (rV 3))
          (RExpr.mul (rV 4) (rV 4)))
        (rV 5))
      (rV 6))
      (RExpr.mul
      (RExpr.mul
        (RExpr.mul
          (RExpr.mul
            (RExpr.mul (RExpr.mul (rV 0) (rV 1)) (rV 2)) (rV 3))
          (RExpr.mul (rV 4) (rV 4)))
        (rV 5))
      (rV 6)))
    (RExpr.mul
      (RExpr.mul
        (RExpr.mul
          (RExpr.mul
            (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.mul (rV 0) (rV 0)))
            (RExpr.mul (rV 3) (rV 3)))
          (RExpr.mul (rV 2) (rV 2)))
        (RExpr.mul (rV 5) (rV 5)))
      (RExpr.mul
        (RExpr.mul (RExpr.mul (rV 4) (rV 4)) (RExpr.mul (rV 4) (rV 4)))
        (RExpr.mul (rV 6) (rV 6))))
    rfl

private theorem qJarlskogSqRHS_of_circles (c12 s12 c23 s23 c13 s13 sd : RatV3)
    (h12 : qEq (qSqSum c12 s12) qOne)
    (h23 : qEq (qSqSum c23 s23) qOne)
    (h13 : qEq (qSqSum c13 s13) qOne) :
    qEq (qMul
          (qMul (qMul (qMul (qMul (qSq s12) (qSq c12)) (qSq s23)) (qSq c23)) (qSq s13))
          (qMul (qMul (qSq c13) (qSq c13)) (qSq sd)))
        (qJarlskogSqRHS s12 s23 s13 sd) := by
  have h12' : qEq (qSq c12) (qSub qOne (qSq s12)) := qSub_of_add_eq_one h12
  have h23' : qEq (qSq c23) (qSub qOne (qSq s23)) := qSub_of_add_eq_one h23
  have h13' : qEq (qSq c13) (qSub qOne (qSq s13)) := qSub_of_add_eq_one h13
  have hA : qEq (qMul (qSq s12) (qSq c12))
      (qMul (qSq s12) (qSub qOne (qSq s12))) :=
    qEq_congr_mul (qEq_refl (qSq s12)) h12'
  have hA1 : qEq (qMul (qMul (qSq s12) (qSq c12)) (qSq s23))
      (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) :=
    qEq_congr_mul hA (qEq_refl (qSq s23))
  have hA2 : qEq (qMul (qMul (qMul (qSq s12) (qSq c12)) (qSq s23)) (qSq c23))
      (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSq c23)) :=
    qEq_congr_mul hA1 (qEq_refl (qSq c23))
  have hA3 : qEq
      (qMul (qMul (qMul (qMul (qSq s12) (qSq c12)) (qSq s23)) (qSq c23)) (qSq s13))
      (qMul (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSq c23)) (qSq s13)) :=
    qEq_congr_mul hA2 (qEq_refl (qSq s13))
  have hB : qEq
      (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSq c23))
      (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSub qOne (qSq s23))) :=
    qEq_congr_mul (qEq_refl (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23))) h23'
  have hB1 : qEq
      (qMul (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSq c23)) (qSq s13))
      (qMul (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSub qOne (qSq s23))) (qSq s13)) :=
    qEq_congr_mul hB (qEq_refl (qSq s13))
  have hC : qEq (qMul (qSq c13) (qSq c13))
      (qMul (qSub qOne (qSq s13)) (qSub qOne (qSq s13))) :=
    qEq_congr_mul h13' h13'
  have hC1 : qEq (qMul (qMul (qSq c13) (qSq c13)) (qSq sd))
      (qMul (qMul (qSub qOne (qSq s13)) (qSub qOne (qSq s13))) (qSq sd)) :=
    qEq_congr_mul hC (qEq_refl (qSq sd))
  have hL : qEq
      (qMul (qMul (qMul (qMul (qSq s12) (qSq c12)) (qSq s23)) (qSq c23)) (qSq s13))
      (qMul (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSub qOne (qSq s23))) (qSq s13)) :=
    qEq_trans hA3 hB1
  have hR : qEq
      (qMul
        (qMul (qMul (qMul (qMul (qSq s12) (qSq c12)) (qSq s23)) (qSq c23)) (qSq s13))
        (qMul (qMul (qSq c13) (qSq c13)) (qSq sd)))
      (qMul
        (qMul (qMul (qMul (qMul (qSq s12) (qSub qOne (qSq s12))) (qSq s23)) (qSub qOne (qSq s23))) (qSq s13))
        (qMul (qMul (qSub qOne (qSq s13)) (qSub qOne (qSq s13))) (qSq sd))) :=
    qEq_congr_mul hL hC1
  unfold qJarlskogSqRHS
  exact hR

private theorem jarlskog_sq_on_circle (c12 s12 c23 s23 c13 s13 cd sd : RatV3)
    (h12 : qEq (qSqSum c12 s12) qOne)
    (h23 : qEq (qSqSum c23 s23) qOne)
    (h13 : qEq (qSqSum c13 s13) qOne)
    (hcd : qEq (qSqSum cd sd) qOne) :
    qEq (qMul (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
              (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd)))
        (qJarlskogSqRHS s12 s23 s13 sd) := by
  have hJ := jarlskog_VSU3 c12 s12 c23 s23 c13 s13 cd sd
  have h1 : qEq (qMul (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
                      (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd)))
      (qMul (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd)
            (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd)) :=
    qEq_congr_mul hJ hJ
  have h2 := jarlskog_sq_reorg c12 s12 c23 s23 c13 s13 sd
  have h3 := qJarlskogSqRHS_of_circles c12 s12 c23 s23 c13 s13 sd h12 h23 h13
  exact qEq_trans h1 (qEq_trans h2 h3)


private def genv6 (a0 a1 a2 b0 b1 b2 : GaussianRat) : Nat → GaussianRat :=
  fun k =>
    if k = 0 then a0 else if k = 1 then a1 else if k = 2 then a2 else
      if k = 3 then b0 else if k = 4 then b1 else b2

private theorem gAdd_zero_with_single (h : GaussianRat) :
    gEq (gAdd (gMul gZero h) gZero) gZero :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l h) (bt3_gEq_refl gZero))
    (bt3_gAdd_zero_l gZero)

private theorem gAdd_zero_with_single_r (h : GaussianRat) :
    gEq (gAdd (gMul h gZero) gZero) gZero :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r h) (bt3_gEq_refl gZero))
    (bt3_gAdd_zero_l gZero)

private theorem gsum3_left0 (d h0 h1 h2 : GaussianRat) :
    gEq (gAdd (gMul d h0) (gAdd (gMul gZero h1) (gAdd (gMul gZero h2) gZero)))
        (gMul d h0) :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul d h0)) (gAdd_zero_products h1 h2))
    (bt3_gAdd_zero_r (gMul d h0))

private theorem gsum3_left1 (d h0 h1 h2 : GaussianRat) :
    gEq (gAdd (gMul gZero h0) (gAdd (gMul d h1) (gAdd (gMul gZero h2) gZero)))
        (gMul d h1) := by
  have h2' : gEq (gAdd (gMul gZero h2) gZero) gZero := gAdd_zero_with_single h2
  have h1' : gEq (gAdd (gMul d h1) (gAdd (gMul gZero h2) gZero)) (gMul d h1) :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul d h1)) h2')
      (bt3_gAdd_zero_r (gMul d h1))
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l h0) h1')
    (bt3_gAdd_zero_l (gMul d h1))

private theorem gsum3_left2 (d h0 h1 h2 : GaussianRat) :
    gEq (gAdd (gMul gZero h0) (gAdd (gMul gZero h1) (gAdd (gMul d h2) gZero)))
        (gMul d h2) := by
  have h2' : gEq (gAdd (gMul d h2) gZero) (gMul d h2) := bt3_gAdd_zero_r (gMul d h2)
  have h1' : gEq (gAdd (gMul gZero h1) (gAdd (gMul d h2) gZero)) (gMul d h2) :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l h1) h2')
      (bt3_gAdd_zero_l (gMul d h2))
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_l h0) h1')
    (bt3_gAdd_zero_l (gMul d h2))

private theorem gsum3_right0 (h0 h1 h2 d : GaussianRat) :
    gEq (gAdd (gMul h0 d) (gAdd (gMul h1 gZero) (gAdd (gMul h2 gZero) gZero)))
        (gMul h0 d) :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul h0 d)) (gAdd_zero_products_r h1 h2))
    (bt3_gAdd_zero_r (gMul h0 d))

private theorem gsum3_right1 (h0 h1 h2 d : GaussianRat) :
    gEq (gAdd (gMul h0 gZero) (gAdd (gMul h1 d) (gAdd (gMul h2 gZero) gZero)))
        (gMul h1 d) := by
  have h2' : gEq (gAdd (gMul h2 gZero) gZero) gZero := gAdd_zero_with_single_r h2
  have h1' : gEq (gAdd (gMul h1 d) (gAdd (gMul h2 gZero) gZero)) (gMul h1 d) :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul h1 d)) h2')
      (bt3_gAdd_zero_r (gMul h1 d))
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r h0) h1')
    (bt3_gAdd_zero_l (gMul h1 d))

private theorem gsum3_right2 (h0 h1 h2 d : GaussianRat) :
    gEq (gAdd (gMul h0 gZero) (gAdd (gMul h1 gZero) (gAdd (gMul h2 d) gZero)))
        (gMul h2 d) := by
  have h2' : gEq (gAdd (gMul h2 d) gZero) (gMul h2 d) := bt3_gAdd_zero_r (gMul h2 d)
  have h1' : gEq (gAdd (gMul h1 gZero) (gAdd (gMul h2 d) gZero)) (gMul h2 d) :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r h1) h2')
      (bt3_gAdd_zero_l (gMul h2 d))
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_zero_r h0) h1')
    (bt3_gAdd_zero_l (gMul h2 d))

private theorem mMul_diagG3_left (a0 a1 a2 : GaussianRat) (H : GMat 3) :
    mEq (mMul (diagG3 a0 a1 a2) H)
        (fun i j => gMul (if i.val = 0 then a0 else if i.val = 1 then a1 else a2) (H i j)) := by
  intro i j
  refine fin3_cases (P := fun i' => gEq (mMul (diagG3 a0 a1 a2) H i' j)
      (gMul (if i'.val = 0 then a0 else if i'.val = 1 then a1 else a2) (H i' j))) ?_ ?_ ?_ i
  · change gEq (mMul (diagG3 a0 a1 a2) H 0 j) (gMul a0 (H 0 j))
    rw [mMul3_entry (diagG3 a0 a1 a2) H 0 j]
    exact gsum3_left0 a0 (H 0 j) (H 1 j) (H 2 j)
  · change gEq (mMul (diagG3 a0 a1 a2) H 1 j) (gMul a1 (H 1 j))
    rw [mMul3_entry (diagG3 a0 a1 a2) H 1 j]
    exact gsum3_left1 a1 (H 0 j) (H 1 j) (H 2 j)
  · change gEq (mMul (diagG3 a0 a1 a2) H 2 j) (gMul a2 (H 2 j))
    rw [mMul3_entry (diagG3 a0 a1 a2) H 2 j]
    exact gsum3_left2 a2 (H 0 j) (H 1 j) (H 2 j)

private theorem mMul_mul_diagG3_right (A : GMat 3) (b0 b1 b2 : GaussianRat) :
    mEq (mMul A (diagG3 b0 b1 b2))
        (fun i j => gMul (A i j) (if j.val = 0 then b0 else if j.val = 1 then b1 else b2)) := by
  intro i j
  refine fin3_cases (P := fun j' => gEq (mMul A (diagG3 b0 b1 b2) i j')
      (gMul (A i j') (if j'.val = 0 then b0 else if j'.val = 1 then b1 else b2))) ?_ ?_ ?_ j
  · change gEq (mMul A (diagG3 b0 b1 b2) i 0) (gMul (A i 0) b0)
    rw [mMul3_entry A (diagG3 b0 b1 b2) i 0]
    exact gsum3_right0 (A i 0) (A i 1) (A i 2) b0
  · change gEq (mMul A (diagG3 b0 b1 b2) i 1) (gMul (A i 1) b1)
    rw [mMul3_entry A (diagG3 b0 b1 b2) i 1]
    exact gsum3_right1 (A i 0) (A i 1) (A i 2) b1
  · change gEq (mMul A (diagG3 b0 b1 b2) i 2) (gMul (A i 2) b2)
    rw [mMul3_entry A (diagG3 b0 b1 b2) i 2]
    exact gsum3_right2 (A i 0) (A i 1) (A i 2) b2

private theorem diagG3_mMul_diagG3 (a0 a1 a2 b0 b1 b2 : GaussianRat) :
    mEq (mMul (diagG3 a0 a1 a2) (diagG3 b0 b1 b2))
        (diagG3 (gMul a0 b0) (gMul a1 b1) (gMul a2 b2)) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 0 0]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 0 0)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 0 0) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 0 1]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 0 1)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 0 1) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 0 2]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 0 2)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 0 2) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 1 0]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 1 0)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 1 0) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 1 1]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 1 1)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 1 1) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 1 2]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 1 2)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 1 2) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 2 0]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 2 0)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 2 0) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 2 1]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 2 1)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 2 1) rfl
  · rw [mMul3_entry (diagG3 a0 a1 a2) (diagG3 b0 b1 b2) 2 2]
    exact RingKit.gRing_eq (genv6 a0 a1 a2 b0 b1 b2)
      (mulEntryR (diagG3R (rV 0) (rV 1) (rV 2)) (diagG3R (rV 3) (rV 4) (rV 5)) 2 2)
      (diagG3R (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 4)) (RExpr.mul (rV 2) (rV 5)) 2 2) rfl


private theorem U13_dagger_dag_mul (c13 s13 cd sd : RatV3) :
    mEq (mMul (dagger (U13 c13 s13 cd sd)) (U13 c13 s13 cd sd))
        (diagG3 (gU13Diag c13 s13 cd sd) gOne (gU13Diag c13 s13 cd sd)) :=
  mEq_trans3 (mMul_congr_left (dagger_U13 c13 s13 cd sd)) (U13_dag_mul c13 s13 cd sd)

theorem LP7_su3_unitarity_and_jarlskog :
    LP7_su3_unitarity_and_jarlskog_stmt := by
  unfold LP7_su3_unitarity_and_jarlskog_stmt
  intro c12 s12 c23 s23 c13 s13 cd sd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact R12_dag_mul c12 s12
  · exact R23_dag_mul c23 s23
  · exact U13_dagger_dag_mul c13 s13 cd sd
  · intro hcircle
    unfold circleCKM at hcircle
    rcases hcircle with ⟨h12, h23, h13, hcd⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact R12_on_circle c12 s12 h12
    · exact R23_on_circle c23 s23 h23
    · exact U13_on_circle c13 s13 cd sd h13 hcd
    · exact VSU3_on_circle c12 s12 c23 s23 c13 s13 cd sd h12 h23 h13 hcd
    · exact columnOrth_of_unitary
        (VSU3_on_circle c12 s12 c23 s23 c13 s13 cd sd h12 h23 h13 hcd)
    · exact jarlskog_sq_on_circle c12 s12 c23 s23 c13 s13 cd sd h12 h23 h13 hcd
  · exact jarlskog_VSU3 c12 s12 c23 s23 c13 s13 cd sd


theorem LP7_neutrino_tripod_cut_certificates :
    LP7_neutrino_tripod_cut_certificates_stmt := by
  unfold LP7_neutrino_tripod_cut_certificates_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · decide
  · decide
  · exact btsr_cos_low 2 a1Hi
  · exact btsr_cos_high 2 a1Lo (by decide)
  · exact btsr_cos_low 2 a2Hi
  · exact btsr_cos_high 2 a2Lo (by decide)
  · exact btsr_cos_low 2 a3
  · exact btsr_cos_high 2 a3 (by decide)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem gMul_perm (a b c : GaussianRat) :
    gEq (gMul (gMul a b) c) (gMul b (gMul a c)) := by
  have h1 : gEq (gMul (gMul a b) c) (gMul a (gMul b c)) := bt3_gMul_assoc_l a b c
  have h2 : gEq (gMul a (gMul b c)) (gMul a (gMul c b)) :=
    bt3_gMul_congr (bt3_gEq_refl a) (bt3_gMul_comm_l b c)
  have h3 : gEq (gMul a (gMul c b)) (gMul (gMul a c) b) :=
    bt3_gEq_symm (bt3_gMul_assoc_l a c b)
  have h4 : gEq (gMul (gMul a c) b) (gMul b (gMul a c)) :=
    bt3_gMul_comm_l (gMul a c) b
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4))

private theorem gMul_zero2 (a b : GaussianRat) :
    gEq (gMul (gMul a gZero) b) gZero :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_zero_r a) (bt3_gEq_refl b))
    (bt3_gMul_zero_l b)

private theorem diagG3_congr {a a' b b' c c' : GaussianRat}
    (ha : gEq a a') (hb : gEq b b') (hc : gEq c c') :
    mEq (diagG3 a b c) (diagG3 a' b' c') := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold diagG3
  · exact ha
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact hb
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact bt3_gEq_refl gZero
  · exact hc

private theorem dagger_diagG3 (a b c : GaussianRat) :
    mEq (dagger (diagG3 a b c))
        (diagG3 (gConj a) (gConj b) (gConj c)) := by
  unfold mEq
  refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold dagger diagG3
  · exact bt3_gEq_refl (gConj a)
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact bt3_gEq_refl (gConj b)
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact QB0.qb0_gConj_gZero
  · exact bt3_gEq_refl (gConj c)

private theorem Dph_eq_diag (c1 s1 c2 s2 : RatV3) :
    mEq (Dph c1 s1 c2 s2)
        (diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2)) :=
  fun i j => bt3_gEq_refl _

private theorem dagger_Dph (c1 s1 c2 s2 : RatV3) :
    mEq (dagger (Dph c1 s1 c2 s2))
        (diagG3 (gPhase c1 s1) gOne (gPhaseConj c2 s2)) := by
  have h := dagger_diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2)
  have hc : mEq
      (diagG3 (gConj (gPhaseConj c1 s1)) (gConj gOne) (gConj (gPhase c2 s2)))
      (diagG3 (gPhase c1 s1) gOne (gPhaseConj c2 s2)) :=
    diagG3_congr (gConj_gPhaseConj c1 s1) (QB0.qb0_gConj_gOne) (gConj_gPhase c2 s2)
  change mEq (dagger (diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2)))
    (diagG3 (gPhase c1 s1) gOne (gPhaseConj c2 s2))
  exact mEq_trans3 h hc

private theorem Dph_dag_mul (c1 s1 c2 s2 : RatV3) :
    mEq (mMul (Dph c1 s1 c2 s2) (dagger (Dph c1 s1 c2 s2)))
        (diagG3 (gSqSum c1 s1) gOne (gSqSum c2 s2)) := by
  have hleft : mEq (Dph c1 s1 c2 s2)
      (diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2)) :=
    Dph_eq_diag c1 s1 c2 s2
  have hright : mEq (dagger (Dph c1 s1 c2 s2))
      (diagG3 (gPhase c1 s1) gOne (gPhaseConj c2 s2)) :=
    dagger_Dph c1 s1 c2 s2
  have hprod : mEq (mMul (Dph c1 s1 c2 s2) (dagger (Dph c1 s1 c2 s2)))
      (mMul (diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2))
            (diagG3 (gPhase c1 s1) gOne (gPhaseConj c2 s2))) :=
    mEq_trans3 (mMul_congr_left hleft) (mMul_congr_right hright)
  have hdiag := diagG3_mMul_diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2)
    (gPhase c1 s1) gOne (gPhaseConj c2 s2)
  have hfinal : mEq
      (diagG3 (gMul (gPhaseConj c1 s1) (gPhase c1 s1)) (gMul gOne gOne)
        (gMul (gPhase c2 s2) (gPhaseConj c2 s2)))
      (diagG3 (gSqSum c1 s1) gOne (gSqSum c2 s2)) :=
    diagG3_congr (gMul_phaseConj_phase_gSqSum c1 s1) (bt3_gMul_one_l gOne)
      (gMul_phase_phaseConj_gSqSum c2 s2)
  exact mEq_trans3 hprod (mEq_trans3 hdiag hfinal)

private theorem rephase_Pc_d_P (d c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul (gPhaseConj c s) (gOfRat d)) (gPhase c s)) (gOfRat d) := by
  have hperm := gMul_perm (gPhaseConj c s) (gOfRat d) (gPhase c s)
  have h1 : gEq (gMul (gOfRat d) (gMul (gPhaseConj c s) (gPhase c s)))
      (gMul (gOfRat d) (gSqSum c s)) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat d)) (gMul_phaseConj_phase_gSqSum c s)
  have h2 : gEq (gMul (gOfRat d) (gSqSum c s)) (gMul (gOfRat d) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat d)) (gSqSum_eq_one hcs)
  have h3 : gEq (gMul (gOfRat d) gOne) (gOfRat d) := bt3_gMul_one_r (gOfRat d)
  exact bt3_gEq_trans hperm (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3))

private theorem rephase_d_P_Pc (d c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul (gPhase c s) (gOfRat d)) (gPhaseConj c s)) (gOfRat d) := by
  have hperm := gMul_perm (gPhase c s) (gOfRat d) (gPhaseConj c s)
  have h1 : gEq (gMul (gOfRat d) (gMul (gPhase c s) (gPhaseConj c s)))
      (gMul (gOfRat d) (gSqSum c s)) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat d)) (gMul_phase_phaseConj_gSqSum c s)
  have h2 : gEq (gMul (gOfRat d) (gSqSum c s)) (gMul (gOfRat d) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat d)) (gSqSum_eq_one hcs)
  have h3 : gEq (gMul (gOfRat d) gOne) (gOfRat d) := bt3_gMul_one_r (gOfRat d)
  exact bt3_gEq_trans hperm (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3))

private theorem rephase_Pc_h_P (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gPhaseConj c s) (gMul (gOfRat h) (gPhase c s))) (gOfRat h) := by
  have hassoc : gEq (gMul (gPhaseConj c s) (gMul (gOfRat h) (gPhase c s)))
      (gMul (gMul (gPhaseConj c s) (gOfRat h)) (gPhase c s)) :=
    bt3_gEq_symm (bt3_gMul_assoc_l (gPhaseConj c s) (gOfRat h) (gPhase c s))
  have hperm := gMul_perm (gPhaseConj c s) (gOfRat h) (gPhase c s)
  have h1 : gEq (gMul (gOfRat h) (gMul (gPhaseConj c s) (gPhase c s)))
      (gMul (gOfRat h) (gSqSum c s)) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gMul_phaseConj_phase_gSqSum c s)
  have h2 : gEq (gMul (gOfRat h) (gSqSum c s)) (gMul (gOfRat h) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gSqSum_eq_one hcs)
  have h3 : gEq (gMul (gOfRat h) gOne) (gOfRat h) := bt3_gMul_one_r (gOfRat h)
  exact bt3_gEq_trans hassoc (bt3_gEq_trans hperm (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)))

private theorem rephase_P_h_Pc (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gPhase c s) (gMul (gOfRat h) (gPhaseConj c s))) (gOfRat h) := by
  have hassoc : gEq (gMul (gPhase c s) (gMul (gOfRat h) (gPhaseConj c s)))
      (gMul (gMul (gPhase c s) (gOfRat h)) (gPhaseConj c s)) :=
    bt3_gEq_symm (bt3_gMul_assoc_l (gPhase c s) (gOfRat h) (gPhaseConj c s))
  have hperm := gMul_perm (gPhase c s) (gOfRat h) (gPhaseConj c s)
  have h1 : gEq (gMul (gOfRat h) (gMul (gPhase c s) (gPhaseConj c s)))
      (gMul (gOfRat h) (gSqSum c s)) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gMul_phase_phaseConj_gSqSum c s)
  have h2 : gEq (gMul (gOfRat h) (gSqSum c s)) (gMul (gOfRat h) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gSqSum_eq_one hcs)
  have h3 : gEq (gMul (gOfRat h) gOne) (gOfRat h) := bt3_gMul_one_r (gOfRat h)
  exact bt3_gEq_trans hassoc (bt3_gEq_trans hperm (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)))

private theorem rephase_Pc_P (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul (gOfRat h) (gPhaseConj c s)) (gPhase c s)) (gOfRat h) := by
  have hassoc := bt3_gMul_assoc_l (gOfRat h) (gPhaseConj c s) (gPhase c s)
  have h1 : gEq (gMul (gOfRat h) (gMul (gPhaseConj c s) (gPhase c s)))
      (gMul (gOfRat h) (gSqSum c s)) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gMul_phaseConj_phase_gSqSum c s)
  have h2 : gEq (gMul (gOfRat h) (gSqSum c s)) (gMul (gOfRat h) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gSqSum_eq_one hcs)
  have h3 : gEq (gMul (gOfRat h) gOne) (gOfRat h) := bt3_gMul_one_r (gOfRat h)
  exact bt3_gEq_trans hassoc (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3))

private theorem rephase_P_Pc (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul (gOfRat h) (gPhase c s)) (gPhaseConj c s)) (gOfRat h) := by
  have hassoc := bt3_gMul_assoc_l (gOfRat h) (gPhase c s) (gPhaseConj c s)
  have h1 : gEq (gMul (gOfRat h) (gMul (gPhase c s) (gPhaseConj c s)))
      (gMul (gOfRat h) (gSqSum c s)) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gMul_phase_phaseConj_gSqSum c s)
  have h2 : gEq (gMul (gOfRat h) (gSqSum c s)) (gMul (gOfRat h) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gOfRat h)) (gSqSum_eq_one hcs)
  have h3 : gEq (gMul (gOfRat h) gOne) (gOfRat h) := bt3_gMul_one_r (gOfRat h)
  exact bt3_gEq_trans hassoc (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3))

private theorem rephase_one_d_one (d : RatV3) :
    gEq (gMul (gMul gOne (gOfRat d)) gOne) (gOfRat d) :=
  bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_one_l (gOfRat d)) (bt3_gEq_refl gOne))
    (bt3_gMul_one_r (gOfRat d))

private theorem rephase_Pc_h_P_one (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul (gPhaseConj c s) (gMul (gOfRat h) (gPhase c s))) gOne) (gOfRat h) :=
  bt3_gEq_trans
    (bt3_gMul_one_r (gMul (gPhaseConj c s) (gMul (gOfRat h) (gPhase c s))))
    (rephase_Pc_h_P h c s hcs)

private theorem rephase_P_h_Pc_one (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul (gPhase c s) (gMul (gOfRat h) (gPhaseConj c s))) gOne) (gOfRat h) :=
  bt3_gEq_trans
    (bt3_gMul_one_r (gMul (gPhase c s) (gMul (gOfRat h) (gPhaseConj c s))))
    (rephase_P_h_Pc h c s hcs)

private theorem rephase_one_Pc_P (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul gOne (gMul (gOfRat h) (gPhaseConj c s))) (gPhase c s)) (gOfRat h) :=
  bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_one_l (gMul (gOfRat h) (gPhaseConj c s)))
      (bt3_gEq_refl (gPhase c s)))
    (rephase_Pc_P h c s hcs)

private theorem rephase_one_P_Pc (h c s : RatV3) (hcs : qEq (qSqSum c s) qOne) :
    gEq (gMul (gMul gOne (gMul (gOfRat h) (gPhase c s))) (gPhaseConj c s)) (gOfRat h) :=
  bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_one_l (gMul (gOfRat h) (gPhase c s)))
      (bt3_gEq_refl (gPhaseConj c s)))
    (rephase_P_Pc h c s hcs)

private theorem Dph_Htri_Dph (d1 d2 d3 h12 h23 c1 s1 c2 s2 : RatV3)
    (h1 : qEq (qSqSum c1 s1) qOne)
    (h2 : qEq (qSqSum c2 s2) qOne) :
    mEq (mMul (mMul (Dph c1 s1 c2 s2) (Htri d1 d2 d3 h12 h23 c1 s1 c2 s2))
              (dagger (Dph c1 s1 c2 s2)))
        (Hreal d1 d2 d3 h12 h23) := by
  let H : GMat 3 := Htri d1 d2 d3 h12 h23 c1 s1 c2 s2
  let D0 : GMat 3 := diagG3 (gPhaseConj c1 s1) gOne (gPhase c2 s2)
  let D1 : GMat 3 := diagG3 (gPhase c1 s1) gOne (gPhaseConj c2 s2)
  let dIf : Fin 3 → GaussianRat := fun i =>
    if i.val = 0 then gPhaseConj c1 s1 else if i.val = 1 then gOne else gPhase c2 s2
  let eIf : Fin 3 → GaussianRat := fun j =>
    if j.val = 0 then gPhase c1 s1 else if j.val = 1 then gOne else gPhaseConj c2 s2
  have hD0 : mEq (Dph c1 s1 c2 s2) D0 := Dph_eq_diag c1 s1 c2 s2
  have hD1 : mEq (dagger (Dph c1 s1 c2 s2)) D1 := dagger_Dph c1 s1 c2 s2
  have hprod1 : mEq
      (mMul (mMul (Dph c1 s1 c2 s2) H) (dagger (Dph c1 s1 c2 s2)))
      (mMul (mMul D0 H) D1) := by
    have hL : mEq (mMul (Dph c1 s1 c2 s2) H) (mMul D0 H) := mMul_congr_left hD0
    have hL2 : mEq (mMul (mMul (Dph c1 s1 c2 s2) H) (dagger (Dph c1 s1 c2 s2)))
        (mMul (mMul D0 H) (dagger (Dph c1 s1 c2 s2))) := mMul_congr_left hL
    have hR : mEq (mMul (mMul D0 H) (dagger (Dph c1 s1 c2 s2))) (mMul (mMul D0 H) D1) :=
      mMul_congr_right hD1
    exact mEq_trans3 hL2 hR
  have hleft : mEq (mMul D0 H) (fun i j => gMul (dIf i) (H i j)) :=
    mMul_diagG3_left (gPhaseConj c1 s1) gOne (gPhase c2 s2) H
  have hprod2 : mEq (mMul (mMul D0 H) D1)
      (mMul (fun i j => gMul (dIf i) (H i j)) D1) :=
    mMul_congr_left hleft
  have hright : mEq (mMul (fun i j => gMul (dIf i) (H i j)) D1)
      (fun i j => gMul (gMul (dIf i) (H i j)) (eIf j)) :=
    mMul_mul_diagG3_right (fun i j => gMul (dIf i) (H i j))
      (gPhase c1 s1) gOne (gPhaseConj c2 s2)
  have hprod3 : mEq (mMul (mMul D0 H) D1)
      (fun i j => gMul (gMul (dIf i) (H i j)) (eIf j)) :=
    mEq_trans3 hprod2 hright
  have hfinal : mEq (fun i j => gMul (gMul (dIf i) (H i j)) (eIf j))
      (Hreal d1 d2 d3 h12 h23) := by
    unfold mEq
    refine fin3_cases2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change gEq (gMul (gMul (gPhaseConj c1 s1) (gOfRat d1)) (gPhase c1 s1)) (gOfRat d1)
      exact rephase_Pc_d_P d1 c1 s1 h1
    · change gEq (gMul (gMul (gPhaseConj c1 s1) (gMul (gOfRat h12) (gPhase c1 s1))) gOne)
          (gOfRat h12)
      exact rephase_Pc_h_P_one h12 c1 s1 h1
    · change gEq (gMul (gMul (gPhaseConj c1 s1) gZero) (gPhaseConj c2 s2)) gZero
      exact gMul_zero2 (gPhaseConj c1 s1) (gPhaseConj c2 s2)
    · change gEq (gMul (gMul gOne (gMul (gOfRat h12) (gPhaseConj c1 s1))) (gPhase c1 s1))
          (gOfRat h12)
      exact rephase_one_Pc_P h12 c1 s1 h1
    · change gEq (gMul (gMul gOne (gOfRat d2)) gOne) (gOfRat d2)
      exact rephase_one_d_one d2
    · change gEq (gMul (gMul gOne (gMul (gOfRat h23) (gPhase c2 s2))) (gPhaseConj c2 s2))
          (gOfRat h23)
      exact rephase_one_P_Pc h23 c2 s2 h2
    · change gEq (gMul (gMul (gPhase c2 s2) gZero) (gPhase c1 s1)) gZero
      exact gMul_zero2 (gPhase c2 s2) (gPhase c1 s1)
    · change gEq (gMul (gMul (gPhase c2 s2) (gMul (gOfRat h23) (gPhaseConj c2 s2))) gOne)
          (gOfRat h23)
      exact rephase_P_h_Pc_one h23 c2 s2 h2
    · change gEq (gMul (gMul (gPhase c2 s2) (gOfRat d3)) (gPhaseConj c2 s2)) (gOfRat d3)
      exact rephase_d_P_Pc d3 c2 s2 h2
  exact mEq_trans3 hprod1 (mEq_trans3 hprod3 hfinal)

private theorem jarlskog_Hreal_zero (d1 d2 d3 h12 h23 : RatV3) :
    qEq (jarlskog (Hreal d1 d2 d3 h12 h23)) qZero := by
  unfold jarlskog Hreal
  have h0 : gEq (gConj gZero) gZero := QB0.qb0_gConj_gZero
  have hprod1 : gEq
      (gMul (gMul (gOfRat h12) (gOfRat h23)) (gConj gZero)) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (gMul (gOfRat h12) (gOfRat h23))) h0)
      (bt3_gMul_zero_r (gMul (gOfRat h12) (gOfRat h23)))
  have hprod2 : gEq
      (gMul (gMul (gMul (gOfRat h12) (gOfRat h23)) (gConj gZero)) (gConj (gOfRat d2)))
      gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr hprod1 (bt3_gEq_refl (gConj (gOfRat d2))))
      (bt3_gMul_zero_l (gConj (gOfRat d2)))
  exact hprod2.2

theorem LP7_tridiagonal_rephasing_and_down_cone_lock :
    LP7_tridiagonal_rephasing_and_down_cone_lock_stmt := by
  unfold LP7_tridiagonal_rephasing_and_down_cone_lock_stmt
  refine ⟨?_, ?_⟩
  · intro d1 d2 d3 h12 h23 c1 s1 c2 s2
    refine ⟨?_, ?_, ?_⟩
    · exact Dph_dag_mul c1 s1 c2 s2
    · intro hcircle
      rcases hcircle with ⟨h1, h2⟩
      exact Dph_Htri_Dph d1 d2 d3 h12 h23 c1 s1 c2 s2 h1 h2
    · exact jarlskog_Hreal_zero d1 d2 d3 h12 h23
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide


end LP7

end Qubiticks
