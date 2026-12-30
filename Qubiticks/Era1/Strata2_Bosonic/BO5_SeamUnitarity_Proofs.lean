import Qubiticks.Era1.Strata2_Bosonic.BO5_SeamUnitarity_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.5 — SEAM UNITARITY — PROOFS.

The block algebras of the 19 + 7 seam split are established here: the block
unitary seam identities with their power law, the 26 = 12 + 7 + 7 layer ledger
with its trace balance and the D-minus coset count, the five bulk-return
horizons of the three-layer operator, and the octet-cloud Gell-Mann-Okubo
closure.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO5

open Qubiticks.RingKit
open Qubiticks.QB1

/-- The two-variable evaluation environment on the share line. -/
def qEnv2R (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b

/-! ## The Gaussian share toolkit -/

theorem gEq_refl (z : GaussianRat) : gEq z z := bt3_gEq_refl z

theorem gEq_symm {x y : GaussianRat} (h : gEq x y) : gEq y x := bt3_gEq_symm h

theorem gEq_trans {x y z : GaussianRat} (h1 : gEq x y) (h2 : gEq y z) : gEq x z :=
  bt3_gEq_trans h1 h2

theorem gAdd_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gAdd a b) (gAdd a' b') := bt3_gAdd_congr h1 h2

theorem gMul_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gMul a b) (gMul a' b') := bt3_gMul_congr h1 h2

theorem gNeg_congr {z w : GaussianRat} (h : gEq z w) : gEq (gNeg z) (gNeg w) :=
  bt3_gNeg_congr h

theorem gAdd_comm (x y : GaussianRat) : gEq (gAdd x y) (gAdd y x) := bt3_gAdd_comm_l x y

theorem gAdd_assoc (x y z : GaussianRat) :
    gEq (gAdd (gAdd x y) z) (gAdd x (gAdd y z)) := bt3_gAdd_assoc_l x y z

theorem gAdd_zero_l (z : GaussianRat) : gEq (gAdd gZero z) z := bt3_gAdd_zero_l z

theorem gAdd_zero_r (z : GaussianRat) : gEq (gAdd z gZero) z := bt3_gAdd_zero_r z

theorem gNeg_neg (z : GaussianRat) : gEq (gNeg (gNeg z)) z := bt3_gNeg_neg_l z

theorem gMul_assoc (x y z : GaussianRat) :
    gEq (gMul (gMul x y) z) (gMul x (gMul y z)) := bt3_gMul_assoc_l x y z

theorem gMul_one_l (z : GaussianRat) : gEq (gMul gOne z) z := bt3_gMul_one_l z

theorem gMul_one_r (z : GaussianRat) : gEq (gMul z gOne) z := bt3_gMul_one_r z

theorem gMul_zero_l (z : GaussianRat) : gEq (gMul gZero z) gZero := bt3_gMul_zero_l z

theorem gMul_zero_r (z : GaussianRat) : gEq (gMul z gZero) gZero := bt3_gMul_zero_r z

theorem gMul_neg_one_l (z : GaussianRat) : gEq (gMul (gNeg gOne) z) (gNeg z) :=
  bt3_gMul_neg_one_l z

theorem gMul_distrib_l (c z w : GaussianRat) :
    gEq (gMul c (gAdd z w)) (gAdd (gMul c z) (gMul c w)) := bt3_gMul_distrib_l c z w

theorem gMul_distrib_r (z w c : GaussianRat) :
    gEq (gMul (gAdd z w) c) (gAdd (gMul z c) (gMul w c)) := bt3_gMul_distrib_r c z w

theorem gMul_comm (x y : GaussianRat) : gEq (gMul x y) (gMul y x) := bt3_gMul_comm_l x y

theorem gMul_one_sign (k : Nat) : gEq (gMul (gSign k) (gSign k)) gOne := by
  induction k using gSign.induct with
  | case1 => exact gMul_one_l gOne
  | case2 =>
      show gEq (gMul (gNeg gOne) (gNeg gOne)) gOne
      exact bt3_gEq_trans
        (bt3_gEq_trans (gMul_congr (gEq_refl _) (bt3_gEq_symm (bt3_gMul_neg_one_r gOne)))
          (bt3_gMul_neg_one_r (gNeg gOne)))
        (gNeg_neg gOne)
  | case3 k ih => exact ih

theorem gMul_neg_l (a b : GaussianRat) : gEq (gMul (gNeg a) b) (gNeg (gMul a b)) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (fun i => if i = 0 then a.1 else if i = 1 then a.2
        else if i = 2 then b.1 else b.2)
      (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.var 2))
        (RExpr.neg (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 3))))
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.var 3))))) rfl
  · exact qRing_eq (fun i => if i = 0 then a.1 else if i = 1 then a.2
        else if i = 2 then b.1 else b.2)
      (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.var 3))
        (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 2)))
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3))
        (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem gNeg_add (a b : GaussianRat) :
    gEq (gNeg (gAdd a b)) (gAdd (gNeg a) (gNeg b)) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (qEnv2R a.1 b.1)
      (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 1)))
      (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) rfl
  · exact qRing_eq (qEnv2R a.2 b.2)
      (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 1)))
      (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) rfl
/-- A four-variable evaluation environment on the share line. -/
def qEnv4R (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem gSub_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gSub a b) (gSub a' b') := gAdd_congr h1 (gNeg_congr h2)

theorem gMul_neg_r (x y : GaussianRat) : gEq (gMul x (gNeg y)) (gNeg (gMul x y)) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (qEnv4R x.1 x.2 y.1 y.2)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.neg (RExpr.var 2)))
        (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 3)))))
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.var 3))))) (by decide)
  · exact qRing_eq (qEnv4R x.1 x.2 y.1 y.2)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.neg (RExpr.var 3)))
        (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 2))))
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3))
        (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) (by decide)

theorem gSub_self_add_l (a b : GaussianRat) : gEq (gSub (gAdd a b) a) b := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (qEnv2R a.1 b.1)
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))
      (RExpr.var 1) (by decide)
  · exact qRing_eq (qEnv2R a.2 b.2)
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))
      (RExpr.var 1) (by decide)

theorem gSub_of_add {a b c : GaussianRat} (h : gEq (gAdd a b) c) : gEq (gSub c a) b :=
  gEq_trans (gSub_congr (gEq_symm h) (gEq_refl a)) (gSub_self_add_l a b)

theorem gAdd_neg_of_zero {x y : GaussianRat} (h : gEq (gAdd x y) gZero) : gEq x (gNeg y) := by
  have h1 : gEq (gAdd (gAdd x y) (gNeg y)) (gAdd gZero (gNeg y)) :=
    gAdd_congr h (gEq_refl (gNeg y))
  have h2 : gEq (gAdd (gAdd x y) (gNeg y)) x := by
    refine ⟨?_, ?_⟩
    · exact qRing_eq (qEnv2R x.1 y.1)
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))
        (RExpr.var 0) (by decide)
    · exact qRing_eq (qEnv2R x.2 y.2)
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))
        (RExpr.var 0) (by decide)
  exact gEq_trans (gEq_symm h2) (gEq_trans h1 (gAdd_zero_l (gNeg y)))

theorem gSign_succ (k : Nat) : gEq (gSign (k + 1)) (gNeg (gSign k)) := by
  induction k using gSign.induct with
  | case1 => exact gEq_refl (gNeg gOne)
  | case2 => exact gEq_symm (gNeg_neg gOne)
  | case3 k ih =>
      show gEq (gSign (k + 1)) (gNeg (gSign k))
      exact ih

theorem gEq_of_eq {z w : GaussianRat} (h : z = w) : gEq z w := by
  rw [h]; exact gEq_refl w

theorem bo5_if_pos {c : Prop} [Decidable c] {alpha : Sort u} {a b : alpha} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem bo5_if_neg {c : Prop} [Decidable c] {alpha : Sort u} {a b : alpha} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem gsum_indicator_aux {alpha : Type} [DecidableEq alpha] (l : List alpha) (i : alpha)
    (v : GaussianRat) (hnd : l.Nodup) (h : i ∈ l) :
    gEq (qb1_gsum (l.map (fun t => if t = i then v else gZero))) v := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hnotmem, hndrest⟩ := hnd
      by_cases hai : a = i
      · subst hai
        have hz : ∀ t ∈ rest, gEq (if t = a then v else gZero) gZero := by
          intro t ht
          have hne : t ≠ a := fun hke => hnotmem (hke ▸ ht)
          rw [bo5_if_neg hne]
          exact gEq_refl gZero
        have hzero : gEq (qb1_gsum (rest.map (fun t => if t = a then v else gZero))) gZero :=
          gEq_trans (qb1_gsum_congr _ _ _ hz) (qb1_gsum_zero rest)
        show gEq (gAdd (if a = a then v else gZero)
          (qb1_gsum (rest.map (fun t => if t = a then v else gZero)))) v
        rw [bo5_if_pos rfl]
        exact gEq_trans (gAdd_congr (gEq_refl v) hzero) (gAdd_zero_r v)
      · have hmem : i ∈ rest := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hndrest hmem
        have hfa : gEq (if a = i then v else gZero) gZero := by
          rw [bo5_if_neg hai]
          exact gEq_refl gZero
        show gEq (gAdd (if a = i then v else gZero)
          (qb1_gsum (rest.map (fun t => if t = i then v else gZero)))) v
        exact gEq_trans (gAdd_congr hfa ih') (gAdd_zero_l v)

theorem gsum_indicator {n : Nat} (i : Fin n) (v : GaussianRat) :
    gEq (qb1_gsum ((List.finRange n).map (fun t => if t = i then v else gZero))) v :=
  gsum_indicator_aux (List.finRange n) i v (List.nodup_finRange n) (List.mem_finRange i)

/-! ## Rectangular matrices -/

theorem rEq_refl {m n : Nat} (A : RMat m n) : rEq A A := fun _ _ => gEq_refl _

theorem rEq_symm {m n : Nat} {A B : RMat m n} (h : rEq A B) : rEq B A :=
  fun i j => gEq_symm (h i j)

theorem rEq_trans {m n : Nat} {A B C : RMat m n} (h1 : rEq A B) (h2 : rEq B C) : rEq A C :=
  fun i j => gEq_trans (h1 i j) (h2 i j)

theorem rEq_add {m n : Nat} {A A' B B' : RMat m n} (hA : rEq A A') (hB : rEq B B') :
    rEq (rAdd A B) (rAdd A' B') := fun i j => gAdd_congr (hA i j) (hB i j)

theorem rEq_neg {m n : Nat} {A A' : RMat m n} (h : rEq A A') :
    rEq (rNeg A) (rNeg A') := fun i j => gNeg_congr (h i j)

theorem rEq_scale {m n : Nat} {c c' : GaussianRat} (h : gEq c c') {A A' : RMat m n}
    (hA : rEq A A') : rEq (rScale c A) (rScale c' A') :=
  fun i j => gMul_congr h (hA i j)

theorem rMul_entry {m k n : Nat} (A : RMat m k) (B : RMat k n) (i : Fin m) (j : Fin n) :
    rMul A B i j
      = qb1_gsum ((List.finRange k).map (fun t => gMul (A i t) (B t j))) := by
  dsimp only [rMul, qb1_gsum]
  exact (List.foldr_map).symm

theorem rFold_mul {m k n : Nat} (A A' : RMat m k) (B B' : RMat k n)
    (i : Fin m) (j : Fin n) :
    ∀ l : List (Fin k),
      (∀ t, gEq (A i t) (A' i t)) → (∀ t, gEq (B t j) (B' t j)) →
      gEq (l.foldr (fun t acc => gAdd (gMul (A i t) (B t j)) acc) gZero)
        (l.foldr (fun t acc => gAdd (gMul (A' i t) (B' t j)) acc) gZero)
  | [], _, _ => gEq_refl gZero
  | t :: rest, hA, hB =>
      gAdd_congr (gMul_congr (hA t) (hB t)) (rFold_mul A A' B B' i j rest hA hB)

theorem rEq_mul {m k n : Nat} {A A' : RMat m k} {B B' : RMat k n}
    (hA : rEq A A') (hB : rEq B B') : rEq (rMul A B) (rMul A' B') := by
  intro i j
  exact rFold_mul A A' B B' i j (List.finRange k) (fun t => hA i t) (fun t => hB t j)

theorem rMul_zero_l {m k n : Nat} (B : RMat k n) : rEq (rMul (rZero : RMat m k) B) rZero := by
  intro i j
  rw [rMul_entry]
  refine gEq_trans (qb1_gsum_congr _ _ _ (fun t _ => gMul_zero_l (B t j))) ?_
  exact qb1_gsum_zero _

theorem rMul_zero_r {m k n : Nat} (A : RMat m k) : rEq (rMul A (rZero : RMat k n)) rZero := by
  intro i j
  rw [rMul_entry]
  refine gEq_trans (qb1_gsum_congr _ _ _ (fun t _ => gMul_zero_r (A i t))) ?_
  exact qb1_gsum_zero _

theorem rAdd_zero_l {m n : Nat} (A : RMat m n) : rEq (rAdd rZero A) A :=
  fun _ _ => gAdd_zero_l _

theorem rAdd_zero_r {m n : Nat} (A : RMat m n) : rEq (rAdd A rZero) A :=
  fun _ _ => gAdd_zero_r _

theorem rMul_add_l {m k n : Nat} (A A' : RMat m k) (B : RMat k n) :
    rEq (rMul (rAdd A A') B) (rAdd (rMul A B) (rMul A' B)) := by
  intro i j
  change gEq (rMul (rAdd A A') B i j) (gAdd (rMul A B i j) (rMul A' B i j))
  rw [rMul_entry (rAdd A A') B, rMul_entry A B, rMul_entry A' B]
  exact gEq_trans
    (qb1_gsum_congr (fun t => gMul (gAdd (A i t) (A' i t)) (B t j))
      (fun t => gAdd (gMul (A i t) (B t j)) (gMul (A' i t) (B t j)))
      (List.finRange k) (fun t _ => gMul_distrib_r (A i t) (A' i t) (B t j)))
    (qb1_gsum_map_add (fun t => gMul (A i t) (B t j))
      (fun t => gMul (A' i t) (B t j)) (List.finRange k))

theorem rMul_add_r {m k n : Nat} (A : RMat m k) (B B' : RMat k n) :
    rEq (rMul A (rAdd B B')) (rAdd (rMul A B) (rMul A B')) := by
  intro i j
  change gEq (rMul A (rAdd B B') i j) (gAdd (rMul A B i j) (rMul A B' i j))
  rw [rMul_entry A (rAdd B B')]
  rw [rMul_entry A B, rMul_entry A B']
  exact gEq_trans
    (qb1_gsum_congr (fun t => gMul (A i t) (gAdd (B t j) (B' t j)))
      (fun t => gAdd (gMul (A i t) (B t j)) (gMul (A i t) (B' t j)))
      (List.finRange k) (fun t _ => gMul_distrib_l (A i t) (B t j) (B' t j)))
    (qb1_gsum_map_add (fun t => gMul (A i t) (B t j))
      (fun t => gMul (A i t) (B' t j)) (List.finRange k))
theorem rMul_assoc {m k n p : Nat} (A : RMat m k) (B : RMat k n) (C : RMat n p) :
    rEq (rMul (rMul A B) C) (rMul A (rMul B C)) := by
  intro i j
  rw [rMul_entry (rMul A B) C, rMul_entry A (rMul B C)]
  have h1 : gEq (qb1_gsum ((List.finRange n).map (fun l => gMul (rMul A B i l) (C l j))))
      (qb1_gsum ((List.finRange n).map (fun l =>
        qb1_gsum ((List.finRange k).map (fun t => gMul (gMul (A i t) (B t l)) (C l j)))))) := by
    refine qb1_gsum_congr _ _ _ (fun l _ => ?_)
    show gEq (gMul (rMul A B i l) (C l j))
      (qb1_gsum ((List.finRange k).map (fun t => gMul (gMul (A i t) (B t l)) (C l j))))
    rw [rMul_entry A B i l]
    exact gEq_symm (qb1_gsum_distrib_right (C l j) (fun t => gMul (A i t) (B t l))
      (List.finRange k))
  have h2 : gEq (qb1_gsum ((List.finRange n).map (fun l =>
        qb1_gsum ((List.finRange k).map (fun t => gMul (gMul (A i t) (B t l)) (C l j))))))
      (qb1_gsum ((List.finRange n).map (fun l =>
        qb1_gsum ((List.finRange k).map (fun t => gMul (A i t) (gMul (B t l) (C l j))))))) := by
    refine qb1_gsum_congr _ _ _ (fun l _ => qb1_gsum_congr _ _ _
      (fun t _ => gMul_assoc (A i t) (B t l) (C l j)))
  have h3 : gEq (qb1_gsum ((List.finRange n).map (fun l =>
        qb1_gsum ((List.finRange k).map (fun t => gMul (A i t) (gMul (B t l) (C l j)))))))
      (qb1_gsum ((List.finRange k).map (fun t => qb1_gsum ((List.finRange n).map
        (fun l => gMul (A i t) (gMul (B t l) (C l j))))))) :=
    qb1_gsum_swap (List.finRange k)
      (fun l t => gMul (A i t) (gMul (B t l) (C l j))) (List.finRange n)
  have h4 : gEq (qb1_gsum ((List.finRange k).map (fun t => qb1_gsum ((List.finRange n).map
        (fun l => gMul (A i t) (gMul (B t l) (C l j)))))))
      (qb1_gsum ((List.finRange k).map (fun t => gMul (A i t)
        (qb1_gsum ((List.finRange n).map (fun l => gMul (B t l) (C l j))))))) := by
    refine qb1_gsum_congr _ _ _ (fun t _ => ?_)
    exact qb1_gsum_distrib_left (A i t) (fun l => gMul (B t l) (C l j)) (List.finRange n)
  have h5 : gEq (qb1_gsum ((List.finRange k).map (fun t => gMul (A i t)
        (qb1_gsum ((List.finRange n).map (fun l => gMul (B t l) (C l j)))))))
      (qb1_gsum ((List.finRange k).map (fun t => gMul (A i t) (rMul B C t j)))) := by
    refine qb1_gsum_congr _ _ _ (fun t _ => ?_)
    exact gMul_congr (gEq_refl _) (gEq_of_eq (rMul_entry B C t j).symm)
  exact gEq_trans h1 (gEq_trans h2 (gEq_trans h3 (gEq_trans h4 h5)))

theorem gMul_rotate (x c y : GaussianRat) :
    gEq (gMul x (gMul c y)) (gMul c (gMul x y)) := by
  refine gEq_trans (gEq_symm (gMul_assoc x c y)) ?_
  refine gEq_trans (gMul_congr (gMul_comm x c) (gEq_refl y)) ?_
  exact gMul_assoc c x y

theorem rScale_mul_l {m k n : Nat} (c : GaussianRat) (A : RMat m k) (B : RMat k n) :
    rEq (rMul (rScale c A) B) (rScale c (rMul A B)) := by
  intro i j
  rw [rMul_entry (rScale c A) B]
  show gEq (qb1_gsum ((List.finRange k).map (fun t => gMul (gMul c (A i t)) (B t j))))
    (gMul c (rMul A B i j))
  rw [rMul_entry A B]
  refine gEq_trans (qb1_gsum_congr _ _ _ (fun t _ => gMul_assoc c (A i t) (B t j))) ?_
  exact qb1_gsum_distrib_left c (fun t => gMul (A i t) (B t j)) (List.finRange k)

theorem rScale_mul_r {m k n : Nat} (c : GaussianRat) (A : RMat m k) (B : RMat k n) :
    rEq (rMul A (rScale c B)) (rScale c (rMul A B)) := by
  intro i j
  show gEq (rMul A (rScale c B) i j) (gMul c (rMul A B i j))
  rw [rMul_entry A (rScale c B) i j, rMul_entry A B i j]
  refine gEq_trans (qb1_gsum_congr _ _ _ (fun t _ => gMul_rotate (A i t) c (B t j)))
    (qb1_gsum_distrib_left c (fun t => gMul (A i t) (B t j)) (List.finRange k))

theorem rScale_one_l {m n : Nat} (X : RMat m n) : rEq (rScale gOne X) X :=
  fun _ _ => gMul_one_l _

theorem rScale_neg_l {m n : Nat} (c : GaussianRat) (X : RMat m n) :
    rEq (rScale (gNeg c) X) (rNeg (rScale c X)) :=
  fun _ _ => gMul_neg_l c _

theorem rScale_scale {m n : Nat} (c d : GaussianRat) (X : RMat m n) :
    rEq (rScale c (rScale d X)) (rScale (gMul c d) X) :=
  fun _ _ => gEq_symm (gMul_assoc c d _)

theorem rMul_one_l {m n : Nat} (A : RMat m n) : rEq (rMul (rOne m) A) A := by
  intro i j
  rw [rMul_entry]
  have hc : gEq (qb1_gsum ((List.finRange m).map
      (fun t => gMul ((rOne m) i t) (A t j))))
      (qb1_gsum ((List.finRange m).map (fun t => if t = i then A i j else gZero))) := by
    refine qb1_gsum_congr _ _ _ (fun t _ => ?_)
    by_cases hti : t = i
    · rw [hti]
      show gEq (gMul (if i = i then gOne else gZero) (A i j))
        (if i = i then A i j else gZero)
      rw [bo5_if_pos rfl, bo5_if_pos rfl]
      exact gMul_one_l (A i j)
    · show gEq (gMul (if i = t then gOne else gZero) (A t j))
        (if t = i then A i j else gZero)
      rw [bo5_if_neg (fun h' => hti h'.symm), bo5_if_neg hti]
      exact gMul_zero_l (A t j)
  exact gEq_trans hc (gsum_indicator i (A i j))

theorem rMul_one_r {m n : Nat} (A : RMat m n) : rEq (rMul A (rOne n)) A := by
  intro i j
  rw [rMul_entry]
  have hc : gEq (qb1_gsum ((List.finRange n).map
      (fun t => gMul (A i t) ((rOne n) t j))))
      (qb1_gsum ((List.finRange n).map (fun t => if t = j then A i j else gZero))) := by
    refine qb1_gsum_congr _ _ _ (fun t _ => ?_)
    by_cases htj : t = j
    · rw [htj]
      show gEq (gMul (A i j) (if j = j then gOne else gZero))
        (if j = j then A i j else gZero)
      rw [bo5_if_pos rfl, bo5_if_pos rfl]
      exact gMul_one_r (A i j)
    · show gEq (gMul (A i t) (if t = j then gOne else gZero))
        (if t = j then A i j else gZero)
      rw [bo5_if_neg htj, bo5_if_neg htj]
      exact gMul_zero_r (A i t)
  exact gEq_trans hc (gsum_indicator j (A i j))
/-! ## Conjugation, negation and the conjugate transpose -/

theorem gConj_add (x y : GaussianRat) : gEq (gConj (gAdd x y)) (gAdd (gConj x) (gConj y)) := by
  refine ⟨?_, ?_⟩
  · exact qEq_refl _
  · exact (gNeg_add x y).2

theorem gConj_conj (x : GaussianRat) : gEq (gConj (gConj x)) x :=
  ⟨qEq_refl _, qNeg_neg _⟩

theorem gConj_mul (x y : GaussianRat) :
    gEq (gConj (gMul x y)) (gMul (gConj y) (gConj x)) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (qEnv4R x.1 x.2 y.1 y.2)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.var 3))))
      (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.var 0))
        (RExpr.neg (RExpr.mul (RExpr.neg (RExpr.var 3)) (RExpr.neg (RExpr.var 1))))) rfl
  · exact qRing_eq (qEnv4R x.1 x.2 y.1 y.2)
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3))
        (RExpr.mul (RExpr.var 1) (RExpr.var 2))))
      (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.neg (RExpr.var 1)))
        (RExpr.mul (RExpr.neg (RExpr.var 3)) (RExpr.var 0))) rfl

theorem gConj_zero : gEq (gConj gZero) gZero := by decide

theorem gConj_gsum {a : Type} (l : List a) (f : a -> GaussianRat) :
    gEq (gConj (qb1_gsum (l.map f))) (qb1_gsum (l.map (fun x => gConj (f x)))) := by
  induction l with
  | nil => exact gConj_zero
  | cons x xs ih =>
      show gEq (gConj (gAdd (f x) (qb1_gsum (xs.map f))))
        (gAdd (gConj (f x)) (qb1_gsum (xs.map (fun y => gConj (f y)))))
      exact gEq_trans (gConj_add (f x) _) (gAdd_congr (gEq_refl _) ih)

theorem gsum_neg {a : Type} (l : List a) (f : a -> GaussianRat) :
    gEq (gNeg (qb1_gsum (l.map f))) (qb1_gsum (l.map (fun x => gNeg (f x)))) := by
  induction l with
  | nil => exact bt3_gNeg_zero
  | cons x xs ih =>
      show gEq (gNeg (gAdd (f x) (qb1_gsum (xs.map f))))
        (gAdd (gNeg (f x)) (qb1_gsum (xs.map (fun y => gNeg (f y)))))
      exact gEq_trans (gNeg_add (f x) _) (gAdd_congr (gEq_refl _) ih)

theorem rDag_rMul {m k n : Nat} (A : RMat m k) (B : RMat k n) :
    rEq (rDag (rMul A B)) (rMul (rDag B) (rDag A)) := by
  intro i j
  show gEq (gConj (rMul A B j i)) (rMul (rDag B) (rDag A) i j)
  rw [rMul_entry A B j i, rMul_entry (rDag B) (rDag A) i j]
  refine gEq_trans (gConj_gsum (List.finRange k) (fun t => gMul (A j t) (B t i))) ?_
  exact qb1_gsum_congr _ _ _ (fun t _ => gConj_mul (A j t) (B t i))

theorem rDag_rAdd {m n : Nat} (X Y : RMat m n) :
    rEq (rDag (rAdd X Y)) (rAdd (rDag X) (rDag Y)) :=
  fun _ _ => gConj_add _ _

theorem rDag_rNeg {m n : Nat} (X : RMat m n) : rEq (rDag (rNeg X)) (rNeg (rDag X)) :=
  fun _ _ => gEq_refl _

theorem rDag_rZero {m n : Nat} : rEq (rDag (rZero : RMat m n)) rZero :=
  fun _ _ => gConj_zero

theorem rNeg_neg {m n : Nat} (X : RMat m n) : rEq (rNeg (rNeg X)) X :=
  fun _ _ => gNeg_neg _

theorem rAdd_comm {m n : Nat} (X Y : RMat m n) : rEq (rAdd X Y) (rAdd Y X) :=
  fun _ _ => gAdd_comm _ _

theorem rNeg_mul_l {m k n : Nat} (X : RMat m k) (Y : RMat k n) :
    rEq (rMul (rNeg X) Y) (rNeg (rMul X Y)) := by
  intro i j
  show gEq (rMul (rNeg X) Y i j) (gNeg (rMul X Y i j))
  rw [rMul_entry (rNeg X) Y]
  rw [rMul_entry X Y]
  refine gEq_trans (qb1_gsum_congr (fun t => gMul (rNeg X i t) (Y t j))
    (fun t => gNeg (gMul (X i t) (Y t j))) (List.finRange k) (fun t _ => ?_)) ?_
  · exact gMul_neg_l (X i t) (Y t j)
  · exact gEq_symm (gsum_neg (List.finRange k) (fun t => gMul (X i t) (Y t j)))

theorem rNeg_mul_r {m k n : Nat} (X : RMat m k) (Y : RMat k n) :
    rEq (rMul X (rNeg Y)) (rNeg (rMul X Y)) := by
  intro i j
  show gEq (rMul X (rNeg Y) i j) (gNeg (rMul X Y i j))
  rw [rMul_entry X (rNeg Y)]
  rw [rMul_entry X Y]
  refine gEq_trans (qb1_gsum_congr (fun t => gMul (X i t) (rNeg Y t j))
    (fun t => gNeg (gMul (X i t) (Y t j))) (List.finRange k) (fun t _ => ?_)) ?_
  · exact gMul_neg_r (X i t) (Y t j)
  · exact gEq_symm (gsum_neg (List.finRange k) (fun t => gMul (X i t) (Y t j)))

theorem rAdd_neg_of_zero {m n : Nat} {X Y : RMat m n} (h : rEq (rAdd X Y) rZero) :
    rEq X (rNeg Y) := fun i j => gAdd_neg_of_zero (h i j)

theorem rSub_one_of_add {n : Nat} {X Y : RMat n n} (h : rEq (rAdd X Y) (rOne n)) :
    rEq (rSub (rOne n) X) Y := by
  intro i j
  show gEq (gSub (rOne n i j) (X i j)) (Y i j)
  exact gSub_of_add (h i j)
/-! ## The two block inductions and the seam theorem -/

theorem rScale_congr {m n : Nat} {c c' : GaussianRat} (h : gEq c c') (X : RMat m n) :
    rEq (rScale c X) (rScale c' X) := fun _ _ => gMul_congr h (gEq_refl _)

theorem rScale_sign_succ {m n : Nat} (X : RMat m n) (k : Nat) :
    rEq (rScale (gSign (k + 1)) X) (rNeg (rScale (gSign k) X)) := by
  refine rEq_trans (rEq_scale (gSign_succ k) (rEq_refl X)) ?_
  exact rScale_neg_l (gSign k) X

/-- The right power law: A^k B = (-1)^k B C^k. -/
theorem seam_pow_right {m n : Nat} (A : RMat m m) (B : RMat m n) (C : RMat n n)
    (hAB : rEq (rAdd (rMul A B) (rMul B C)) rZero) :
    ∀ k : Nat, rEq (rMul (rPow A k) B) (rMul (rScale (gSign k) B) (rPow C k)) := by
  intro k
  induction k with
  | zero =>
      refine rEq_trans (rMul_one_l B) ?_
      refine rEq_trans (rEq_symm (rScale_one_l B)) ?_
      exact rEq_symm (rMul_one_r (rScale gOne B))
  | succ k ih =>
      have hBC : rEq (rMul A B) (rNeg (rMul B C)) := rAdd_neg_of_zero hAB
      have h1 : rEq (rMul (rMul (rPow A k) A) B) (rMul (rPow A k) (rMul A B)) :=
        rMul_assoc (rPow A k) A B
      have h2 : rEq (rMul (rPow A k) (rMul A B)) (rMul (rPow A k) (rNeg (rMul B C))) :=
        rEq_mul (rEq_refl _) hBC
      have h3 : rEq (rMul (rPow A k) (rNeg (rMul B C)))
          (rNeg (rMul (rPow A k) (rMul B C))) := rNeg_mul_r (rPow A k) (rMul B C)
      have h4 : rEq (rNeg (rMul (rPow A k) (rMul B C)))
          (rNeg (rMul (rMul (rPow A k) B) C)) :=
        rEq_neg (rEq_symm (rMul_assoc (rPow A k) B C))
      have h5 : rEq (rNeg (rMul (rMul (rPow A k) B) C))
          (rNeg (rMul (rMul (rScale (gSign k) B) (rPow C k)) C)) :=
        rEq_neg (rEq_mul ih (rEq_refl _))
      have h6 : rEq (rMul (rMul (rScale (gSign k) B) (rPow C k)) C)
          (rScale (gSign k) (rMul B (rMul (rPow C k) C))) :=
        rEq_trans (rMul_assoc (rScale (gSign k) B) (rPow C k) C)
          (rScale_mul_l (gSign k) B (rMul (rPow C k) C))
      have h7 : rEq (rNeg (rMul (rMul (rScale (gSign k) B) (rPow C k)) C))
          (rNeg (rScale (gSign k) (rMul B (rMul (rPow C k) C)))) := rEq_neg h6
      have h8 : rEq (rNeg (rScale (gSign k) (rMul B (rMul (rPow C k) C))))
          (rScale (gSign (k + 1)) (rMul B (rMul (rPow C k) C))) :=
        rEq_symm (rScale_sign_succ _ k)
      have h9 : rEq (rScale (gSign (k + 1)) (rMul B (rMul (rPow C k) C)))
          (rMul (rScale (gSign (k + 1)) B) (rMul (rPow C k) C)) :=
        rEq_symm (rScale_mul_l (gSign (k + 1)) B (rMul (rPow C k) C))
      exact rEq_trans h1 (rEq_trans h2 (rEq_trans h3 (rEq_trans h4
        (rEq_trans h5 (rEq_trans h7 (rEq_trans h8 h9))))))

/-- The left power law, read off the right one by cancelling the sign. -/
theorem seam_pow_left {m n : Nat} (A : RMat m m) (B : RMat m n) (C : RMat n n)
    (hAB : rEq (rAdd (rMul A B) (rMul B C)) rZero) :
    ∀ k : Nat, rEq (rMul B (rPow C k)) (rMul (rScale (gSign k) (rPow A k)) B) := by
  intro k
  have hr : rEq (rMul (rPow A k) B) (rMul (rScale (gSign k) B) (rPow C k)) :=
    seam_pow_right A B C hAB k
  have h1 : rEq (rScale (gSign k) (rMul (rPow A k) B))
      (rScale (gSign k) (rMul (rScale (gSign k) B) (rPow C k))) :=
    rEq_scale (gEq_refl _) hr
  have hs : rEq (rScale (gSign k) (rScale (gSign k) B)) B :=
    rEq_trans (rScale_scale (gSign k) (gSign k) B)
      (rEq_trans (rScale_congr (gMul_one_sign k) B) (rScale_one_l B))
  have e1 : rEq (rMul B (rPow C k)) (rMul (rScale (gSign k) (rScale (gSign k) B)) (rPow C k)) :=
    rEq_mul (rEq_symm hs) (rEq_refl _)
  have e2 : rEq (rMul (rScale (gSign k) (rScale (gSign k) B)) (rPow C k))
      (rScale (gSign k) (rMul (rScale (gSign k) B) (rPow C k))) :=
    rScale_mul_l (gSign k) (rScale (gSign k) B) (rPow C k)
  have e3 : rEq (rScale (gSign k) (rMul (rScale (gSign k) B) (rPow C k)))
      (rScale (gSign k) (rMul (rPow A k) B)) := rEq_symm h1
  have e4 : rEq (rScale (gSign k) (rMul (rPow A k) B))
      (rMul (rScale (gSign k) (rPow A k)) B) := rEq_symm (rScale_mul_l (gSign k) (rPow A k) B)
  exact rEq_trans e1 (rEq_trans e2 (rEq_trans e3 e4))

/-- The block-unitary seam identities of the 26 = 19 + 7 split. -/
theorem BO5_seam_optical_theorem : BO5_seam_optical_theorem_stmt := by
  intro A B C hA hC hAA hAB hBA hCC
  refine ⟨?_, ?_, hAB, hBA, ?_, ?_⟩
  · exact rSub_one_of_add hAA
  · exact rSub_one_of_add (rEq_trans (rAdd_comm (rMul C C) (rMul (rDag B) B)) hCC)
  · intro k
    exact seam_pow_right A B C hAB k
  · intro k
    exact seam_pow_left A B C hAB k

/-! ## The ledger and the octet cloud -/

theorem BO5_i11_seam_sparsity : BO5_i11_seam_sparsity_stmt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem BO5_octet_cloud_gmo : BO5_octet_cloud_gmo_stmt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
/-! ## The Seam row recursion of the three-layer operator -/

/-- The Seam row of a three-layer operator: the Seam-Seam, Seam-Shell and
Seam-Bulk blocks. -/
structure Row3 where
  /-- The Seam-Seam entry. -/
  q0 : RMat 7 7
  /-- The Seam-Shell entry. -/
  q1 : RMat 7 7
  /-- The Seam-Bulk entry. -/
  q2 : RMat 7 12

/-- The Seam row of a three-layer operator. -/
def rowOfM (M : Block3 7 7 12) : Row3 := ⟨M.b00, M.b01, M.b02⟩

/-- The row update of the seam-state operator, written with the vanishing
Seam-Seam and Seam-Bulk blocks kept in place so that it is definitionally the
Seam row of the block product. -/
def rowStep (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) (X : Row3) : Row3 where
  q0 := rAdd (rAdd (rMul X.q0 (rZero : RMat 7 7)) (rMul X.q1 (rDag V)))
    (rMul X.q2 (rZero : RMat 12 7))
  q1 := rAdd (rAdd (rMul X.q0 V) (rMul X.q1 W)) (rMul X.q2 (rDag U))
  q2 := rAdd (rAdd (rMul X.q0 (rZero : RMat 7 12)) (rMul X.q1 U)) (rMul X.q2 Z)

/-- The Seam row of the (k+1)-st iterate. -/
def rsN (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : Nat → Row3
  | 0 => ⟨rZero, V, rZero⟩
  | k + 1 => rowStep V W U Z (rsN V W U Z k)

/-- The row recursion is definitional: the Seam row of the (k+1)-st power is the
k-th row of the row recursion. -/
theorem rAdd_assoc {m n : Nat} (A B C : RMat m n) :
    rEq (rAdd (rAdd A B) C) (rAdd A (rAdd B C)) :=
  fun _ _ => gAdd_assoc _ _ _

theorem rSub_congr {m n : Nat} {A A' B B' : RMat m n}
    (h1 : rEq A A') (h2 : rEq B B') : rEq (rSub A B) (rSub A' B') :=
  fun i j => gSub_congr (h1 i j) (h2 i j)

theorem rSub_rAdd_cancel_l {m n : Nat} (C X Y : RMat m n) :
    rEq (rSub (rAdd C X) (rAdd C Y)) (rSub X Y) :=
  fun i j => gRing_eq
    (fun k => if k = 0 then C i j else if k = 1 then X i j else Y i j)
    (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1))
               (RExpr.add (RExpr.var 0) (RExpr.var 2)))
    (RExpr.sub (RExpr.var 1) (RExpr.var 2)) rfl

theorem rMul_rSub_l {m k n : Nat} (X Y : RMat m k) (Z : RMat k n) :
    rEq (rMul (rSub X Y) Z) (rSub (rMul X Z) (rMul Y Z)) := by
  refine rEq_trans (rMul_add_l X (rNeg Y) Z) ?_
  refine rEq_trans (rEq_add (rEq_refl _) (rNeg_mul_l Y Z)) ?_
  exact rEq_refl _

theorem rMul_rSub_r {m k n : Nat} (X : RMat m k) (Y Z : RMat k n) :
    rEq (rMul X (rSub Y Z)) (rSub (rMul X Y) (rMul X Z)) := by
  refine rEq_trans (rMul_add_r X Y (rNeg Z)) ?_
  refine rEq_trans (rEq_add (rEq_refl _) (rNeg_mul_r X Z)) ?_
  exact rEq_refl _

theorem rAdd_zero3 {m n : Nat} (A B C : RMat m n)
    (hA : rEq A rZero) (hB : rEq B rZero) (hC : rEq C rZero) :
    rEq (rAdd (rAdd A B) C) rZero :=
  rEq_trans (rEq_add (rEq_add hA hB) hC)
    (rEq_trans (rEq_add (rAdd_zero_l _) (rEq_refl _)) (rAdd_zero_l _))

/-- Componentwise rEq on seam rows. -/
def rEq3 (X Y : Row3) : Prop := rEq X.q0 Y.q0 ∧ rEq X.q1 Y.q1 ∧ rEq X.q2 Y.q2

theorem rEq3_refl (X : Row3) : rEq3 X X := ⟨rEq_refl _, rEq_refl _, rEq_refl _⟩

theorem rEq3_trans {X Y Z : Row3} (h1 : rEq3 X Y) (h2 : rEq3 Y Z) : rEq3 X Z :=
  ⟨rEq_trans h1.1 h2.1, rEq_trans h1.2.1 h2.2.1, rEq_trans h1.2.2 h2.2.2⟩

/-- The seam row of a block product against the seam-state operator is the row
update. -/
theorem rowOfM_bmul (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12)
    (Q : Block3 7 7 12) :
    rEq3 (rowOfM (bmul Q (seamState V W U Z))) (rowStep V W U Z (rowOfM Q)) :=
  ⟨rEq_refl _, rEq_refl _, rEq_refl _⟩

theorem rowStep_congr (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12)
    {X Y : Row3} (h : rEq3 X Y) : rEq3 (rowStep V W U Z X) (rowStep V W U Z Y) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact rEq_add (rEq_add (rEq_mul h.1 (rEq_refl _)) (rEq_mul h.2.1 (rEq_refl _)))
      (rEq_mul h.2.2 (rEq_refl _))

/-- The Seam row of the (k+1)-st power is the k-th row of the row recursion,
up to componentwise rEq. -/
theorem rowOfM_bpow (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    ∀ k : Nat, rEq3 (rowOfM (bpow (seamState V W U Z) (k + 1))) (rsN V W U Z k) := by
  intro k
  induction k with
  | zero =>
      have h0 : rEq
          (rAdd (rAdd (rMul (rOne 7) (rZero : RMat 7 7))
                      (rMul (rZero : RMat 7 7) (rDag V)))
                (rMul (rZero : RMat 7 12) (rZero : RMat 12 7))) rZero :=
        rAdd_zero3 _ _ _ (rMul_one_l (rZero : RMat 7 7))
          (rMul_zero_l (rDag V)) (rMul_zero_l (rZero : RMat 12 7))
      have h1 : rEq
          (rAdd (rAdd (rMul (rOne 7) V) (rMul (rZero : RMat 7 7) W))
                (rMul (rZero : RMat 7 12) (rDag U))) V :=
        rEq_trans (rEq_add (rEq_add (rMul_one_l V) (rMul_zero_l W))
            (rMul_zero_l (rDag U)))
          (rEq_trans (rEq_add (rAdd_zero_r V) (rEq_refl _)) (rAdd_zero_r V))
      have h2 : rEq
          (rAdd (rAdd (rMul (rOne 7) (rZero : RMat 7 12))
                      (rMul (rZero : RMat 7 7) U))
                (rMul (rZero : RMat 7 12) Z)) rZero :=
        rAdd_zero3 _ _ _ (rMul_one_l (rZero : RMat 7 12))
          (rMul_zero_l U) (rMul_zero_l Z)
      exact ⟨h0, h1, h2⟩
  | succ k ih =>
      show rEq3 (rowOfM (bpow (seamState V W U Z) (k + 1 + 1))) (rsN V W U Z (k + 1))
      exact rEq3_trans (rowOfM_bmul V W U Z (bpow (seamState V W U Z) (k + 1)))
        (rEq3_trans (rowStep_congr V W U Z ih) (rEq3_refl _))

/-- The seam projection of the (k+1)-st power is the Seam-Seam entry of the k-th
row of the recursion. -/
theorem seamProj_bpow (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) (k : Nat) :
    rEq (seamProj (bpow (seamState V W U Z) (k + 1))) ((rsN V W U Z k).q0) :=
  (rowOfM_bpow V W U Z k).1

theorem rowStep_q0 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) (X : Row3) :
    rEq (rowStep V W U Z X).q0 (rMul X.q1 (rDag V)) := by
  have s1 : rEq
      (rAdd (rAdd (rMul X.q0 (rZero : RMat 7 7)) (rMul X.q1 (rDag V)))
            (rMul X.q2 (rZero : RMat 12 7)))
      (rAdd (rAdd rZero (rMul X.q1 (rDag V))) rZero) :=
    rEq_add (rEq_add (rMul_zero_r X.q0) (rEq_refl _)) (rMul_zero_r X.q2)
  have s2 : rEq (rAdd (rAdd rZero (rMul X.q1 (rDag V))) rZero)
      (rAdd (rMul X.q1 (rDag V)) rZero) :=
    rEq_add (rAdd_zero_l _) (rEq_refl _)
  exact rEq_trans s1 (rEq_trans s2 (rAdd_zero_r _))

theorem rsN1_q0 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 1).q0 (rMul V (rDag V)) :=
  rowStep_q0 V W U Z (rsN V W U Z 0)

theorem rsN1_q1 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 1).q1 (rMul V W) := by
  have s1 : rEq
      (rAdd (rAdd (rMul (rsN V W U Z 0).q0 V) (rMul (rsN V W U Z 0).q1 W))
            (rMul (rsN V W U Z 0).q2 (rDag U)))
      (rAdd (rAdd rZero (rMul V W)) rZero) :=
    rEq_add (rEq_add (rMul_zero_l V) (rEq_refl _)) (rMul_zero_l (rDag U))
  have s2 : rEq (rAdd (rAdd rZero (rMul V W)) rZero) (rAdd (rMul V W) rZero) :=
    rEq_add (rAdd_zero_l _) (rEq_refl _)
  exact rEq_trans s1 (rEq_trans s2 (rAdd_zero_r _))

theorem rsN1_q2 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 1).q2 (rMul V U) := by
  have s1 : rEq
      (rAdd (rAdd (rMul (rsN V W U Z 0).q0 (rZero : RMat 7 12)) (rMul (rsN V W U Z 0).q1 U))
            (rMul (rsN V W U Z 0).q2 Z))
      (rAdd (rAdd rZero (rMul V U)) rZero) :=
    rEq_add (rEq_add (rMul_zero_r (rsN V W U Z 0).q0) (rEq_refl _)) (rMul_zero_l Z)
  have s2 : rEq (rAdd (rAdd rZero (rMul V U)) rZero) (rAdd (rMul V U) rZero) :=
    rEq_add (rAdd_zero_l _) (rEq_refl _)
  exact rEq_trans s1 (rEq_trans s2 (rAdd_zero_r _))

theorem rsN2_q0 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 2).q0 (rMul (rMul V W) (rDag V)) :=
  rEq_trans (rowStep_q0 V W U Z (rsN V W U Z 1))
    (rEq_mul (rsN1_q1 V W U Z) (rEq_refl (rDag V)))

theorem rsN2_q1 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 2).q1
      (rAdd (rAdd (rMul (rMul V (rDag V)) V) (rMul (rMul V W) W))
            (rMul (rMul V U) (rDag U))) :=
  rEq_add
    (rEq_add (rEq_mul (rsN1_q0 V W U Z) (rEq_refl V))
             (rEq_mul (rsN1_q1 V W U Z) (rEq_refl W)))
    (rEq_mul (rsN1_q2 V W U Z) (rEq_refl (rDag U)))

theorem rsN2_q2 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 2).q2
      (rAdd (rMul (rMul V W) U) (rMul (rMul V U) Z)) := by
  have s1 : rEq
      (rAdd (rAdd (rMul (rsN V W U Z 1).q0 (rZero : RMat 7 12)) (rMul (rsN V W U Z 1).q1 U))
            (rMul (rsN V W U Z 1).q2 Z))
      (rAdd (rAdd rZero (rMul (rsN V W U Z 1).q1 U)) (rMul (rsN V W U Z 1).q2 Z)) :=
    rEq_add (rEq_add (rMul_zero_r (rsN V W U Z 1).q0) (rEq_refl _)) (rEq_refl _)
  have s2 : rEq (rAdd (rAdd rZero (rMul (rsN V W U Z 1).q1 U)) (rMul (rsN V W U Z 1).q2 Z))
      (rAdd (rMul (rsN V W U Z 1).q1 U) (rMul (rsN V W U Z 1).q2 Z)) :=
    rEq_add (rAdd_zero_l _) (rEq_refl _)
  have s3 : rEq (rAdd (rMul (rsN V W U Z 1).q1 U) (rMul (rsN V W U Z 1).q2 Z))
      (rAdd (rMul (rMul V W) U) (rMul (rMul V U) Z)) :=
    rEq_add (rEq_mul (rsN1_q1 V W U Z) (rEq_refl U))
            (rEq_mul (rsN1_q2 V W U Z) (rEq_refl Z))
  exact rEq_trans s1 (rEq_trans s2 s3)

def bo5A0 (V W : RMat 7 7) : RMat 7 7 := rMul (rMul (rMul V W) (rDag V)) V

def bo5A1 (V W : RMat 7 7) (U : RMat 7 12) : RMat 7 7 :=
  rMul (rAdd (rAdd (rMul (rMul V (rDag V)) V) (rMul (rMul V W) W))
             (rMul (rMul V U) (rDag U))) W

def bo5S (V W : RMat 7 7) (U : RMat 7 12) : RMat 7 12 := rMul (rMul V W) U

def bo5B2 (V : RMat 7 7) (U : RMat 7 12) : RMat 7 12 := rMul V U

def bo5Q (V W : RMat 7 7) (U : RMat 7 12) : RMat 7 7 := rMul (bo5S V W U) (rDag U)

def bo5R (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) : RMat 7 7 :=
  rMul (rMul (bo5B2 V U) Z) (rDag U)

def bo5C (V W : RMat 7 7) (U : RMat 7 12) : RMat 7 7 :=
  rAdd (rAdd (bo5A0 V W) (bo5A1 V W U)) (bo5Q V W U)

theorem rsN3_q0_canon (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 3).q0
      (rMul (rAdd (rAdd (rMul (rMul V (rDag V)) V) (rMul (rMul V W) W))
                  (rMul (rMul V U) (rDag U))) (rDag V)) :=
  rEq_trans (rowStep_q0 V W U Z (rsN V W U Z 2))
    (rEq_mul (rsN2_q1 V W U Z) (rEq_refl (rDag V)))

theorem rsN3_q1 (V W : RMat 7 7) (U : RMat 7 12) (Z : RMat 12 12) :
    rEq (rsN V W U Z 3).q1
      (rAdd (rAdd (bo5A0 V W) (bo5A1 V W U))
            (rMul (rAdd (bo5S V W U) (rMul (bo5B2 V U) Z)) (rDag U))) :=
  rEq_add
    (rEq_add (rEq_mul (rsN2_q0 V W U Z) (rEq_refl V))
             (rEq_mul (rsN2_q1 V W U Z) (rEq_refl W)))
    (rEq_mul (rsN2_q2 V W U Z) (rEq_refl (rDag U)))

theorem rsN3_q1_diff (V W : RMat 7 7) (U : RMat 7 12) (Z Z' : RMat 12 12) :
    rEq (rSub (rsN V W U Z 3).q1 (rsN V W U Z' 3).q1)
        (rMul (rMul (rMul V U) (rSub Z Z')) (rDag U)) := by
  have H1 : rEq (rSub (rsN V W U Z 3).q1 (rsN V W U Z' 3).q1)
      (rSub (rAdd (rAdd (bo5A0 V W) (bo5A1 V W U))
                  (rMul (rAdd (bo5S V W U) (rMul (bo5B2 V U) Z)) (rDag U)))
            (rAdd (rAdd (bo5A0 V W) (bo5A1 V W U))
                  (rMul (rAdd (bo5S V W U) (rMul (bo5B2 V U) Z')) (rDag U)))) :=
    rSub_congr (rsN3_q1 V W U Z) (rsN3_q1 V W U Z')
  have H2 : rEq
      (rSub (rAdd (rAdd (bo5A0 V W) (bo5A1 V W U))
                  (rMul (rAdd (bo5S V W U) (rMul (bo5B2 V U) Z)) (rDag U)))
            (rAdd (rAdd (bo5A0 V W) (bo5A1 V W U))
                  (rMul (rAdd (bo5S V W U) (rMul (bo5B2 V U) Z')) (rDag U))))
      (rSub (rAdd (bo5C V W U) (bo5R V W U Z)) (rAdd (bo5C V W U) (bo5R V W U Z'))) :=
    rSub_congr
      (rEq_trans (rEq_add (rEq_refl _) (rMul_add_l (bo5S V W U) (rMul (bo5B2 V U) Z) (rDag U)))
        (rEq_symm (rAdd_assoc (rAdd (bo5A0 V W) (bo5A1 V W U)) (bo5Q V W U) (bo5R V W U Z))))
      (rEq_trans (rEq_add (rEq_refl _) (rMul_add_l (bo5S V W U) (rMul (bo5B2 V U) Z') (rDag U)))
        (rEq_symm (rAdd_assoc (rAdd (bo5A0 V W) (bo5A1 V W U)) (bo5Q V W U) (bo5R V W U Z'))))
  have H3 : rEq (rSub (rAdd (bo5C V W U) (bo5R V W U Z)) (rAdd (bo5C V W U) (bo5R V W U Z')))
      (rSub (bo5R V W U Z) (bo5R V W U Z')) :=
    rSub_rAdd_cancel_l (bo5C V W U) (bo5R V W U Z) (bo5R V W U Z')
  have H4 : rEq (rSub (bo5R V W U Z) (bo5R V W U Z'))
      (rMul (rSub (rMul (bo5B2 V U) Z) (rMul (bo5B2 V U) Z')) (rDag U)) :=
    rEq_symm (rMul_rSub_l (rMul (bo5B2 V U) Z) (rMul (bo5B2 V U) Z') (rDag U))
  have H5 : rEq (rMul (rSub (rMul (bo5B2 V U) Z) (rMul (bo5B2 V U) Z')) (rDag U))
      (rMul (rMul (bo5B2 V U) (rSub Z Z')) (rDag U)) :=
    rEq_mul (rEq_symm (rMul_rSub_r (bo5B2 V U) Z Z')) (rEq_refl (rDag U))
  have H6 : rEq (rMul (rMul (bo5B2 V U) (rSub Z Z')) (rDag U))
      (rMul (rMul (rMul V U) (rSub Z Z')) (rDag U)) :=
    rEq_refl _
  exact rEq_trans H1 (rEq_trans H2 (rEq_trans H3 (rEq_trans H4 (rEq_trans H5 H6))))

theorem BO5_bulk_return_horizon : BO5_bulk_return_horizon_stmt := by
  intro V W U Z Z'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact seamProj_bpow V W U Z 0
  · exact rEq_trans (seamProj_bpow V W U Z 1) (rsN1_q0 V W U Z)
  · exact rEq_trans (seamProj_bpow V W U Z 2)
      (rEq_trans (rsN2_q0 V W U Z) (rMul_assoc V W (rDag V)))
  · exact rEq_trans (seamProj_bpow V W U Z 3)
      (rEq_trans (rsN3_q0_canon V W U Z)
        (rEq_trans (rEq_symm (rsN3_q0_canon V W U Z'))
          (rEq_symm (seamProj_bpow V W U Z' 3))))
  · refine rEq_trans (rSub_congr (seamProj_bpow V W U Z 4) (seamProj_bpow V W U Z' 4)) ?_
    refine rEq_trans (rSub_congr (rowStep_q0 V W U Z (rsN V W U Z 3))
                                  (rowStep_q0 V W U Z' (rsN V W U Z' 3))) ?_
    refine rEq_trans (rEq_symm (rMul_rSub_l (rsN V W U Z 3).q1 (rsN V W U Z' 3).q1 (rDag V))) ?_
    refine rEq_trans (rEq_mul (rsN3_q1_diff V W U Z Z') (rEq_refl (rDag V))) ?_
    exact rEq_trans
      (rMul_assoc (rMul (rMul V U) (rSub Z Z')) (rDag U) (rDag V))
      (rEq_trans
        (rMul_assoc (rMul V U) (rSub Z Z') (rMul (rDag U) (rDag V)))
        (rMul_assoc V U (rMul (rSub Z Z') (rMul (rDag U) (rDag V)))))

end BO5

end Qubiticks

