import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.0 — INVARIANT PROOFS.

The colour invariants: the meson pairing of a colour vector with its dual, and the
baryon determinant of three colour vectors.

The meson half is closed here: the pairing expands into a triple sum over the three
colour indices, the summand is exchanged into its middle form, the summation order
is moved so that the contracted index is innermost, the two colour vectors are
pulled out of the inner pairing, and the unitarity of the acting matrix is read as
the Kronecker delta.

The baryon half is not closed here yet.  It needs the determinant of a product,
which is assembled from column multilinearity, the vanishing on a repeated column
and the six signed column permutations; the pieces of that assembly are recorded in
docs/MEMORY.md.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO0

open Qubiticks.QB0

/-! ## The three-term sums -/

theorem bo0_gsumF3_expand (f : Fin 3 -> GaussianRat) :
    gsumF3 f = gAdd (f 0) (gAdd (f 1) (gAdd (f 2) gZero)) := rfl

theorem bo0_gsumF3_sum (f : Fin 3 -> GaussianRat) :
    gsumF3 f = QB1.qb1_gsum ((List.finRange 3).map f) := rfl

/-- The one-index colour sum. -/
def bo0Sig1 (f : Fin 3 -> GaussianRat) : GaussianRat :=
  QB1.qb1_gsum ((List.finRange 3).map f)

/-- The two-index colour sum. -/
def bo0Sig2 (f : Fin 3 -> Fin 3 -> GaussianRat) : GaussianRat :=
  QB1.qb1_gsum ((List.finRange 3).map (fun j =>
    QB1.qb1_gsum ((List.finRange 3).map (fun k => f j k))))

/-- The three-index colour sum in the order (i, j, k). -/
def bo0Sig3 (f : Fin 3 -> Fin 3 -> Fin 3 -> GaussianRat) : GaussianRat :=
  QB1.qb1_gsum ((List.finRange 3).map (fun i => QB1.qb1_gsum ((List.finRange 3).map
    (fun j => QB1.qb1_gsum ((List.finRange 3).map (fun k => f i j k))))))

/-- The three-index colour sum in the order (j, i, k). -/
def bo0Sig3b (f : Fin 3 -> Fin 3 -> Fin 3 -> GaussianRat) : GaussianRat :=
  QB1.qb1_gsum ((List.finRange 3).map (fun j => QB1.qb1_gsum ((List.finRange 3).map
    (fun i => QB1.qb1_gsum ((List.finRange 3).map (fun k => f i j k))))))

/-- The three-index colour sum in the order (j, k, i). -/
def bo0Sig3c (f : Fin 3 -> Fin 3 -> Fin 3 -> GaussianRat) : GaussianRat :=
  QB1.qb1_gsum ((List.finRange 3).map (fun j => QB1.qb1_gsum ((List.finRange 3).map
    (fun k => QB1.qb1_gsum ((List.finRange 3).map (fun i => f i j k))))))

/-! ## The identity of the three-by-three algebra -/

theorem bo0_I3_self (i : Fin 3) : gEq (I3 i i) gOne := by
  show gEq (if i = i then gOne else gZero) gOne
  split
  next _ => exact bt3_gEq_refl gOne
  next hc => exact absurd rfl hc

theorem bo0_I3_diag (a b : Fin 3) (h : a ≠ b) : gEq (I3 a b) gZero := by
  show gEq (if a = b then gOne else gZero) gZero
  split
  next hc => exact absurd hc h
  next _ => exact bt3_gEq_refl gZero

/-! ## The zero patterns of a three-term sum -/

theorem bo0_gzero3 : gEq (gAdd gZero (gAdd gZero gZero)) gZero :=
  bt3_gEq_trans (bt3_gAdd_zero_l (gAdd gZero gZero)) (bt3_gAdd_zero_l gZero)

/-- A three-term sum whose first slot survives. -/
theorem bo0_gsA (x : GaussianRat) : gEq (gAdd x (gAdd gZero (gAdd gZero gZero))) x :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x) bo0_gzero3) (bt3_gAdd_zero_r x)

/-- A three-term sum whose second slot survives. -/
theorem bo0_gsB (x : GaussianRat) : gEq (gAdd gZero (gAdd x (gAdd gZero gZero))) x :=
  bt3_gEq_trans (bt3_gAdd_zero_l (gAdd x (gAdd gZero gZero)))
    (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl x) (bt3_gAdd_zero_l gZero))
      (bt3_gAdd_zero_r x))

/-- A three-term sum whose third slot survives. -/
theorem bo0_gsC (x : GaussianRat) : gEq (gAdd gZero (gAdd gZero (gAdd x gZero))) x :=
  bt3_gEq_trans (bt3_gAdd_zero_l (gAdd gZero (gAdd x gZero)))
    (bt3_gEq_trans (bt3_gAdd_zero_l (gAdd x gZero)) (bt3_gAdd_zero_r x))

/-! ## The Gaussian middle exchanges -/

/-- The middle exchange of two pairs of Gaussian factors. -/
theorem bo0_gMid2 (a b c d : GaussianRat) :
    gEq (gMul (gMul a b) (gMul c d)) (gMul (gMul b c) (gMul a d)) :=
  bt3_gEq_trans (bt3_gMul_assoc_l a b (gMul c d))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl a)
        (bt3_gEq_symm (bt3_gMul_assoc_l b c d)))
      (bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l a (gMul b c) d))
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_comm_l a (gMul b c)) (bt3_gEq_refl d))
          (bt3_gMul_assoc_l (gMul b c) a d))))

/-! ## The summands of the meson computation -/

/-- The summand of the meson pairing, before the middle exchange. -/
def bo0Triple (U : Mat3) (r q : ColVec) (i j k : Fin 3) : GaussianRat :=
  gMul (gMul (r j) (gConj (U i j))) (gMul (U i k) (q k))

/-- The summand of the meson pairing, after the middle exchange. -/
def bo0TripEx (U : Mat3) (r q : ColVec) (i j k : Fin 3) : GaussianRat :=
  gMul (gMul (r j) (q k)) (gMul (gConj (U i j)) (U i k))

/-- The unitarity pairing summed over the colour index. -/
def bo0U3 (U : Mat3) (j k : Fin 3) : GaussianRat :=
  QB1.qb1_gsum ((List.finRange 3).map (fun i => gMul (gConj (U i j)) (U i k)))

/-- The unitarity pairing read as a Kronecker delta. -/
theorem bo0_unitary_entry (U : Mat3) (hU : IsUnitary3 U) (j k : Fin 3) :
    gEq (bo0U3 U j k) (I3 j k) :=
  hU.1 j k

/-- The product of the two inner sums of the meson pairing. -/
theorem bo0_meson_hprod (U : Mat3) (r q : ColVec) (i : Fin 3) :
    gEq (gMul (dualMat3Vec U r i) (mat3Vec U q i))
      (bo0Sig2 (fun j k => bo0Triple U r q i j k)) := by
  have h1 : gEq (gMul (dualMat3Vec U r i) (mat3Vec U q i))
      (QB1.qb1_gsum ((List.finRange 3).map (fun j =>
        gMul (gMul (r j) (gConj (U i j))) (mat3Vec U q i)))) :=
    bt3_gEq_symm (QB1.qb1_gsum_distrib_right (mat3Vec U q i)
      (fun j => gMul (r j) (gConj (U i j))) (List.finRange 3))
  have h2 : gEq (QB1.qb1_gsum ((List.finRange 3).map (fun j =>
        gMul (gMul (r j) (gConj (U i j))) (mat3Vec U q i))))
      (QB1.qb1_gsum ((List.finRange 3).map (fun j => QB1.qb1_gsum ((List.finRange 3).map
        (fun k => bo0Triple U r q i j k))))) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun j _ => bt3_gEq_symm
      (QB1.qb1_gsum_distrib_left (gMul (r j) (gConj (U i j)))
        (fun k => gMul (U i k) (q k)) (List.finRange 3)))
  exact bt3_gEq_trans h1 h2

/-! ## The three surviving slots of the collapsed double sum -/

theorem bo0_collapse0 (r q : ColVec) :
    gEq (QB1.qb1_gsum ((List.finRange 3).map (fun k => gMul (gMul (r 0) (q k)) (I3 0 k))))
      (gMul (r 0) (q 0)) := by
  show gEq (gAdd (gMul (gMul (r 0) (q 0)) (I3 0 0))
    (gAdd (gMul (gMul (r 0) (q 1)) (I3 0 1))
      (gAdd (gMul (gMul (r 0) (q 2)) (I3 0 2)) gZero))) (gMul (r 0) (q 0))
  have e0 : gEq (gMul (gMul (r 0) (q 0)) (I3 0 0)) (gMul (r 0) (q 0)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_self 0)) (bt3_gMul_one_r _)
  have e1 : gEq (gMul (gMul (r 0) (q 1)) (I3 0 1)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_diag 0 1 (by decide)))
      (bt3_gMul_zero_r _)
  have e2 : gEq (gMul (gMul (r 0) (q 2)) (I3 0 2)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_diag 0 2 (by decide)))
      (bt3_gMul_zero_r _)
  exact bt3_gEq_trans (bt3_gAdd_congr e0 (bt3_gAdd_congr e1
    (bt3_gAdd_congr e2 (bt3_gEq_refl gZero)))) (bo0_gsA _)

theorem bo0_collapse1 (r q : ColVec) :
    gEq (QB1.qb1_gsum ((List.finRange 3).map (fun k => gMul (gMul (r 1) (q k)) (I3 1 k))))
      (gMul (r 1) (q 1)) := by
  show gEq (gAdd (gMul (gMul (r 1) (q 0)) (I3 1 0))
    (gAdd (gMul (gMul (r 1) (q 1)) (I3 1 1))
      (gAdd (gMul (gMul (r 1) (q 2)) (I3 1 2)) gZero))) (gMul (r 1) (q 1))
  have e0 : gEq (gMul (gMul (r 1) (q 0)) (I3 1 0)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_diag 1 0 (by decide)))
      (bt3_gMul_zero_r _)
  have e1 : gEq (gMul (gMul (r 1) (q 1)) (I3 1 1)) (gMul (r 1) (q 1)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_self 1)) (bt3_gMul_one_r _)
  have e2 : gEq (gMul (gMul (r 1) (q 2)) (I3 1 2)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_diag 1 2 (by decide)))
      (bt3_gMul_zero_r _)
  exact bt3_gEq_trans (bt3_gAdd_congr e0 (bt3_gAdd_congr e1
    (bt3_gAdd_congr e2 (bt3_gEq_refl gZero)))) (bo0_gsB _)

theorem bo0_collapse2 (r q : ColVec) :
    gEq (QB1.qb1_gsum ((List.finRange 3).map (fun k => gMul (gMul (r 2) (q k)) (I3 2 k))))
      (gMul (r 2) (q 2)) := by
  show gEq (gAdd (gMul (gMul (r 2) (q 0)) (I3 2 0))
    (gAdd (gMul (gMul (r 2) (q 1)) (I3 2 1))
      (gAdd (gMul (gMul (r 2) (q 2)) (I3 2 2)) gZero))) (gMul (r 2) (q 2))
  have e0 : gEq (gMul (gMul (r 2) (q 0)) (I3 2 0)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_diag 2 0 (by decide)))
      (bt3_gMul_zero_r _)
  have e1 : gEq (gMul (gMul (r 2) (q 1)) (I3 2 1)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_diag 2 1 (by decide)))
      (bt3_gMul_zero_r _)
  have e2 : gEq (gMul (gMul (r 2) (q 2)) (I3 2 2)) (gMul (r 2) (q 2)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bo0_I3_self 2)) (bt3_gMul_one_r _)
  exact bt3_gEq_trans (bt3_gAdd_congr e0 (bt3_gAdd_congr e1
    (bt3_gAdd_congr e2 (bt3_gEq_refl gZero)))) (bo0_gsC _)

/-- One diagonal slot of the collapsed double sum. -/
theorem bo0_inner_collapse (r q : ColVec) (j : Fin 3) :
    gEq (bo0Sig1 (fun k => gMul (gMul (r j) (q k)) (I3 j k))) (gMul (r j) (q j)) :=
  Fin.cases (bo0_collapse0 r q)
    (fun i => Fin.cases (bo0_collapse1 r q)
      (fun i2 => Fin.cases (bo0_collapse2 r q) (fun z => Fin.elim0 z) i2) i) j

/-! ## The meson half of the invariant theorem -/

theorem bo0_meson_invariant (U : Mat3) (hU : IsUnitary3 U) (r q : ColVec) :
    gEq (meson3 (dualMat3Vec U r) (mat3Vec U q)) (meson3 r q) := by
  have hs1 : gEq (meson3 (dualMat3Vec U r) (mat3Vec U q))
      (bo0Sig3 (bo0Triple U r q)) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun i _ => bo0_meson_hprod U r q i)
  have hs2 : gEq (bo0Sig3 (bo0Triple U r q)) (bo0Sig3 (bo0TripEx U r q)) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun i _ => QB1.qb1_gsum_congr _ _
      (List.finRange 3) (fun j _ => QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun k _ =>
        bt3_gEq_trans (bo0_gMid2 (r j) (gConj (U i j)) (U i k) (q k))
          (bt3_gMul_comm_l (gMul (gConj (U i j)) (U i k)) (gMul (r j) (q k))))))
  have hs3 : gEq (bo0Sig3 (bo0TripEx U r q)) (bo0Sig3b (bo0TripEx U r q)) :=
    QB1.qb1_gsum_swap (List.finRange 3)
      (fun i j => QB1.qb1_gsum ((List.finRange 3).map (fun k => bo0TripEx U r q i j k)))
      (List.finRange 3)
  have hs4 : gEq (bo0Sig3b (bo0TripEx U r q)) (bo0Sig3c (bo0TripEx U r q)) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun j _ =>
      QB1.qb1_gsum_swap (List.finRange 3) (fun i k => bo0TripEx U r q i j k)
        (List.finRange 3))
  have hs5 : gEq (bo0Sig3c (bo0TripEx U r q))
      (bo0Sig2 (fun j k => gMul (gMul (r j) (q k)) (bo0U3 U j k))) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun j _ => QB1.qb1_gsum_congr _ _
      (List.finRange 3) (fun k _ => QB1.qb1_gsum_distrib_left
        (gMul (r j) (q k)) (fun i => gMul (gConj (U i j)) (U i k)) (List.finRange 3)))
  have hs6 : gEq (bo0Sig2 (fun j k => gMul (gMul (r j) (q k)) (bo0U3 U j k)))
      (bo0Sig2 (fun j k => gMul (gMul (r j) (q k)) (I3 j k))) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun j _ => QB1.qb1_gsum_congr _ _
      (List.finRange 3) (fun k _ => bt3_gMul_congr (bt3_gEq_refl (gMul (r j) (q k)))
        (bo0_unitary_entry U hU j k)))
  have hs7 : gEq (bo0Sig2 (fun j k => gMul (gMul (r j) (q k)) (I3 j k)))
      (bo0Sig1 (fun j => gMul (r j) (q j))) :=
    QB1.qb1_gsum_congr _ _ (List.finRange 3) (fun j _ => bo0_inner_collapse r q j)
  exact bt3_gEq_trans hs1 (bt3_gEq_trans hs2 (bt3_gEq_trans hs3 (bt3_gEq_trans hs4
    (bt3_gEq_trans hs5 (bt3_gEq_trans hs6 hs7)))))


/-! ## The baryon half: the determinant of a colour transformation -/

open Qubiticks.RingKit

/-- The colour matrix of three vectors. -/
def bo0colMat (v0 v1 v2 : ColVec) : Mat3 :=
  fun i j => if j.val = 0 then v0 i else if j.val = 1 then v1 i else v2 i

/-- The colour product of two three-by-three matrices, summed by the tier's own
three-term sum so that its entries are literal addition chains. -/
def bo0mul3 (A B : Mat3) : Mat3 := fun i j => gsumF3 (fun k => gMul (A i k) (B k j))

/-- The environment that reads two three-by-three matrices entry by entry. -/
def bo0env (A B : Mat3) : Nat → GaussianRat := fun k =>
  if k = 0 then A 0 0 else if k = 1 then A 0 1 else if k = 2 then A 0 2
  else if k = 3 then A 1 0 else if k = 4 then A 1 1 else if k = 5 then A 1 2
  else if k = 6 then A 2 0 else if k = 7 then A 2 1 else if k = 8 then A 2 2
  else if k = 9 then B 0 0 else if k = 10 then B 0 1 else if k = 11 then B 0 2
  else if k = 12 then B 1 0 else if k = 13 then B 1 1 else if k = 14 then B 1 2
  else if k = 15 then B 2 0 else if k = 16 then B 2 1 else B 2 2

/-- The determinant of the colour product is the reflected expression of the
product of the two determinants. -/
theorem bo0_det3_mul_eval (A B : Mat3) :
    gEq (det3 (bo0mul3 A B))
      (evalR gaussRing (bo0env A B) detMulE) := ⟨rfl, rfl⟩

/-- The product of the two determinants is the reflected product. -/
theorem bo0_det3_prod_eval (A B : Mat3) :
    gEq (gMul (det3 A) (det3 B))
      (evalR gaussRing (bo0env A B) detProdE) := ⟨rfl, rfl⟩

/-- The determinant of a colour product is the product of the determinants. -/
theorem bo0_det3_mul (A B : Mat3) :
    gEq (det3 (bo0mul3 A B)) (gMul (det3 A) (det3 B)) :=
  bt3_gEq_trans (bo0_det3_mul_eval A B)
    (bt3_gEq_trans (gRing_eq (bo0env A B) detMulE detProdE detMul_norm)
      (bt3_gEq_symm (bo0_det3_prod_eval A B)))

/-- The image of the baryon determinant is the determinant of the colour product. -/
theorem bo0_baryon_image (U : Mat3) (q1 q2 q3 : ColVec) :
    gEq (baryon3 (mat3Vec U q1) (mat3Vec U q2) (mat3Vec U q3))
      (det3 (bo0mul3 U (bo0colMat q1 q2 q3))) := ⟨rfl, rfl⟩

/-- The baryon determinant of three colour vectors is invariant under the colour
group. -/
theorem bo0_baryon_invariant (U : Mat3) (hU : IsSU3 U) (q1 q2 q3 : ColVec) :
    gEq (baryon3 (mat3Vec U q1) (mat3Vec U q2) (mat3Vec U q3)) (baryon3 q1 q2 q3) :=
  bt3_gEq_trans (bo0_baryon_image U q1 q2 q3)
    (bt3_gEq_trans (bo0_det3_mul U (bo0colMat q1 q2 q3))
      (bt3_gEq_trans (bt3_gMul_congr hU.2 (bt3_gEq_refl _))
        (bt3_gMul_one_l (det3 (bo0colMat q1 q2 q3)))))

/-! ## The invariant theorem -/

theorem T_BO_0_2_invariants : T_BO_0_2_invariants_stmt := by
  intro U hU
  exact ⟨fun r q => bo0_meson_invariant U hU.1 r q, fun q1 q2 q3 => bo0_baryon_invariant U hU q1 q2 q3⟩

end BO0

end Qubiticks
