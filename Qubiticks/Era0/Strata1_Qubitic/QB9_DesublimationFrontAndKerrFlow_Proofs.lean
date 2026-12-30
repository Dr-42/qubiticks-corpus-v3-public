import Qubiticks.Era0.Strata1_Qubitic.QB9_DesublimationFrontAndKerrFlow_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_SpacetimeLadder_Proofs
import Qubiticks.Core.RingKit

/-!
Era 0 • Strata 1 (Qubitic) — QB.9 — PROOFS.

The four closed Bell decisions are closed Gaussian computations, decided
outright over the opened definitions.  The two universal coins are proved
by a three-step chain: the Bell-basis read of the committed Janus
rotation is distributed over its three summands into the identity, the
first coin generator and the square coin generator; the two coin
generators are identified with the literal flip and diagonal constants by
closed decisions; and the recombined rows are checked entrywise by the
Gaussian reflection over the exact shares, off the circle as well as on
it.  The Kerr flow and the compact-star boundaries are pure rational
algebra: every identity closes through the rational reflection
`qRing_eq` or a closed decision, with the congruence chains carrying the
hypotheses.  No decision procedure branches on a proposition anywhere in
the terms.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB9

open Qubiticks
open Qubiticks.RingKit
open QB2Ladder QB2

/-! ## A. the closed Bell decisions -/

theorem qb9_belt_orth_l :
    mEq (mMul (dagger B2) B2) (mScale (gOfRat qTwo) (mOne 4)) := by
  decide

theorem qb9_belt_orth_r :
    mEq (mMul B2 (dagger B2)) (mScale (gOfRat qTwo) (mOne 4)) := by
  decide

theorem qb9_triplet_sep :
    mEq (mMul (dagger B2) (mMul PiR B2)) bellTripletSep := by
  decide

theorem qb9_singlet_sep :
    mEq (mMul (dagger B2) (mMul PiV B2)) bellSingletSep := by
  decide

/-! ## B. the coin generator constants and their identifications -/

/-- The first coin generator `B2ᵀ · J₁ · B2`. -/
def jbelt1 : Mat4 := mMul (dagger B2) (mMul (QB3.Jv 0) B2)

/-- The square coin generator `B2ᵀ · J₁² · B2`. -/
def jbelt2 : Mat4 :=
  mMul (dagger B2) (mMul (mMul (QB3.Jv 0) (QB3.Jv 0)) B2)

/-- The third-direction coin generator `B2ᵀ · K₃ · B2`. -/
def kbelt1 : Mat4 := mMul (dagger B2) (mMul (QB3.Kv 2) B2)

/-- The square coin generator `B2ᵀ · K₃² · B2`. -/
def kbelt2 : Mat4 :=
  mMul (dagger B2) (mMul (mMul (QB3.Kv 2) (QB3.Kv 2)) B2)

/-- The mixed-pair flip `E₁₃ − E₃₁` of the real coin. -/
def bellFlip : Mat4 :=
  fun i j =>
    if i.val = 1 ∧ j.val = 3 then gOne
    else if i.val = 3 ∧ j.val = 1 then gNeg gOne
    else gZero

/-- The diagonal `diag(0, 2, 0, 2)` of the real coin. -/
def bellDD : Mat4 :=
  fun i j =>
    if i = j then
      if i.val = 1 ∨ i.val = 3 then gOfRat qTwo else gZero
    else gZero

/-- The mixed-pair flip `E₂₃ + E₃₂` of the complex coin. -/
def bellFlipK : Mat4 :=
  fun i j =>
    if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then gOne
    else gZero

/-- The diagonal `diag(0, 0, 2, 2)` of the complex coin. -/
def bellDDK : Mat4 :=
  fun i j =>
    if i = j then
      if i.val = 2 ∨ i.val = 3 then gOfRat qTwo else gZero
    else gZero

theorem qb9_jbelt1_id : mEq jbelt1 (mScale (gMul gI (gOfRat qTwo)) bellFlip) := by
  decide

theorem qb9_jbelt2_id : mEq jbelt2 bellDD := by
  decide

theorem qb9_kbelt1_id : mEq kbelt1 (mScale (gOfRat (qNeg qTwo)) bellFlipK) := by
  decide

theorem qb9_kbelt2_id : mEq kbelt2 bellDDK := by
  decide

/-! ## C. the two scalar identities -/

/-- The real-coin scalar: `−i S · 2 i = 2 S`. -/
theorem qb9_is_two_S (S : RatV3) :
    gEq (gMul (gNeg (gMul gI (gOfRat S))) (gMul gI (gOfRat qTwo)))
      (gOfRat (qMul qTwo S)) := by
  have h1 : gEq (gMul (gNeg (gMul gI (gOfRat S))) (gMul gI (gOfRat qTwo)))
      (gNeg (gMul (gMul gI (gOfRat S)) (gMul gI (gOfRat qTwo)))) :=
    SetoidRing.negMulL gaussRing (gMul gI (gOfRat S)) (gMul gI (gOfRat qTwo))
  have h2 : gEq (gMul (gMul gI (gOfRat S)) (gMul gI (gOfRat qTwo)))
      (gMul (gMul gI gI) (gMul (gOfRat S) (gOfRat qTwo))) :=
    SetoidRing.mid4 gaussRing gI (gOfRat S) gI (gOfRat qTwo)
  have h3 : gEq (gMul (gMul gI gI) (gMul (gOfRat S) (gOfRat qTwo)))
      (gNeg (gMul gOne (gMul (gOfRat S) (gOfRat qTwo)))) :=
    bt3_gEq_trans
      (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
      (SetoidRing.negMulL gaussRing gOne (gMul (gOfRat S) (gOfRat qTwo)))
  have h4 : gEq (gNeg (gMul gOne (gMul (gOfRat S) (gOfRat qTwo))))
      (gNeg (gMul (gOfRat S) (gOfRat qTwo))) :=
    bt3_gNeg_congr (SetoidRing.mulOneL gaussRing (gMul (gOfRat S) (gOfRat qTwo)))
  have h5 : gEq (gNeg (gNeg (gMul (gOfRat S) (gOfRat qTwo))))
      (gMul (gOfRat S) (gOfRat qTwo)) := qb2l_gNeg_gNeg _
  have h6 : gEq (gMul (gOfRat S) (gOfRat qTwo)) (gOfRat (qMul S qTwo)) :=
    qb2_gMul_gOfRat S qTwo
  have h7 : gEq (gOfRat (qMul S qTwo)) (gOfRat (qMul qTwo S)) :=
    qb2_gOfRat_congr (qMul_comm S qTwo)
  exact bt3_gEq_trans h1
    (bt3_gEq_trans (bt3_gNeg_congr (bt3_gEq_trans h2
       (bt3_gEq_trans h3
         (bt3_gEq_trans h4 (bt3_gEq_refl _)))))
     (bt3_gEq_trans h5 (bt3_gEq_trans h6 h7)))

/-- The complex-coin scalar: `−i S · (−2) = 2 S · i`. -/
theorem qb9_is_two_iS (S : RatV3) :
    gEq (gMul (gNeg (gMul gI (gOfRat S))) (gOfRat (qNeg qTwo)))
      (gMul (gOfRat (qMul qTwo S)) gI) := by
  have hrat : qEq (qMul S (qNeg qTwo)) (qNeg (qMul qTwo S)) :=
    qRing_eq (fun i => if i = 0 then S else qTwo)
      (RExpr.mul (RExpr.var 0) (RExpr.const (-2)))
      (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 0))) rfl
  have h34 : gEq (gMul (gOfRat S) (gOfRat (qNeg qTwo)))
      (gOfRat (qNeg (qMul qTwo S))) :=
    bt3_gEq_trans (qb2_gMul_gOfRat S (qNeg qTwo))
      (qb2_gOfRat_congr hrat)
  have h1 : gEq (gMul (gNeg (gMul gI (gOfRat S))) (gOfRat (qNeg qTwo)))
      (gNeg (gMul (gMul gI (gOfRat S)) (gOfRat (qNeg qTwo)))) :=
    SetoidRing.negMulL gaussRing (gMul gI (gOfRat S)) (gOfRat (qNeg qTwo))
  have h2 : gEq (gMul (gMul gI (gOfRat S)) (gOfRat (qNeg qTwo)))
      (gMul gI (gMul (gOfRat S) (gOfRat (qNeg qTwo)))) :=
    bt3_gMul_assoc_l gI (gOfRat S) (gOfRat (qNeg qTwo))
  have h5 : gEq (gNeg (gMul gI (gOfRat (qNeg (qMul qTwo S)))))
      (gNeg (gMul gI (gNeg (gOfRat (qMul qTwo S))))) :=
    bt3_gNeg_congr
      (bt3_gMul_congr (bt3_gEq_refl gI)
        (bt3_gEq_symm (gneg_ofRat (qMul qTwo S))))
  have h6 : gEq (gNeg (gMul gI (gNeg (gOfRat (qMul qTwo S)))))
      (gNeg (gNeg (gMul gI (gOfRat (qMul qTwo S))))) :=
    bt3_gNeg_congr (SetoidRing.negMulR gaussRing gI (gOfRat (qMul qTwo S)))
  have h7 : gEq (gNeg (gNeg (gMul gI (gOfRat (qMul qTwo S)))))
      (gMul gI (gOfRat (qMul qTwo S))) := qb2l_gNeg_gNeg _
  have h8 : gEq (gMul gI (gOfRat (qMul qTwo S)))
      (gMul (gOfRat (qMul qTwo S)) gI) :=
    bt3_gMul_comm_l gI (gOfRat (qMul qTwo S))
  exact bt3_gEq_trans h1
    (bt3_gEq_trans (bt3_gNeg_congr h2)
      (bt3_gEq_trans
        (bt3_gNeg_congr (bt3_gMul_congr (bt3_gEq_refl gI) h34))
        (bt3_gEq_trans h5
          (bt3_gEq_trans h6 (bt3_gEq_trans h7 h8)))))

/-! ## D. the universal coins -/

/-- The reflection environment on `(C, S)` into Gaussian shares. -/
def qenvCS (C S : RatV3) : Nat → GaussianRat :=
  fun i => if i = 0 then gOfRat C else gOfRat S

/-- The reflection environment on `(C, S, i)` into Gaussian shares. -/
def qenvCSI (C S : RatV3) : Nat → GaussianRat :=
  fun i => if i = 0 then gOfRat C else if i = 1 then gOfRat S else gI

/-- The entrywise rewrite of the real-coin combination entry. -/
theorem qb9_jrw (C S : RatV3) (D F G : GaussianRat) :
    gEq (gAdd (gAdd (gMul (gOfRat qTwo) D) (gMul (gOfRat (qMul qTwo S)) F))
          (gMul (gOfRat (qSub C qOne)) G))
      (gAdd (gAdd (gMul (gOfRat qTwo) D)
            (gMul (gMul (gOfRat qTwo) (gOfRat S)) F))
          (gMul (gSub (gOfRat C) gOne) G)) :=
  bt3_gAdd_congr
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gMul_congr (bt3_gEq_symm (qb2_gMul_gOfRat qTwo S)) (bt3_gEq_refl _)))
    (bt3_gMul_congr (qb2l_gOfRat_sub_one C) (bt3_gEq_refl _))

/-- The entrywise rewrite of the complex-coin combination entry. -/
theorem qb9_krw (C S : RatV3) (D F G : GaussianRat) :
    gEq (gAdd (gAdd (gMul (gOfRat qTwo) D)
            (gMul (gMul (gOfRat (qMul qTwo S)) gI) F))
          (gMul (gOfRat (qSub C qOne)) G))
      (gAdd (gAdd (gMul (gOfRat qTwo) D)
            (gMul (gMul (gMul (gOfRat qTwo) (gOfRat S)) gI) F))
          (gMul (gSub (gOfRat C) gOne) G)) :=
  bt3_gAdd_congr
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gMul_congr
        (bt3_gMul_congr (bt3_gEq_symm (qb2_gMul_gOfRat qTwo S)) (bt3_gEq_refl gI))
        (bt3_gEq_refl _)))
    (bt3_gMul_congr (qb2l_gOfRat_sub_one C) (bt3_gEq_refl _))

/-- A real-coin zero entry collapses to zero. -/
theorem qb9_j_zero_entry (C S : RatV3) :
    gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero)
            (gMul (gOfRat (qMul qTwo S)) gZero))
          (gMul (gOfRat (qSub C qOne)) gZero)) gZero := by
  have h1 : gEq (gMul (gOfRat qTwo) gZero) gZero := bt3_gMul_zero_r _
  have h2 : gEq (gMul (gOfRat (qMul qTwo S)) gZero) gZero := bt3_gMul_zero_r _
  have h3 : gEq (gMul (gOfRat (qSub C qOne)) gZero) gZero := bt3_gMul_zero_r _
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_congr h1 h2) h3)
    (bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_zero_r gZero) (bt3_gEq_refl gZero))
      (bt3_gAdd_zero_r gZero))

/-- A complex-coin zero entry collapses to zero. -/
theorem qb9_k_zero_entry (C S : RatV3) :
    gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero)
            (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero))
          (gMul (gOfRat (qSub C qOne)) gZero)) gZero := by
  have h1 : gEq (gMul (gOfRat qTwo) gZero) gZero := bt3_gMul_zero_r _
  have h2 : gEq (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero) gZero :=
    bt3_gMul_zero_r _
  have h3 : gEq (gMul (gOfRat (qSub C qOne)) gZero) gZero := bt3_gMul_zero_r _
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_congr h1 h2) h3)
    (bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_zero_r gZero) (bt3_gEq_refl gZero))
      (bt3_gAdd_zero_r gZero))

/-- The real-coin combination collapses onto the literal rows, entrywise
over the exact shares, off the circle as well as on it. -/
theorem qb9_jcoins_rows (C S : RatV3) :
    mEq (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gOfRat (qMul qTwo S)) bellFlip))
        (mScale (gOfRat (qSub C qOne)) bellDD))
      (bellJCoins C S) := by
  refine qb2l_fin4 (P := fun x => ∀ j, gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gOfRat (qMul qTwo S)) bellFlip))
        (mScale (gOfRat (qSub C qOne)) bellDD)) x j) (bellJCoins C S x j)) ?_ ?_ ?_ ?_
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gOfRat (qMul qTwo S)) bellFlip))
        (mScale (gOfRat (qSub C qOne)) bellDD)) ⟨0, by decide⟩ y) (bellJCoins C S ⟨0, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gOfRat (qMul qTwo S)) (gZero))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gOfRat qTwo)
      exact bt3_gEq_trans (qb9_jrw C S (gOne) (gZero) (gZero))
        (gRing_eq (qenvCS C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.const 2) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gOfRat (qMul qTwo S)) bellFlip))
        (mScale (gOfRat (qSub C qOne)) bellDD)) ⟨1, by decide⟩ y) (bellJCoins C S ⟨1, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gOfRat (qMul qTwo S)) (gZero))) (gMul (gOfRat (qSub C qOne)) (gOfRat qTwo))) (gMul (gOfRat qTwo) (gOfRat C))
      exact bt3_gEq_trans (qb9_jrw C S (gOne) (gZero) (gOfRat qTwo))
        (gRing_eq (qenvCS C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2) (RExpr.var 0)) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gZero)) (gMul (gOfRat (qMul qTwo S)) (gOne))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gMul (gOfRat qTwo) (gOfRat S))
      exact bt3_gEq_trans (qb9_jrw C S (gZero) (gOne) (gZero))
        (gRing_eq (qenvCS C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.mul (RExpr.const 2) (RExpr.var 1)) rfl)
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gOfRat (qMul qTwo S)) bellFlip))
        (mScale (gOfRat (qSub C qOne)) bellDD)) ⟨2, by decide⟩ y) (bellJCoins C S ⟨2, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gOfRat (qMul qTwo S)) (gZero))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gOfRat qTwo)
      exact bt3_gEq_trans (qb9_jrw C S (gOne) (gZero) (gZero))
        (gRing_eq (qenvCS C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.const 2) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gOfRat (qMul qTwo S)) bellFlip))
        (mScale (gOfRat (qSub C qOne)) bellDD)) ⟨3, by decide⟩ y) (bellJCoins C S ⟨3, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gZero)) (gMul (gOfRat (qMul qTwo S)) (gNeg gOne))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gNeg (gMul (gOfRat qTwo) (gOfRat S)))
      exact bt3_gEq_trans (qb9_jrw C S (gZero) (gNeg gOne) (gZero))
        (gRing_eq (qenvCS C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.neg (RExpr.const 1)))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gOfRat (qMul qTwo S)) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_j_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gOfRat (qMul qTwo S)) (gZero))) (gMul (gOfRat (qSub C qOne)) (gOfRat qTwo))) (gMul (gOfRat qTwo) (gOfRat C))
      exact bt3_gEq_trans (qb9_jrw C S (gOne) (gZero) (gOfRat qTwo))
        (gRing_eq (qenvCS C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2) (RExpr.var 0)) rfl)

theorem qb9_kcoins_rows (C S : RatV3) :
    mEq (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
        (mScale (gOfRat (qSub C qOne)) bellDDK))
      (bellKCoins C S) := by
  refine qb2l_fin4 (P := fun x => ∀ j, gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
        (mScale (gOfRat (qSub C qOne)) bellDDK)) x j) (bellKCoins C S x j)) ?_ ?_ ?_ ?_
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
        (mScale (gOfRat (qSub C qOne)) bellDDK)) ⟨0, by decide⟩ y) (bellKCoins C S ⟨0, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gMul (gOfRat (qMul qTwo S)) gI) (gZero))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gOfRat qTwo)
      exact bt3_gEq_trans (qb9_krw C S (gOne) (gZero) (gZero))
        (gRing_eq (qenvCSI C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 2)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.const 2) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
        (mScale (gOfRat (qSub C qOne)) bellDDK)) ⟨1, by decide⟩ y) (bellKCoins C S ⟨1, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gMul (gOfRat (qMul qTwo S)) gI) (gZero))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gOfRat qTwo)
      exact bt3_gEq_trans (qb9_krw C S (gOne) (gZero) (gZero))
        (gRing_eq (qenvCSI C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 2)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.const 2) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
        (mScale (gOfRat (qSub C qOne)) bellDDK)) ⟨2, by decide⟩ y) (bellKCoins C S ⟨2, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gMul (gOfRat (qMul qTwo S)) gI) (gZero))) (gMul (gOfRat (qSub C qOne)) (gOfRat qTwo))) (gMul (gOfRat qTwo) (gOfRat C))
      exact bt3_gEq_trans (qb9_krw C S (gOne) (gZero) (gOfRat qTwo))
        (gRing_eq (qenvCSI C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 2)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2) (RExpr.var 0)) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gZero)) (gMul (gMul (gOfRat (qMul qTwo S)) gI) (gOne))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gMul (gOfRat qTwo) (gMul gI (gOfRat S)))
      exact bt3_gEq_trans (qb9_krw C S (gZero) (gOne) (gZero))
        (gRing_eq (qenvCSI C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 2)) (RExpr.const 1))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 1))) rfl)
  · intro j
    refine qb2l_fin4 (P := fun y => gEq ((mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
        (mScale (gOfRat (qSub C qOne)) bellDDK)) ⟨3, by decide⟩ y) (bellKCoins C S ⟨3, by decide⟩ y)) ?_ ?_ ?_ ?_ j
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) gZero) (gMul (gMul (gOfRat (qMul qTwo S)) gI) gZero)) (gMul (gOfRat (qSub C qOne)) gZero)) gZero
      exact qb9_k_zero_entry C S
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gZero)) (gMul (gMul (gOfRat (qMul qTwo S)) gI) (gOne))) (gMul (gOfRat (qSub C qOne)) (gZero))) (gMul (gOfRat qTwo) (gMul gI (gOfRat S)))
      exact bt3_gEq_trans (qb9_krw C S (gZero) (gOne) (gZero))
        (gRing_eq (qenvCSI C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 2)) (RExpr.const 1))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 0)))
          (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 1))) rfl)
    · change gEq (gAdd (gAdd (gMul (gOfRat qTwo) (gOne)) (gMul (gMul (gOfRat (qMul qTwo S)) gI) (gZero))) (gMul (gOfRat (qSub C qOne)) (gOfRat qTwo))) (gMul (gOfRat qTwo) (gOfRat C))
      exact bt3_gEq_trans (qb9_krw C S (gOne) (gZero) (gOfRat qTwo))
        (gRing_eq (qenvCSI C S)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.const 1)) (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 2)) (RExpr.const 0))) (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2) (RExpr.var 0)) rfl)


theorem qb9_jcoins_decomp (C S : RatV3) :
    mEq (mMul (dagger B2) (mMul (QB8.U_J1 C S) B2))
      (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                (mScale (gNeg (gMul gI (gOfRat S))) jbelt1))
          (mScale (gOfRat (qSub C qOne)) jbelt2)) := by
  have hinner : mEq (mMul (QB8.U_J1 C S) B2)
      (mAdd B2
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Jv 0) B2))
              (mScale (gOfRat (qSub C qOne))
                (mMul (mMul (QB3.Jv 0) (QB3.Jv 0)) B2)))) := by
    unfold QB8.U_J1
    refine qb2l_mEq_trans
      (qb2l_mMul_add_l (mOne 4)
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (QB3.Jv 0))
              (mScale (gOfRat (qSub C qOne)) (mMul (QB3.Jv 0) (QB3.Jv 0)))) B2) ?_
    refine qb2l_mEq_trans
      (qb2l_mAdd_congr (qb2l_mMul_mOne_l B2)
        (qb2l_mMul_add_l (mScale (gNeg (gMul gI (gOfRat S))) (QB3.Jv 0))
                         (mScale (gOfRat (qSub C qOne)) (mMul (QB3.Jv 0) (QB3.Jv 0)))
                         B2)) ?_
    exact qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mAdd_congr
        (qb2l_mMul_scale_l (gNeg (gMul gI (gOfRat S))) (QB3.Jv 0) B2)
        (qb2l_mMul_scale_l (gOfRat (qSub C qOne)) (mMul (QB3.Jv 0) (QB3.Jv 0)) B2))
  have houter : mEq (mMul (dagger B2) (mAdd B2
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Jv 0) B2))
              (mScale (gOfRat (qSub C qOne))
                (mMul (mMul (QB3.Jv 0) (QB3.Jv 0)) B2)))))
      (mAdd (mScale (gOfRat qTwo) (mOne 4))
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) jbelt1)
              (mScale (gOfRat (qSub C qOne)) jbelt2))) := by
    refine qb2l_mEq_trans
      (qb2l_mMul_add_r (dagger B2) B2
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Jv 0) B2))
              (mScale (gOfRat (qSub C qOne))
                (mMul (mMul (QB3.Jv 0) (QB3.Jv 0)) B2)))) ?_
    refine qb2l_mEq_trans
      (qb2l_mAdd_congr qb9_belt_orth_l
        (qb2l_mMul_add_r (dagger B2)
          (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Jv 0) B2))
          (mScale (gOfRat (qSub C qOne))
            (mMul (mMul (QB3.Jv 0) (QB3.Jv 0)) B2)))) ?_
    exact qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mAdd_congr
        (qb2l_mMul_scale_r (gNeg (gMul gI (gOfRat S))) (dagger B2)
          (mMul (QB3.Jv 0) B2))
        (qb2l_mMul_scale_r (gOfRat (qSub C qOne)) (dagger B2)
          (mMul (mMul (QB3.Jv 0) (QB3.Jv 0)) B2)))
  exact qb2l_mEq_trans (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl (dagger B2)) hinner) houter) (qb2l_mEq_symm (qb2l_mAdd_assoc _ _ _))

theorem qb9_kcoins_decomp (C S : RatV3) :
    mEq (mMul (dagger B2) (mMul (QB8.U_K3 C S) B2))
      (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                (mScale (gNeg (gMul gI (gOfRat S))) kbelt1))
          (mScale (gOfRat (qSub C qOne)) kbelt2)) := by
  have hinner : mEq (mMul (QB8.U_K3 C S) B2)
      (mAdd B2
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Kv 2) B2))
              (mScale (gOfRat (qSub C qOne))
                (mMul (mMul (QB3.Kv 2) (QB3.Kv 2)) B2)))) := by
    unfold QB8.U_K3
    refine qb2l_mEq_trans
      (qb2l_mMul_add_l (mOne 4)
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (QB3.Kv 2))
              (mScale (gOfRat (qSub C qOne)) (mMul (QB3.Kv 2) (QB3.Kv 2)))) B2) ?_
    refine qb2l_mEq_trans
      (qb2l_mAdd_congr (qb2l_mMul_mOne_l B2)
        (qb2l_mMul_add_l (mScale (gNeg (gMul gI (gOfRat S))) (QB3.Kv 2))
                         (mScale (gOfRat (qSub C qOne)) (mMul (QB3.Kv 2) (QB3.Kv 2)))
                         B2)) ?_
    exact qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mAdd_congr
        (qb2l_mMul_scale_l (gNeg (gMul gI (gOfRat S))) (QB3.Kv 2) B2)
        (qb2l_mMul_scale_l (gOfRat (qSub C qOne)) (mMul (QB3.Kv 2) (QB3.Kv 2)) B2))
  have houter : mEq (mMul (dagger B2) (mAdd B2
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Kv 2) B2))
              (mScale (gOfRat (qSub C qOne))
                (mMul (mMul (QB3.Kv 2) (QB3.Kv 2)) B2)))))
      (mAdd (mScale (gOfRat qTwo) (mOne 4))
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) kbelt1)
              (mScale (gOfRat (qSub C qOne)) kbelt2))) := by
    refine qb2l_mEq_trans
      (qb2l_mMul_add_r (dagger B2) B2
        (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Kv 2) B2))
              (mScale (gOfRat (qSub C qOne))
                (mMul (mMul (QB3.Kv 2) (QB3.Kv 2)) B2)))) ?_
    refine qb2l_mEq_trans
      (qb2l_mAdd_congr qb9_belt_orth_l
        (qb2l_mMul_add_r (dagger B2)
          (mScale (gNeg (gMul gI (gOfRat S))) (mMul (QB3.Kv 2) B2))
          (mScale (gOfRat (qSub C qOne))
            (mMul (mMul (QB3.Kv 2) (QB3.Kv 2)) B2)))) ?_
    exact qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mAdd_congr
        (qb2l_mMul_scale_r (gNeg (gMul gI (gOfRat S))) (dagger B2)
          (mMul (QB3.Kv 2) B2))
        (qb2l_mMul_scale_r (gOfRat (qSub C qOne)) (dagger B2)
          (mMul (mMul (QB3.Kv 2) (QB3.Kv 2)) B2)))
  exact qb2l_mEq_trans (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl (dagger B2)) hinner) houter) (qb2l_mEq_symm (qb2l_mAdd_assoc _ _ _))

/-! ## F. the coin recombining and universality -/

theorem qb9_jcoins_recomb (C S : RatV3) :
    mEq (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gNeg (gMul gI (gOfRat S)))
                (mScale (gMul gI (gOfRat qTwo)) bellFlip)))
        (mScale (gOfRat (qSub C qOne)) bellDD))
      (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                (mScale (gOfRat (qMul qTwo S)) bellFlip))
          (mScale (gOfRat (qSub C qOne)) bellDD)) := by
  have hAssoc : mEq (mScale (gNeg (gMul gI (gOfRat S)))
        (mScale (gMul gI (gOfRat qTwo)) bellFlip))
      (mScale (gMul (gNeg (gMul gI (gOfRat S))) (gMul gI (gOfRat qTwo)))
        bellFlip) :=
    qb2l_mEq_symm (qb2l_mScale_assoc _ _ bellFlip)
  have hComb : mEq (mScale (gMul (gNeg (gMul gI (gOfRat S))) (gMul gI (gOfRat qTwo)))
        bellFlip)
      (mScale (gOfRat (qMul qTwo S)) bellFlip) :=
    qb2l_mScale_congr (qb9_is_two_S S) (qb2l_mEq_refl bellFlip)
  exact qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mEq_trans hAssoc hComb))
    (qb2l_mEq_refl _)

theorem qb9_kcoins_recomb (C S : RatV3) :
    mEq (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
              (mScale (gNeg (gMul gI (gOfRat S)))
                (mScale (gOfRat (qNeg qTwo)) bellFlipK)))
        (mScale (gOfRat (qSub C qOne)) bellDDK))
      (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK))
          (mScale (gOfRat (qSub C qOne)) bellDDK)) := by
  have hAssoc : mEq (mScale (gNeg (gMul gI (gOfRat S)))
        (mScale (gOfRat (qNeg qTwo)) bellFlipK))
      (mScale (gMul (gNeg (gMul gI (gOfRat S))) (gOfRat (qNeg qTwo)))
        bellFlipK) :=
    qb2l_mEq_symm (qb2l_mScale_assoc _ _ bellFlipK)
  have hComb : mEq (mScale (gMul (gNeg (gMul gI (gOfRat S))) (gOfRat (qNeg qTwo)))
        bellFlipK)
      (mScale (gMul (gOfRat (qMul qTwo S)) gI) bellFlipK) :=
    qb2l_mScale_congr (qb9_is_two_iS S) (qb2l_mEq_refl bellFlipK)
  exact qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mEq_trans hAssoc hComb))
    (qb2l_mEq_refl _)

theorem qb9_jcoins_universal (C S : RatV3) :
    mEq (mMul (dagger B2) (mMul (QB8.U_J1 C S) B2)) (bellJCoins C S) := by
  have hdec := qb9_jcoins_decomp C S
  have hid : mEq (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                    (mScale (gNeg (gMul gI (gOfRat S))) jbelt1))
              (mScale (gOfRat (qSub C qOne)) jbelt2))
      (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                (mScale (gNeg (gMul gI (gOfRat S)))
                  (mScale (gMul gI (gOfRat qTwo)) bellFlip)))
          (mScale (gOfRat (qSub C qOne)) bellDD)) :=
    qb2l_mAdd_congr
      (qb2l_mAdd_congr (qb2l_mEq_refl _)
        (qb2l_mScale_congr (bt3_gEq_refl _) qb9_jbelt1_id))
      (qb2l_mScale_congr (bt3_gEq_refl _) qb9_jbelt2_id)
  have hrec := qb9_jcoins_recomb C S
  have hrows := qb9_jcoins_rows C S
  exact qb2l_mEq_trans hdec (qb2l_mEq_trans hid (qb2l_mEq_trans hrec hrows))

theorem qb9_kcoins_universal (C S : RatV3) :
    mEq (mMul (dagger B2) (mMul (QB8.U_K3 C S) B2)) (bellKCoins C S) := by
  have hdec := qb9_kcoins_decomp C S
  have hid : mEq (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                    (mScale (gNeg (gMul gI (gOfRat S))) kbelt1))
              (mScale (gOfRat (qSub C qOne)) kbelt2))
      (mAdd (mAdd (mScale (gOfRat qTwo) (mOne 4))
                (mScale (gNeg (gMul gI (gOfRat S)))
                  (mScale (gOfRat (qNeg qTwo)) bellFlipK)))
          (mScale (gOfRat (qSub C qOne)) bellDDK)) :=
    qb2l_mAdd_congr
      (qb2l_mAdd_congr (qb2l_mEq_refl _)
        (qb2l_mScale_congr (bt3_gEq_refl _) qb9_kbelt1_id))
      (qb2l_mScale_congr (bt3_gEq_refl _) qb9_kbelt2_id)
  have hrec := qb9_kcoins_recomb C S
  have hrows := qb9_kcoins_rows C S
  exact qb2l_mEq_trans hdec (qb2l_mEq_trans hid (qb2l_mEq_trans hrec hrows))

/-! ## G. the Kerr velocity flow -/

/-- The reflection environment on `(N, s)`. -/
def qenvNs (N s : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then N else s

/-- The reflection environment on `(dtP, dtM, N, s, dL)`. -/
def qenvKerr (N s dtP dtM dL : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then dtP else if i = 1 then dtM else if i = 2 then N
    else if i = 3 then s else dL

theorem qb9_kerr_basic (N s : RatV3) :
    qEq (qAdd (vP N s) (vM N s)) (qMul (qOfInt 2) s) ∧
    qEq (qSub (vP N s) (vM N s)) (qMul (qOfInt 2) N) ∧
    qEq (qMul (vP N s) (vM N s)) (qSub (qMul s s) (qMul N N)) := by
  have h1 : qEq (qAdd (vP N s) (vM N s)) (qMul (qOfInt 2) s) := by
    unfold vP vM
    exact qRing_eq (qenvNs N s)
      (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 0))
        (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
      (RExpr.mul (RExpr.const 2) (RExpr.var 1)) rfl
  have h2 : qEq (qSub (vP N s) (vM N s)) (qMul (qOfInt 2) N) := by
    unfold vP vM
    exact qRing_eq (qenvNs N s)
      (RExpr.sub (RExpr.add (RExpr.var 1) (RExpr.var 0))
        (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
      (RExpr.mul (RExpr.const 2) (RExpr.var 0)) rfl
  have h3 : qEq (qMul (vP N s) (vM N s)) (qSub (qMul s s) (qMul N N)) := by
    unfold vP vM
    exact qRing_eq (qenvNs N s)
      (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 0))
        (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
      (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1))
        (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
      rfl
  exact ⟨h1, h2, h3⟩

theorem qb9_kerr_lapse (N s Om2 eps : RatV3)
    (h : qEq (qMul N N) (qAdd Om2 (qMul s s))) :
    qEq (qMul (vP N s) (vM N s)) (qNeg Om2) := by
  have h1 : qEq (qMul (vP N s) (vM N s)) (qSub (qMul s s) (qMul N N)) :=
    (qb9_kerr_basic N s).2.2
  have h2 : qEq (qSub (qMul s s) (qMul N N))
      (qSub (qMul s s) (qAdd Om2 (qMul s s))) :=
    qEq_congr_sub (qEq_refl _) h
  have h3 : qEq (qSub (qMul s s) (qAdd Om2 (qMul s s))) (qNeg Om2) :=
    qRing_eq (fun i => if i = 0 then Om2 else s)
      (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1))
        (RExpr.add (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
      (RExpr.neg (RExpr.var 0)) rfl
  exact qEq_trans h1 (qEq_trans h2 h3)

theorem qb9_kerr_defect (N s Om2 eps : RatV3)
    (hN : qEq (qMul N N) (qAdd Om2 (qMul s s)))
    (hOm : qEq Om2 (qSub qOne (qMul (qOfInt 4) eps))) :
    qEq (qMul (vP N s) (vM N s)) (qSub (qMul (qOfInt 4) eps) qOne) := by
  have h1 : qEq (qMul (vP N s) (vM N s)) (qNeg Om2) :=
    qb9_kerr_lapse N s Om2 eps hN
  have h2 : qEq (qNeg Om2)
      (qNeg (qSub qOne (qMul (qOfInt 4) eps))) :=
    qEq_congr_neg hOm
  have h3 : qEq (qNeg (qSub qOne (qMul (qOfInt 4) eps)))
      (qSub (qMul (qOfInt 4) eps) qOne) :=
    qRing_eq (fun _ => eps)
      (RExpr.neg (RExpr.sub (RExpr.const 1)
        (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 1))
      rfl
  exact qEq_trans h1 (qEq_trans h2 h3)

theorem qb9_kerr_neg_prod (N s : RatV3) :
    qEq (qNeg (qMul (vP N s) (vM N s))) (qMul (qSub N s) (qAdd N s)) := by
  unfold vP vM
  exact qRing_eq (qenvNs N s)
    (RExpr.neg (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 0))
      (RExpr.sub (RExpr.var 1) (RExpr.var 0))))
    (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
      (RExpr.add (RExpr.var 0) (RExpr.var 1)))
    rfl

theorem qb9_kerr_radar (N s dtP dtM dL : RatV3)
    (hP : qEq (qMul dtP (qSub N s)) dL)
    (hM : qEq (qMul dtM (qAdd N s)) dL) :
    qEq (qMul dtP (qNeg (vM N s))) dL ∧
    qEq (qMul dtM (vP N s)) dL ∧
    qEq (qMul (qAdd dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
      (qMul (qOfInt 2) (qMul N dL)) ∧
    qEq (qMul (qSub dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
      (qMul (qOfInt 2) (qMul s dL)) := by
  have hnegM : qEq (qNeg (vM N s)) (qSub N s) := by
    unfold vM
    exact qRing_eq (qenvNs N s)
      (RExpr.neg (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
      (RExpr.sub (RExpr.var 0) (RExpr.var 1)) rfl
  have hleg1 : qEq (qMul dtP (qNeg (vM N s))) dL :=
    qEq_trans (qEq_congr_mul (qEq_refl dtP) hnegM) hP
  have hnegP : qEq (vP N s) (qAdd N s) := by
    unfold vP
    exact qRing_eq (qenvNs N s)
      (RExpr.add (RExpr.var 1) (RExpr.var 0))
      (RExpr.add (RExpr.var 0) (RExpr.var 1)) rfl
  have hleg2 : qEq (qMul dtM (vP N s)) dL :=
    qEq_trans (qEq_congr_mul (qEq_refl dtM) hnegP) hM
  have hsum1 : qEq (qMul (qAdd dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
      (qMul (qAdd dtP dtM) (qMul (qSub N s) (qAdd N s))) :=
    qEq_congr_mul (qEq_refl _) (qb9_kerr_neg_prod N s)
  have hsum2 : qEq (qMul (qAdd dtP dtM) (qMul (qSub N s) (qAdd N s)))
      (qAdd (qMul (qMul dtP (qSub N s)) (qAdd N s))
        (qMul (qSub N s) (qMul dtM (qAdd N s)))) :=
    qRing_eq (qenvKerr N s dtP dtM dL)
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3))
          (RExpr.add (RExpr.var 2) (RExpr.var 3))))
      (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3))
          (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 2) (RExpr.var 3)))))
      rfl
  have hsum3 : qEq (qAdd (qMul (qMul dtP (qSub N s)) (qAdd N s))
        (qMul (qSub N s) (qMul dtM (qAdd N s))))
      (qAdd (qMul dL (qAdd N s)) (qMul (qSub N s) dL)) :=
    qEq_congr_add
      (qEq_congr_mul hP (qEq_refl _))
      (qEq_congr_mul (qEq_refl _) hM)
  have hsum4 : qEq (qAdd (qMul dL (qAdd N s)) (qMul (qSub N s) dL))
      (qMul (qOfInt 2) (qMul N dL)) :=
    qRing_eq (qenvKerr N s dtP dtM dL)
      (RExpr.add (RExpr.mul (RExpr.var 4) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3)) (RExpr.var 4)))
      (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 4)))
      rfl
  have hsum : qEq (qMul (qAdd dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
      (qMul (qOfInt 2) (qMul N dL)) :=
    qEq_trans hsum1 (qEq_trans hsum2 (qEq_trans hsum3 hsum4))
  have hdiff1 : qEq (qMul (qSub dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
      (qMul (qSub dtP dtM) (qMul (qSub N s) (qAdd N s))) :=
    qEq_congr_mul (qEq_refl _) (qb9_kerr_neg_prod N s)
  have hdiff2 : qEq (qMul (qSub dtP dtM) (qMul (qSub N s) (qAdd N s)))
      (qAdd (qMul (qMul dtP (qSub N s)) (qAdd N s))
        (qNeg (qMul (qSub N s) (qMul dtM (qAdd N s))))) :=
    qRing_eq (qenvKerr N s dtP dtM dL)
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3))
          (RExpr.add (RExpr.var 2) (RExpr.var 3))))
      (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.neg (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3))
          (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 2) (RExpr.var 3))))))
      rfl
  have hdiff3 : qEq (qAdd (qMul (qMul dtP (qSub N s)) (qAdd N s))
        (qNeg (qMul (qSub N s) (qMul dtM (qAdd N s)))))
      (qAdd (qMul dL (qAdd N s)) (qNeg (qMul (qSub N s) dL))) :=
    qEq_congr_add
      (qEq_congr_mul hP (qEq_refl _))
      (qEq_congr_neg (qEq_congr_mul (qEq_refl _) hM))
  have hdiff4 : qEq (qAdd (qMul dL (qAdd N s)) (qNeg (qMul (qSub N s) dL)))
      (qMul (qOfInt 2) (qMul s dL)) :=
    qRing_eq (qenvKerr N s dtP dtM dL)
      (RExpr.add (RExpr.mul (RExpr.var 4) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.neg (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3)) (RExpr.var 4))))
      (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 3) (RExpr.var 4)))
      rfl
  have hdiff : qEq (qMul (qSub dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
      (qMul (qOfInt 2) (qMul s dL)) :=
    qEq_trans hdiff1 (qEq_trans hdiff2 (qEq_trans hdiff3 hdiff4))
  exact ⟨hleg1, hleg2, hsum, hdiff⟩

theorem qb9_witness_exterior :
    (qEq (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
        (⟨8, 5, by decide⟩ : RatV3) ∧
     qEq (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
        (⟨-2, 5, by decide⟩ : RatV3) ∧
     qEq (qMul (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
          (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3)))
        (⟨-16, 25, by decide⟩ : RatV3) ∧
     qLt qZero (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3)) ∧
     qLt (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3)) qZero ∧
     qLt (qMul (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
          (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))) qZero ∧
     qEq (qSub (qMul (qOfInt 1) (qOfInt 1))
          (qMul (⟨3, 5, by decide⟩ : RatV3) (⟨3, 5, by decide⟩ : RatV3)))
        (qSub qOne (qMul (qOfInt 4) (⟨9, 100, by decide⟩ : RatV3)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem qb9_witness_ergosphere :
    (qEq (vP (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)) qOne ∧
     qEq (vM (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)) qZero ∧
     qEq (qMul (vP (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3))
          (vM (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3))) qZero ∧
     qEq (qSub (qMul (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3))
          (qMul (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)))
        (qSub qOne (qMul (qOfInt 4) (⟨1, 4, by decide⟩ : RatV3)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem qb9_witness_ergoregion :
    (qEq (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
        (⟨7, 5, by decide⟩ : RatV3) ∧
     qEq (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
        (⟨1, 5, by decide⟩ : RatV3) ∧
     qEq (qMul (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
          (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)))
        (⟨7, 25, by decide⟩ : RatV3) ∧
     qLt qZero (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)) ∧
     qLt qZero (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)) ∧
     qLt qZero (qMul (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
          (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))) ∧
     qEq (qSub (qMul (⟨3, 5, by decide⟩ : RatV3) (⟨3, 5, by decide⟩ : RatV3))
          (qMul (⟨4, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)))
        (qSub qOne (qMul (qOfInt 4) (⟨8, 25, by decide⟩ : RatV3)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem qb9_witness_horizon :
    (qEq (vP qZero (⟨1, 2, by decide⟩ : RatV3))
        (⟨1, 2, by decide⟩ : RatV3) ∧
     qEq (vM qZero (⟨1, 2, by decide⟩ : RatV3))
        (⟨1, 2, by decide⟩ : RatV3) ∧
     qEq (qMul (vP qZero (⟨1, 2, by decide⟩ : RatV3))
          (vM qZero (⟨1, 2, by decide⟩ : RatV3)))
        (⟨1, 4, by decide⟩ : RatV3) ∧
     qLt qZero (vP qZero (⟨1, 2, by decide⟩ : RatV3)) ∧
     qLt qZero (vM qZero (⟨1, 2, by decide⟩ : RatV3)) ∧
     qLt qZero (qMul (vP qZero (⟨1, 2, by decide⟩ : RatV3))
          (vM qZero (⟨1, 2, by decide⟩ : RatV3))) ∧
     qEq (qSub (qMul qZero qZero)
          (qMul (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)))
        (qSub qOne (qMul (qOfInt 4) (⟨5, 16, by decide⟩ : RatV3)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## H. the compact-star boundaries -/

theorem qb9_star_arithmetic :
    (qEq (qSub (⟨1, 4, by decide⟩ : RatV3) (⟨3, 28, by decide⟩ : RatV3))
        (⟨1, 7, by decide⟩ : RatV3) ∧
     qEq (qMul (qOfInt 4) (⟨1, 7, by decide⟩ : RatV3))
        (⟨4, 7, by decide⟩ : RatV3) ∧
     qLt (⟨4, 7, by decide⟩ : RatV3) (⟨8, 9, by decide⟩ : RatV3) ∧
     qEq (qSub (⟨1, 4, by decide⟩ : RatV3) (⟨2, 9, by decide⟩ : RatV3))
        (⟨1, 36, by decide⟩ : RatV3) ∧
     qEq (qSub qOne (qMul (qOfInt 4) (⟨1, 36, by decide⟩ : RatV3)))
        (⟨8, 9, by decide⟩ : RatV3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem qb9_star_xhi :
    (qEq (xHi deltaE) (⟨109, 360, by decide⟩ : RatV3) ∧
     qEq (xHi deltaNu) (⟨2, 5, by decide⟩ : RatV3) ∧
     qEq (xHi deltaD) (⟨149, 360, by decide⟩ : RatV3) ∧
     qEq (xHi deltaU) (⟨487, 1080, by decide⟩ : RatV3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem qb9_star_guards :
    (qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaE)) ∧
     qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaNu)) ∧
     qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaD)) ∧
     qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaU)) ∧
     qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (⟨47, 100, by decide⟩ : RatV3))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-! ## I. the three theorems -/

theorem QB9_bell_basis_desublimation_coins :
    QB9_bell_basis_desublimation_coins_stmt := by
  unfold QB9_bell_basis_desublimation_coins_stmt
  have horl := qb9_belt_orth_l
  have horr := qb9_belt_orth_r
  have htri := qb9_triplet_sep
  have hsin := qb9_singlet_sep
  have hJ := fun C S => qb9_jcoins_universal C S
  have hK := fun C S => qb9_kcoins_universal C S
  exact ⟨horl, horr, htri, hsin, hJ, hK⟩

theorem QB9_kerr_ergoregion_velocity_flow :
    QB9_kerr_ergoregion_velocity_flow_stmt := by
  unfold QB9_kerr_ergoregion_velocity_flow_stmt
  have hbas := fun N s => qb9_kerr_basic N s
  have hlapse := fun N s Om2 eps h => qb9_kerr_lapse N s Om2 eps h
  have hdefect := fun N s Om2 eps h1 h2 => qb9_kerr_defect N s Om2 eps h1 h2
  have hrada := fun N s dtP dtM dL hP hM => qb9_kerr_radar N s dtP dtM dL hP hM
  exact ⟨hbas, hlapse, hdefect, hrada, qb9_witness_exterior,
    qb9_witness_ergosphere, qb9_witness_ergoregion, qb9_witness_horizon⟩

theorem QB9_compact_star_two_boundaries :
    QB9_compact_star_two_boundaries_stmt := by
  unfold QB9_compact_star_two_boundaries_stmt
  have hbound := qb9_star_arithmetic
  have hxhi := qb9_star_xhi
  have hguard := qb9_star_guards
  exact ⟨hbound, hxhi, hguard⟩

end QB9

end Qubiticks