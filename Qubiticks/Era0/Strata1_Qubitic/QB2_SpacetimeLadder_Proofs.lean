import Qubiticks.Era0.Strata1_Qubitic.QB2_SpacetimeLadder_Spec
import Qubiticks.Core.RingKit

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

/-!
Era 0 - Strata 1 (Qubitic) - T.QB.2 - SPACETIME LADDER (PROOFS).

Green subset of the track-A module pair.  Every theorem below is proved from the
share laws of BT.1b and BT.3b only, inside the footprint {propext, Quot.sound}.
-/

namespace Qubiticks
namespace QB2Ladder

open Qubiticks
open Qubiticks.RingKit
open Qubiticks.QB1
open Qubiticks.QB0

/-! ### index case splitters (core only: no fin_cases / interval_cases available) -/

theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro i
  match i with
  | ⟨0, hp⟩ => exact h0
  | ⟨1, hp⟩ => exact h1
  | ⟨2, hp⟩ => exact h2

theorem fin11_cases {P : Fin 11 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) (h8 : P ⟨8, by decide⟩)
    (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) :
    ∀ i : Fin 11, P i := by
  intro i
  match i with
  | ⟨0, hp⟩ => exact h0
  | ⟨1, hp⟩ => exact h1
  | ⟨2, hp⟩ => exact h2
  | ⟨3, hp⟩ => exact h3
  | ⟨4, hp⟩ => exact h4
  | ⟨5, hp⟩ => exact h5
  | ⟨6, hp⟩ => exact h6
  | ⟨7, hp⟩ => exact h7
  | ⟨8, hp⟩ => exact h8
  | ⟨9, hp⟩ => exact h9
  | ⟨10, hp⟩ => exact h10

theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ i : Fin 2, P i := by
  intro i
  match i with
  | ⟨0, hp⟩ => exact h0
  | ⟨1, hp⟩ => exact h1

theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i := by
  intro i
  match i with
  | ⟨0, hp⟩ => exact h0
  | ⟨1, hp⟩ => exact h1
  | ⟨2, hp⟩ => exact h2
  | ⟨3, hp⟩ => exact h3

/-! ### helpful constructive share shuffles -/

theorem qMul_zeroL (X : RatV3) : qEq (qMul qZero X) qZero :=
  qEq_trans (qMul_comm qZero X) (qMul_zero X)

theorem qMul_oneL (X : RatV3) : qEq (qMul qOne X) X :=
  qEq_trans (qMul_comm qOne X) (qMul_one X)

theorem qAdd_zeroL (X : RatV3) : qEq (qAdd qZero X) X :=
  qEq_trans (qAdd_comm qZero X) (qAdd_zero X)

theorem qMul_pq_sum_left (p q X : RatV3) (h : qEq (qAdd p q) qOne) :
    qEq (qAdd (qMul X p) (qMul X q)) X := by
  have hd : qEq (qAdd (qMul X p) (qMul X q)) (qMul X (qAdd p q)) :=
    qEq_symm (qMul_distrib X p q)
  exact qEq_trans hd (qEq_trans (qEq_congr_mul (qEq_refl X) h) (qMul_one X))

/-! ## 1. the reversal involution -/

theorem QB2L_OmegaT_invol : QB2L_OmegaT_invol_stmt := by
  show ∀ i : Fin 11, OmegaT (OmegaT i) = i
  decide

theorem QB2L_OmegaT_nontriv : QB2L_OmegaT_nontriv_stmt := by
  show OmegaT ≠ id
  intro h
  have h1 : OmegaT (⟨1, by decide⟩ : Fin 11) = id (⟨1, by decide⟩ : Fin 11) := by rw [h]
  have h2 : (⟨2, by decide⟩ : Fin 11) = ⟨1, by decide⟩ := h1
  exact absurd h2 (by decide)

/-! ## 2. H is Hermitian -/

theorem QB2L_H_herm (c s : RatV3) : QB2L_H_herm_stmt c s := by
  show mHerm (H c s)
  intro i
  revert i
  refine fin11_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro j; revert j;
     refine fin11_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
     (simp only [H, gEq, gConj, gOfRat, gZero, gOne, qEq, qZero, qOne, qNeg]
      split <;> simp_all))

/-! ## 3. rung-2 Markov transfer: every column sums to one -/

theorem QB2L_R2_columns (p q : RatV3) : QB2L_R2_columns_stmt p q := by
  intro h j
  revert j
  refine fin3_cases ?_ ?_ ?_ <;>
    simp only [colSum, R2]
  · show qEq (qAdd (qAdd qZero qOne) qZero) qOne
    exact qEq_trans (qEq_congr_add (qAdd_zero qOne) (qEq_refl _)) (qAdd_zero qOne)
  · show qEq (qAdd (qAdd p qZero) q) qOne
    exact qEq_trans (qEq_congr_add (qAdd_zero p) (qEq_refl _)) h
  · show qEq (qAdd (qAdd qZero qOne) qZero) qOne
    exact qEq_trans (qEq_congr_add (qAdd_zero qOne) (qEq_refl _)) (qAdd_zero qOne)

/-! ## 5. ladder rules 0, 2, 3 (closed, hence decidable) -/

theorem QB2L_Rule0_conj : QB2L_Rule0_conj_stmt := by
  show (mEq (conjO Jsum) Jsum) ∧ (mEq (conjO Jdiff) (mNeg Jdiff))
  constructor
  · show ∀ i j : Fin 11, _
    decide
  · show ∀ i j : Fin 11, _
    decide

theorem QB2L_Rule2 : QB2L_Rule2_stmt := by
  show (qEq (gRe (gBra (vKet (⟨4, by decide⟩ : Fin 11)) (appM Jdiff Rg1P))) qZero) ∧
    (qEq (gRe (gBra (vKet (⟨4, by decide⟩ : Fin 11)) (appM Jsum Rg1P))) (qOfInt 2))
  decide

theorem QB2L_Rule3 : QB2L_Rule3_stmt := by
  show (∀ b : Fin 4,
      gEq ((appM Jdiff (vKet (rung3node b))) (⟨10, by decide⟩ : Fin 11)) gZero) ∧
    (qEq ((List.finRange 4).foldr
      (fun b acc => qAdd (qMul (ampJ b) (ampJ b)) acc) qZero) (qOfInt 16))
  decide

/-! ## 4. unified lapse identities -/

open Qubiticks.RingKit

/-- (1 - 2e) + 2e = 1. -/
theorem lapse_A (e : RatV3) :
    qEq (qAdd (qSub qOne (qMul (qOfInt 2) e)) (qMul (qOfInt 2) e)) qOne :=
  qRing_eq (fun _ => e)
    (RExpr.add (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
               (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
    (RExpr.const 1) rfl

/-- (1 - 2e) - 2e = 1 - 4e. -/
theorem lapse_B (e : RatV3) :
    qEq (qSub (qSub qOne (qMul (qOfInt 2) e)) (qMul (qOfInt 2) e))
        (qSub qOne (qMul (qOfInt 4) e)) :=
  qRing_eq (fun _ => e)
    (RExpr.add (RExpr.add (RExpr.const 1) (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
               (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
    (RExpr.add (RExpr.const 1) (RExpr.neg (RExpr.mul (RExpr.const 4) (RExpr.var 0)))) rfl

/-- (1 - 4e) + 4e = 1. -/
theorem lapse_C (e : RatV3) :
    qEq (qAdd (qSub qOne (qMul (qOfInt 4) e)) (qMul (qOfInt 4) e)) qOne :=
  qRing_eq (fun _ => e)
    (RExpr.add (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
               (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
    (RExpr.const 1) rfl

/-- 4 * ((1 - 4e) * 4e) = 16 e (1 - 4e). -/
theorem lapse_D (e : RatV3) :
    qEq (qMul (qOfInt 4) (qMul (qSub qOne (qMul (qOfInt 4) e)) (qMul (qOfInt 4) e)))
        (qMul (qOfInt 16) (qMul e (qSub qOne (qMul (qOfInt 4) e)))) :=
  qRing_eq (fun _ => e)
    (RExpr.mul (RExpr.const 4)
      (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
                 (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
    (RExpr.mul (RExpr.const 16)
      (RExpr.mul (RExpr.var 0)
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))) rfl

theorem QB2L_lapse_1 (c s e : RatV3) : QB2L_lapse_1_stmt c s e := by
  intro h1 h2
  constructor
  · exact qEq_trans (qEq_congr_add h1 h2) (lapse_A e)
  · exact qEq_trans (qEq_congr_add h1 (qEq_congr_neg h2)) (lapse_B e)

theorem QB2L_lapse_2 (c s e : RatV3) : QB2L_lapse_2_stmt c s e := by
  intro h1 h2
  constructor
  · exact qEq_trans (qEq_congr_add h1 h2) (lapse_C e)
  · exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 4)) (qEq_congr_mul h1 h2)) (lapse_D e)

/-! ## 2c. tripotency of the rung blocks and the dark kernel -/

theorem qb2l_mul_zero_l (a : RatV3) : qEq (qMul qZero a) qZero :=
  qRing_eq (fun _ => a) (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.const 0) rfl

theorem qb2l_mul_zero_r (a : RatV3) : qEq (qMul a qZero) qZero :=
  qRing_eq (fun _ => a) (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.const 0) rfl

theorem qb2l_mul_one_l (a : RatV3) : qEq (qMul qOne a) a :=
  qRing_eq (fun _ => a) (RExpr.mul (RExpr.const 1) (RExpr.var 0)) (RExpr.var 0) rfl

theorem qb2l_add_zero_l (a : RatV3) : qEq (qAdd qZero a) a :=
  qRing_eq (fun _ => a) (RExpr.add (RExpr.const 0) (RExpr.var 0)) (RExpr.var 0) rfl

theorem qb2l_fin11 {P : Fin 11 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) (h8 : P ⟨8, by decide⟩)
    (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) :
    ∀ i : Fin 11, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨8, _⟩ => exact h8
  | ⟨9, _⟩ => exact h9
  | ⟨10, _⟩ => exact h10

theorem qb2l_fin2 {P : Fin 2 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ i : Fin 2, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem qb2l_fin4 {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-- Rung 1: sigma1^3 = sigma1, unconditionally. -/
theorem QB2L_H1_cube (c s : RatV3) : QB2L_H1_cube_stmt c s := by
  intro i j
  revert i j
  refine qb2l_fin2 ?_ ?_ <;> refine qb2l_fin2 ?_ ?_ <;>
    (simp only [mul2, H1b] <;>
     first
      | exact qEq_refl _
      | exact qb2l_mul_zero_l _
      | exact qb2l_mul_zero_r _
      | exact qb2l_mul_one_l _
      | exact qb2l_add_zero_l _
      | (refine qEq_trans (qEq_congr_add ?_ ?_) (qb2l_add_zero_l _) <;>
         (exact qb2l_mul_zero_l _ <|> exact qb2l_mul_one_l _ <|> exact qEq_refl _)))

/-- Rung 2, unconditionally: H2^3 = (c^2 + s^2) H2 entrywise; with c^2+s^2=1
this is the tripotency law H2^3 = H2. -/
theorem QB2L_H2_cube (c s : RatV3) : QB2L_H2_cube_stmt c s := by
  intro h i j
  have h00 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 0 0)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 0 0)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 0)) rfl
  have h01 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 0 1)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 0 1)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.var 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.var 1)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 0)) rfl
  have h02 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 0 2)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 0 2)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 0)) rfl
  have h10 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 1 0)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 1 0)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 0)) rfl
  have h11 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 1 1)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 1 1)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.var 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.var 1)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 0)) rfl
  have h12 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 1 2)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 1 2)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 1)) rfl
  have h20 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 2 0)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 2 0)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 0)) rfl
  have h21 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 2 1)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 2 1)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.var 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.var 1)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 1)) rfl
  have h22 : qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) 2 2)
      (qMul (qAdd (qMul c c) (qMul s s)) (H2b c s 2 2)) := by
    simp only [mul3, H2b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 0)) rfl
  revert i j
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    exact qEq_trans (by assumption)
      (qEq_trans (qEq_congr_mul h (qEq_refl _)) (qb2l_mul_one_l _))
/-- Rung 3: H3^3 = (c^2+s^2)^2 H3.  Since <i|e> = <e|i> = 0, H3^2 is
(c^2+s^2) times the projector |e><e| + |i><i|, so squaring once more multiplies
by (c^2+s^2) again.  With c^2+s^2 = 1 this reads H3^3 = H3. -/
theorem QB2L_H3_cube (c s : RatV3) : QB2L_H3_cube_stmt c s := by
  intro h i j
  have g00 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 0 0)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 0 0)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g01 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 0 1)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 0 1)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 0))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl
  have g02 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 0 2)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 0 2)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  have g03 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 0 3)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 0 3)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g10 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 1 0)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 1 0)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl
  have g11 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 1 1)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 1 1)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 0))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g12 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 1 2)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 1 2)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g13 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 1 3)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 1 3)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 0))) rfl
  have g20 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 2 0)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 2 0)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  have g21 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 2 1)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 2 1)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 0))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g22 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 2 2)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 2 2)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g23 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 2 3)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 2 3)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl
  have g30 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 3 0)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 3 0)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have g31 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 3 1)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 3 1)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 0))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 0))) rfl
  have g32 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 3 2)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 3 2)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl
  have g33 : qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) 3 3)
      (qMul (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) (H3b c s 3 3)) := by
    simp only [mul4, H3b]
    exact qRing_eq (fun n => if n = 0 then c else s)
      (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.const 0)))
      (RExpr.mul (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) (RExpr.const 0)) rfl
  have hs : qEq (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))) qOne := by
    refine qEq_trans (qEq_congr_mul h h) ?_
    exact qb2l_mul_one_l qOne
  revert i j
  refine qb2l_fin4 ?_ ?_ ?_ ?_ <;> refine qb2l_fin4 ?_ ?_ ?_ ?_ <;>
    exact qEq_trans (by assumption)
      (qEq_trans (qEq_congr_mul hs (qEq_refl _)) (qb2l_mul_one_l _))


/-- The dark kernel: the eleven-node generator annihilates |0,0>, |D2>, |D3e>,
|D3i> and |sat>.  Every entry of the explicit-sum product is a polynomial
identity in c and s (no hypothesis is needed: the |D2> and |D3e>/|D3i>
cancellations are already polynomial), so each entry closes by share
reflection over RingKit. -/
theorem QB2L_dark_kernel (c s : RatV3) : QB2L_dark_kernel_stmt c s := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    revert i
    refine qb2l_fin11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, e0r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 1)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
  · intro i
    revert i
    refine qb2l_fin11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D2r]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
  · intro i
    revert i
    refine qb2l_fin11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3er]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
  · intro i
    revert i
    refine qb2l_fin11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, D3ir]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.var 1))) (RExpr.mul (RExpr.const 0) (RExpr.neg (RExpr.var 0)))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.const 0) rfl
  · intro i
    revert i
    refine qb2l_fin11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.var 1) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.const 0))) (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl
    · simp only [appM11, Hr, esatr]
      exact qRing_eq (fun n => if n = 0 then c else s)
        (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 0) (RExpr.const 0)) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 0))) (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.const 0) rfl


/-! ## Generic square-matrix algebra over GaussianRat (Rodrigues unitarity) -/

def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a
def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b
def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c
def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem qb2l_if_pos {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem qb2l_if_neg {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem qb2l_mEq_refl {n : Nat} (A : GMat n) : mEq A A := fun _ _ => bt3_gEq_refl _

theorem qb2l_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem qb2l_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem qb2l_mAdd_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mAdd A B) (mAdd A' B') :=
  fun i j => bt3_gAdd_congr (hA i j) (hB i j)

theorem qb2l_mAdd_comm {n : Nat} (A B : GMat n) : mEq (mAdd A B) (mAdd B A) :=
  fun i j => bt3_gAdd_comm_l (A i j) (B i j)

theorem qb2l_mAdd_assoc {n : Nat} (A B C : GMat n) :
    mEq (mAdd (mAdd A B) C) (mAdd A (mAdd B C)) :=
  fun i j => bt3_gAdd_assoc_l (A i j) (B i j) (C i j)

theorem qb2l_mAdd_zero_l {n : Nat} (A : GMat n) : mEq (mAdd (mZero n) A) A :=
  fun i j => bt3_gAdd_zero_l (A i j)

theorem qb2l_mAdd_zero_r {n : Nat} (A : GMat n) : mEq (mAdd A (mZero n)) A :=
  fun i j => bt3_gAdd_zero_r (A i j)

theorem qb2l_mScale_congr {n : Nat} {c c' : GaussianRat} {A A' : GMat n}
    (hc : gEq c c') (hA : mEq A A') : mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

theorem qb2l_mScale_add {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mScale c (mAdd A B)) (mAdd (mScale c A) (mScale c B)) :=
  fun i j => bt3_gMul_distrib_l c (A i j) (B i j)

theorem qb2l_mScale_assoc {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mScale (gMul a b) A) (mScale a (mScale b A)) :=
  fun i j => bt3_gMul_assoc_l a b (A i j)

theorem qb2l_gMul_swap3 (a b c : GaussianRat) :
    gEq (gMul a (gMul b c)) (gMul b (gMul a c)) :=
  gRing_eq (fun k => if k = 0 then a else if k = 1 then b else c)
    (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
    (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl

theorem qb2l_mMul_entry {n : Nat} (A B : GMat n) (i j : Fin n) :
    mMul A B i j = qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (B k j))) := by
  dsimp only [mMul, qb1_gsum]
  exact (List.foldr_map).symm

theorem qb2l_mMul_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mMul A B) (mMul A' B') := by
  intro i j
  rw [qb2l_mMul_entry A B i j, qb2l_mMul_entry A' B' i j]
  exact qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_congr (hA i k) (hB k j))

theorem qb2l_mMul_add_r {n : Nat} (A B C : GMat n) :
    mEq (mMul A (mAdd B C)) (mAdd (mMul A B) (mMul A C)) := by
  intro i j
  change gEq (mMul A (mAdd B C) i j) (gAdd (mMul A B i j) (mMul A C i j))
  rw [qb2l_mMul_entry A (mAdd B C) i j, qb2l_mMul_entry A B i j, qb2l_mMul_entry A C i j]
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

theorem qb2l_gMul_distrib_r (u v w : GaussianRat) :
    gEq (gMul (gAdd u v) w) (gAdd (gMul u w) (gMul v w)) :=
  Qubiticks.QB0.qb0_gMul_distrib_r u v w

theorem qb2l_mScale_add_coeff {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mAdd (mScale a A) (mScale b A)) (mScale (gAdd a b) A) :=
  fun i j => bt3_gEq_symm (qb2l_gMul_distrib_r a b (A i j))

theorem qb2l_mMul_add_l {n : Nat} (A B C : GMat n) :
    mEq (mMul (mAdd A B) C) (mAdd (mMul A C) (mMul B C)) := by
  intro i j
  change gEq (mMul (mAdd A B) C i j) (gAdd (mMul A C i j) (mMul B C i j))
  rw [qb2l_mMul_entry (mAdd A B) C i j, qb2l_mMul_entry A C i j, qb2l_mMul_entry B C i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (mAdd A B i k) (C k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => qb2l_gMul_distrib_r (A i k) (B i k) (C k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j)))))
      (gAdd (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (C k j))))
        (qb1_gsum ((List.finRange n).map (fun k => gMul (B i k) (C k j))))) :=
    qb1_gsum_map_add (fun k => gMul (A i k) (C k j))
      (fun k => gMul (B i k) (C k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem qb2l_mMul_scale_l {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mMul (mScale c A) B) (mScale c (mMul A B)) := by
  intro i j
  change gEq (mMul (mScale c A) B i j) (gMul c (mMul A B i j))
  rw [qb2l_mMul_entry (mScale c A) B i j, qb2l_mMul_entry A B i j]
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

theorem qb2l_mMul_scale_r {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mMul A (mScale c B)) (mScale c (mMul A B)) := by
  intro i j
  change gEq (mMul A (mScale c B) i j) (gMul c (mMul A B i j))
  rw [qb2l_mMul_entry A (mScale c B) i j, qb2l_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) (mScale c B k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => qb2l_gMul_swap3 (A i k) c (B k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j)))))
      (gMul c (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) (B k j))))) :=
    qb1_gsum_distrib_left c (fun k => gMul (A i k) (B k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem qb2l_mMul_zero_r {n : Nat} (A : GMat n) :
    mEq (mMul A (mZero n)) (mZero n) := by
  intro i j
  change gEq (mMul A (mZero n) i j) gZero
  rw [qb2l_mMul_entry A (mZero n) i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) gZero)))
      (qb1_gsum ((List.finRange n).map (fun _ => gZero))) :=
    qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_zero_r (A i k))
  exact bt3_gEq_trans h1 (qb1_gsum_zero (List.finRange n))

theorem qb2l_mMul_zero_l {n : Nat} (A : GMat n) :
    mEq (mMul (mZero n) A) (mZero n) := by
  intro i j
  change gEq (mMul (mZero n) A i j) gZero
  rw [qb2l_mMul_entry (mZero n) A i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul gZero (A k j))))
      (qb1_gsum ((List.finRange n).map (fun _ => gZero))) :=
    qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_zero_l (A k j))
  exact bt3_gEq_trans h1 (qb1_gsum_zero (List.finRange n))

theorem qb2l_mMul_assoc {n : Nat} (A B C : GMat n) :
    mEq (mMul (mMul A B) C) (mMul A (mMul B C)) := by
  intro i j
  rw [qb2l_mMul_entry (mMul A B) C i j, qb2l_mMul_entry A (mMul B C) i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun l => gMul ((mMul A B) i l) (C l j))))
      (qb1_gsum ((List.finRange n).map
        (fun l => gMul (qb1_gsum ((List.finRange n).map
          (fun k => gMul (A i k) (B k l)))) (C l j)))) :=
    qb1_gsum_congr _ _ _ (fun l _ => by
      rw [qb2l_mMul_entry A B i l]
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
      rw [qb2l_mMul_entry B C k j]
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

theorem qb2l_gsum_indicator_aux {α : Type} [DecidableEq α] (l : List α) (i : α)
    (v : GaussianRat) (hnd : l.Nodup) (h : i ∈ l) :
    gEq (qb1_gsum (l.map (fun k => if k = i then v else gZero))) v := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hndrest⟩
      by_cases hai : a = i
      · subst hai
        have hz : ∀ k ∈ rest, gEq (if k = a then v else gZero) gZero := by
          intro k hk
          have hne : k ≠ a := fun hke => hnotmem (hke ▸ hk)
          rw [qb2l_if_neg hne]
          exact bt3_gEq_refl gZero
        have hzero : gEq (qb1_gsum (rest.map (fun k => if k = a then v else gZero))) gZero :=
          bt3_gEq_trans (qb1_gsum_congr _ _ _ hz) (qb1_gsum_zero rest)
        show gEq (gAdd (if a = a then v else gZero)
          (qb1_gsum (rest.map (fun k => if k = a then v else gZero)))) v
        rw [qb2l_if_pos rfl]
        exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl v) hzero)
          (bt3_gAdd_zero_r v)
      · have hmem : i ∈ rest := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hndrest hmem
        have hfa : gEq (if a = i then v else gZero) gZero := by
          rw [qb2l_if_neg hai]
          exact bt3_gEq_refl gZero
        show gEq (gAdd (if a = i then v else gZero)
          (qb1_gsum (rest.map (fun k => if k = i then v else gZero)))) v
        exact bt3_gEq_trans (bt3_gAdd_congr hfa ih') (bt3_gAdd_zero_l v)

theorem qb2l_gsum_indicator {n : Nat} (i : Fin n) (v : GaussianRat) :
    gEq (qb1_gsum ((List.finRange n).map (fun k => if k = i then v else gZero))) v :=
  qb2l_gsum_indicator_aux (List.finRange n) i v (List.nodup_finRange n) (List.mem_finRange i)

theorem qb2l_mMul_mOne_l {n : Nat} (A : GMat n) : mEq (mMul (mOne n) A) A := by
  intro i j
  rw [qb2l_mMul_entry (mOne n) A i j]
  have hc : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul ((mOne n) i k) (A k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => if k = i then A i j else gZero))) := by
    refine qb1_gsum_congr _ _ _ (fun k _ => ?_)
    by_cases hki : k = i
    · rw [hki]
      show gEq (gMul (if i = i then gOne else gZero) (A i j))
        (if i = i then A i j else gZero)
      rw [qb2l_if_pos rfl, qb2l_if_pos rfl]
      exact bt3_gMul_one_l (A i j)
    · show gEq (gMul (if i = k then gOne else gZero) (A k j))
        (if k = i then A i j else gZero)
      rw [qb2l_if_neg (fun h' => hki h'.symm), qb2l_if_neg hki]
      exact bt3_gMul_zero_l (A k j)
  exact bt3_gEq_trans hc (qb2l_gsum_indicator i (A i j))

theorem qb2l_mMul_mOne_r {n : Nat} (A : GMat n) : mEq (mMul A (mOne n)) A := by
  intro i j
  rw [qb2l_mMul_entry A (mOne n) i j]
  have hc : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) ((mOne n) k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => if k = j then A i j else gZero))) := by
    refine qb1_gsum_congr _ _ _ (fun k _ => ?_)
    by_cases hkj : k = j
    · rw [hkj]
      show gEq (gMul (A i j) (if j = j then gOne else gZero))
        (if j = j then A i j else gZero)
      rw [qb2l_if_pos rfl, qb2l_if_pos rfl]
      exact bt3_gMul_one_r (A i j)
    · show gEq (gMul (A i k) (if k = j then gOne else gZero))
        (if k = j then A i j else gZero)
      rw [qb2l_if_neg hkj, qb2l_if_neg hkj]
      exact bt3_gMul_zero_r (A i k)
  exact bt3_gEq_trans hc (qb2l_gsum_indicator j (A i j))

theorem qb2l_mScale_mMul {n : Nat} (a b : GaussianRat) (A B : GMat n) :
    mEq (mMul (mScale a A) (mScale b B)) (mScale (gMul a b) (mMul A B)) := by
  intro i j
  change gEq (mMul (mScale a A) (mScale b B) i j)
    (gMul (gMul a b) (mMul A B i j))
  rw [qb2l_mMul_entry (mScale a A) (mScale b B) i j, qb2l_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (mScale a A i k) (mScale b B k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gMul (gMul a b) (gMul (A i k) (B k j))))) := by
    refine qb1_gsum_congr _ _ _ (fun k _ => ?_)
    show gEq (gMul (gMul a (A i k)) (gMul b (B k j)))
      (gMul (gMul a b) (gMul (A i k) (B k j)))
    exact gRing_eq (fun m => if m = 0 then a else if m = 1 then b
        else if m = 2 then A i k else B k j)
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.var 2) (RExpr.var 3))) rfl
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul (gMul a b) (gMul (A i k) (B k j)))))
      (gMul (gMul a b) (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) (B k j))))) :=
    qb1_gsum_distrib_left (gMul a b) (fun k => gMul (A i k) (B k j))
      (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem qb2l_mScale_zero {n : Nat} (a : GaussianRat) :
    mEq (mScale a (mZero n)) (mZero n) :=
  fun i j => bt3_gMul_zero_r a

theorem qb2l_mScale_one {n : Nat} (A : GMat n) : mEq (mScale gOne A) A :=
  fun i j => bt3_gMul_one_l (A i j)

theorem qb2l_mNeg_congr {n : Nat} {A B : GMat n} (h : mEq A B) : mEq (mNeg A) (mNeg B) :=
  fun i j => bt3_gNeg_congr (h i j)

theorem qb2l_mNeg_scale {n : Nat} (a : GaussianRat) (A : GMat n) :
    mEq (mNeg (mScale a A)) (mScale (gNeg a) A) :=
  fun i j => bt3_gEq_symm (SetoidRing.negMulL gaussRing a (A i j))

theorem qb2l_mScale_neg {n : Nat} (a : GaussianRat) (A : GMat n) :
    mEq (mScale (gNeg a) A) (mNeg (mScale a A)) :=
  fun i j => SetoidRing.negMulL gaussRing a (A i j)

theorem qb2l_mScale_mNeg {n : Nat} (a : GaussianRat) (A : GMat n) :
    mEq (mScale a (mNeg A)) (mNeg (mScale a A)) :=
  fun i j => SetoidRing.negMulR gaussRing a (A i j)

theorem qb2l_mScale_mSub {n : Nat} (a : GaussianRat) (A B : GMat n) :
    mEq (mScale a (mSub A B)) (mSub (mScale a A) (mScale a B)) := by
  intro i j
  exact bt3_gEq_trans (bt3_gMul_distrib_l a (A i j) (gNeg (B i j)))
    (bt3_gAdd_congr (bt3_gEq_refl _) (SetoidRing.negMulR gaussRing a (B i j)))


/-! ### conjugation and the dagger -/

theorem qb2l_gConj_congr {x y : GaussianRat} (h : gEq x y) :
    gEq (gConj x) (gConj y) :=
  ⟨h.1, qEq_congr_neg h.2⟩

theorem qb2l_gConj_gZero : gEq (gConj gZero) gZero := by decide

theorem qb2l_gConj_gOne : gEq (gConj gOne) gOne := by decide

theorem qb2l_gConj_gOfRat (r : RatV3) : gEq (gConj (gOfRat r)) (gOfRat r) := by
  constructor
  · exact qEq_refl r
  · show qEq (qNeg qZero) qZero
    exact qEq_refl qZero

theorem qb2l_gConj_gI : gEq (gConj gI) (gNeg gI) := by decide

theorem qb2l_gConj_add (x y : GaussianRat) :
    gEq (gConj (gAdd x y)) (gAdd (gConj x) (gConj y)) := by
  constructor
  · exact qEq_refl _
  · show qEq (qNeg (qAdd x.2 y.2)) (qAdd (qNeg x.2) (qNeg y.2))
    exact qRing_eq (qenv2 x.2 y.2)
      (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 1)))
      (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) rfl

theorem qb2l_gConj_mul (x y : GaussianRat) :
    gEq (gConj (gMul x y)) (gMul (gConj x) (gConj y)) := by
  constructor
  · show qEq (qSub (qMul x.1 y.1) (qMul x.2 y.2))
      (qSub (qMul x.1 y.1) (qMul (qNeg x.2) (qNeg y.2)))
    exact qRing_eq (qenv4 x.1 x.2 y.1 y.2)
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 3)))) rfl
  · show qEq (qNeg (qAdd (qMul x.1 y.2) (qMul x.2 y.1)))
      (qAdd (qMul x.1 (qNeg y.2)) (qMul (qNeg x.2) y.1))
    exact qRing_eq (qenv4 x.1 x.2 y.1 y.2)
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3))
        (RExpr.mul (RExpr.var 1) (RExpr.var 2))))
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.neg (RExpr.var 3)))
        (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 2))) rfl

theorem qb2l_gNeg_gNeg (x : GaussianRat) : gEq (gNeg (gNeg x)) x := by
  constructor
  · exact qRing_eq (qenv1 x.1) (RExpr.neg (RExpr.neg (RExpr.var 0))) (RExpr.var 0) rfl
  · exact qRing_eq (qenv1 x.2) (RExpr.neg (RExpr.neg (RExpr.var 0))) (RExpr.var 0) rfl

theorem qb2l_gMul_gI_sq : gEq (gMul gI gI) (gNeg gOne) := by decide

theorem qb2l_gNeg_negOne_mul (y : GaussianRat) :
    gEq (gNeg (gMul (gNeg gOne) y)) y := by
  have h1 : gEq (gMul (gNeg gOne) y) (gNeg (gMul gOne y)) :=
    SetoidRing.negMulL gaussRing gOne y
  have h2 : gEq (gNeg (gMul (gNeg gOne) y)) (gNeg (gNeg (gMul gOne y))) :=
    bt3_gNeg_congr h1
  have h3 : gEq (gNeg (gNeg (gMul gOne y))) (gNeg (gNeg y)) :=
    bt3_gNeg_congr (bt3_gNeg_congr (bt3_gMul_one_l y))
  exact bt3_gEq_trans h2 (bt3_gEq_trans h3 (qb2l_gNeg_gNeg y))

theorem qb2l_gMul_is_neg_is (s : RatV3) :
    gEq (gMul (gMul gI (gOfRat s)) (gNeg (gMul gI (gOfRat s))))
       (gMul (gOfRat s) (gOfRat s)) := by
  have h1 : gEq (gNeg (gMul gI (gOfRat s))) (gMul (gNeg gI) (gOfRat s)) :=
    bt3_gEq_symm (SetoidRing.negMulL gaussRing gI (gOfRat s))
  have h2 : gEq (gMul (gMul gI (gOfRat s)) (gMul (gNeg gI) (gOfRat s)))
      (gNeg (gMul (gMul gI gI) (gMul (gOfRat s) (gOfRat s)))) :=
    gRing_eq (fun k => if k = 0 then gI else gOfRat s)
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.var 1)))
      (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl
  have h3 : gEq (gNeg (gMul (gMul gI gI) (gMul (gOfRat s) (gOfRat s))))
      (gMul (gOfRat s) (gOfRat s)) :=
    bt3_gEq_trans
      (bt3_gNeg_congr (bt3_gMul_congr qb2l_gMul_gI_sq
        (bt3_gEq_refl (gMul (gOfRat s) (gOfRat s)))))
      (qb2l_gNeg_negOne_mul (gMul (gOfRat s) (gOfRat s)))
  exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gMul gI (gOfRat s))) h1)
    (bt3_gEq_trans h2 h3)

theorem qb2l_gMul_is_c (s c : RatV3) :
    gEq (gMul (gMul gI (gOfRat s)) (gOfRat c))
       (gMul gI (gOfRat (qMul c s))) := by
  have h1 : gEq (gMul (gMul gI (gOfRat s)) (gOfRat c))
      (gMul gI (gMul (gOfRat s) (gOfRat c))) :=
    gRing_eq (fun k => if k = 0 then gI else if k = 1 then gOfRat s else gOfRat c)
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
      (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2))) rfl
  have h2 : gEq (gMul (gOfRat s) (gOfRat c)) (gOfRat (qMul s c)) :=
    Qubiticks.QB2.qb2_gMul_gOfRat s c
  have h3 : gEq (gOfRat (qMul s c)) (gOfRat (qMul c s)) :=
    Qubiticks.QB2.qb2_gOfRat_congr (qMul_comm s c)
  exact bt3_gEq_trans h1 (bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl gI) h2)
    (bt3_gMul_congr (bt3_gEq_refl gI) h3))

theorem qb2l_gMul_c_is_neg (c s : RatV3) :
    gEq (gMul (gOfRat c) (gNeg (gMul gI (gOfRat s))))
       (gNeg (gMul gI (gOfRat (qMul c s)))) := by
  have hpoly : gEq (gMul (gOfRat c) (gNeg (gMul gI (gOfRat s))))
      (gNeg (gMul gI (gMul (gOfRat c) (gOfRat s)))) :=
    gRing_eq (fun k => if k = 0 then gOfRat c else if k = 1 then gOfRat s else gI)
      (RExpr.mul (RExpr.var 0) (RExpr.neg (RExpr.mul (RExpr.var 2) (RExpr.var 1))))
      (RExpr.neg (RExpr.mul (RExpr.var 2)
        (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) rfl
  have h2 : gEq (gMul (gOfRat c) (gOfRat s)) (gOfRat (qMul c s)) :=
    Qubiticks.QB2.qb2_gMul_gOfRat c s
  exact bt3_gEq_trans hpoly
    (bt3_gNeg_congr (bt3_gMul_congr (bt3_gEq_refl gI) h2))

theorem qb2l_dagger_congr {n : Nat} {A B : GMat n} (h : mEq A B) :
    mEq (dagger A) (dagger B) :=
  fun i j => qb2l_gConj_congr (h j i)

theorem qb2l_dagger_add {n : Nat} (A B : GMat n) :
    mEq (dagger (mAdd A B)) (mAdd (dagger A) (dagger B)) :=
  fun i j => qb2l_gConj_add (A j i) (B j i)

theorem qb2l_dagger_scale {n : Nat} (x : GaussianRat) (A : GMat n) :
    mEq (dagger (mScale x A)) (mScale (gConj x) (dagger A)) :=
  fun i j => qb2l_gConj_mul x (A j i)

theorem qb2l_dagger_mOne {n : Nat} : mEq (dagger (mOne n)) (mOne n) := by
  intro i j
  show gEq (gConj (if j = i then gOne else gZero)) (if i = j then gOne else gZero)
  by_cases h : i = j
  · subst h
    have h1 : (if i = i then gOne else gZero) = gOne := qb2l_if_pos rfl
    rw [h1]
    exact qb2l_gConj_gOne
  · have hji : ¬ (j = i) := fun h' => h h'.symm
    have h1 : (if j = i then gOne else gZero) = gZero := qb2l_if_neg hji
    have h2 : (if i = j then gOne else gZero) = gZero := qb2l_if_neg h
    rw [h1, h2]
    exact qb2l_gConj_gZero


/-! ## extra matrix and scalar helpers for the Rodrigues unitarity -/

theorem qb2l_gsum_neg {α : Type} (l : List α) (f : α → GaussianRat) :
    gEq (qb1_gsum (l.map (fun x => gNeg (f x)))) (gNeg (qb1_gsum (l.map f))) := by
  induction l with
  | nil => exact bt3_gNeg_zero
  | cons x xs ih =>
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gNeg (f x))) ih) ?_
    exact bt3_gEq_symm (SetoidRing.negAdd gaussRing (f x) (qb1_gsum (xs.map f)))

theorem qb2l_mMul_neg_l {n : Nat} (A B : GMat n) :
    mEq (mMul (mNeg A) B) (mNeg (mMul A B)) := by
  intro i j
  show gEq (mMul (mNeg A) B i j) (gNeg (mMul A B i j))
  rw [qb2l_mMul_entry (mNeg A) B i j, qb2l_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum (List.map (fun k => gMul (mNeg A i k) (B k j)) (List.finRange n)))
      (qb1_gsum (List.map (fun k => gNeg (gMul (A i k) (B k j))) (List.finRange n))) :=
    qb1_gsum_congr _ _ _ (fun k _ => SetoidRing.negMulL gaussRing (A i k) (B k j))
  have h2 : gEq (qb1_gsum (List.map (fun k => gNeg (gMul (A i k) (B k j))) (List.finRange n)))
      (gNeg (qb1_gsum (List.map (fun k => gMul (A i k) (B k j)) (List.finRange n)))) :=
    qb2l_gsum_neg (List.finRange n) (fun k => gMul (A i k) (B k j))
  exact bt3_gEq_trans h1 h2

theorem qb2l_mMul_neg_r {n : Nat} (A B : GMat n) :
    mEq (mMul A (mNeg B)) (mNeg (mMul A B)) := by
  intro i j
  show gEq (mMul A (mNeg B) i j) (gNeg (mMul A B i j))
  rw [qb2l_mMul_entry A (mNeg B) i j, qb2l_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum (List.map (fun k => gMul (A i k) (mNeg B k j)) (List.finRange n)))
      (qb1_gsum (List.map (fun k => gNeg (gMul (A i k) (B k j))) (List.finRange n))) :=
    qb1_gsum_congr _ _ _ (fun k _ => SetoidRing.negMulR gaussRing (A i k) (B k j))
  have h2 : gEq (qb1_gsum (List.map (fun k => gNeg (gMul (A i k) (B k j))) (List.finRange n)))
      (gNeg (qb1_gsum (List.map (fun k => gMul (A i k) (B k j)) (List.finRange n)))) :=
    qb2l_gsum_neg (List.finRange n) (fun k => gMul (A i k) (B k j))
  exact bt3_gEq_trans h1 h2

theorem qb2l_gConj_gsum {α : Type} (l : List α) (f : α → GaussianRat) :
    gEq (gConj (qb1_gsum (l.map f))) (qb1_gsum (l.map (fun x => gConj (f x)))) := by
  induction l with
  | nil => exact qb2l_gConj_gZero
  | cons x xs ih =>
    refine bt3_gEq_trans (qb2l_gConj_add (f x) (qb1_gsum (xs.map f))) ?_
    exact bt3_gAdd_congr (bt3_gEq_refl (gConj (f x))) ih

theorem qb2l_dagger_mMul {n : Nat} (A B : GMat n) :
    mEq (dagger (mMul A B)) (mMul (dagger B) (dagger A)) := by
  intro i j
  show gEq (gConj (mMul A B j i)) (mMul (dagger B) (dagger A) i j)
  rw [qb2l_mMul_entry A B j i, qb2l_mMul_entry (dagger B) (dagger A) i j]
  have h1 : gEq (gConj (qb1_gsum (List.map (fun k => gMul (A j k) (B k i)) (List.finRange n))))
      (qb1_gsum (List.map (fun k => gConj (gMul (A j k) (B k i))) (List.finRange n))) :=
    qb2l_gConj_gsum (List.finRange n) (fun k => gMul (A j k) (B k i))
  have h2 : gEq (qb1_gsum (List.map (fun k => gConj (gMul (A j k) (B k i))) (List.finRange n)))
      (qb1_gsum (List.map (fun k => gMul (gConj (B k i)) (gConj (A j k))) (List.finRange n))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      bt3_gEq_trans (qb2l_gConj_mul (A j k) (B k i))
        (bt3_gMul_comm_l (gConj (A j k)) (gConj (B k i))))
  exact bt3_gEq_trans h1 h2

theorem qb2l_gConj_iS (S : RatV3) :
    gEq (gConj (gMul gI (gOfRat S))) (gNeg (gMul gI (gOfRat S))) := by
  have hc1 := qb2l_gConj_mul gI (gOfRat S)
  have hc2 : gEq (gMul (gConj gI) (gConj (gOfRat S))) (gMul (gNeg gI) (gOfRat S)) :=
    bt3_gMul_congr qb2l_gConj_gI (qb2l_gConj_gOfRat S)
  have hc3 : gEq (gMul (gNeg gI) (gOfRat S)) (gNeg (gMul gI (gOfRat S))) :=
    SetoidRing.negMulL gaussRing gI (gOfRat S)
  exact bt3_gEq_trans hc1 (bt3_gEq_trans hc2 hc3)

theorem qb2l_neg_iS_sq (S : RatV3) :
    gEq (gNeg (gMul (gMul gI (gOfRat S)) (gMul gI (gOfRat S)))) (gOfRat (qMul S S)) := by
  have h1 : gEq (gNeg (gMul (gMul gI (gOfRat S)) (gMul gI (gOfRat S))))
      (gMul (gMul gI (gOfRat S)) (gNeg (gMul gI (gOfRat S)))) :=
    bt3_gEq_symm (SetoidRing.negMulR gaussRing (gMul gI (gOfRat S)) (gMul gI (gOfRat S)))
  exact bt3_gEq_trans h1 (bt3_gEq_trans (qb2l_gMul_is_neg_is S) (Qubiticks.QB2.qb2_gMul_gOfRat S S))

theorem qb2l_gOfRat_add (a b : RatV3) :
    gEq (gAdd (gOfRat a) (gOfRat b)) (gOfRat (qAdd a b)) := by
  constructor
  · exact qEq_refl (qAdd a b)
  · show qEq (qAdd qZero qZero) qZero
    decide

theorem qb2l_gOfRat_sub (a b : RatV3) :
    gEq (gSub (gOfRat a) (gOfRat b)) (gOfRat (qSub a b)) := by
  constructor
  · exact qEq_refl (qSub a b)
  · show qEq (qAdd qZero (qNeg qZero)) qZero
    decide

theorem qb2l_X_mul_X2 {n : Nat} (X : GMat n)
    (h3 : mEq (mMul (mMul X X) X) X) :
    mEq (mMul X (mMul X X)) X :=
  qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mMul_assoc X X X)) h3

theorem qb2l_X2_mul_X2 {n : Nat} (X : GMat n)
    (h3 : mEq (mMul (mMul X X) X) X) :
    mEq (mMul (mMul X X) (mMul X X)) (mMul X X) := by
  refine qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mMul_assoc (mMul X X) X X)) ?_
  refine qb2l_mEq_trans (qb2l_mMul_congr h3 (qb2l_mEq_refl X)) ?_
  exact qb2l_mEq_refl (mMul X X)


/-! ## the nine elementary products of the P3 expansion -/

theorem qb2l_E11 {n : Nat} (p p' : GaussianRat) :
    mEq (mMul (mScale p (mOne n)) (mScale p' (mOne n))) (mScale (gMul p p') (mOne n)) :=
  qb2l_mEq_trans (qb2l_mScale_mMul p p' (mOne n) (mOne n))
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_l (mOne n)))

theorem qb2l_E12 {n : Nat} (p q' : GaussianRat) (X : GMat n) :
    mEq (mMul (mScale p (mOne n)) (mScale q' X)) (mScale (gMul p q') X) :=
  qb2l_mEq_trans (qb2l_mScale_mMul p q' (mOne n) X)
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_l X))

theorem qb2l_E13 {n : Nat} (p r' : GaussianRat) (X : GMat n) :
    mEq (mMul (mScale p (mOne n)) (mScale r' (mMul X X))) (mScale (gMul p r') (mMul X X)) :=
  qb2l_mEq_trans (qb2l_mScale_mMul p r' (mOne n) (mMul X X))
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_l (mMul X X)))

theorem qb2l_E21 {n : Nat} (q p' : GaussianRat) (X : GMat n) :
    mEq (mMul (mScale q X) (mScale p' (mOne n))) (mScale (gMul q p') X) :=
  qb2l_mEq_trans (qb2l_mScale_mMul q p' X (mOne n))
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_r X))

theorem qb2l_E22 {n : Nat} (q q' : GaussianRat) (X : GMat n) :
    mEq (mMul (mScale q X) (mScale q' X)) (mScale (gMul q q') (mMul X X)) :=
  qb2l_mScale_mMul q q' X X

theorem qb2l_E23 {n : Nat} (q r' : GaussianRat) (X : GMat n)
    (h3 : mEq (mMul (mMul X X) X) X) :
    mEq (mMul (mScale q X) (mScale r' (mMul X X))) (mScale (gMul q r') X) :=
  qb2l_mEq_trans (qb2l_mScale_mMul q r' X (mMul X X))
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_X_mul_X2 X h3))

theorem qb2l_E31 {n : Nat} (r p' : GaussianRat) (X : GMat n) :
    mEq (mMul (mScale r (mMul X X)) (mScale p' (mOne n))) (mScale (gMul r p') (mMul X X)) :=
  qb2l_mEq_trans (qb2l_mScale_mMul r p' (mMul X X) (mOne n))
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_r (mMul X X)))

theorem qb2l_E32 {n : Nat} (r q' : GaussianRat) (X : GMat n)
    (h3 : mEq (mMul (mMul X X) X) X) :
    mEq (mMul (mScale r (mMul X X)) (mScale q' X)) (mScale (gMul r q') X) :=
  qb2l_mEq_trans (qb2l_mScale_mMul r q' (mMul X X) X)
    (qb2l_mScale_congr (bt3_gEq_refl _) h3)

theorem qb2l_E33 {n : Nat} (r r' : GaussianRat) (X : GMat n)
    (h3 : mEq (mMul (mMul X X) X) X) :
    mEq (mMul (mScale r (mMul X X)) (mScale r' (mMul X X))) (mScale (gMul r r') (mMul X X)) :=
  qb2l_mEq_trans (qb2l_mScale_mMul r r' (mMul X X) (mMul X X))
    (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_X2_mul_X2 X h3))

theorem qb2l_P3_congr {n : Nat} (X : GMat n) {p p' q q' r r' : GaussianRat}
    (hp : gEq p p') (hq : gEq q q') (hr : gEq r r') :
    mEq (P3 X p q r) (P3 X p' q' r') :=
  qb2l_mAdd_congr
    (qb2l_mAdd_congr (qb2l_mScale_congr hp (qb2l_mEq_refl _)) (qb2l_mScale_congr hq (qb2l_mEq_refl _)))
    (qb2l_mScale_congr hr (qb2l_mEq_refl _))

theorem qb2l_mAdd_swap23 {n : Nat} (A B C : GMat n) :
    mEq (mAdd (mAdd A B) C) (mAdd (mAdd A C) B) :=
  qb2l_mEq_trans (qb2l_mAdd_assoc A B C)
    (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl A) (qb2l_mAdd_comm B C))
      (qb2l_mEq_symm (qb2l_mAdd_assoc A C B)))

theorem qb2l_P3_mul {n : Nat} (X : GMat n) (h3 : mEq (mMul (mMul X X) X) X)
    (p q r p' q' r' : GaussianRat) :
    mEq (mMul (P3 X p q r) (P3 X p' q' r'))
        (P3 X (gMul p p') (gAdd (gAdd (gMul p q') (gMul q p')) (gAdd (gMul q r') (gMul r q'))) (gAdd (gAdd (gMul p r') (gMul q q')) (gAdd (gMul r p') (gMul r r')))) := by
  have hsplit : mEq (mMul (P3 X p q r) (P3 X p' q' r'))
      (mAdd (mAdd (mMul (mScale p (mOne n)) (P3 X p' q' r')) (mMul (mScale q X) (P3 X p' q' r'))) (mMul (mScale r (mMul X X)) (P3 X p' q' r'))) :=
    qb2l_mEq_trans (qb2l_mMul_add_l (mAdd (mScale p (mOne n)) (mScale q X)) (mScale r (mMul X X)) (P3 X p' q' r'))
      (qb2l_mAdd_congr (qb2l_mMul_add_l (mScale p (mOne n)) (mScale q X) (P3 X p' q' r')) (qb2l_mEq_refl (mMul (mScale r (mMul X X)) (P3 X p' q' r'))))
  have hrow1 : mEq (mMul (mScale p (mOne n)) (P3 X p' q' r')) (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) :=
    qb2l_mEq_trans (qb2l_mMul_add_r (mScale p (mOne n)) (mAdd (mScale p' (mOne n)) (mScale q' X)) (mScale r' (mMul X X)))
      (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mMul_add_r (mScale p (mOne n)) (mScale p' (mOne n)) (mScale q' X)) (qb2l_mEq_refl (mMul (mScale p (mOne n)) (mScale r' (mMul X X)))))
        (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_E11 p p') (qb2l_E12 p q' X)) (qb2l_E13 p r' X)))
  have hrow2 : mEq (mMul (mScale q X) (P3 X p' q' r')) (mAdd (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X)) :=
    qb2l_mEq_trans (qb2l_mMul_add_r (mScale q X) (mAdd (mScale p' (mOne n)) (mScale q' X)) (mScale r' (mMul X X)))
      (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mMul_add_r (mScale q X) (mScale p' (mOne n)) (mScale q' X)) (qb2l_mEq_refl (mMul (mScale q X) (mScale r' (mMul X X)))))
        (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_E21 q p' X) (qb2l_E22 q q' X)) (qb2l_E23 q r' X h3)))
  have hrow3 : mEq (mMul (mScale r (mMul X X)) (P3 X p' q' r')) (mAdd (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (mScale (gMul r r') (mMul X X))) :=
    qb2l_mEq_trans (qb2l_mMul_add_r (mScale r (mMul X X)) (mAdd (mScale p' (mOne n)) (mScale q' X)) (mScale r' (mMul X X)))
      (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mMul_add_r (mScale r (mMul X X)) (mScale p' (mOne n)) (mScale q' X)) (qb2l_mEq_refl (mMul (mScale r (mMul X X)) (mScale r' (mMul X X)))))
        (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_E31 r p' X) (qb2l_E32 r q' X h3)) (qb2l_E33 r r' X h3)))
  have hTsrc : mEq (mMul (P3 X p q r) (P3 X p' q' r')) (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mAdd (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X))) (mAdd (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (mScale (gMul r r') (mMul X X)))) :=
    qb2l_mEq_trans hsplit (qb2l_mAdd_congr (qb2l_mAdd_congr hrow1 hrow2) hrow3)
  have hTT : mEq (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mAdd (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X))) (mAdd (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (mScale (gMul r r') (mMul X X)))) (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mAdd (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mAdd (mScale (gMul q r') X) (mScale (gMul r q') X)))) (mAdd (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X))))) :=
    qb2l_mEq_trans (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p p') (mOne n))) (qb2l_mEq_refl (mScale (gMul p q') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p p') (mOne n))) (qb2l_mEq_refl (mScale (gMul p q') X))) (qb2l_mEq_refl (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X))))) (qb2l_mEq_refl (mScale (gMul p r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X))) (qb2l_mEq_refl (mScale (gMul p r') (mMul X X)))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X)))))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul q p') X)) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul q p') X)) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_refl (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X)))))) (qb2l_mEq_refl (mScale (gMul q r') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul q r') X))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X)))))) (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mAdd (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X))) (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q p') X) (mScale (gMul q q') (mMul X X)))) (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q p') X))) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X))))) (qb2l_mEq_refl (mScale (gMul q r') X)))))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (mScale (gMul r r') (mMul X X))))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q p') X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul r p') (mMul X X))) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul r p') (mMul X X))) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_refl (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X))))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (mScale (gMul r r') (mMul X X))))))) (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q p') X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X)) (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (mScale (gMul r r') (mMul X X)))) (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q p') X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X)) (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X))) (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q p') X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul q r') X)) (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r q') X)))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X))))))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_swap23 (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul p r') (mMul X X)) (mScale (gMul q p') X)) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul q r') X))) (qb2l_mEq_refl (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_swap23 (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q q') (mMul X X)) (mScale (gMul q r') X)) (qb2l_mEq_refl (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_swap23 (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul p r') (mMul X X)) (mScale (gMul q r') X)) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_swap23 (mAdd (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q q') (mMul X X))) (mScale (gMul r p') (mMul X X)) (mScale (gMul r q') X)) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_swap23 (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul p r') (mMul X X))) (mScale (gMul q q') (mMul X X)) (mScale (gMul r q') X)) (qb2l_mEq_refl (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mAdd_swap23 (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul p r') (mMul X X)) (mScale (gMul r q') X)) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_symm (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p p') (mOne n))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mAdd (mScale (gMul q r') X) (mScale (gMul r q') X))))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p p') (mOne n))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p q') X)) (qb2l_mEq_refl (mScale (gMul q p') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p q') X)) (qb2l_mEq_refl (mScale (gMul q p') X))) (qb2l_mEq_refl (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X))))) (qb2l_mEq_refl (mAdd (mScale (gMul q r') X) (mScale (gMul r q') X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul q r') X)) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul q r') X)) (qb2l_mEq_refl (mScale (gMul r q') X))) (qb2l_mEq_refl (mAdd (mScale (gMul q r') X) (mScale (gMul r q') X)))))) (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mScale (gMul q r') X) (mScale (gMul r q') X))) (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mScale (gMul q r') X))) (qb2l_mEq_refl (mScale (gMul r q') X))))))) (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mScale (gMul p p') (mOne n)) (mAdd (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul r q') X))) (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mScale (gMul p p') (mOne n)) (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mScale (gMul q r') X))) (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X) (mScale (gMul q p') X))) (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X))) (qb2l_mEq_refl (mScale (gMul q p') X)))) (qb2l_mEq_refl (mScale (gMul q r') X)))) (qb2l_mEq_refl (mScale (gMul r q') X)))))) (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X)))))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul r q') X))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p r') (mMul X X))) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p r') (mMul X X))) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_refl (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X)))))) (qb2l_mEq_refl (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X))))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul r p') (mMul X X))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul r p') (mMul X X))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))) (qb2l_mEq_refl (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X))))))) (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X)))) (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul r p') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X)))))))) (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul r q') X)) (mAdd (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul r p') (mMul X X))) (mScale (gMul r r') (mMul X X)))) (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul r q') X)) (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mScale (gMul r p') (mMul X X)))) (qb2l_mAdd_congr (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mAdd_assoc (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul r q') X)) (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X)))) (qb2l_mAdd_congr (qb2l_mEq_refl (mAdd (mAdd (mAdd (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mScale (gMul p q') X)) (mScale (gMul q p') X)) (mScale (gMul q r') X)) (mScale (gMul r q') X)) (mScale (gMul p r') (mMul X X)))) (qb2l_mEq_refl (mScale (gMul q q') (mMul X X))))) (qb2l_mEq_refl (mScale (gMul r p') (mMul X X))))) (qb2l_mEq_refl (mScale (gMul r r') (mMul X X))))))))))))))
  have hQ : mEq (mScale (gAdd (gAdd (gMul p q') (gMul q p')) (gAdd (gMul q r') (gMul r q'))) X) (mAdd (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mAdd (mScale (gMul q r') X) (mScale (gMul r q') X))) :=
    qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mScale_add_coeff (gAdd (gMul p q') (gMul q p')) (gAdd (gMul q r') (gMul r q')) X))
      (qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mScale_add_coeff (gMul p q') (gMul q p') X))
        (qb2l_mEq_symm (qb2l_mScale_add_coeff (gMul q r') (gMul r q') X)))
  have hR : mEq (mScale (gAdd (gAdd (gMul p r') (gMul q q')) (gAdd (gMul r p') (gMul r r'))) (mMul X X)) (mAdd (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X)))) :=
    qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mScale_add_coeff (gAdd (gMul p r') (gMul q q')) (gAdd (gMul r p') (gMul r r')) (mMul X X)))
      (qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mScale_add_coeff (gMul p r') (gMul q q') (mMul X X)))
        (qb2l_mEq_symm (qb2l_mScale_add_coeff (gMul r p') (gMul r r') (mMul X X))))
  have hPt : mEq (P3 X (gMul p p') (gAdd (gAdd (gMul p q') (gMul q p')) (gAdd (gMul q r') (gMul r q'))) (gAdd (gAdd (gMul p r') (gMul q q')) (gAdd (gMul r p') (gMul r r')))) (mAdd (mAdd (mScale (gMul p p') (mOne n)) (mAdd (mAdd (mScale (gMul p q') X) (mScale (gMul q p') X)) (mAdd (mScale (gMul q r') X) (mScale (gMul r q') X)))) (mAdd (mAdd (mScale (gMul p r') (mMul X X)) (mScale (gMul q q') (mMul X X))) (mAdd (mScale (gMul r p') (mMul X X)) (mScale (gMul r r') (mMul X X))))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl (mScale (gMul p p') (mOne n))) hQ) hR
  exact qb2l_mEq_trans hTsrc (qb2l_mEq_trans hTT (qb2l_mEq_symm hPt))


/-! ## Rodrigues unitarity: scalar and dagger helpers -/

theorem qb2l_mScale_gZero {n : Nat} (A : GMat n) :
    mEq (mScale gZero A) (mZero n) :=
  fun i j => bt3_gMul_zero_l (A i j)

theorem qb2l_gConj_gNeg (x : GaussianRat) : gEq (gConj (gNeg x)) (gNeg (gConj x)) :=
  bt3_gEq_refl _

theorem qb2l_gOfRat_sub_one (C : RatV3) :
    gEq (gOfRat (qSub C qOne)) (gSub (gOfRat C) gOne) := by
  constructor
  · exact qEq_refl (qSub C qOne)
  · show qEq qZero (qAdd qZero (qNeg qZero))
    decide

theorem qb2l_P3_dagger {n : Nat} (X : GMat n) (hHX : mEq (dagger X) X)
    (p q r : GaussianRat) :
    mEq (dagger (P3 X p q r)) (P3 X (gConj p) (gConj q) (gConj r)) := by
  have hdX2 : mEq (dagger (mMul X X)) (mMul X X) :=
    qb2l_mEq_trans (qb2l_dagger_mMul X X) (qb2l_mMul_congr hHX hHX)
  have e1 : mEq (dagger (P3 X p q r))
      (mAdd (dagger (mAdd (mScale p (mOne n)) (mScale q X))) (dagger (mScale r (mMul X X)))) :=
    qb2l_dagger_add _ _
  have e2 : mEq (mAdd (dagger (mAdd (mScale p (mOne n)) (mScale q X))) (dagger (mScale r (mMul X X))))
      (mAdd (mAdd (dagger (mScale p (mOne n))) (dagger (mScale q X))) (dagger (mScale r (mMul X X)))) :=
    qb2l_mAdd_congr (qb2l_dagger_add _ _) (qb2l_mEq_refl _)
  have e3a : mEq (dagger (mScale p (mOne n))) (mScale (gConj p) (mOne n)) :=
    qb2l_mEq_trans (qb2l_dagger_scale p (mOne n)) (qb2l_mScale_congr (bt3_gEq_refl _) qb2l_dagger_mOne)
  have e3b : mEq (dagger (mScale q X)) (mScale (gConj q) X) :=
    qb2l_mEq_trans (qb2l_dagger_scale q X) (qb2l_mScale_congr (bt3_gEq_refl _) hHX)
  have e3c : mEq (dagger (mScale r (mMul X X))) (mScale (gConj r) (mMul X X)) :=
    qb2l_mEq_trans (qb2l_dagger_scale r (mMul X X)) (qb2l_mScale_congr (bt3_gEq_refl _) hdX2)
  have e3 : mEq (mAdd (mAdd (dagger (mScale p (mOne n))) (dagger (mScale q X))) (dagger (mScale r (mMul X X))))
      (mAdd (mAdd (mScale (gConj p) (mOne n)) (mScale (gConj q) X)) (mScale (gConj r) (mMul X X))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr e3a e3b) e3c
  exact qb2l_mEq_trans e1 (qb2l_mEq_trans e2 e3)

theorem qb2l_Qc_zero (C S : RatV3) :
    gEq (gAdd (gAdd (gMul gOne (gNeg (gMul gI (gOfRat S)))) (gMul (gMul gI (gOfRat S)) gOne))
              (gAdd (gMul (gMul gI (gOfRat S)) (gOfRat (qSub C qOne)))
                    (gMul (gOfRat (qSub C qOne)) (gNeg (gMul gI (gOfRat S)))))) gZero :=
  gRing_eq (fun i => if i = 0 then gOfRat (qSub C qOne) else gMul gI (gOfRat S))
    (RExpr.add
      (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.neg (RExpr.var 1)))
                 (RExpr.mul (RExpr.var 1) (RExpr.const 1)))
      (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 0))
                 (RExpr.mul (RExpr.var 0) (RExpr.neg (RExpr.var 1)))))
    (RExpr.const 0) rfl


/-! ## the Rc coefficient: Rc = C^2 + S^2 - 1 -/

theorem qb2l_Rc_eq (C S : RatV3) :
    gEq (gAdd (gAdd (gMul gOne (gOfRat (qSub C qOne))) (gMul (gMul gI (gOfRat S)) (gNeg (gMul gI (gOfRat S))))) (gAdd (gMul (gOfRat (qSub C qOne)) gOne) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))))) (gSub (gAdd (gMul (gOfRat C) (gOfRat C)) (gMul (gOfRat S) (gOfRat S))) gOne) := by
  have h1 : gEq (gAdd (gAdd (gMul gOne (gOfRat (qSub C qOne))) (gMul (gMul gI (gOfRat S)) (gNeg (gMul gI (gOfRat S))))) (gAdd (gMul (gOfRat (qSub C qOne)) gOne) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))))) (gAdd (gAdd (gAdd (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne)))) (gNeg (gMul (gMul gI (gOfRat S)) (gMul gI (gOfRat S))))) :=
    gRing_eq (fun i => if i = 0 then gOfRat (qSub C qOne) else gMul gI (gOfRat S))
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.const 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 1))))
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 0))))
      (RExpr.add
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
        (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl
  have h2 : gEq (gAdd (gAdd (gAdd (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne)))) (gNeg (gMul (gMul gI (gOfRat S)) (gMul gI (gOfRat S))))) (gAdd (gAdd (gAdd (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne)))) (gOfRat (qMul S S))) :=
    bt3_gAdd_congr (bt3_gEq_refl _) (qb2l_neg_iS_sq S)
  have ha : gEq (gOfRat (qSub C qOne)) (gSub (gOfRat C) gOne) := qb2l_gOfRat_sub_one C
  have k1 : gEq (gAdd (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gAdd (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) := bt3_gAdd_congr ha ha
  have k2 : gEq (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gMul (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) := bt3_gMul_congr ha ha
  have k3 : gEq (gAdd (gAdd (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne)))) (gAdd (gAdd (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) (gMul (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne))) :=
    bt3_gAdd_congr k1 k2
  have h3 : gEq (gAdd (gAdd (gAdd (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne)))) (gOfRat (qMul S S))) (gAdd (gAdd (gAdd (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) (gMul (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne))) (gOfRat (qMul S S))) := bt3_gAdd_congr k3 (bt3_gEq_refl _)
  have hsym : gEq (gOfRat (qMul S S)) (gMul (gOfRat S) (gOfRat S)) :=
    bt3_gEq_symm (Qubiticks.QB2.qb2_gMul_gOfRat S S)
  have h4 : gEq (gAdd (gAdd (gAdd (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) (gMul (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne))) (gOfRat (qMul S S))) (gAdd (gAdd (gAdd (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) (gMul (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne))) (gMul (gOfRat S) (gOfRat S))) := bt3_gAdd_congr (bt3_gEq_refl _) hsym
  have h5 : gEq (gAdd (gAdd (gAdd (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne)) (gMul (gSub (gOfRat C) gOne) (gSub (gOfRat C) gOne))) (gMul (gOfRat S) (gOfRat S))) (gSub (gAdd (gMul (gOfRat C) (gOfRat C)) (gMul (gOfRat S) (gOfRat S))) gOne) :=
    gRing_eq (fun i => if i = 0 then gOfRat C else gOfRat S)
      (RExpr.add
        (RExpr.add (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.var 0) (RExpr.const 1)))
                   (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1)) (RExpr.sub (RExpr.var 0) (RExpr.const 1))))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      (RExpr.sub
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
        (RExpr.const 1)) rfl
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 (bt3_gEq_trans h4 h5)))

theorem qb2l_Rc_zero (C S : RatV3) (hCS : qEq (qAdd (qMul C C) (qMul S S)) qOne) :
    gEq (gAdd (gAdd (gMul gOne (gOfRat (qSub C qOne))) (gMul (gMul gI (gOfRat S)) (gNeg (gMul gI (gOfRat S))))) (gAdd (gMul (gOfRat (qSub C qOne)) gOne) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))))) gZero := by
  refine bt3_gEq_trans (qb2l_Rc_eq C S) ?_
  have hin : gEq (gAdd (gMul (gOfRat C) (gOfRat C)) (gMul (gOfRat S) (gOfRat S)))
      (gOfRat (qAdd (qMul C C) (qMul S S))) :=
    bt3_gEq_trans
      (bt3_gAdd_congr (Qubiticks.QB2.qb2_gMul_gOfRat C C) (Qubiticks.QB2.qb2_gMul_gOfRat S S))
      (qb2l_gOfRat_add (qMul C C) (qMul S S))
  have hs1 : gEq (gSub (gAdd (gMul (gOfRat C) (gOfRat C)) (gMul (gOfRat S) (gOfRat S))) gOne) (gSub (gOfRat (qAdd (qMul C C) (qMul S S))) gOne) :=
    bt3_gAdd_congr hin (bt3_gEq_refl (gNeg gOne))
  have hs2 : gEq (gSub (gOfRat (qAdd (qMul C C) (qMul S S))) gOne) (gSub (gOfRat qOne) gOne) :=
    bt3_gAdd_congr (Qubiticks.QB2.qb2_gOfRat_congr hCS) (bt3_gEq_refl (gNeg gOne))
  have hs3 : gEq (gSub (gOfRat qOne) gOne) (gSub gOne gOne) := bt3_gEq_refl _
  exact bt3_gEq_trans hs1 (bt3_gEq_trans hs2 (bt3_gEq_trans hs3 (bt3_gSub_self gOne)))

theorem QB2L_rodrigues_unitary : QB2L_rodrigues_unitary_stmt := by
  intro X hH h3 C S hCS
  have hHX : mEq (dagger X) X := fun i j => bt3_gEq_symm (hH i j)
  have hU : mEq (Ugen X C S) (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne))) := by
    have e0 : mEq (mAdd (mSub (mOne 11) (mScale gI (mScale (gOfRat S) X))) (mScale (gOfRat (qSub C qOne)) (mMul X X)))
        (mAdd (mAdd (mOne 11) (mNeg (mScale gI (mScale (gOfRat S) X)))) (mScale (gOfRat (qSub C qOne)) (mMul X X))) :=
      qb2l_mEq_refl _
    have e1 : mEq (mAdd (mAdd (mOne 11) (mNeg (mScale gI (mScale (gOfRat S) X)))) (mScale (gOfRat (qSub C qOne)) (mMul X X)))
        (mAdd (mAdd (mOne 11) (mNeg (mScale (gMul gI (gOfRat S)) X))) (mScale (gOfRat (qSub C qOne)) (mMul X X))) :=
      qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl (mOne 11))
        (qb2l_mNeg_congr (qb2l_mEq_symm (qb2l_mScale_assoc gI (gOfRat S) X)))) (qb2l_mEq_refl _)
    have e2 : mEq (mAdd (mAdd (mOne 11) (mNeg (mScale (gMul gI (gOfRat S)) X))) (mScale (gOfRat (qSub C qOne)) (mMul X X)))
        (mAdd (mAdd (mOne 11) (mScale (gNeg (gMul gI (gOfRat S))) X)) (mScale (gOfRat (qSub C qOne)) (mMul X X))) :=
      qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl (mOne 11))
        (qb2l_mEq_symm (qb2l_mScale_neg (gMul gI (gOfRat S)) X))) (qb2l_mEq_refl _)
    have e3 : mEq (mAdd (mAdd (mOne 11) (mScale (gNeg (gMul gI (gOfRat S))) X)) (mScale (gOfRat (qSub C qOne)) (mMul X X)))
        (mAdd (mAdd (mScale gOne (mOne 11)) (mScale (gNeg (gMul gI (gOfRat S))) X)) (mScale (gOfRat (qSub C qOne)) (mMul X X))) :=
      qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mScale_one (mOne 11))) (qb2l_mEq_refl _)) (qb2l_mEq_refl _)
    exact qb2l_mEq_trans e0 (qb2l_mEq_trans e1 (qb2l_mEq_trans e2 e3))
  have hdP : mEq (dagger (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne))))
      (P3 X (gConj gOne) (gConj (gNeg (gMul gI (gOfRat S)))) (gConj (gOfRat (qSub C qOne)))) :=
    qb2l_P3_dagger X hHX gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne))
  have hbconj : gEq (gConj (gNeg (gMul gI (gOfRat S)))) (gMul gI (gOfRat S)) :=
    bt3_gEq_trans (qb2l_gConj_gNeg (gMul gI (gOfRat S)))
      (bt3_gEq_trans (bt3_gNeg_congr (qb2l_gConj_iS S)) (qb2l_gNeg_gNeg (gMul gI (gOfRat S))))
  have hAconj : gEq (gConj (gOfRat (qSub C qOne))) (gOfRat (qSub C qOne)) := qb2l_gConj_gOfRat (qSub C qOne)
  have hdP2 : mEq (dagger (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne)))) (P3 X gOne (gMul gI (gOfRat S)) (gOfRat (qSub C qOne))) :=
    qb2l_mEq_trans hdP (qb2l_P3_congr X qb2l_gConj_gOne hbconj hAconj)
  have hPromise := qb2l_P3_mul X h3 gOne (gMul gI (gOfRat S)) (gOfRat (qSub C qOne)) gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne))
  have hQ : gEq (gAdd (gAdd (gMul gOne (gNeg (gMul gI (gOfRat S)))) (gMul (gMul gI (gOfRat S)) gOne)) (gAdd (gMul (gMul gI (gOfRat S)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gNeg (gMul gI (gOfRat S)))))) gZero :=
    qb2l_Qc_zero C S
  have hR : gEq (gAdd (gAdd (gMul gOne (gOfRat (qSub C qOne))) (gMul (gMul gI (gOfRat S)) (gNeg (gMul gI (gOfRat S))))) (gAdd (gMul (gOfRat (qSub C qOne)) gOne) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))))) gZero :=
    qb2l_Rc_zero C S hCS
  have hP3eq : mEq
      (P3 X (gMul gOne gOne)
        (gAdd (gAdd (gMul gOne (gNeg (gMul gI (gOfRat S)))) (gMul (gMul gI (gOfRat S)) gOne)) (gAdd (gMul (gMul gI (gOfRat S)) (gOfRat (qSub C qOne))) (gMul (gOfRat (qSub C qOne)) (gNeg (gMul gI (gOfRat S))))))
        (gAdd (gAdd (gMul gOne (gOfRat (qSub C qOne))) (gMul (gMul gI (gOfRat S)) (gNeg (gMul gI (gOfRat S))))) (gAdd (gMul (gOfRat (qSub C qOne)) gOne) (gMul (gOfRat (qSub C qOne)) (gOfRat (qSub C qOne))))))
      (P3 X gOne gZero gZero) :=
    qb2l_P3_congr X (bt3_gMul_one_l gOne) hQ hR
  have t1 : mEq (P3 X gOne gZero gZero) (mAdd (mAdd (mOne 11) (mZero 11)) (mZero 11)) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mScale_one (mOne 11)) (qb2l_mScale_gZero X))
      (qb2l_mScale_gZero (mMul X X))
  have t2 : mEq (mAdd (mAdd (mOne 11) (mZero 11)) (mZero 11)) (mOne 11) :=
    qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_zero_r (mOne 11)) (qb2l_mEq_refl (mZero 11)))
      (qb2l_mAdd_zero_r (mOne 11))
  have hz : mEq (P3 X gOne gZero gZero) (mOne 11) := qb2l_mEq_trans t1 t2
  have c1 : mEq (mMul (dagger (Ugen X C S)) (Ugen X C S))
      (mMul (dagger (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne)))) (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne)))) :=
    qb2l_mMul_congr (qb2l_dagger_congr hU) hU
  have c2 : mEq (mMul (dagger (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne)))) (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne))))
      (mMul (P3 X gOne (gMul gI (gOfRat S)) (gOfRat (qSub C qOne))) (P3 X gOne (gNeg (gMul gI (gOfRat S))) (gOfRat (qSub C qOne)))) :=
    qb2l_mMul_congr hdP2 (qb2l_mEq_refl _)
  exact qb2l_mEq_trans c1 (qb2l_mEq_trans c2 (qb2l_mEq_trans hPromise (qb2l_mEq_trans hP3eq hz)))


/-! ## the dark kernel is fixed by the spin-1 rotation -/

def col11 (v : Fin 11 → GaussianRat) : GMat 11 :=
  fun a b => if b = (0 : Fin 11) then v a else gZero

theorem qb2l_col11_0 (v : Fin 11 → GaussianRat) (i : Fin 11) :
    gEq (col11 v i (0 : Fin 11)) (v i) := by
  show gEq (if (0 : Fin 11) = (0 : Fin 11) then v i else gZero) (v i)
  rw [qb2l_if_pos rfl]
  exact bt3_gEq_refl (v i)

theorem qb2l_col11_ne (v : Fin 11 → GaussianRat) (i j : Fin 11) (hj : j ≠ (0 : Fin 11)) :
    gEq (col11 v i j) gZero := by
  show gEq (if j = (0 : Fin 11) then v i else gZero) gZero
  rw [qb2l_if_neg hj]
  exact bt3_gEq_refl gZero

theorem qb2l_appM_gsum (A : GMat 11) (v : Fin 11 → GaussianRat) (i : Fin 11) :
    appM A v i = qb1_gsum ((List.finRange 11).map (fun k => gMul (A i k) (v k))) := by
  dsimp only [appM, qb1_gsum]
  exact (List.foldr_map).symm

theorem qb2l_appM_col11 (A : GMat 11) (v : Fin 11 → GaussianRat) (i : Fin 11) :
    gEq (appM A v i) (mMul A (col11 v) i 0) := by
  rw [qb2l_appM_gsum A v i]
  have h2 : gEq (qb1_gsum ((List.finRange 11).map (fun k => gMul (A i k) (v k))))
      (qb1_gsum ((List.finRange 11).map (fun k => gMul (A i k) (col11 v k (0 : Fin 11))))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      bt3_gMul_congr (bt3_gEq_refl _) (bt3_gEq_symm (qb2l_col11_0 v k)))
  rw [qb2l_mMul_entry A (col11 v) i 0]
  exact h2

theorem qb2l_mMul_col11_zero (X : GMat 11) (v : Fin 11 → GaussianRat)
    (hv : ∀ i, gEq (appM X v i) gZero) :
    mEq (mMul X (col11 v)) (mZero 11) := by
  intro i j
  rw [qb2l_mMul_entry X (col11 v) i j]
  by_cases hj : j = (0 : Fin 11)
  · subst hj
    have e1 : gEq (qb1_gsum ((List.finRange 11).map (fun k => gMul (X i k) (col11 v k 0))))
        (appM X v i) := by
      have h := qb2l_appM_col11 X v i
      rw [qb2l_mMul_entry X (col11 v) i 0] at h
      exact bt3_gEq_symm h
    exact bt3_gEq_trans e1 (hv i)
  · have e1 : gEq (qb1_gsum ((List.finRange 11).map (fun k => gMul (X i k) (col11 v k j))))
        (qb1_gsum ((List.finRange 11).map (fun _ => gZero))) :=
      qb1_gsum_congr _ _ _ (fun k _ => bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (qb2l_col11_ne v k j hj)) (bt3_gMul_zero_r (X i k)))
    exact bt3_gEq_trans e1 (qb1_gsum_zero (List.finRange 11))

theorem QB2L_rodrigues_fix : QB2L_rodrigues_fix_stmt := by
  intro X hH h3 C S hCS v hv i
  have hWX : mEq (mMul X (col11 v)) (mZero 11) := qb2l_mMul_col11_zero X v hv
  have hWX2 : mEq (mMul (mMul X X) (col11 v)) (mZero 11) :=
    qb2l_mEq_trans (qb2l_mMul_assoc X X (col11 v))
      (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl X) hWX) (qb2l_mMul_zero_r X))
  have hneg0 : mEq (mNeg (mZero 11)) (mZero 11) := fun a b => bt3_gNeg_zero
  have hU : mEq (mMul (Ugen X C S) (col11 v)) (col11 v) := by
    have kB : mEq (mMul (mScale gI (mScale (gOfRat S) X)) (col11 v)) (mZero 11) :=
      qb2l_mEq_trans (qb2l_mMul_scale_l gI (mScale (gOfRat S) X) (col11 v))
        (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_scale_l (gOfRat S) X (col11 v)))
          (qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mScale_assoc gI (gOfRat S) (mMul X (col11 v))))
            (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hWX) (qb2l_mScale_zero _))))
    have kD : mEq (mMul (mScale (gOfRat (qSub C qOne)) (mMul X X)) (col11 v)) (mZero 11) :=
      qb2l_mEq_trans (qb2l_mMul_scale_l (gOfRat (qSub C qOne)) (mMul X X) (col11 v))
        (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hWX2) (qb2l_mScale_zero _))
    have kInner : mEq (mMul (mSub (mOne 11) (mScale gI (mScale (gOfRat S) X))) (col11 v))
        (mAdd (col11 v) (mNeg (mMul (mScale gI (mScale (gOfRat S) X)) (col11 v)))) :=
      qb2l_mEq_trans (qb2l_mEq_refl _)
        (qb2l_mEq_trans (qb2l_mMul_add_l (mOne 11) (mNeg (mScale gI (mScale (gOfRat S) X))) (col11 v))
          (qb2l_mAdd_congr (qb2l_mMul_mOne_l (col11 v))
            (qb2l_mMul_neg_l (mScale gI (mScale (gOfRat S) X)) (col11 v))))
    have s1 : mEq (mAdd (mAdd (col11 v) (mNeg (mMul (mScale gI (mScale (gOfRat S) X)) (col11 v))))
          (mMul (mScale (gOfRat (qSub C qOne)) (mMul X X)) (col11 v)))
        (mAdd (mAdd (col11 v) (mNeg (mZero 11))) (mZero 11)) :=
      qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl (col11 v)) (qb2l_mNeg_congr kB)) kD
    have s2 : mEq (mAdd (mAdd (col11 v) (mNeg (mZero 11))) (mZero 11))
        (mAdd (mAdd (col11 v) (mZero 11)) (mZero 11)) :=
      qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl (col11 v)) hneg0) (qb2l_mEq_refl (mZero 11))
    have s3 : mEq (mAdd (mAdd (col11 v) (mZero 11)) (mZero 11)) (col11 v) :=
      qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mAdd_zero_r (col11 v)) (qb2l_mEq_refl (mZero 11)))
        (qb2l_mAdd_zero_r (col11 v))
    refine qb2l_mEq_trans (qb2l_mMul_add_l (mSub (mOne 11) (mScale gI (mScale (gOfRat S) X)))
      (mScale (gOfRat (qSub C qOne)) (mMul X X)) (col11 v)) ?_
    refine qb2l_mEq_trans (qb2l_mAdd_congr kInner (qb2l_mEq_refl _)) ?_
    exact qb2l_mEq_trans s1 (qb2l_mEq_trans s2 s3)
  have h1 : gEq (appM (Ugen X C S) v i) (mMul (Ugen X C S) (col11 v) i 0) :=
    qb2l_appM_col11 (Ugen X C S) v i
  have h2 : gEq (mMul (Ugen X C S) (col11 v) i 0) (col11 v i 0) := hU i 0
  have h3 : gEq (col11 v i 0) (v i) := qb2l_col11_0 v i
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 h3)

end QB2Ladder
end Qubiticks