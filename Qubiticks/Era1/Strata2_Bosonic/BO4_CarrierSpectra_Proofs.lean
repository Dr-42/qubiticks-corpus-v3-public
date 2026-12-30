import Qubiticks.Era1.Strata2_Bosonic.BO4_CarrierSpectra_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_CutMul_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.4 — CARRIER SPECTRA PROOFS.

The exact finite invariants of the 26-dimensional carrier are established here:
the twist-sign counts and moments, the physical theta-star deformation, the
minimal-completion block spectrum with its total trace, trace-square and
determinant, and the abstract 16-dimensional Schur mediation.

The electroweak rank certificate is proved under the block-form and
photon-kernel hypotheses that are the statements of the already-committed
BO.0 carrier tier; those hypotheses are the exact interface consumed here.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO4

open Qubiticks.BO0
open Qubiticks.QB0

/-! ## Share algebra helpers -/

theorem bo4_qsumL_congr {α : Type} (f g : α -> RatV3) :
    ∀ L : List α, (∀ x ∈ L, qEq (f x) (g x)) ->
      qEq (qsumL (L.map f)) (qsumL (L.map g))
  | [], _ => qEq_refl qZero
  | x :: xs, h => by
      have hx : qEq (f x) (g x) := h x List.mem_cons_self
      have hxs : ∀ y ∈ xs, qEq (f y) (g y) :=
        fun y hy => h y (List.mem_cons_of_mem x hy)
      exact qEq_congr_add hx (bo4_qsumL_congr f g xs hxs)

theorem bo4_qsumL_append_map {α : Type} (f : α -> RatV3) (a b : List α) :
    qEq (qsumL ((a ++ b).map f))
      (qAdd (qsumL (a.map f)) (qsumL (b.map f))) := by
  induction a with
  | nil => exact qEq_symm (qZero_add (qsumL (b.map f)))
  | cons x xs ih =>
      exact qEq_trans (qEq_congr_add (qEq_refl (f x)) ih)
        (qEq_symm (qAdd_assoc (f x) (qsumL (xs.map f)) (qsumL (b.map f))))

theorem bo4_qsumL_map_mul {α : Type} (c : RatV3) :
    ∀ (L : List α) (f : α -> RatV3),
      qEq (qsumL (L.map (fun t => qMul c (f t))))
        (qMul c (qsumL (L.map f)))
  | [], _ => qEq_symm (qMul_zero c)
  | x :: xs, f => by
      have hIH := bo4_qsumL_map_mul c xs f
      have hsplit : qEq (qsumL ((x :: xs).map (fun t => qMul c (f t))))
          (qAdd (qMul c (f x)) (qMul c (qsumL (xs.map f)))) :=
        qEq_congr_add (qEq_refl _) hIH
      have hdist := qMul_distrib c (f x) (qsumL (xs.map f))
      exact qEq_trans hsplit (qEq_symm hdist)

theorem bo4_qsumL_zero_of {α : Type} :
    ∀ (L : List α) (f : α -> RatV3), (∀ x ∈ L, qEq (f x) qZero) ->
      qEq (qsumL (L.map f)) qZero
  | [], _, _ => qEq_refl qZero
  | x :: xs, f, h => by
      have hx : qEq (f x) qZero := h x List.mem_cons_self
      have hxs : ∀ y ∈ xs, qEq (f y) qZero :=
        fun y hy => h y (List.mem_cons_of_mem x hy)
      exact qEq_trans (qEq_congr_add hx (bo4_qsumL_zero_of xs f hxs))
        (qZero_add qZero)

theorem bo4_qsumF4_expand (f : Fin 4 -> RatV3) :
    qsumF4 f = qAdd (f 0) (qAdd (f 1) (qAdd (f 2) (qAdd (f 3) qZero))) := rfl

theorem bo4_qsumF4_congr (f g : Fin 4 -> RatV3)
    (h : ∀ a : Fin 4, qEq (f a) (g a)) :
    qEq (qsumF4 f) (qsumF4 g) := by
  unfold qsumF4
  exact bo4_qsumL_congr f g (List.finRange 4) (fun a _ => h a)

theorem bo4_qsumF4_mul (c : RatV3) (f : Fin 4 -> RatV3) :
    qEq (qsumF4 (fun a => qMul c (f a))) (qMul c (qsumF4 f)) := by
  unfold qsumF4
  exact bo4_qsumL_map_mul c (List.finRange 4) f

theorem bo4_qMul_eq_zero_of_nonzero {a b : RatV3} (ha : ¬ qEq a qZero)
    (h : qEq (qMul a b) qZero) : qEq b qZero := by
  have han : a.num ≠ 0 := fun h0 => ha ((qEq_zero_iff a).mpr h0)
  have hprod : a.num * b.num = 0 := by
    have h' := (qEq_zero_iff (qMul a b)).mp h
    simpa [qMul] using h'
  have hbn : b.num = 0 := by
    rcases Int.mul_eq_zero.mp hprod with h0 | h0
    · exact absurd h0 han
    · exact h0
  exact (qEq_zero_iff b).mpr hbn

theorem bo4_qMul_nonzero {a b : RatV3} (ha : ¬ qEq a qZero) (hb : ¬ qEq b qZero) :
    ¬ qEq (qMul a b) qZero := by
  intro h
  have han : a.num ≠ 0 := fun h0 => ha ((qEq_zero_iff a).mpr h0)
  have hbn : b.num ≠ 0 := fun h0 => hb ((qEq_zero_iff b).mpr h0)
  have hprod : a.num * b.num = 0 := by
    have h' := (qEq_zero_iff (qMul a b)).mp h
    simpa [qMul] using h'
  rcases Int.mul_eq_zero.mp hprod with h0 | h0
  · exact han h0
  · exact hbn h0

theorem bo4_qMul_left_cancel {a b c : RatV3} (ha : ¬ qEq a qZero)
    (h : qEq (qMul a b) (qMul a c)) : qEq b c := by
  have han : a.num ≠ 0 := fun h0 => ha ((qEq_zero_iff a).mpr h0)
  have haden : (a.den : Int) ≠ 0 := qDen_ne_zero a
  have hprodne : a.num * (a.den : Int) ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact han h1
    · exact haden h1
  have h' : (b.num * (c.den : Int)) * (a.num * (a.den : Int))
      = (c.num * (b.den : Int)) * (a.num * (a.den : Int)) := by
    have hh := h
    simp only [qEq, qMul, Int.natCast_mul] at hh
    calc (b.num * (c.den : Int)) * (a.num * (a.den : Int))
        = (a.num * b.num) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
      _ = (a.num * c.num) * ((a.den : Int) * (b.den : Int)) := hh
      _ = (c.num * (b.den : Int)) * (a.num * (a.den : Int)) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hprodne h'

theorem bo4_qAdd_neg_eq_zero {a b : RatV3} (h : qEq (qAdd a (qNeg b)) qZero) :
    qEq a b := by
  have hh := h
  simp only [qEq, qAdd, qNeg, qZero, Int.natCast_mul, Int.natCast_one,
    Int.mul_one, Int.zero_mul, Int.mul_zero, Int.neg_mul] at hh
  unfold qEq
  omega

theorem bo4_qAdd_left_mid (a b c x : RatV3) (h : qEq (qAdd a b) c) :
    qEq (qAdd a (qAdd x b)) (qAdd c x) := by
  refine qEq_trans (qEq_symm (qAdd_assoc a x b)) ?_
  refine qEq_trans (qEq_congr_add (qAdd_comm a x) (qEq_refl b)) ?_
  refine qEq_trans (qAdd_assoc x a b) ?_
  refine qEq_trans (qEq_congr_add (qEq_refl x) h) ?_
  exact qAdd_comm x c

theorem bo4_qMul_front (a b c : RatV3) :
    qEq (qMul a (qMul b c)) (qMul b (qMul a c)) := by
  refine qEq_trans (qEq_symm (qMul_assoc a b c)) ?_
  refine qEq_trans (qEq_congr_mul (qMul_comm a b) (qEq_refl c)) ?_
  exact qMul_assoc b a c

theorem bo4_qsum4_pos0 (X : RatV3) :
    qEq (qAdd X (qAdd qZero (qAdd qZero (qAdd qZero qZero)))) X := by
  refine qEq_trans (qEq_congr_add (qEq_refl X) ?_) (qAdd_zero X)
  exact qEq_trans (qZero_add (qAdd qZero (qAdd qZero qZero)))
    (qEq_trans (qZero_add (qAdd qZero qZero)) (qZero_add qZero))

theorem bo4_qsum4_pos1 (X : RatV3) :
    qEq (qAdd qZero (qAdd X (qAdd qZero (qAdd qZero qZero)))) X := by
  have htail : qEq (qAdd qZero (qAdd qZero qZero)) qZero :=
    qEq_trans (qZero_add (qAdd qZero qZero)) (qZero_add qZero)
  have hinner : qEq (qAdd X (qAdd qZero (qAdd qZero qZero))) X :=
    qAdd_zero_of_qEq htail
  exact qEq_trans (qEq_congr_add (qEq_refl qZero) hinner) (qZero_add X)

theorem bo4_qsum4_pos23 (X Y : RatV3) :
    qEq (qAdd qZero (qAdd qZero (qAdd X (qAdd Y qZero)))) (qAdd X Y) := by
  have hinner : qEq (qAdd X (qAdd Y qZero)) (qAdd X Y) :=
    qEq_congr_add (qEq_refl X) (qAdd_zero Y)
  have h2 : qEq (qAdd qZero (qAdd qZero (qAdd X (qAdd Y qZero))))
      (qAdd qZero (qAdd qZero (qAdd X Y))) :=
    qEq_congr_add (qEq_refl qZero) (qEq_congr_add (qEq_refl qZero) hinner)
  exact qEq_trans h2
    (qEq_trans (qEq_congr_add (qEq_refl qZero) (qZero_add (qAdd X Y)))
      (qZero_add (qAdd X Y)))

theorem bo4_qsum3_pos0 (X : RatV3) :
    qEq (qAdd X (qAdd qZero qZero)) X :=
  qAdd_zero_of_qEq (qAdd_zero qZero)

theorem bo4_qsum3_pos1 (X : RatV3) :
    qEq (qAdd qZero (qAdd X qZero)) X :=
  qEq_trans (qZero_add (qAdd X qZero)) (qAdd_zero X)

theorem bo4_qsum3_pos2 (X : RatV3) :
    qEq (qAdd qZero (qAdd qZero X)) X :=
  qEq_trans (qZero_add (qAdd qZero X)) (qZero_add X)

/-! ## The twist-sign diagonal -/

theorem fSign_pos_count : countPos26 fSign = 19 := by decide

theorem fSign_neg_count : countNeg26 fSign = 7 := by decide

theorem fSign_kind_pos_count : countKind26 fSignKind .plus = 19 := by decide

theorem fSign_kind_neg_count : countKind26 fSignKind .minus = 7 := by decide

theorem fSign_trace : qEq (trace26 fSign) (qOfInt 12) := by decide

theorem fSign_sqSum : qEq (sqSum26 fSign) (qOfInt 26) := by decide

theorem fSign_sqSum_not_82 : ¬ qEq (sqSum26 fSign) (qOfInt 82) := by decide

theorem fSign_invariants : fSign_stmt := by
  unfold fSign_stmt
  exact ⟨fSign_pos_count, fSign_neg_count, fSign_kind_pos_count,
    fSign_kind_neg_count, fSign_trace, fSign_sqSum, fSign_sqSum_not_82⟩

/-! ## The physical theta-star diagonal -/

theorem fSignKind_ne_pole : ∀ i : Fin 26, fSignKind i ≠ DiagKind.pole := by decide

theorem fPhys_eq_fSign_of_ne (thetaStar : RatV3) (i : Fin 26) (h : i.val ≠ 15) :
    qEq (fPhys thetaStar i) (fSign i) := by
  unfold fPhys fSign fPhysKind
  rw [ite_eq_right h]
  cases hk : fSignKind i with
  | plus => exact qEq_refl _
  | minus => exact qEq_refl _
  | pole => exact absurd hk (fSignKind_ne_pole i)

theorem fPhys_at_15 (thetaStar : RatV3) :
    qEq (fPhys thetaStar (15 : Fin 26)) thetaStar := rfl

theorem fSign_at_15 : qEq (fSign (15 : Fin 26)) qOne := by decide

def bo4_allNe15 (l : List (Fin 26)) : Bool := l.all (fun i => decide (i.val ≠ 15))

theorem bo4_pre15_all_ne15 : bo4_allNe15 pre15 = true := by decide

theorem bo4_post10_all_ne15 : bo4_allNe15 post10 = true := by decide

theorem pre15_ne_15 : ∀ i ∈ pre15, i.val ≠ 15 := by
  intro i hi
  have h := (List.all_eq_true.mp bo4_pre15_all_ne15) i hi
  exact of_decide_eq_true h

theorem post10_ne_15 : ∀ i ∈ post10, i.val ≠ 15 := by
  intro i hi
  have h := (List.all_eq_true.mp bo4_post10_all_ne15) i hi
  exact of_decide_eq_true h

theorem fSign_pre_sum : qEq (qsumL (pre15.map fSign)) (qOfInt 3) := by decide

theorem fSign_post_sum : qEq (qsumL (post10.map fSign)) (qOfInt 8) := by decide

theorem fSign_sq_pre_sum :
    qEq (qsumL (pre15.map (fun i => qMul (fSign i) (fSign i)))) (qOfInt 15) := by
  decide

theorem fSign_sq_post_sum :
    qEq (qsumL (post10.map (fun i => qMul (fSign i) (fSign i)))) (qOfInt 10) := by
  decide

theorem qsum26_split (f : Fin 26 -> RatV3) :
    qEq (qsum26 f)
      (qAdd (qsumL (pre15.map f))
        (qAdd (f (15 : Fin 26)) (qsumL (post10.map f)))) := by
  unfold qsum26 all26
  exact bo4_qsumL_append_map f pre15 ((15 : Fin 26) :: post10)

theorem fPhys_count_plus : countKind26 fPhysKind .plus = 18 := by decide

theorem fPhys_count_minus : countKind26 fPhysKind .minus = 7 := by decide

theorem fPhys_count_pole : countKind26 fPhysKind .pole = 1 := by decide

theorem fPhys_trace (thetaStar : RatV3) :
    qEq (trace26 (fPhys thetaStar)) (qAdd (qOfInt 11) thetaStar) := by
  have hsplit := qsum26_split (fPhys thetaStar)
  have hpre : qEq (qsumL (pre15.map (fPhys thetaStar))) (qOfInt 3) := by
    have h1 : qEq (qsumL (pre15.map (fPhys thetaStar)))
        (qsumL (pre15.map fSign)) :=
      bo4_qsumL_congr (fun i => fPhys thetaStar i) fSign pre15
        (fun i hi => fPhys_eq_fSign_of_ne thetaStar i (pre15_ne_15 i hi))
    exact qEq_trans h1 fSign_pre_sum
  have hpost : qEq (qsumL (post10.map (fPhys thetaStar))) (qOfInt 8) := by
    have h1 : qEq (qsumL (post10.map (fPhys thetaStar)))
        (qsumL (post10.map fSign)) :=
      bo4_qsumL_congr (fun i => fPhys thetaStar i) fSign post10
        (fun i hi => fPhys_eq_fSign_of_ne thetaStar i (post10_ne_15 i hi))
    exact qEq_trans h1 fSign_post_sum
  have hmid : qEq
      (qAdd (qsumL (pre15.map (fPhys thetaStar)))
        (qAdd (fPhys thetaStar (15 : Fin 26)) (qsumL (post10.map (fPhys thetaStar)))))
      (qAdd (qOfInt 3) (qAdd thetaStar (qOfInt 8))) :=
    qEq_congr_add hpre (qEq_congr_add (fPhys_at_15 thetaStar) hpost)
  have hfinal : qEq (qAdd (qOfInt 3) (qAdd thetaStar (qOfInt 8)))
      (qAdd (qOfInt 11) thetaStar) :=
    bo4_qAdd_left_mid (qOfInt 3) (qOfInt 8) (qOfInt 11) thetaStar (by decide)
  exact qEq_trans hsplit (qEq_trans hmid hfinal)

theorem fPhys_sqSum (thetaStar : RatV3) :
    qEq (sqSum26 (fPhys thetaStar))
      (qAdd (qOfInt 25) (qMul thetaStar thetaStar)) := by
  have hsplit := qsum26_split (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))
  have hpre : qEq
      (qsumL (pre15.map (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))))
      (qOfInt 15) := by
    have h1 : qEq
        (qsumL (pre15.map (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))))
        (qsumL (pre15.map (fun i => qMul (fSign i) (fSign i)))) := by
      refine bo4_qsumL_congr _ _ pre15 ?_
      intro i hi
      have heq := fPhys_eq_fSign_of_ne thetaStar i (pre15_ne_15 i hi)
      exact qEq_congr_mul heq heq
    exact qEq_trans h1 fSign_sq_pre_sum
  have hpost : qEq
      (qsumL (post10.map (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))))
      (qOfInt 10) := by
    have h1 : qEq
        (qsumL (post10.map (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))))
        (qsumL (post10.map (fun i => qMul (fSign i) (fSign i)))) := by
      refine bo4_qsumL_congr _ _ post10 ?_
      intro i hi
      have heq := fPhys_eq_fSign_of_ne thetaStar i (post10_ne_15 i hi)
      exact qEq_congr_mul heq heq
    exact qEq_trans h1 fSign_sq_post_sum
  have h15 : qEq
      (qMul (fPhys thetaStar (15 : Fin 26)) (fPhys thetaStar (15 : Fin 26)))
      (qMul thetaStar thetaStar) :=
    qEq_congr_mul (fPhys_at_15 thetaStar) (fPhys_at_15 thetaStar)
  have hmid : qEq
      (qAdd (qsumL (pre15.map (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))))
        (qAdd (qMul (fPhys thetaStar (15 : Fin 26)) (fPhys thetaStar (15 : Fin 26)))
          (qsumL (post10.map (fun i => qMul (fPhys thetaStar i) (fPhys thetaStar i))))))
      (qAdd (qOfInt 15) (qAdd (qMul thetaStar thetaStar) (qOfInt 10))) :=
    qEq_congr_add hpre (qEq_congr_add h15 hpost)
  have hfinal : qEq (qAdd (qOfInt 15) (qAdd (qMul thetaStar thetaStar) (qOfInt 10)))
      (qAdd (qOfInt 25) (qMul thetaStar thetaStar)) :=
    bo4_qAdd_left_mid (qOfInt 15) (qOfInt 10) (qOfInt 25)
      (qMul thetaStar thetaStar) (by decide)
  exact qEq_trans hsplit (qEq_trans hmid hfinal)

theorem fPhys_invariants : fPhys_stmt := by
  unfold fPhys_stmt
  exact ⟨fPhys_count_plus, fPhys_count_minus, fPhys_count_pole,
    fPhys_trace, fPhys_sqSum⟩

/-! ## The minimal-completion block spectrum -/

theorem spec26_blocks : spec26_blocks_stmt := by
  unfold spec26_blocks_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> rfl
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

theorem spec26_blocks_dim_sum : blockDimSum spec2Blocks = 12 := by decide

theorem spec26_singletons_length : specSingletonList.length = 14 := by decide

theorem spec26_totals : spec26_totals_stmt := by
  unfold spec26_totals_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem spec26_matrix_trace : qEq (matTrace26 spec26) (qOfInt 12) := by decide

set_option maxRecDepth 10000 in
theorem spec26_matrix_trSq : qEq (matTrSq26 spec26) q327_10 := by decide

theorem spec26_matrix : spec26_matrix_stmt :=
  ⟨spec26_matrix_trace, spec26_matrix_trSq⟩

/-! ## The abstract 16-dimensional Schur mediation -/

theorem fCore_posPos (k : Fin 10) : fCore (posPos k) = qOne := by
  unfold fCore posPos
  have h : k.val < 10 := k.isLt
  rw [ite_eq_left h]

theorem fCore_negPos (j : Fin 6) : fCore (negPos j) = qNeg qOne := by
  unfold fCore negPos
  have h : ¬ (j.val + 10 < 10) := by omega
  rw [ite_eq_right h]

theorem fCore_ten_six : fCore_stmt := by
  unfold fCore_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold fCore
    split <;> decide
  · decide
  · decide

theorem kCompat_positive_vanish : kCompat_positive_vanish_stmt := by
  unfold kCompat_positive_vanish_stmt
  intro V_EM V_S hK k
  have hf : qEq (fCore (posPos k)) qOne := by
    rw [fCore_posPos k]
  exact hK (posPos k) hf

theorem coreSum_split (g : Fin 16 -> RatV3) :
    qEq (coreSum g) (qAdd (posSum g) (negSum g)) := by
  unfold coreSum posSum negSum coreIdxList
  exact bo4_qsumL_append_map g posIdxList negIdxList

theorem schurM_pos_zero : schurM_pos_zero_stmt := by
  unfold schurM_pos_zero_stmt
  intro V_EM V_S hK a
  unfold schurMPos posSum
  refine bo4_qsumL_zero_of posIdxList
    (fun i => qMul (qMul (V_S i a) (fCore i)) (V_EM i)) ?_
  intro i hi
  rcases List.mem_map.mp hi with ⟨k, _hk, rfl⟩
  have hf : qEq (fCore (posPos k)) qOne := by
    rw [fCore_posPos k]
  have hV : qEq (V_EM (posPos k)) qZero := (hK (posPos k) hf).1
  exact qEq_trans (qEq_congr_mul (qEq_refl _) hV) (qMul_zero _)

theorem schurM_neg_six : schurM_neg_six_stmt := by
  unfold schurM_neg_six_stmt
  intro V_EM V_S hK a
  let f : Fin 16 -> RatV3 := fun i => qMul (qMul (V_S i a) (fCore i)) (V_EM i)
  have hsplit : qEq (schurM V_EM V_S a) (qAdd (posSum f) (negSum f)) := by
    unfold schurM
    exact coreSum_split f
  have hpos : qEq (posSum f) qZero := by
    unfold f
    exact schurM_pos_zero V_EM V_S hK a
  have hneg : qEq (negSum f)
      (qsumL ((List.finRange 6).map
        (fun j : Fin 6 =>
          qMul (qMul (V_S (negPos j) a) (qNeg qOne)) (V_EM (negPos j))))) := by
    unfold negSum negIdxList f
    rw [List.map_map]
    refine bo4_qsumL_congr
      (fun j : Fin 6 =>
        qMul (qMul (V_S (negPos j) a) (fCore (negPos j))) (V_EM (negPos j)))
      (fun j : Fin 6 =>
        qMul (qMul (V_S (negPos j) a) (qNeg qOne)) (V_EM (negPos j)))
      (List.finRange 6) ?_
    intro j _
    rw [fCore_negPos j]
  have hmain : qEq (schurM V_EM V_S a) (negSum f) := by
    refine qEq_trans hsplit ?_
    refine qEq_trans (qEq_congr_add hpos (qEq_refl (negSum f))) ?_
    exact qZero_add (negSum f)
  exact qEq_trans hmain hneg

theorem qsum1_mul_one (x : RatV3) :
    qEq (qsumL ((List.finRange 1).map (fun _ : Fin 1 => qMul x qOne))) x := by
  have h1 : qsumL ((List.finRange 1).map (fun _ : Fin 1 => qMul x qOne))
      = qAdd (qMul x qOne) qZero := rfl
  rw [h1]
  exact qEq_trans (qAdd_zero _) (qMul_one x)

theorem schurM_rank_one : schurM_rank_one_stmt := by
  unfold schurM_rank_one_stmt
  intro V_EM V_S
  refine ⟨fun a _ => schurM V_EM V_S a, fun _ => qOne, ?_⟩
  intro a
  exact qEq_symm (qsum1_mul_one (schurM V_EM V_S a))

/-! ## The electroweak Gram rank and nullity certificate -/

/-- The block-form hypothesis of the electroweak Gram matrix, stated as in the
committed BO.0 carrier tier. -/
def ewGramBlockForm (muSq g g' : RatV3) : Prop :=
  ∀ a b : Fin 4, qEq (ewGram muSq g g' a b) (ewBlock muSq g g' a b)

/-- The photon-kernel hypothesis of the electroweak Gram matrix, stated as in
the committed BO.0 carrier tier. -/
def ewGramPhotonKernel (muSq g g' : RatV3) : Prop :=
  ∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') (photonVec g g') a) qZero

theorem mWSq_nonzero (muSq g : RatV3) (hmu : ¬ qEq muSq qZero)
    (hg : ¬ qEq g qZero) : ¬ qEq (mWSq muSq g) qZero := by
  unfold mWSq
  exact bo4_qMul_nonzero (by decide)
    (bo4_qMul_nonzero hmu (bo4_qMul_nonzero hg hg))

theorem ewBlock_00 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 0 0) (mWSq muSq g) := by
  unfold ewBlock mWSq
  rfl

theorem ewBlock_01 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 0 1) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_02 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 0 2) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_03 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 0 3) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_10 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 1 0) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_11 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 1 1) (mWSq muSq g) := by
  unfold ewBlock mWSq
  rfl

theorem ewBlock_12 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 1 2) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_13 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 1 3) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_20 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 2 0) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_21 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 2 1) qZero := by
  unfold ewBlock
  rfl

theorem ewBlock_22 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 2 2) (mWSq muSq g) := by
  unfold ewBlock mWSq
  rfl

theorem ewBlock_23 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 2 3) (qNeg (ewOffD muSq g g')) := by
  unfold ewBlock ewOffD
  rfl

theorem ewBlock_32 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 3 2) (qNeg (ewOffD muSq g g')) := by
  unfold ewBlock ewOffD
  rfl

theorem ewBlock_33 (muSq g g' : RatV3) :
    qEq (ewBlock muSq g g' 3 3) (ewOffE muSq g g') := by
  unfold ewBlock ewOffE
  rfl

theorem matVec4_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (v : Fin 4 -> RatV3) (a : Fin 4) :
    qEq (matVec4 (ewGram muSq g g') v a) (matVec4 (ewBlock muSq g g') v a) := by
  unfold matVec4
  refine bo4_qsumF4_congr _ _ ?_
  intro b
  exact qEq_congr_mul (hblock a b) (qEq_refl (v b))

theorem matVec4_ewBlock_row0 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 0) (qMul (mWSq muSq g) (v 0)) := by
  unfold matVec4
  rw [bo4_qsumF4_expand]
  refine qEq_trans ?_ (bo4_qsum4_pos0 (qMul (mWSq muSq g) (v 0)))
  refine qEq_congr_add ?_ ?_
  · exact qEq_congr_mul (ewBlock_00 muSq g g') (qEq_refl (v 0))
  refine qEq_congr_add ?_ ?_
  · exact qEq_trans (qEq_congr_mul (ewBlock_01 muSq g g') (qEq_refl (v 1)))
      (bt2m_qMul_zero_left (v 1))
  refine qEq_congr_add ?_ ?_
  · exact qEq_trans (qEq_congr_mul (ewBlock_02 muSq g g') (qEq_refl (v 2)))
      (bt2m_qMul_zero_left (v 2))
  exact qEq_congr_add
    (qEq_trans (qEq_congr_mul (ewBlock_03 muSq g g') (qEq_refl (v 3)))
      (bt2m_qMul_zero_left (v 3))) (qEq_refl qZero)

theorem matVec4_ewBlock_row1 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 1) (qMul (mWSq muSq g) (v 1)) := by
  unfold matVec4
  rw [bo4_qsumF4_expand]
  refine qEq_trans ?_ (bo4_qsum4_pos1 (qMul (mWSq muSq g) (v 1)))
  refine qEq_congr_add ?_ ?_
  · exact qEq_trans (qEq_congr_mul (ewBlock_10 muSq g g') (qEq_refl (v 0)))
      (bt2m_qMul_zero_left (v 0))
  refine qEq_congr_add ?_ ?_
  · exact qEq_congr_mul (ewBlock_11 muSq g g') (qEq_refl (v 1))
  refine qEq_congr_add ?_ ?_
  · exact qEq_trans (qEq_congr_mul (ewBlock_12 muSq g g') (qEq_refl (v 2)))
      (bt2m_qMul_zero_left (v 2))
  exact qEq_congr_add
    (qEq_trans (qEq_congr_mul (ewBlock_13 muSq g g') (qEq_refl (v 3)))
      (bt2m_qMul_zero_left (v 3))) (qEq_refl qZero)

theorem matVec4_ewBlock_row2 (muSq g g' : RatV3) (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewBlock muSq g g') v 2)
      (qAdd (qMul (mWSq muSq g) (v 2))
        (qMul (qNeg (ewOffD muSq g g')) (v 3))) := by
  unfold matVec4
  rw [bo4_qsumF4_expand]
  refine qEq_trans ?_ (bo4_qsum4_pos23
    (qMul (mWSq muSq g) (v 2))
    (qMul (qNeg (ewOffD muSq g g')) (v 3)))
  refine qEq_congr_add ?_ ?_
  · exact qEq_trans (qEq_congr_mul (ewBlock_20 muSq g g') (qEq_refl (v 0)))
      (bt2m_qMul_zero_left (v 0))
  refine qEq_congr_add ?_ ?_
  · exact qEq_trans (qEq_congr_mul (ewBlock_21 muSq g g') (qEq_refl (v 1)))
      (bt2m_qMul_zero_left (v 1))
  refine qEq_congr_add ?_ ?_
  · exact qEq_congr_mul (ewBlock_22 muSq g g') (qEq_refl (v 2))
  exact qEq_congr_add
    (qEq_congr_mul (ewBlock_23 muSq g g') (qEq_refl (v 3))) (qEq_refl qZero)

theorem ewGram_row0_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewGram muSq g g') v 0) (qMul (mWSq muSq g) (v 0)) :=
  qEq_trans (matVec4_of_block muSq g g' hblock v 0)
    (matVec4_ewBlock_row0 muSq g g' v)

theorem ewGram_row1_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewGram muSq g g') v 1) (qMul (mWSq muSq g) (v 1)) :=
  qEq_trans (matVec4_of_block muSq g g' hblock v 1)
    (matVec4_ewBlock_row1 muSq g g' v)

theorem ewGram_row2_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (v : Fin 4 -> RatV3) :
    qEq (matVec4 (ewGram muSq g g') v 2)
      (qAdd (qMul (mWSq muSq g) (v 2))
        (qMul (qNeg (ewOffD muSq g g')) (v 3))) :=
  qEq_trans (matVec4_of_block muSq g g' hblock v 2)
    (matVec4_ewBlock_row2 muSq g g' v)

theorem ewGram_kernel_line_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g')
    (hmu : ¬ qEq muSq qZero) (hg : ¬ qEq g qZero)
    (x : Fin 4 -> RatV3)
    (hx : ∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) :
    ∃ t : RatV3, ∀ a : Fin 4, qEq (x a) (qMul t (photonVec g g' a)) := by
  have hc : ¬ qEq (mWSq muSq g) qZero := mWSq_nonzero muSq g hmu hg
  have hg_num : g.num ≠ 0 := fun h0 => hg ((qEq_zero_iff g).mpr h0)
  let q : RatV3 := qInv g hg_num
  let t : RatV3 := qMul (x 3) q
  have hx0 : qEq (x 0) qZero := by
    have hrow := ewGram_row0_of_block muSq g g' hblock x
    have hzero : qEq (qMul (mWSq muSq g) (x 0)) qZero :=
      qEq_trans (qEq_symm hrow) (hx 0)
    exact bo4_qMul_eq_zero_of_nonzero hc hzero
  have hx1 : qEq (x 1) qZero := by
    have hrow := ewGram_row1_of_block muSq g g' hblock x
    have hzero : qEq (qMul (mWSq muSq g) (x 1)) qZero :=
      qEq_trans (qEq_symm hrow) (hx 1)
    exact bo4_qMul_eq_zero_of_nonzero hc hzero
  have hc2 : qEq (qMul (mWSq muSq g) (x 2))
      (qMul (ewOffD muSq g g') (x 3)) := by
    have hrow := ewGram_row2_of_block muSq g g' hblock x
    have hsum : qEq
        (qAdd (qMul (mWSq muSq g) (x 2))
          (qMul (qNeg (ewOffD muSq g g')) (x 3))) qZero :=
      qEq_trans (qEq_symm hrow) (hx 2)
    have hneg : qEq (qMul (qNeg (ewOffD muSq g g')) (x 3))
        (qNeg (qMul (ewOffD muSq g g') (x 3))) :=
      bt2m_qMul_neg_left (ewOffD muSq g g') (x 3)
    have hsum' : qEq
        (qAdd (qMul (mWSq muSq g) (x 2))
          (qNeg (qMul (ewOffD muSq g g') (x 3)))) qZero :=
      qEq_trans (qEq_symm (qEq_congr_add (qEq_refl _) hneg)) hsum
    exact bo4_qAdd_neg_eq_zero hsum'
  have hQ : qEq
      (qMul qQuarter (qMul (qMul muSq (qMul g g)) (x 2)))
      (qMul qQuarter (qMul (qMul muSq (qMul g g')) (x 3))) := by
    have hL : qEq (qMul (mWSq muSq g) (x 2))
        (qMul qQuarter (qMul (qMul muSq (qMul g g)) (x 2))) :=
      qMul_assoc qQuarter (qMul muSq (qMul g g)) (x 2)
    have hR : qEq (qMul (ewOffD muSq g g') (x 3))
        (qMul qQuarter (qMul (qMul muSq (qMul g g')) (x 3))) :=
      qMul_assoc qQuarter (qMul muSq (qMul g g')) (x 3)
    exact qEq_trans (qEq_symm hL) (qEq_trans hc2 hR)
  have hX : qEq (qMul (qMul muSq (qMul g g)) (x 2))
      (qMul (qMul muSq (qMul g g')) (x 3)) :=
    bo4_qMul_left_cancel (by decide) hQ
  have hLm : qEq (qMul (qMul muSq (qMul g g)) (x 2))
      (qMul muSq (qMul (qMul g g) (x 2))) :=
    qMul_assoc muSq (qMul g g) (x 2)
  have hRm : qEq (qMul (qMul muSq (qMul g g')) (x 3))
      (qMul muSq (qMul (qMul g g') (x 3))) :=
    qMul_assoc muSq (qMul g g') (x 3)
  have hM : qEq (qMul muSq (qMul (qMul g g) (x 2)))
      (qMul muSq (qMul (qMul g g') (x 3))) :=
    qEq_trans (qEq_symm hLm) (qEq_trans hX hRm)
  have hA : qEq (qMul (qMul g g) (x 2)) (qMul (qMul g g') (x 3)) :=
    bo4_qMul_left_cancel hmu hM
  have hLg : qEq (qMul (qMul g g) (x 2)) (qMul g (qMul g (x 2))) :=
    qMul_assoc g g (x 2)
  have hRg : qEq (qMul (qMul g g') (x 3)) (qMul g (qMul g' (x 3))) :=
    qMul_assoc g g' (x 3)
  have hG : qEq (qMul g (qMul g (x 2))) (qMul g (qMul g' (x 3))) :=
    qEq_trans (qEq_symm hLg) (qEq_trans hA hRg)
  have hfin : qEq (qMul g (x 2)) (qMul g' (x 3)) :=
    bo4_qMul_left_cancel hg hG
  have hqmul : qEq (qMul q (qMul g (x 2))) (qMul q (qMul g' (x 3))) :=
    qEq_congr_mul (qEq_refl q) hfin
  have hqg : qEq (qMul q g) qOne :=
    qEq_trans (qMul_comm q g) (qMul_inv g hg_num)
  have hLHS1 : qEq (qMul q (qMul g (x 2))) (qMul (qMul q g) (x 2)) :=
    qEq_symm (qMul_assoc q g (x 2))
  have hLHS2 : qEq (qMul (qMul q g) (x 2)) (qMul qOne (x 2)) :=
    qEq_congr_mul hqg (qEq_refl (x 2))
  have hLHS3 : qEq (qMul qOne (x 2)) (x 2) :=
    qEq_trans (qMul_comm qOne (x 2)) (qMul_one (x 2))
  have hLHS : qEq (qMul q (qMul g (x 2))) (x 2) :=
    qEq_trans hLHS1 (qEq_trans hLHS2 hLHS3)
  have hRHS1 : qEq (qMul q (qMul g' (x 3))) (qMul (qMul q g') (x 3)) :=
    qEq_symm (qMul_assoc q g' (x 3))
  have hRHS2 : qEq (qMul (qMul q g') (x 3)) (qMul (qMul g' q) (x 3)) :=
    qEq_congr_mul (qMul_comm q g') (qEq_refl (x 3))
  have hRHS3 : qEq (qMul (qMul g' q) (x 3)) (qMul g' (qMul q (x 3))) :=
    qMul_assoc g' q (x 3)
  have hRHS4 : qEq (qMul g' (qMul q (x 3))) (qMul g' (qMul (x 3) q)) :=
    qEq_congr_mul (qEq_refl g') (qMul_comm q (x 3))
  have hRHS5 : qEq (qMul g' (qMul (x 3) q)) (qMul (qMul (x 3) q) g') :=
    qMul_comm g' (qMul (x 3) q)
  have hRHS : qEq (qMul q (qMul g' (x 3))) (qMul (qMul (x 3) q) g') :=
    qEq_trans hRHS1 (qEq_trans hRHS2 (qEq_trans hRHS3 (qEq_trans hRHS4 hRHS5)))
  have hx2 : qEq (x 2) (qMul t g') :=
    qEq_trans (qEq_symm hLHS) (qEq_trans hqmul hRHS)
  refine ⟨t, ?_⟩
  intro a
  match a with
  | ⟨0, _⟩ =>
      refine qEq_trans hx0 ?_
      exact qEq_symm (qMul_zero t)
  | ⟨1, _⟩ =>
      refine qEq_trans hx1 ?_
      exact qEq_symm (qMul_zero t)
  | ⟨2, _⟩ => exact hx2
  | ⟨3, _⟩ =>
      have hqg2 : qEq (qMul q g) qOne :=
        qEq_trans (qMul_comm q g) (qMul_inv g hg_num)
      have h1 : qEq (qMul t g) (qMul (qMul (x 3) q) g) := qEq_refl _
      have h2 : qEq (qMul (qMul (x 3) q) g) (qMul (x 3) (qMul q g)) :=
        qMul_assoc (x 3) q g
      have h3 : qEq (qMul (x 3) (qMul q g)) (qMul (x 3) qOne) :=
        qEq_congr_mul (qEq_refl (x 3)) hqg2
      have h4 : qEq (qMul (x 3) qOne) (x 3) := qMul_one (x 3)
      exact qEq_symm (qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4)))

theorem matVec4_congr (M : Fin 4 -> Fin 4 -> RatV3) {u v : Fin 4 -> RatV3}
    (h : ∀ b : Fin 4, qEq (u b) (v b)) (a : Fin 4) :
    qEq (matVec4 M u a) (matVec4 M v a) := by
  unfold matVec4
  refine bo4_qsumF4_congr _ _ ?_
  intro b
  exact qEq_congr_mul (qEq_refl (M a b)) (h b)

theorem matVec4_scale (M : Fin 4 -> Fin 4 -> RatV3) (t : RatV3)
    (v : Fin 4 -> RatV3) (a : Fin 4) :
    qEq (matVec4 M (fun b => qMul t (v b)) a) (qMul t (matVec4 M v a)) := by
  unfold matVec4
  have hpoint : ∀ b : Fin 4,
      qEq (qMul (M a b) (qMul t (v b))) (qMul t (qMul (M a b) (v b))) := by
    intro b
    have h1 : qEq (qMul (M a b) (qMul t (v b)))
        (qMul (qMul (M a b) t) (v b)) :=
      qEq_symm (qMul_assoc (M a b) t (v b))
    have h2 : qEq (qMul (qMul (M a b) t) (v b))
        (qMul (qMul t (M a b)) (v b)) :=
      qEq_congr_mul (qMul_comm (M a b) t) (qEq_refl (v b))
    have h3 : qEq (qMul (qMul t (M a b)) (v b))
        (qMul t (qMul (M a b) (v b))) :=
      qMul_assoc t (M a b) (v b)
    exact qEq_trans h1 (qEq_trans h2 h3)
  have h1 : qEq (qsumF4 (fun b => qMul (M a b) (qMul t (v b))))
      (qsumF4 (fun b => qMul t (qMul (M a b) (v b)))) :=
    bo4_qsumF4_congr _ _ hpoint
  have h2 : qEq (qsumF4 (fun b => qMul t (qMul (M a b) (v b))))
      (qMul t (qsumF4 (fun b => qMul (M a b) (v b)))) :=
    bo4_qsumF4_mul t (fun b => qMul (M a b) (v b))
  exact qEq_trans h1 h2

theorem ewGram_photon_line_kernel_of_photon (muSq g g' t : RatV3)
    (hphoton : ewGramPhotonKernel muSq g g') (a : Fin 4) :
    qEq (matVec4 (ewGram muSq g g') (fun b => qMul t (photonVec g g' b)) a)
      qZero := by
  have hscale := matVec4_scale (ewGram muSq g g') t (photonVec g g') a
  have h0 := hphoton a
  have h1 : qEq (qMul t (matVec4 (ewGram muSq g g') (photonVec g g') a))
      (qMul t qZero) :=
    qEq_congr_mul (qEq_refl t) h0
  have h2 : qEq (qMul t qZero) qZero := qMul_zero t
  exact qEq_trans hscale (qEq_trans h1 h2)

theorem ewGram_kernel_iff_of_block_and_photon (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g')
    (hphoton : ewGramPhotonKernel muSq g g')
    (hmu : ¬ qEq muSq qZero) (hg : ¬ qEq g qZero) (x : Fin 4 -> RatV3) :
    (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) ↔
      ∃ t : RatV3, ∀ a : Fin 4, qEq (x a) (qMul t (photonVec g g' a)) := by
  constructor
  · intro hx
    exact ewGram_kernel_line_of_block muSq g g' hblock hmu hg x hx
  · intro h a
    rcases h with ⟨t, ht⟩
    refine qEq_trans (matVec4_congr (ewGram muSq g g') ht a) ?_
    exact ewGram_photon_line_kernel_of_photon muSq g g' t hphoton a

theorem linComb3_row0_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (c : Fin 3 -> RatV3) :
    qEq (linComb3 c (fun j => ewGram muSq g g' 0 (fin4OfFin3 j)))
      (qMul (c 0) (mWSq muSq g)) := by
  unfold linComb3
  have hA : qEq (qMul (c 0) (ewGram muSq g g' 0 (fin4OfFin3 0)))
      (qMul (c 0) (mWSq muSq g)) :=
    qEq_congr_mul (qEq_refl (c 0))
      (qEq_trans (hblock 0 0) (ewBlock_00 muSq g g'))
  have hB : qEq (qMul (c 1) (ewGram muSq g g' 0 (fin4OfFin3 1))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (c 1))
      (qEq_trans (hblock 0 1) (ewBlock_01 muSq g g'))) (qMul_zero (c 1))
  have hC : qEq (qMul (c 2) (ewGram muSq g g' 0 (fin4OfFin3 2))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (c 2))
      (qEq_trans (hblock 0 2) (ewBlock_02 muSq g g'))) (qMul_zero (c 2))
  have hsum : qEq
      (qAdd (qMul (c 0) (ewGram muSq g g' 0 (fin4OfFin3 0)))
        (qAdd (qMul (c 1) (ewGram muSq g g' 0 (fin4OfFin3 1)))
          (qMul (c 2) (ewGram muSq g g' 0 (fin4OfFin3 2)))))
      (qAdd (qMul (c 0) (mWSq muSq g)) (qAdd qZero qZero)) :=
    qEq_congr_add hA (qEq_congr_add hB hC)
  exact qEq_trans hsum (bo4_qsum3_pos0 (qMul (c 0) (mWSq muSq g)))

theorem linComb3_row1_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (c : Fin 3 -> RatV3) :
    qEq (linComb3 c (fun j => ewGram muSq g g' 1 (fin4OfFin3 j)))
      (qMul (c 1) (mWSq muSq g)) := by
  unfold linComb3
  have hA : qEq (qMul (c 0) (ewGram muSq g g' 1 (fin4OfFin3 0))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (c 0))
      (qEq_trans (hblock 1 0) (ewBlock_10 muSq g g'))) (qMul_zero (c 0))
  have hB : qEq (qMul (c 1) (ewGram muSq g g' 1 (fin4OfFin3 1)))
      (qMul (c 1) (mWSq muSq g)) :=
    qEq_congr_mul (qEq_refl (c 1))
      (qEq_trans (hblock 1 1) (ewBlock_11 muSq g g'))
  have hC : qEq (qMul (c 2) (ewGram muSq g g' 1 (fin4OfFin3 2))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (c 2))
      (qEq_trans (hblock 1 2) (ewBlock_12 muSq g g'))) (qMul_zero (c 2))
  have hsum : qEq
      (qAdd (qMul (c 0) (ewGram muSq g g' 1 (fin4OfFin3 0)))
        (qAdd (qMul (c 1) (ewGram muSq g g' 1 (fin4OfFin3 1)))
          (qMul (c 2) (ewGram muSq g g' 1 (fin4OfFin3 2)))))
      (qAdd qZero (qAdd (qMul (c 1) (mWSq muSq g)) qZero)) :=
    qEq_congr_add hA (qEq_congr_add hB hC)
  exact qEq_trans hsum (bo4_qsum3_pos1 (qMul (c 1) (mWSq muSq g)))

theorem linComb3_row2_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') (c : Fin 3 -> RatV3) :
    qEq (linComb3 c (fun j => ewGram muSq g g' 2 (fin4OfFin3 j)))
      (qMul (c 2) (mWSq muSq g)) := by
  unfold linComb3
  have hA : qEq (qMul (c 0) (ewGram muSq g g' 2 (fin4OfFin3 0))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (c 0))
      (qEq_trans (hblock 2 0) (ewBlock_20 muSq g g'))) (qMul_zero (c 0))
  have hB : qEq (qMul (c 1) (ewGram muSq g g' 2 (fin4OfFin3 1))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (c 1))
      (qEq_trans (hblock 2 1) (ewBlock_21 muSq g g'))) (qMul_zero (c 1))
  have hC : qEq (qMul (c 2) (ewGram muSq g g' 2 (fin4OfFin3 2)))
      (qMul (c 2) (mWSq muSq g)) :=
    qEq_congr_mul (qEq_refl (c 2))
      (qEq_trans (hblock 2 2) (ewBlock_22 muSq g g'))
  have hsum : qEq
      (qAdd (qMul (c 0) (ewGram muSq g g' 2 (fin4OfFin3 0)))
        (qAdd (qMul (c 1) (ewGram muSq g g' 2 (fin4OfFin3 1)))
          (qMul (c 2) (ewGram muSq g g' 2 (fin4OfFin3 2)))))
      (qAdd qZero (qAdd qZero (qMul (c 2) (mWSq muSq g)))) :=
    qEq_congr_add hA (qEq_congr_add hB hC)
  exact qEq_trans hsum (bo4_qsum3_pos2 (qMul (c 2) (mWSq muSq g)))

theorem ewGram_first_three_columns_independent_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g')
    (hmu : ¬ qEq muSq qZero) (hg : ¬ qEq g qZero) :
    ∀ c : Fin 3 -> RatV3,
      (∀ i : Fin 4,
        qEq (linComb3 c (fun j => ewGram muSq g g' i (fin4OfFin3 j))) qZero) ->
      qEq (c 0) qZero ∧ qEq (c 1) qZero ∧ qEq (c 2) qZero := by
  intro c hc
  have hcm : ¬ qEq (mWSq muSq g) qZero := mWSq_nonzero muSq g hmu hg
  have h0z : qEq (qMul (mWSq muSq g) (c 0)) qZero := by
    have hz : qEq (qMul (c 0) (mWSq muSq g)) qZero :=
      qEq_trans (qEq_symm (linComb3_row0_of_block muSq g g' hblock c)) (hc 0)
    exact qEq_trans (qEq_symm (qMul_comm (c 0) (mWSq muSq g))) hz
  have h1z : qEq (qMul (mWSq muSq g) (c 1)) qZero := by
    have hz : qEq (qMul (c 1) (mWSq muSq g)) qZero :=
      qEq_trans (qEq_symm (linComb3_row1_of_block muSq g g' hblock c)) (hc 1)
    exact qEq_trans (qEq_symm (qMul_comm (c 1) (mWSq muSq g))) hz
  have h2z : qEq (qMul (mWSq muSq g) (c 2)) qZero := by
    have hz : qEq (qMul (c 2) (mWSq muSq g)) qZero :=
      qEq_trans (qEq_symm (linComb3_row2_of_block muSq g g' hblock c)) (hc 2)
    exact qEq_trans (qEq_symm (qMul_comm (c 2) (mWSq muSq g))) hz
  exact ⟨bo4_qMul_eq_zero_of_nonzero hcm h0z,
    bo4_qMul_eq_zero_of_nonzero hcm h1z,
    bo4_qMul_eq_zero_of_nonzero hcm h2z⟩

theorem ewGram_rel_row2 (muSq g g' : RatV3) :
    qEq (qMul g (ewOffD muSq g g'))
      (qMul g' (mWSq muSq g)) := by
  have hL : qEq (qMul g (ewOffD muSq g g'))
      (qMul qQuarter (qMul muSq (qMul g (qMul g g')))) := by
    unfold ewOffD
    refine qEq_trans (bo4_qMul_front g qQuarter (qMul muSq (qMul g g'))) ?_
    exact qEq_congr_mul (qEq_refl qQuarter) (bo4_qMul_front g muSq (qMul g g'))
  have hR : qEq (qMul g' (mWSq muSq g))
      (qMul qQuarter (qMul muSq (qMul g (qMul g g')))) := by
    unfold mWSq
    refine qEq_trans (bo4_qMul_front g' qQuarter (qMul muSq (qMul g g))) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
      (bo4_qMul_front g' muSq (qMul g g))) ?_
    refine qEq_congr_mul (qEq_refl qQuarter)
      (qEq_congr_mul (qEq_refl muSq) ?_)
    refine qEq_trans (bo4_qMul_front g' g g) ?_
    exact qEq_congr_mul (qEq_refl g) (qMul_comm g' g)
  exact qEq_trans hL (qEq_symm hR)

theorem ewGram_rel_row3 (muSq g g' : RatV3) :
    qEq (qMul g (ewOffE muSq g g'))
      (qMul g' (ewOffD muSq g g')) := by
  have hL : qEq (qMul g (ewOffE muSq g g'))
      (qMul qQuarter (qMul muSq (qMul g (qMul g' g')))) := by
    unfold ewOffE
    refine qEq_trans (bo4_qMul_front g qQuarter (qMul muSq (qMul g' g'))) ?_
    exact qEq_congr_mul (qEq_refl qQuarter) (bo4_qMul_front g muSq (qMul g' g'))
  have hR : qEq (qMul g' (ewOffD muSq g g'))
      (qMul qQuarter (qMul muSq (qMul g (qMul g' g')))) := by
    unfold ewOffD
    refine qEq_trans (bo4_qMul_front g' qQuarter (qMul muSq (qMul g g'))) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl qQuarter)
      (bo4_qMul_front g' muSq (qMul g g'))) ?_
    refine qEq_congr_mul (qEq_refl qQuarter)
      (qEq_congr_mul (qEq_refl muSq) ?_)
    exact bo4_qMul_front g' g g'
  exact qEq_trans hL (qEq_symm hR)

theorem ewGram_column_relation_of_block (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g') :
    ∀ i : Fin 4,
      qEq (qAdd (qMul g (ewGram muSq g g' i 3))
        (qMul g' (ewGram muSq g g' i 2))) qZero := by
  intro i
  match i with
  | ⟨0, _⟩ =>
      have h3 : qEq (ewGram muSq g g' 0 3) qZero :=
        qEq_trans (hblock 0 3) (ewBlock_03 muSq g g')
      have h2 : qEq (ewGram muSq g g' 0 2) qZero :=
        qEq_trans (hblock 0 2) (ewBlock_02 muSq g g')
      refine qEq_trans (qEq_congr_add
        (qEq_trans (qEq_congr_mul (qEq_refl g) h3) (qMul_zero g))
        (qEq_trans (qEq_congr_mul (qEq_refl g') h2) (qMul_zero g'))) ?_
      exact qAdd_zero qZero
  | ⟨1, _⟩ =>
      have h3 : qEq (ewGram muSq g g' 1 3) qZero :=
        qEq_trans (hblock 1 3) (ewBlock_13 muSq g g')
      have h2 : qEq (ewGram muSq g g' 1 2) qZero :=
        qEq_trans (hblock 1 2) (ewBlock_12 muSq g g')
      refine qEq_trans (qEq_congr_add
        (qEq_trans (qEq_congr_mul (qEq_refl g) h3) (qMul_zero g))
        (qEq_trans (qEq_congr_mul (qEq_refl g') h2) (qMul_zero g'))) ?_
      exact qAdd_zero qZero
  | ⟨2, _⟩ =>
      have h3 : qEq (ewGram muSq g g' 2 3) (qNeg (ewOffD muSq g g')) :=
        qEq_trans (hblock 2 3) (ewBlock_23 muSq g g')
      have h2 : qEq (ewGram muSq g g' 2 2) (mWSq muSq g) :=
        qEq_trans (hblock 2 2) (ewBlock_22 muSq g g')
      have hneg : qEq (qMul g (qNeg (ewOffD muSq g g')))
          (qNeg (qMul g (ewOffD muSq g g'))) :=
        bt2m_qMul_neg_right g (ewOffD muSq g g')
      have hrel := ewGram_rel_row2 muSq g g'
      have hgoal : qEq
          (qAdd (qMul g (qNeg (ewOffD muSq g g')))
            (qMul g' (mWSq muSq g))) qZero := by
        refine qEq_trans (qEq_congr_add hneg (qEq_refl _)) ?_
        refine qEq_trans (qEq_congr_add (qEq_refl (qNeg (qMul g (ewOffD muSq g g'))))
          (qEq_symm hrel)) ?_
        exact qEq_trans (qAdd_comm _ _) (qAdd_neg _)
      refine qEq_trans ?_ hgoal
      exact qEq_congr_add
        (qEq_congr_mul (qEq_refl g) h3)
        (qEq_congr_mul (qEq_refl g') h2)
  | ⟨3, _⟩ =>
      have h3 : qEq (ewGram muSq g g' 3 3) (ewOffE muSq g g') :=
        qEq_trans (hblock 3 3) (ewBlock_33 muSq g g')
      have h2 : qEq (ewGram muSq g g' 3 2) (qNeg (ewOffD muSq g g')) :=
        qEq_trans (hblock 3 2) (ewBlock_32 muSq g g')
      have hneg : qEq (qMul g' (qNeg (ewOffD muSq g g')))
          (qNeg (qMul g' (ewOffD muSq g g'))) :=
        bt2m_qMul_neg_right g' (ewOffD muSq g g')
      have hrel := ewGram_rel_row3 muSq g g'
      have hgoal : qEq
          (qAdd (qMul g (ewOffE muSq g g'))
            (qMul g' (qNeg (ewOffD muSq g g')))) qZero := by
        refine qEq_trans (qEq_congr_add (qEq_refl _) hneg) ?_
        refine qEq_trans (qEq_congr_add hrel (qEq_refl _)) ?_
        exact qAdd_neg _
      refine qEq_trans ?_ hgoal
      exact qEq_congr_add
        (qEq_congr_mul (qEq_refl g) h3)
        (qEq_congr_mul (qEq_refl g') h2)

theorem ewGram_rank_certificate_of_block_and_photon (muSq g g' : RatV3)
    (hblock : ewGramBlockForm muSq g g')
    (hphoton : ewGramPhotonKernel muSq g g')
    (hmu : ¬ qEq muSq qZero) (hg : ¬ qEq g qZero) :
    (∀ x : Fin 4 -> RatV3,
      (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) ↔
        ∃ t : RatV3, ∀ a : Fin 4,
          qEq (x a) (qMul t (photonVec g g' a))) ∧
    (∀ c : Fin 3 -> RatV3,
      (∀ i : Fin 4,
        qEq (linComb3 c (fun j => ewGram muSq g g' i (fin4OfFin3 j))) qZero) ->
      qEq (c 0) qZero ∧ qEq (c 1) qZero ∧ qEq (c 2) qZero) ∧
    (∀ i : Fin 4,
      qEq (qAdd (qMul g (ewGram muSq g g' i 3))
        (qMul g' (ewGram muSq g g' i 2))) qZero) :=
  ⟨ewGram_kernel_iff_of_block_and_photon muSq g g' hblock hphoton hmu hg,
    ewGram_first_three_columns_independent_of_block muSq g g' hblock hmu hg,
    ewGram_column_relation_of_block muSq g g' hblock⟩

/-- The committed BO.0 block form, restated as the hypothesis of the rank
certificate. -/
theorem ewGram_block_unconditional (muSq g g' : RatV3) :
    ewGramBlockForm muSq g g' :=
  fun a b => (T_BO_0_4_gram_entries).1 muSq g g' a b

/-- The committed BO.0 photon kernel, restated as the hypothesis of the rank
certificate. -/
theorem ewGram_photon_unconditional (muSq g g' : RatV3) :
    ewGramPhotonKernel muSq g g' :=
  fun a => (T_BO_0_4_photon_Z muSq g g').1 a

/-- Unconditional rank-three / nullity-one certificate for the electroweak
Gram matrix: the kernel is exactly the photon line, the first three columns
are independent, and the fourth column is tied to the second by the exact
relation g col3 + g' col2 = 0. -/
theorem ewGram_rank_unconditional (muSq g g' : RatV3)
    (hmu : ¬ qEq muSq qZero) (hg : ¬ qEq g qZero) :
    (∀ x : Fin 4 -> RatV3,
      (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) ↔
        ∃ t : RatV3, ∀ a : Fin 4,
          qEq (x a) (qMul t (photonVec g g' a))) ∧
    (∀ c : Fin 3 -> RatV3,
      (∀ i : Fin 4,
        qEq (linComb3 c (fun j => ewGram muSq g g' i (fin4OfFin3 j))) qZero) ->
      qEq (c 0) qZero ∧ qEq (c 1) qZero ∧ qEq (c 2) qZero) ∧
    (∀ i : Fin 4,
      qEq (qAdd (qMul g (ewGram muSq g g' i 3))
        (qMul g' (ewGram muSq g g' i 2))) qZero) :=
  ewGram_rank_certificate_of_block_and_photon muSq g g'
    (ewGram_block_unconditional muSq g g')
    (ewGram_photon_unconditional muSq g g') hmu hg

theorem ewGram_kernel : ewGram_kernel_stmt := by
  intro muSq g g' hmu hg x hx
  exact ((ewGram_rank_unconditional muSq g g' hmu hg).1 x).mp hx

theorem ewGram_kernel_iff : ewGram_kernel_iff_stmt := by
  intro muSq g g' hmu hg
  exact (ewGram_rank_unconditional muSq g g' hmu hg).1

theorem ewGram_independent : ewGram_independent_stmt := by
  intro muSq g g' hmu hg
  exact (ewGram_rank_unconditional muSq g g' hmu hg).2.1

theorem ewGram_column_relation : ewGram_column_relation_stmt := by
  intro muSq g g' i
  exact ewGram_column_relation_of_block muSq g g'
    (ewGram_block_unconditional muSq g g') i

theorem ewGram_rank : ewGram_rank_stmt := ewGram_rank_unconditional

end BO4

end Qubiticks
