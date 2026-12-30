import Qubiticks.Era2.Strata6_Isotopic.IT3_AbsoluteRelativity_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 6 (Isotopic) — IT.3 — Absolute Relativity — PROOFS.

All six pillars of IT3_AbsoluteRelativity_Spec are proved here, exactly and
choice-free.  Pure polynomial identities in the rational share are closed by the
reflective normaliser of RingKit (qRing_eq), and the concrete finite matrix
facts are closed by decide.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT3

open Qubiticks
open Qubiticks.RingKit
open Qubiticks.QB1

/-! ## Reflection environments -/

def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a
def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b
def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c
def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem it3_if_pos {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem it3_if_neg {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Order helpers -/

theorem it3_qEq_zero_num (a : RatV3) : qEq a qZero ↔ a.num = 0 := by
  have h1 : qEq a qZero = (a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int)) := rfl
  rw [h1]
  constructor
  · intro h
    simpa using h
  · intro h
    rw [h]
    simp

theorem it3_qMul_eq_zero (a b : RatV3) :
    qEq (qMul a b) qZero ↔ qEq a qZero ∨ qEq b qZero := by
  rw [it3_qEq_zero_num (qMul a b), it3_qEq_zero_num a, it3_qEq_zero_num b]
  show a.num * b.num = 0 ↔ a.num = 0 ∨ b.num = 0
  exact Int.mul_eq_zero

theorem it3_self_eq_zero (a : RatV3) :
    qEq (qMul a a) qZero ↔ qEq a qZero := by
  rw [it3_qMul_eq_zero a a]
  constructor
  · intro h
    rcases h with h | h <;> exact h
  · intro h
    exact Or.inl h

theorem it3_sub_zero_iff (a b : RatV3) :
    qEq (qSub a b) qZero ↔ qEq a b := by
  rw [it3_qEq_zero_num (qSub a b)]
  show a.num * (b.den : Int) + (-b.num) * (a.den : Int) = 0 ↔
    a.num * (b.den : Int) = b.num * (a.den : Int)
  rw [Int.neg_mul]
  constructor <;> intro h <;> omega

theorem it3_qLe_of_zero_sub {a b : RatV3} (h : qLe qZero (qSub b a)) :
    qLe a b := by
  have h' : (0 : Int) * ((qSub b a).den : Int) ≤
      (qSub b a).num * ((1 : Nat) : Int) := h
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
  have hnum : (qSub b a).num = b.num * (a.den : Int) + (-a.num) * (b.den : Int) := rfl
  rw [hnum, Int.neg_mul] at h'
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  omega

theorem it3_qLe_quarter_of_four {z : RatV3} (h : qLe (qMul qFour z) qOne) :
    qLe z qQuarter := by
  have h' : qLe (qMul qFour z) qOne := h
  simp only [qLe, qMul, qFour, qQuarter, qOne, Nat.one_mul, Nat.mul_one,
    Int.zero_mul, Int.one_mul, Int.natCast_one, Int.mul_one] at h' ⊢
  omega

theorem it3_qLe_mul3 {a b : RatV3} (h : qLe a b) :
    qLe (qMul qThree a) (qMul qThree b) := by
  have h' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h
  simp only [qLe, qMul, qThree, Nat.one_mul, Nat.mul_one,
    Int.natCast_one, Int.mul_one] at h' ⊢
  have e1 : (3 * a.num) * (b.den : Int) = 3 * (a.num * (b.den : Int)) :=
    Int.mul_assoc 3 a.num (b.den : Int)
  have e2 : (3 * b.num) * (a.den : Int) = 3 * (b.num * (a.den : Int)) :=
    Int.mul_assoc 3 b.num (a.den : Int)
  rw [e1, e2]
  exact Int.mul_le_mul_of_nonneg_left h' (by decide)

theorem it3_cancel_three {a b : RatV3}
    (h : qEq (qMul qThree a) (qMul qThree b)) : qEq a b := by
  have h' : qEq (qMul qThree a) (qMul qThree b) := h
  simp only [qEq, qMul, qThree, Nat.one_mul, Nat.mul_one,
    Int.natCast_one, Int.mul_one] at h' ⊢
  have e1 : (3 * a.num) * (b.den : Int) = 3 * (a.num * (b.den : Int)) :=
    Int.mul_assoc 3 a.num (b.den : Int)
  have e2 : (3 * b.num) * (a.den : Int) = 3 * (b.num * (a.den : Int)) :=
    Int.mul_assoc 3 b.num (a.den : Int)
  rw [e1, e2] at h'
  omega

theorem it3_qMul_cancel_two {a b : RatV3}
    (h : qEq (qMul qTwo a) (qMul qTwo b)) : qEq a b := by
  have h' : qEq (qMul qTwo a) (qMul qTwo b) := h
  simp only [qEq, qMul, qTwo, Nat.one_mul, Nat.mul_one,
    Int.natCast_one, Int.mul_one] at h' ⊢
  have e1 : (2 * a.num) * (b.den : Int) = 2 * (a.num * (b.den : Int)) :=
    Int.mul_assoc 2 a.num (b.den : Int)
  have e2 : (2 * b.num) * (a.den : Int) = 2 * (b.num * (a.den : Int)) :=
    Int.mul_assoc 2 b.num (a.den : Int)
  rw [e1, e2] at h'
  omega

theorem it3_two_p_eq_one {p : RatV3} (h : qEq (qMul qTwo p) qOne) :
    qEq p qHalf := by
  have h' : qEq (qMul qTwo p) qOne := h
  simp only [qEq, qMul, qTwo, qHalf, qOne, Nat.one_mul, Nat.mul_one,
    Int.natCast_one, Int.mul_one] at h' ⊢
  omega

theorem it3_sub_eq_of_add_eq {a b : RatV3} (h : qEq (qAdd a b) qOne) :
    qEq (qSub qOne b) a := by
  have h1 : qEq (qAdd (qAdd a b) (qNeg b)) (qAdd qOne (qNeg b)) :=
    qEq_congr_add h (qEq_refl (qNeg b))
  have h2 : qEq (qAdd (qAdd a b) (qNeg b)) a :=
    qRing_eq (qenv2 a b)
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.neg (RExpr.var 1)))
      (RExpr.var 0) rfl
  exact qEq_trans (qEq_refl (qSub qOne b)) (qEq_trans (qEq_symm h1) h2)

theorem it3_fin_ne {L : Nat} {a b : Nat} (ha : a < L) (hb : b < L) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin L) ≠ ⟨b, hb⟩ := by
  intro h
  exact hab (congrArg Fin.val h)

/-! ## Pillar I — special relativity -/

theorem T_IT3_sr_deficit_cross : T_IT3_sr_deficit_cross_stmt := by
  intro E p m hE
  have h1 : qEq (qMul (qSub E p) (qAdd E p)) (qSub (qMul E E) (qMul p p)) :=
    qRing_eq (qenv3 E p m)
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
        (RExpr.add (RExpr.var 0) (RExpr.var 1)))
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl
  have h2 : qEq (qSub (qMul E E) (qMul p p))
      (qSub (qAdd (qMul m m) (qMul p p)) (qMul p p)) :=
    qEq_congr_sub hE (qEq_refl (qMul p p))
  have h3 : qEq (qSub (qAdd (qMul m m) (qMul p p)) (qMul p p)) (qMul m m) :=
    qRing_eq (qenv3 m p p)
      (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      (RExpr.mul (RExpr.var 0) (RExpr.var 0)) rfl
  exact qEq_trans h1 (qEq_trans h2 h3)

theorem T_IT3_sr_mass_sq_pos : T_IT3_sr_mass_sq_pos_stmt := by
  intro m hm
  have hm' : (0 : Int) < m.num := by
    have hm2 : (0 : Int) * (m.den : Int) < m.num * ((1 : Nat) : Int) := hm
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hm2
    exact hm2
  simp only [qLt, qZero, qMul, Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_pos hm' hm'

theorem T_IT3_sr_subluminal_pos : T_IT3_sr_subluminal_pos_stmt := by
  intro E p h
  exact qLt_qZero_qSub h

theorem T_IT3_sr_unwind_cancel : T_IT3_sr_unwind_cancel_stmt := by
  intro k
  exact qRing_eq (qenv1 k)
    (RExpr.sub (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0) rfl

/-! ## Pillar II — equivalence principle -/

theorem T_IT3_ep_lapse : T_IT3_ep_lapse_stmt := by
  intro eps
  exact qRing_eq (qenv1 eps)
    (RExpr.add (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
      (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
    (RExpr.const 1) rfl

theorem T_IT3_ep_projector : T_IT3_ep_projector_stmt := by
  unfold T_IT3_ep_projector_stmt
  constructor <;> decide

theorem T_IT3_ep_shift : T_IT3_ep_shift_stmt := by
  intro varpi Q hQ
  exact bt2m_qLe_self_add hQ

/-! ## Pillar III — force-matrix frame covariance -/

theorem T_IT3_frame_orth : T_IT3_frame_orth_stmt := by
  unfold T_IT3_frame_orth_stmt
  decide

theorem T_IT3_frame_trace : T_IT3_frame_trace_stmt := by
  intro M
  have horth : mEq (mMul framePerm (mTranspose framePerm)) I4 := by decide
  have s1 : gEq (tr4 (mMul (mTranspose framePerm) (mMul M framePerm)))
      (tr4 (mMul (mMul M framePerm) (mTranspose framePerm))) :=
    Qubiticks.QB1.qb1_tr4_mMul_comm (mTranspose framePerm) (mMul M framePerm)
  have s2 : gEq (tr4 (mMul (mMul M framePerm) (mTranspose framePerm)))
      (tr4 (mMul M (mMul framePerm (mTranspose framePerm)))) :=
    Qubiticks.QB1.qb1_tr4_congr
      (Qubiticks.QB1.qb1_mMul_assoc M framePerm (mTranspose framePerm))
  have s3 : gEq (tr4 (mMul M (mMul framePerm (mTranspose framePerm))))
      (tr4 (mMul M I4)) :=
    Qubiticks.QB1.qb1_tr4_congr
      (Qubiticks.QB0.qb0_mMul_congr (Qubiticks.QB1.qb1_mEq_refl M) horth)
  have s4 : gEq (tr4 (mMul M I4)) (tr4 M) :=
    Qubiticks.QB1.qb1_tr4_congr (Qubiticks.QB0.qb0_mMul_I4_r M)
  exact bt3_gEq_trans s1 (bt3_gEq_trans s2 (bt3_gEq_trans s3 s4))

theorem T_IT3_split_total : T_IT3_split_total_stmt := by
  unfold T_IT3_split_total_stmt
  decide

theorem T_IT3_involution_bijective : T_IT3_involution_bijective_stmt := by
  have hinv : ∀ i : Fin 25, inv25 (inv25 i) = i := by decide
  constructor
  · intro a b h
    calc a = inv25 (inv25 a) := (hinv a).symm
      _ = inv25 (inv25 b) := by rw [h]
      _ = b := hinv b
  · intro b
    exact ⟨inv25 b, hinv b⟩

theorem T_IT3_schur : T_IT3_schur_stmt := by
  unfold T_IT3_schur_stmt
  constructor <;> decide

/-! ## Pillar IV — local colour seal -/

theorem it3_ph3_all : ∀ v0 v1 v2 v3 : Fin 3,
    v0 = v1 ∨ v0 = v2 ∨ v0 = v3 ∨ v1 = v2 ∨ v1 = v3 ∨ v2 = v3 := by decide

theorem it3_ph2_all : ∀ v0 v1 v2 : Fin 2,
    v0 = v1 ∨ v0 = v2 ∨ v1 = v2 := by decide

theorem T_IT3_pigeonhole3 : T_IT3_pigeonhole3_stmt := by
  intro L hL f
  have h0 : 0 < L := by omega
  have h1 : 1 < L := by omega
  have h2 : 2 < L := by omega
  have h3 : 3 < L := by omega
  have hv := it3_ph3_all (f ⟨0, h0⟩) (f ⟨1, h1⟩) (f ⟨2, h2⟩) (f ⟨3, h3⟩)
  rcases hv with h | h | h | h | h | h
  · exact ⟨⟨0, h0⟩, ⟨1, h1⟩, it3_fin_ne h0 h1 (by decide), h⟩
  · exact ⟨⟨0, h0⟩, ⟨2, h2⟩, it3_fin_ne h0 h2 (by decide), h⟩
  · exact ⟨⟨0, h0⟩, ⟨3, h3⟩, it3_fin_ne h0 h3 (by decide), h⟩
  · exact ⟨⟨1, h1⟩, ⟨2, h2⟩, it3_fin_ne h1 h2 (by decide), h⟩
  · exact ⟨⟨1, h1⟩, ⟨3, h3⟩, it3_fin_ne h1 h3 (by decide), h⟩
  · exact ⟨⟨2, h2⟩, ⟨3, h3⟩, it3_fin_ne h2 h3 (by decide), h⟩

theorem T_IT3_pigeonhole2 : T_IT3_pigeonhole2_stmt := by
  intro L hL g
  have h0 : 0 < L := by omega
  have h1 : 1 < L := by omega
  have h2 : 2 < L := by omega
  have hv := it3_ph2_all (g ⟨0, h0⟩) (g ⟨1, h1⟩) (g ⟨2, h2⟩)
  rcases hv with h | h | h
  · exact ⟨⟨0, h0⟩, ⟨1, h1⟩, it3_fin_ne h0 h1 (by decide), h⟩
  · exact ⟨⟨0, h0⟩, ⟨2, h2⟩, it3_fin_ne h0 h2 (by decide), h⟩
  · exact ⟨⟨1, h1⟩, ⟨2, h2⟩, it3_fin_ne h1 h2 (by decide), h⟩

theorem T_IT3_rung3_floor : T_IT3_rung3_floor_stmt :=
  ⟨rung3Exact, rfl, rfl, rfl⟩

/-! ## Pillar V — the 8 x 8 observation-defect centrepiece -/

theorem T_IT3_s8_invol : T_IT3_s8_invol_stmt := by
  unfold T_IT3_s8_invol_stmt
  decide

theorem T_IT3_vac_locality : T_IT3_vac_locality_stmt := by
  constructor
  · decide
  · constructor
    · decide
    · decide

/-! ### the algebraic defect identities -/

def defect2XY (x y : RatV3) : RatV3 :=
  qSub qThree (qAdd (qMul qThree (qMul x x)) (qMul qThree (qMul y y)))

theorem it3_defect2_poly (x y : RatV3) :
    qEq (defect2XY x y)
      (qAdd (qMul (qOfInt 6) (qMul x y))
        (qMul qThree (qSub qOne (qMul (qAdd x y) (qAdd x y))))) :=
  qRing_eq (qenv2 x y)
    (RExpr.sub (RExpr.const 3)
      (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
        (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))
    (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
      (RExpr.mul (RExpr.const 3)
        (RExpr.sub (RExpr.const 1)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
            (RExpr.add (RExpr.var 0) (RExpr.var 1)))))) rfl

theorem it3_defect2_identity (x y : RatV3) (h : qEq (qAdd x y) qOne) :
    qEq (defect2XY x y) (qMul (qOfInt 6) (qMul x y)) := by
  have hp := it3_defect2_poly x y
  have hsq : qEq (qMul (qAdd x y) (qAdd x y)) qOne := qEq_congr_mul h h
  have hsub1 : qEq (qSub qOne (qMul (qAdd x y) (qAdd x y))) (qSub qOne qOne) :=
    qEq_congr_sub (qEq_refl qOne) hsq
  have hsub2 : qEq (qSub qOne qOne) qZero :=
    qRing_eq (qenv1 qOne) (RExpr.sub (RExpr.const 1) (RExpr.const 1))
      (RExpr.const 0) rfl
  have hzero : qEq (qMul qThree (qSub qOne (qMul (qAdd x y) (qAdd x y)))) qZero := by
    have hz1 : qEq (qMul qThree (qSub qOne (qMul (qAdd x y) (qAdd x y))))
        (qMul qThree qZero) :=
      qEq_congr_mul (qEq_refl qThree) (qEq_trans hsub1 hsub2)
    have hz2 : qEq (qMul qThree qZero) qZero :=
      qRing_eq (qenv1 qThree) (RExpr.mul (RExpr.const 3) (RExpr.const 0))
        (RExpr.const 0) rfl
    exact qEq_trans hz1 hz2
  have ht : qEq
      (qAdd (qMul (qOfInt 6) (qMul x y))
        (qMul qThree (qSub qOne (qMul (qAdd x y) (qAdd x y)))))
      (qAdd (qMul (qOfInt 6) (qMul x y)) qZero) :=
    qEq_congr_add (qEq_refl (qMul (qOfInt 6) (qMul x y))) hzero
  exact qEq_trans hp (qEq_trans ht (qAdd_zero (qMul (qOfInt 6) (qMul x y))))

theorem it3_defect2_eq_two_defect (x y : RatV3) :
    qEq (qMul qTwo (defectXY x y)) (defect2XY x y) := by
  have h1 : qEq (qMul qTwo (defectXY x y))
      (qMul (qMul qTwo (qMul qThree qHalf))
        (qSub qOne (qAdd (qMul x x) (qMul y y)))) :=
    qRing_eq (qenv3 x y (qMul qThree qHalf))
      (RExpr.mul (RExpr.const 2)
        (RExpr.sub (RExpr.var 2)
          (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
            (RExpr.mul (RExpr.var 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))))
      (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 2))
        (RExpr.sub (RExpr.const 1)
          (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
            (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) rfl
  have hc : qEq (qMul qTwo (qMul qThree qHalf)) qThree := by decide
  have h2 : qEq
      (qMul (qMul qTwo (qMul qThree qHalf)) (qSub qOne (qAdd (qMul x x) (qMul y y))))
      (qMul qThree (qSub qOne (qAdd (qMul x x) (qMul y y)))) :=
    qEq_congr_mul hc (qEq_refl _)
  have h3 : qEq (qMul qThree (qSub qOne (qAdd (qMul x x) (qMul y y))))
      (defect2XY x y) :=
    qRing_eq (qenv2 x y)
      (RExpr.mul (RExpr.const 3)
        (RExpr.sub (RExpr.const 1)
          (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
            (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))
      (RExpr.sub (RExpr.const 3)
        (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
          (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) rfl
  exact qEq_trans h1 (qEq_trans h2 h3)

theorem T_IT3_defect_identity : T_IT3_defect_identity_stmt := by
  intro x y h
  have hA := it3_defect2_identity x y h
  have hB := it3_defect2_eq_two_defect x y
  have hC : qEq (qMul qTwo (qMul (qMul qThree x) y)) (qMul (qOfInt 6) (qMul x y)) :=
    qRing_eq (qenv2 x y)
      (RExpr.mul (RExpr.const 2)
        (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.var 1)))
      (RExpr.mul (RExpr.const 6) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  exact it3_qMul_cancel_two (qEq_trans hB (qEq_trans hA (qEq_symm hC)))

theorem T_IT3_defect_nonneg : T_IT3_defect_nonneg_stmt := by
  intro c s h
  have hid := T_IT3_defect_identity (qMul c c) (qMul s s) h
  have h3c : qLe qZero (qMul qThree (qMul c c)) :=
    qMul_nonneg qThree (qMul c c) (by decide) (Qubiticks.QB2.qb2_qMul_self_nonneg c)
  have h3s : qLe qZero (qMul (qMul qThree (qMul c c)) (qMul s s)) :=
    qMul_nonneg (qMul qThree (qMul c c)) (qMul s s) h3c (Qubiticks.QB2.qb2_qMul_self_nonneg s)
  exact bt2m_qLe_congr (qEq_refl qZero) (qEq_symm hid) h3s

theorem T_IT3_defect_zero_iff : T_IT3_defect_zero_iff_stmt := by
  intro c s h
  have hid := T_IT3_defect_identity (qMul c c) (qMul s s) h
  have h3 : ¬ qEq qThree qZero := by decide
  constructor
  · intro hD
    have hz : qEq (qMul (qMul qThree (qMul c c)) (qMul s s)) qZero :=
      qEq_trans (qEq_symm hid) hD
    rcases (it3_qMul_eq_zero (qMul qThree (qMul c c)) (qMul s s)).mp hz with hA | hB
    · rcases (it3_qMul_eq_zero qThree (qMul c c)).mp hA with h3z | hcc
      · exact absurd h3z h3
      · exact Or.inl ((it3_self_eq_zero c).mp hcc)
    · exact Or.inr ((it3_self_eq_zero s).mp hB)
  · intro hcs
    have hz : qEq (qMul (qMul qThree (qMul c c)) (qMul s s)) qZero := by
      rcases hcs with hc | hs
      · have ha : qEq (qMul qThree (qMul c c)) qZero :=
          (it3_qMul_eq_zero qThree (qMul c c)).mpr
            (Or.inr ((it3_self_eq_zero c).mpr hc))
        exact (it3_qMul_eq_zero (qMul qThree (qMul c c)) (qMul s s)).mpr (Or.inl ha)
      · exact (it3_qMul_eq_zero (qMul qThree (qMul c c)) (qMul s s)).mpr
          (Or.inr ((it3_self_eq_zero s).mpr hs))
    exact qEq_trans hid hz

theorem it3_defect2_eps (eps : RatV3) :
    qEq (defect2XY (qSub qOne (qMul qFour eps)) (qMul qFour eps))
        (qMul (qMul (qOfInt 24) eps) (qSub qOne (qMul qFour eps))) :=
  qRing_eq (qenv1 eps)
    (RExpr.sub (RExpr.const 3)
      (RExpr.add
        (RExpr.mul (RExpr.const 3)
          (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
            (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))))
        (RExpr.mul (RExpr.const 3)
          (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0))
            (RExpr.mul (RExpr.const 4) (RExpr.var 0))))))
    (RExpr.mul (RExpr.mul (RExpr.const 24) (RExpr.var 0))
      (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))) rfl

theorem T_IT3_defect_epsilon : T_IT3_defect_epsilon_stmt := by
  intro eps
  have hB := it3_defect2_eq_two_defect (qSub qOne (qMul qFour eps)) (qMul qFour eps)
  have hA := it3_defect2_eps eps
  have hC : qEq
      (qMul qTwo (qMul (qMul (qOfInt 12) eps) (qSub qOne (qMul qFour eps))))
      (qMul (qMul (qOfInt 24) eps) (qSub qOne (qMul qFour eps))) :=
    qRing_eq (qenv1 eps)
      (RExpr.mul (RExpr.const 2)
        (RExpr.mul (RExpr.mul (RExpr.const 12) (RExpr.var 0))
          (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))))
      (RExpr.mul (RExpr.mul (RExpr.const 24) (RExpr.var 0))
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))) rfl
  exact it3_qMul_cancel_two (qEq_trans hB (qEq_trans hA (qEq_symm hC)))

theorem T_IT3_defect_peak : T_IT3_defect_peak_stmt := by
  unfold T_IT3_defect_peak_stmt
  decide

theorem it3_sq_one_minus_four (p : RatV3) :
    qEq (qSub qOne (qMul (qMul qFour p) (qSub qOne p)))
        (qMul (qSub (qMul qTwo p) qOne) (qSub (qMul qTwo p) qOne)) :=
  qRing_eq (qenv1 p)
    (RExpr.sub (RExpr.const 1)
      (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0))
        (RExpr.sub (RExpr.const 1) (RExpr.var 0))))
    (RExpr.mul
      (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))
      (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))) rfl

theorem T_IT3_gibbs : T_IT3_gibbs_stmt := by
  intro p hp0 hp1
  have hsq := it3_sq_one_minus_four p
  have hnn : qLe qZero
      (qMul (qSub (qMul qTwo p) qOne) (qSub (qMul qTwo p) qOne)) :=
    Qubiticks.QB2.qb2_qMul_self_nonneg (qSub (qMul qTwo p) qOne)
  have hnn' : qLe qZero (qSub qOne (qMul (qMul qFour p) (qSub qOne p))) :=
    bt2m_qLe_congr (qEq_refl qZero) (qEq_symm hsq) hnn
  have hle : qLe (qMul (qMul qFour p) (qSub qOne p)) qOne :=
    it3_qLe_of_zero_sub hnn'
  constructor
  · exact hle
  · constructor
    · intro heq
      have hz0 : qEq (qSub qOne (qMul (qMul qFour p) (qSub qOne p))) qZero := by
        have h1 : qEq (qSub qOne (qMul (qMul qFour p) (qSub qOne p)))
            (qSub qOne qOne) := qEq_congr_sub (qEq_refl qOne) heq
        have h2 : qEq (qSub qOne qOne) qZero :=
          qRing_eq (qenv1 qOne) (RExpr.sub (RExpr.const 1) (RExpr.const 1))
            (RExpr.const 0) rfl
        exact qEq_trans h1 h2
      have hs0 : qEq (qMul (qSub (qMul qTwo p) qOne) (qSub (qMul qTwo p) qOne)) qZero :=
        qEq_trans (qEq_symm hsq) hz0
      have hlin : qEq (qSub (qMul qTwo p) qOne) qZero :=
        (it3_self_eq_zero (qSub (qMul qTwo p) qOne)).mp hs0
      have h2 : qEq (qMul qTwo p) qOne := (it3_sub_zero_iff _ _).mp hlin
      exact it3_two_p_eq_one h2
    · intro hp
      have hz : qEq (qMul (qMul qFour p) (qSub qOne p))
          (qMul (qMul qFour qHalf) (qSub qOne qHalf)) :=
        qEq_congr_mul (qEq_congr_mul (qEq_refl qFour) hp)
          (qEq_congr_sub (qEq_refl qOne) hp)
      have hval : qEq (qMul (qMul qFour qHalf) (qSub qOne qHalf)) qOne := by decide
      exact qEq_trans hz hval

theorem T_IT3_defect_max : T_IT3_defect_max_stmt := by
  intro c s h
  have hx : qEq (qAdd (qMul c c) (qMul s s)) qOne := h
  have hid := T_IT3_defect_identity (qMul c c) (qMul s s) h
  have hpoly : qEq (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))
      (qAdd (qMul (qSub (qMul c c) (qMul s s)) (qSub (qMul c c) (qMul s s)))
        (qMul qFour (qMul (qMul c c) (qMul s s)))) :=
    qRing_eq (qenv2 (qMul c c) (qMul s s))
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
        (RExpr.add (RExpr.var 0) (RExpr.var 1)))
      (RExpr.add
        (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
          (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
        (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))) rfl
  have hsq1 : qEq (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))
      qOne := qEq_congr_mul h h
  have hsum : qEq
      (qAdd (qMul (qSub (qMul c c) (qMul s s)) (qSub (qMul c c) (qMul s s)))
        (qMul qFour (qMul (qMul c c) (qMul s s)))) qOne :=
    qEq_trans (qEq_symm hpoly) hsq1
  have hsub : qEq
      (qSub qOne (qMul qFour (qMul (qMul c c) (qMul s s))))
      (qMul (qSub (qMul c c) (qMul s s)) (qSub (qMul c c) (qMul s s))) :=
    it3_sub_eq_of_add_eq hsum
  have hnn : qLe qZero
      (qMul (qSub (qMul c c) (qMul s s)) (qSub (qMul c c) (qMul s s))) :=
    Qubiticks.QB2.qb2_qMul_self_nonneg _
  have hnn' : qLe qZero
      (qSub qOne (qMul qFour (qMul (qMul c c) (qMul s s)))) :=
    bt2m_qLe_congr (qEq_refl qZero) (qEq_symm hsub) hnn
  have h4 : qLe (qMul qFour (qMul (qMul c c) (qMul s s))) qOne :=
    it3_qLe_of_zero_sub hnn'
  have hxy : qLe (qMul (qMul c c) (qMul s s)) qQuarter :=
    it3_qLe_quarter_of_four h4
  have h3 : qLe (qMul qThree (qMul (qMul c c) (qMul s s))) (qMul qThree qQuarter) :=
    it3_qLe_mul3 hxy
  have hass : qEq (qMul (qMul qThree (qMul c c)) (qMul s s))
      (qMul qThree (qMul (qMul c c) (qMul s s))) :=
    qRing_eq (qenv2 (qMul c c) (qMul s s))
      (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.var 1))
      (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  have haeq : qEq (qMul qThree (qMul (qMul c c) (qMul s s)))
      (defectXY (qMul c c) (qMul s s)) :=
    qEq_trans (qEq_symm hass) (qEq_symm hid)
  have hle : qLe (defectXY (qMul c c) (qMul s s)) (qMul qThree qQuarter) :=
    bt2m_qLe_congr haeq (qEq_refl (qMul qThree qQuarter)) h3
  constructor
  · exact hle
  · constructor
    · intro hD
      have h3xy : qEq (qMul qThree (qMul (qMul c c) (qMul s s)))
          (qMul qThree qQuarter) :=
        qEq_trans (qEq_trans (qEq_symm hass) (qEq_symm hid)) hD
      have hxy1 : qEq (qMul (qMul c c) (qMul s s)) qQuarter :=
        it3_cancel_three h3xy
      have h4eq : qEq (qMul qFour (qMul (qMul c c) (qMul s s)))
          (qMul qFour qQuarter) :=
        qEq_congr_mul (qEq_refl qFour) hxy1
      have hq1 : qEq (qMul qFour qQuarter) qOne := by decide
      have h4one : qEq (qMul qFour (qMul (qMul c c) (qMul s s))) qOne :=
        qEq_trans h4eq hq1
      have hz : qEq (qSub qOne (qMul qFour (qMul (qMul c c) (qMul s s)))) qZero :=
        qEq_trans (qEq_congr_sub (qEq_refl qOne) h4one)
          (qRing_eq (qenv1 qOne) (RExpr.sub (RExpr.const 1) (RExpr.const 1))
            (RExpr.const 0) rfl)
      have hsq0 : qEq
          (qMul (qSub (qMul c c) (qMul s s)) (qSub (qMul c c) (qMul s s))) qZero :=
        qEq_trans (qEq_symm hsub) hz
      have hxy0 : qEq (qSub (qMul c c) (qMul s s)) qZero :=
        (it3_self_eq_zero _).mp hsq0
      have hxyeq : qEq (qMul c c) (qMul s s) :=
        (it3_sub_zero_iff _ _).mp hxy0
      have hxx : qEq (qAdd (qMul c c) (qMul c c)) qOne := by
        have h1 : qEq (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul c c)) :=
          qEq_congr_add (qEq_refl (qMul c c)) (qEq_symm hxyeq)
        exact qEq_trans (qEq_symm h1) hx
      have h2c : qEq (qMul qTwo (qMul c c)) qOne := by
        have hcomm : qEq (qMul qTwo (qMul c c)) (qAdd (qMul c c) (qMul c c)) :=
          qRing_eq (qenv1 (qMul c c))
            (RExpr.mul (RExpr.const 2) (RExpr.var 0))
            (RExpr.add (RExpr.var 0) (RExpr.var 0)) rfl
        exact qEq_trans hcomm hxx
      have hchalf : qEq (qMul c c) qHalf := it3_two_p_eq_one h2c
      have hshalf : qEq (qMul s s) qHalf :=
        qEq_trans (qEq_symm hxyeq) hchalf
      exact ⟨hchalf, hshalf⟩
    · intro hh
      rcases hh with ⟨hch, hsh⟩
      have hval : qEq (qMul (qMul qThree (qMul c c)) (qMul s s))
          (qMul (qMul qThree qHalf) qHalf) :=
        qEq_congr_mul (qEq_congr_mul (qEq_refl qThree) hch) hsh
      have hdec : qEq (qMul (qMul qThree qHalf) qHalf) (qMul qThree qQuarter) := by
        decide
      exact qEq_trans hid (qEq_trans hval hdec)

/-! ## Generic square-matrix algebra over GaussianRat for the 8 x 8 centrepiece -/

theorem it3_mEq_refl {n : Nat} (A : GMat n) : mEq A A := fun _ _ => bt3_gEq_refl _

theorem it3_mEq_symm {n : Nat} {A B : GMat n} (h : mEq A B) : mEq B A :=
  fun i j => bt3_gEq_symm (h i j)

theorem it3_mEq_trans {n : Nat} {A B C : GMat n} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

theorem it3_mAdd_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mAdd A B) (mAdd A' B') :=
  fun i j => bt3_gAdd_congr (hA i j) (hB i j)

theorem it3_mAdd_comm {n : Nat} (A B : GMat n) : mEq (mAdd A B) (mAdd B A) :=
  fun i j => bt3_gAdd_comm_l (A i j) (B i j)

theorem it3_mAdd_assoc {n : Nat} (A B C : GMat n) :
    mEq (mAdd (mAdd A B) C) (mAdd A (mAdd B C)) :=
  fun i j => bt3_gAdd_assoc_l (A i j) (B i j) (C i j)

theorem it3_mAdd_zero_l {n : Nat} (A : GMat n) : mEq (mAdd (mZero n) A) A :=
  fun i j => bt3_gAdd_zero_l (A i j)

theorem it3_mAdd_zero_r {n : Nat} (A : GMat n) : mEq (mAdd A (mZero n)) A :=
  fun i j => bt3_gAdd_zero_r (A i j)

theorem it3_mScale_congr {n : Nat} {c c' : GaussianRat} {A A' : GMat n}
    (hc : gEq c c') (hA : mEq A A') : mEq (mScale c A) (mScale c' A') :=
  fun i j => bt3_gMul_congr hc (hA i j)

theorem it3_mScale_add {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mScale c (mAdd A B)) (mAdd (mScale c A) (mScale c B)) :=
  fun i j => bt3_gMul_distrib_l c (A i j) (B i j)

theorem it3_mScale_assoc {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mScale (gMul a b) A) (mScale a (mScale b A)) :=
  fun i j => bt3_gMul_assoc_l a b (A i j)

theorem it3_gMul_swap3 (a b c : GaussianRat) :
    gEq (gMul a (gMul b c)) (gMul b (gMul a c)) :=
  gRing_eq (fun k => if k = 0 then a else if k = 1 then b else c)
    (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
    (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl

theorem it3_mMul_entry {n : Nat} (A B : GMat n) (i j : Fin n) :
    mMul A B i j = qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (B k j))) := by
  dsimp only [mMul, qb1_gsum]
  exact (List.foldr_map).symm

theorem it3_mMul_congr {n : Nat} {A A' B B' : GMat n}
    (hA : mEq A A') (hB : mEq B B') : mEq (mMul A B) (mMul A' B') := by
  intro i j
  rw [it3_mMul_entry A B i j, it3_mMul_entry A' B' i j]
  exact qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_congr (hA i k) (hB k j))

theorem it3_mMul_add_r {n : Nat} (A B C : GMat n) :
    mEq (mMul A (mAdd B C)) (mAdd (mMul A B) (mMul A C)) := by
  intro i j
  change gEq (mMul A (mAdd B C) i j) (gAdd (mMul A B i j) (mMul A C i j))
  rw [it3_mMul_entry A (mAdd B C) i j, it3_mMul_entry A B i j, it3_mMul_entry A C i j]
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

theorem it3_gMul_distrib_r (u v w : GaussianRat) :
    gEq (gMul (gAdd u v) w) (gAdd (gMul u w) (gMul v w)) :=
  Qubiticks.QB0.qb0_gMul_distrib_r u v w

theorem it3_mScale_add_coeff {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mAdd (mScale a A) (mScale b A)) (mScale (gAdd a b) A) :=
  fun i j => bt3_gEq_symm (it3_gMul_distrib_r a b (A i j))

theorem it3_mMul_add_l {n : Nat} (A B C : GMat n) :
    mEq (mMul (mAdd A B) C) (mAdd (mMul A C) (mMul B C)) := by
  intro i j
  change gEq (mMul (mAdd A B) C i j) (gAdd (mMul A C i j) (mMul B C i j))
  rw [it3_mMul_entry (mAdd A B) C i j, it3_mMul_entry A C i j, it3_mMul_entry B C i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (mAdd A B i k) (C k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => it3_gMul_distrib_r (A i k) (B i k) (C k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gAdd (gMul (A i k) (C k j)) (gMul (B i k) (C k j)))))
      (gAdd (qb1_gsum ((List.finRange n).map (fun k => gMul (A i k) (C k j))))
        (qb1_gsum ((List.finRange n).map (fun k => gMul (B i k) (C k j))))) :=
    qb1_gsum_map_add (fun k => gMul (A i k) (C k j))
      (fun k => gMul (B i k) (C k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem it3_mMul_scale_l {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mMul (mScale c A) B) (mScale c (mMul A B)) := by
  intro i j
  change gEq (mMul (mScale c A) B i j) (gMul c (mMul A B i j))
  rw [it3_mMul_entry (mScale c A) B i j, it3_mMul_entry A B i j]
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

theorem it3_mMul_scale_r {n : Nat} (c : GaussianRat) (A B : GMat n) :
    mEq (mMul A (mScale c B)) (mScale c (mMul A B)) := by
  intro i j
  change gEq (mMul A (mScale c B) i j) (gMul c (mMul A B i j))
  rw [it3_mMul_entry A (mScale c B) i j, it3_mMul_entry A B i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) (mScale c B k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j))))) :=
    qb1_gsum_congr _ _ _
      (fun k _ => it3_gMul_swap3 (A i k) c (B k j))
  have h2 : gEq (qb1_gsum ((List.finRange n).map
        (fun k => gMul c (gMul (A i k) (B k j)))))
      (gMul c (qb1_gsum ((List.finRange n).map
        (fun k => gMul (A i k) (B k j))))) :=
    qb1_gsum_distrib_left c (fun k => gMul (A i k) (B k j)) (List.finRange n)
  exact bt3_gEq_trans h1 h2

theorem it3_mMul_zero_r {n : Nat} (A : GMat n) :
    mEq (mMul A (mZero n)) (mZero n) := by
  intro i j
  change gEq (mMul A (mZero n) i j) gZero
  rw [it3_mMul_entry A (mZero n) i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) gZero)))
      (qb1_gsum ((List.finRange n).map (fun _ => gZero))) :=
    qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_zero_r (A i k))
  exact bt3_gEq_trans h1 (qb1_gsum_zero (List.finRange n))

theorem it3_mMul_zero_l {n : Nat} (A : GMat n) :
    mEq (mMul (mZero n) A) (mZero n) := by
  intro i j
  change gEq (mMul (mZero n) A i j) gZero
  rw [it3_mMul_entry (mZero n) A i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul gZero (A k j))))
      (qb1_gsum ((List.finRange n).map (fun _ => gZero))) :=
    qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_zero_l (A k j))
  exact bt3_gEq_trans h1 (qb1_gsum_zero (List.finRange n))

theorem it3_mMul_assoc {n : Nat} (A B C : GMat n) :
    mEq (mMul (mMul A B) C) (mMul A (mMul B C)) := by
  intro i j
  rw [it3_mMul_entry (mMul A B) C i j, it3_mMul_entry A (mMul B C) i j]
  have h1 : gEq (qb1_gsum ((List.finRange n).map
      (fun l => gMul ((mMul A B) i l) (C l j))))
      (qb1_gsum ((List.finRange n).map
        (fun l => gMul (qb1_gsum ((List.finRange n).map
          (fun k => gMul (A i k) (B k l)))) (C l j)))) :=
    qb1_gsum_congr _ _ _ (fun l _ => by
      rw [it3_mMul_entry A B i l]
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
      rw [it3_mMul_entry B C k j]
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

theorem it3_gsum_indicator_aux {α : Type} [DecidableEq α] (l : List α) (i : α)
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
          rw [it3_if_neg hne]
          exact bt3_gEq_refl gZero
        have hzero : gEq (qb1_gsum (rest.map (fun k => if k = a then v else gZero))) gZero :=
          bt3_gEq_trans (qb1_gsum_congr _ _ _ hz) (qb1_gsum_zero rest)
        show gEq (gAdd (if a = a then v else gZero)
          (qb1_gsum (rest.map (fun k => if k = a then v else gZero)))) v
        rw [it3_if_pos rfl]
        exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl v) hzero)
          (bt3_gAdd_zero_r v)
      · have hmem : i ∈ rest := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hndrest hmem
        have hfa : gEq (if a = i then v else gZero) gZero := by
          rw [it3_if_neg hai]
          exact bt3_gEq_refl gZero
        show gEq (gAdd (if a = i then v else gZero)
          (qb1_gsum (rest.map (fun k => if k = i then v else gZero)))) v
        exact bt3_gEq_trans (bt3_gAdd_congr hfa ih') (bt3_gAdd_zero_l v)

theorem it3_gsum_indicator {n : Nat} (i : Fin n) (v : GaussianRat) :
    gEq (qb1_gsum ((List.finRange n).map (fun k => if k = i then v else gZero))) v :=
  it3_gsum_indicator_aux (List.finRange n) i v (List.nodup_finRange n) (List.mem_finRange i)

theorem it3_mMul_mOne_l {n : Nat} (A : GMat n) : mEq (mMul (mOne n) A) A := by
  intro i j
  rw [it3_mMul_entry (mOne n) A i j]
  have hc : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul ((mOne n) i k) (A k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => if k = i then A i j else gZero))) := by
    refine qb1_gsum_congr _ _ _ (fun k _ => ?_)
    by_cases hki : k = i
    · rw [hki]
      show gEq (gMul (if i = i then gOne else gZero) (A i j))
        (if i = i then A i j else gZero)
      rw [it3_if_pos rfl, it3_if_pos rfl]
      exact bt3_gMul_one_l (A i j)
    · show gEq (gMul (if i = k then gOne else gZero) (A k j))
        (if k = i then A i j else gZero)
      rw [it3_if_neg (fun h' => hki h'.symm), it3_if_neg hki]
      exact bt3_gMul_zero_l (A k j)
  exact bt3_gEq_trans hc (it3_gsum_indicator i (A i j))

theorem it3_mMul_mOne_r {n : Nat} (A : GMat n) : mEq (mMul A (mOne n)) A := by
  intro i j
  rw [it3_mMul_entry A (mOne n) i j]
  have hc : gEq (qb1_gsum ((List.finRange n).map
      (fun k => gMul (A i k) ((mOne n) k j))))
      (qb1_gsum ((List.finRange n).map
        (fun k => if k = j then A i j else gZero))) := by
    refine qb1_gsum_congr _ _ _ (fun k _ => ?_)
    by_cases hkj : k = j
    · rw [hkj]
      show gEq (gMul (A i j) (if j = j then gOne else gZero))
        (if j = j then A i j else gZero)
      rw [it3_if_pos rfl, it3_if_pos rfl]
      exact bt3_gMul_one_r (A i j)
    · show gEq (gMul (A i k) (if k = j then gOne else gZero))
        (if k = j then A i j else gZero)
      rw [it3_if_neg hkj, it3_if_neg hkj]
      exact bt3_gMul_zero_r (A i k)
  exact bt3_gEq_trans hc (it3_gsum_indicator j (A i j))

theorem it3_mScale_mMul {n : Nat} (a b : GaussianRat) (A B : GMat n) :
    mEq (mMul (mScale a A) (mScale b B)) (mScale (gMul a b) (mMul A B)) := by
  intro i j
  change gEq (mMul (mScale a A) (mScale b B) i j)
    (gMul (gMul a b) (mMul A B i j))
  rw [it3_mMul_entry (mScale a A) (mScale b B) i j, it3_mMul_entry A B i j]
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

theorem it3_mScale_zero {n : Nat} (a : GaussianRat) :
    mEq (mScale a (mZero n)) (mZero n) :=
  fun i j => bt3_gMul_zero_r a

theorem it3_mScale_one {n : Nat} (A : GMat n) : mEq (mScale gOne A) A :=
  fun i j => bt3_gMul_one_l (A i j)

theorem it3_mNeg_congr {n : Nat} {A B : GMat n} (h : mEq A B) : mEq (mNeg A) (mNeg B) :=
  fun i j => bt3_gNeg_congr (h i j)

theorem it3_mNeg_scale {n : Nat} (a : GaussianRat) (A : GMat n) :
    mEq (mNeg (mScale a A)) (mScale (gNeg a) A) :=
  fun i j => bt3_gEq_symm (SetoidRing.negMulL gaussRing a (A i j))

theorem it3_mScale_neg {n : Nat} (a : GaussianRat) (A : GMat n) :
    mEq (mScale (gNeg a) A) (mNeg (mScale a A)) :=
  fun i j => SetoidRing.negMulL gaussRing a (A i j)

theorem it3_mScale_mNeg {n : Nat} (a : GaussianRat) (A : GMat n) :
    mEq (mScale a (mNeg A)) (mNeg (mScale a A)) :=
  fun i j => SetoidRing.negMulR gaussRing a (A i j)

theorem it3_mScale_mSub {n : Nat} (a : GaussianRat) (A B : GMat n) :
    mEq (mScale a (mSub A B)) (mSub (mScale a A) (mScale a B)) := by
  intro i j
  exact bt3_gEq_trans (bt3_gMul_distrib_l a (A i j) (gNeg (B i j)))
    (bt3_gAdd_congr (bt3_gEq_refl _) (SetoidRing.negMulR gaussRing a (B i j)))

theorem it3_gAdd4_swap2 (a b c d : GaussianRat) :
    gEq (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd a d) (gAdd b c)) :=
  gRing_eq (fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else d)
    (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1))
      (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 3))
      (RExpr.add (RExpr.var 1) (RExpr.var 2))) rfl

theorem it3_mAdd4_swap {n : Nat} (A B C D : GMat n) :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd (mAdd A D) (mAdd B C)) :=
  fun i j => it3_gAdd4_swap2 (A i j) (B i j) (C i j) (D i j)

/-! ### conjugation and the dagger -/

theorem it3_gConj_congr {x y : GaussianRat} (h : gEq x y) :
    gEq (gConj x) (gConj y) :=
  ⟨h.1, qEq_congr_neg h.2⟩

theorem it3_gConj_gZero : gEq (gConj gZero) gZero := by decide

theorem it3_gConj_gOne : gEq (gConj gOne) gOne := by decide

theorem it3_gConj_gOfRat (r : RatV3) : gEq (gConj (gOfRat r)) (gOfRat r) := by
  constructor
  · exact qEq_refl r
  · show qEq (qNeg qZero) qZero
    exact qEq_refl qZero

theorem it3_gConj_gI : gEq (gConj gI) (gNeg gI) := by decide

theorem it3_gConj_add (x y : GaussianRat) :
    gEq (gConj (gAdd x y)) (gAdd (gConj x) (gConj y)) := by
  constructor
  · exact qEq_refl _
  · show qEq (qNeg (qAdd x.2 y.2)) (qAdd (qNeg x.2) (qNeg y.2))
    exact qRing_eq (qenv2 x.2 y.2)
      (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 1)))
      (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) rfl

theorem it3_gConj_mul (x y : GaussianRat) :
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

theorem it3_gNeg_gNeg (x : GaussianRat) : gEq (gNeg (gNeg x)) x := by
  constructor
  · exact qRing_eq (qenv1 x.1) (RExpr.neg (RExpr.neg (RExpr.var 0))) (RExpr.var 0) rfl
  · exact qRing_eq (qenv1 x.2) (RExpr.neg (RExpr.neg (RExpr.var 0))) (RExpr.var 0) rfl

theorem it3_gMul_gI_sq : gEq (gMul gI gI) (gNeg gOne) := by decide

theorem it3_gNeg_negOne_mul (y : GaussianRat) :
    gEq (gNeg (gMul (gNeg gOne) y)) y := by
  have h1 : gEq (gMul (gNeg gOne) y) (gNeg (gMul gOne y)) :=
    SetoidRing.negMulL gaussRing gOne y
  have h2 : gEq (gNeg (gMul (gNeg gOne) y)) (gNeg (gNeg (gMul gOne y))) :=
    bt3_gNeg_congr h1
  have h3 : gEq (gNeg (gNeg (gMul gOne y))) (gNeg (gNeg y)) :=
    bt3_gNeg_congr (bt3_gNeg_congr (bt3_gMul_one_l y))
  exact bt3_gEq_trans h2 (bt3_gEq_trans h3 (it3_gNeg_gNeg y))

theorem it3_gMul_is_neg_is (s : RatV3) :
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
      (bt3_gNeg_congr (bt3_gMul_congr it3_gMul_gI_sq
        (bt3_gEq_refl (gMul (gOfRat s) (gOfRat s)))))
      (it3_gNeg_negOne_mul (gMul (gOfRat s) (gOfRat s)))
  exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gMul gI (gOfRat s))) h1)
    (bt3_gEq_trans h2 h3)

theorem it3_gMul_is_c (s c : RatV3) :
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

theorem it3_gMul_c_is_neg (c s : RatV3) :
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

theorem it3_dagger_congr {n : Nat} {A B : GMat n} (h : mEq A B) :
    mEq (dagger A) (dagger B) :=
  fun i j => it3_gConj_congr (h j i)

theorem it3_dagger_add {n : Nat} (A B : GMat n) :
    mEq (dagger (mAdd A B)) (mAdd (dagger A) (dagger B)) :=
  fun i j => it3_gConj_add (A j i) (B j i)

theorem it3_dagger_scale {n : Nat} (x : GaussianRat) (A : GMat n) :
    mEq (dagger (mScale x A)) (mScale (gConj x) (dagger A)) :=
  fun i j => it3_gConj_mul x (A j i)

theorem it3_dagger_mOne {n : Nat} : mEq (dagger (mOne n)) (mOne n) := by
  intro i j
  show gEq (gConj (if j = i then gOne else gZero)) (if i = j then gOne else gZero)
  by_cases h : i = j
  · subst h
    have h1 : (if i = i then gOne else gZero) = gOne := it3_if_pos rfl
    rw [h1]
    exact it3_gConj_gOne
  · have hji : ¬ (j = i) := fun h' => h h'.symm
    have h1 : (if j = i then gOne else gZero) = gZero := it3_if_neg hji
    have h2 : (if i = j then gOne else gZero) = gZero := it3_if_neg h
    rw [h1, h2]
    exact it3_gConj_gZero

theorem it3_dagger_S8 : mEq (dagger S8) S8 := by decide

/-! ### the two-sided decomposition of the probe unitary -/

def Ure (c s : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat c) (mOne 8)) (mScale (gMul gI (gOfRat s)) S8)

def Uredag (c s : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat c) (mOne 8))
       (mScale (gNeg (gMul gI (gOfRat s))) S8)

theorem it3_Uop_eq_Ure (c s : RatV3) : mEq (Uop c s) (Ure c s) := by
  intro i j
  show gEq
    (gAdd (if i = j then gOfRat c else gZero)
          (if j = swapOA8 i then gMul gI (gOfRat s) else gZero))
    (gAdd (gMul (gOfRat c) (if i = j then gOne else gZero))
          (gMul (gMul gI (gOfRat s)) (if j = swapOA8 i then gOne else gZero)))
  by_cases h1 : i = j <;> by_cases h2 : j = swapOA8 i
  · simp only [it3_if_pos h1, it3_if_pos h2]
    exact bt3_gAdd_congr (bt3_gEq_symm (bt3_gMul_one_r (gOfRat c)))
      (bt3_gEq_symm (bt3_gMul_one_r (gMul gI (gOfRat s))))
  · simp only [it3_if_pos h1, it3_if_neg h2]
    exact bt3_gAdd_congr (bt3_gEq_symm (bt3_gMul_one_r (gOfRat c)))
      (bt3_gEq_symm (bt3_gMul_zero_r (gMul gI (gOfRat s))))
  · simp only [it3_if_neg h1, it3_if_pos h2]
    exact bt3_gAdd_congr (bt3_gEq_symm (bt3_gMul_zero_r (gOfRat c)))
      (bt3_gEq_symm (bt3_gMul_one_r (gMul gI (gOfRat s))))
  · simp only [it3_if_neg h1, it3_if_neg h2]
    exact bt3_gAdd_congr (bt3_gEq_symm (bt3_gMul_zero_r (gOfRat c)))
      (bt3_gEq_symm (bt3_gMul_zero_r (gMul gI (gOfRat s))))

theorem it3_gConj_is (s : RatV3) :
    gEq (gConj (gMul gI (gOfRat s))) (gNeg (gMul gI (gOfRat s))) := by
  have hc1 := it3_gConj_mul gI (gOfRat s)
  have hc2 : gEq (gMul (gConj gI) (gConj (gOfRat s)))
      (gMul (gNeg gI) (gOfRat s)) :=
    bt3_gMul_congr it3_gConj_gI (it3_gConj_gOfRat s)
  have hc3 : gEq (gMul (gNeg gI) (gOfRat s)) (gNeg (gMul gI (gOfRat s))) :=
    SetoidRing.negMulL gaussRing gI (gOfRat s)
  exact bt3_gEq_trans hc1 (bt3_gEq_trans hc2 hc3)

theorem it3_dagger_Ure (c s : RatV3) : mEq (dagger (Ure c s)) (Uredag c s) := by
  have hA := it3_dagger_add (mScale (gOfRat c) (mOne 8))
    (mScale (gMul gI (gOfRat s)) S8)
  have hB1 := it3_dagger_scale (gOfRat c) (mOne 8)
  have hB2 := it3_dagger_scale (gMul gI (gOfRat s)) S8
  have t1 : mEq (dagger (mScale (gOfRat c) (mOne 8))) (mScale (gOfRat c) (mOne 8)) :=
    it3_mEq_trans hB1 (it3_mScale_congr (it3_gConj_gOfRat c) it3_dagger_mOne)
  have t2 : mEq (dagger (mScale (gMul gI (gOfRat s)) S8))
      (mScale (gNeg (gMul gI (gOfRat s))) S8) :=
    it3_mEq_trans hB2 (it3_mScale_congr (it3_gConj_is s) it3_dagger_S8)
  exact it3_mEq_trans hA (it3_mAdd_congr t1 t2)

theorem it3_dagger_Uop (c s : RatV3) : mEq (dagger (Uop c s)) (Uredag c s) :=
  it3_mEq_trans (it3_dagger_congr (it3_Uop_eq_Ure c s)) (it3_dagger_Ure c s)

/-! ### the conjugation expansion of proj -/

def it3X (c : RatV3) (rho : GMat 8) : GMat 8 := mScale (gOfRat c) rho

def it3Y (s : RatV3) (rho : GMat 8) : GMat 8 :=
  mScale (gMul gI (gOfRat s)) (mMul S8 rho)

def it3D (c : RatV3) : GMat 8 := mScale (gOfRat c) (mOne 8)

def it3E (s : RatV3) : GMat 8 :=
  mScale (gNeg (gMul gI (gOfRat s))) S8

theorem it3_mul_DL (c : RatV3) (A : GMat 8) :
    mEq (mMul (it3D c) A) (mScale (gOfRat c) A) :=
  it3_mEq_trans (it3_mMul_scale_l (gOfRat c) (mOne 8) A)
    (it3_mScale_congr (bt3_gEq_refl _) (it3_mMul_mOne_l A))

theorem it3_mul_DR (c : RatV3) (A : GMat 8) :
    mEq (mMul A (it3D c)) (mScale (gOfRat c) A) :=
  it3_mEq_trans (it3_mMul_scale_r (gOfRat c) A (mOne 8))
    (it3_mScale_congr (bt3_gEq_refl _) (it3_mMul_mOne_r A))

theorem it3_mul_XD (c : RatV3) (rho : GMat 8) :
    mEq (mMul (it3X c rho) (it3D c)) (mScale (gOfRat (qMul c c)) rho) := by
  have h1 : mEq (mMul (it3X c rho) (it3D c))
      (mScale (gOfRat c) (mMul rho (it3D c))) :=
    it3_mMul_scale_l (gOfRat c) rho (it3D c)
  have h2 : mEq (mMul rho (it3D c)) (mScale (gOfRat c) rho) := it3_mul_DR c rho
  have h3 : mEq (mScale (gOfRat c) (mMul rho (it3D c)))
      (mScale (gOfRat c) (mScale (gOfRat c) rho)) :=
    it3_mScale_congr (bt3_gEq_refl _) h2
  have h4 : mEq (mScale (gOfRat c) (mScale (gOfRat c) rho))
      (mScale (gMul (gOfRat c) (gOfRat c)) rho) :=
    it3_mEq_symm (it3_mScale_assoc (gOfRat c) (gOfRat c) rho)
  have h5 : mEq (mScale (gMul (gOfRat c) (gOfRat c)) rho)
      (mScale (gOfRat (qMul c c)) rho) :=
    it3_mScale_congr (Qubiticks.QB2.qb2_gMul_gOfRat c c) (it3_mEq_refl rho)
  exact it3_mEq_trans h1 (it3_mEq_trans h3 (it3_mEq_trans h4 h5))

theorem it3_mul_YD (c s : RatV3) (rho : GMat 8) :
    mEq (mMul (it3Y s rho) (it3D c))
        (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho)) := by
  have h1 : mEq (mMul (it3Y s rho) (it3D c))
      (mScale (gMul gI (gOfRat s)) (mMul (mMul S8 rho) (it3D c))) :=
    it3_mMul_scale_l (gMul gI (gOfRat s)) (mMul S8 rho) (it3D c)
  have h2 : mEq (mMul (mMul S8 rho) (it3D c)) (mScale (gOfRat c) (mMul S8 rho)) :=
    it3_mul_DR c (mMul S8 rho)
  have h3 : mEq (mScale (gMul gI (gOfRat s)) (mMul (mMul S8 rho) (it3D c)))
      (mScale (gMul gI (gOfRat s)) (mScale (gOfRat c) (mMul S8 rho))) :=
    it3_mScale_congr (bt3_gEq_refl _) h2
  have h4 : mEq (mScale (gMul gI (gOfRat s)) (mScale (gOfRat c) (mMul S8 rho)))
      (mScale (gMul (gMul gI (gOfRat s)) (gOfRat c)) (mMul S8 rho)) :=
    it3_mEq_symm (it3_mScale_assoc (gMul gI (gOfRat s)) (gOfRat c) (mMul S8 rho))
  have h5 : mEq (mScale (gMul (gMul gI (gOfRat s)) (gOfRat c)) (mMul S8 rho))
      (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho)) :=
    it3_mScale_congr (it3_gMul_is_c s c) (fun _ _ => bt3_gEq_refl _)
  exact it3_mEq_trans h1 (it3_mEq_trans h3 (it3_mEq_trans h4 h5))

theorem it3_mul_XE (c s : RatV3) (rho : GMat 8) :
    mEq (mMul (it3X c rho) (it3E s))
        (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8)) := by
  have h1 : mEq (mMul (it3X c rho) (it3E s))
      (mScale (gOfRat c) (mMul rho (it3E s))) :=
    it3_mMul_scale_l (gOfRat c) rho (it3E s)
  have h2 : mEq (mMul rho (it3E s))
      (mScale (gNeg (gMul gI (gOfRat s))) (mMul rho S8)) :=
    it3_mMul_scale_r (gNeg (gMul gI (gOfRat s))) rho S8
  have h3 : mEq (mScale (gOfRat c) (mMul rho (it3E s)))
      (mScale (gOfRat c) (mScale (gNeg (gMul gI (gOfRat s))) (mMul rho S8))) :=
    it3_mScale_congr (bt3_gEq_refl _) h2
  have h4 : mEq (mScale (gOfRat c) (mScale (gNeg (gMul gI (gOfRat s))) (mMul rho S8)))
      (mScale (gMul (gOfRat c) (gNeg (gMul gI (gOfRat s)))) (mMul rho S8)) :=
    it3_mEq_symm (it3_mScale_assoc (gOfRat c)
      (gNeg (gMul gI (gOfRat s))) (mMul rho S8))
  have h5 : mEq (mScale (gMul (gOfRat c) (gNeg (gMul gI (gOfRat s)))) (mMul rho S8))
      (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8)) :=
    it3_mScale_congr (it3_gMul_c_is_neg c s) (fun _ _ => bt3_gEq_refl _)
  exact it3_mEq_trans h1 (it3_mEq_trans h3 (it3_mEq_trans h4 h5))

theorem it3_mul_YE (s : RatV3) (rho : GMat 8) :
    mEq (mMul (it3Y s rho) (it3E s))
        (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)) := by
  have h1 : mEq (mMul (it3Y s rho) (it3E s))
      (mScale (gMul (gMul gI (gOfRat s)) (gNeg (gMul gI (gOfRat s))))
        (mMul (mMul S8 rho) S8)) :=
    it3_mScale_mMul (gMul gI (gOfRat s)) (gNeg (gMul gI (gOfRat s)))
      (mMul S8 rho) S8
  have h2 : gEq (gMul (gMul gI (gOfRat s)) (gNeg (gMul gI (gOfRat s))))
      (gOfRat (qMul s s)) :=
    bt3_gEq_trans (it3_gMul_is_neg_is s) (Qubiticks.QB2.qb2_gMul_gOfRat s s)
  exact it3_mEq_trans h1 (it3_mScale_congr h2 (fun _ _ => bt3_gEq_refl _))

theorem it3_proj_expand (c s : RatV3) (rho : GMat 8) :
    mEq (proj c s rho)
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho)
                  (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)))
            (mScale (gMul gI (gOfRat (qMul c s)))
                    (mSub (mMul S8 rho) (mMul rho S8)))) := by
  unfold proj
  have h1 : mEq (mMul (mMul (Uop c s) rho) (dagger (Uop c s)))
      (mMul (mMul (Ure c s) rho) (Uredag c s)) :=
    it3_mMul_congr (it3_mMul_congr (it3_Uop_eq_Ure c s) (it3_mEq_refl rho))
      (it3_dagger_Uop c s)
  have hstep : mEq (mMul (Ure c s) rho) (mAdd (it3X c rho) (it3Y s rho)) := by
    have e1 : mEq (mMul (mAdd (it3D c) (mScale (gMul gI (gOfRat s)) S8)) rho)
        (mAdd (mMul (it3D c) rho) (mMul (mScale (gMul gI (gOfRat s)) S8) rho)) :=
      it3_mMul_add_l (it3D c) (mScale (gMul gI (gOfRat s)) S8) rho
    have e2 : mEq (mMul (it3D c) rho) (it3X c rho) := it3_mul_DL c rho
    have e3 : mEq (mMul (mScale (gMul gI (gOfRat s)) S8) rho) (it3Y s rho) :=
      it3_mMul_scale_l (gMul gI (gOfRat s)) S8 rho
    exact it3_mEq_trans e1 (it3_mAdd_congr e2 e3)
  have h2 : mEq (mMul (mMul (Ure c s) rho) (Uredag c s))
      (mMul (mAdd (it3X c rho) (it3Y s rho)) (Uredag c s)) :=
    it3_mMul_congr hstep (it3_mEq_refl (Uredag c s))
  have h3 : mEq (mMul (mAdd (it3X c rho) (it3Y s rho)) (Uredag c s))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho)
                  (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho)))
            (mAdd (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8))
                  (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)))) := by
    have hB : mEq (mMul (mAdd (it3X c rho) (it3Y s rho)) (Uredag c s))
        (mAdd (mMul (mAdd (it3X c rho) (it3Y s rho)) (it3D c))
              (mMul (mAdd (it3X c rho) (it3Y s rho)) (it3E s))) :=
      it3_mMul_add_r (mAdd (it3X c rho) (it3Y s rho)) (it3D c) (it3E s)
    have hBD : mEq (mMul (mAdd (it3X c rho) (it3Y s rho)) (it3D c))
        (mAdd (mScale (gOfRat (qMul c c)) rho)
              (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho))) :=
      it3_mEq_trans (it3_mMul_add_l (it3X c rho) (it3Y s rho) (it3D c))
        (it3_mAdd_congr (it3_mul_XD c rho) (it3_mul_YD c s rho))
    have hBE : mEq (mMul (mAdd (it3X c rho) (it3Y s rho)) (it3E s))
        (mAdd (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8))
              (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8))) :=
      it3_mEq_trans (it3_mMul_add_l (it3X c rho) (it3Y s rho) (it3E s))
        (it3_mAdd_congr (it3_mul_XE c s rho) (it3_mul_YE s rho))
    exact it3_mEq_trans hB (it3_mAdd_congr hBD hBE)
  have h4 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho)
                  (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho)))
            (mAdd (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8))
                  (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8))))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho)
                  (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)))
            (mAdd (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho))
                  (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8)))) :=
    it3_mAdd4_swap _ _ _ _
  have h5 : mEq
      (mAdd (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho))
            (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8)))
      (mScale (gMul gI (gOfRat (qMul c s)))
        (mSub (mMul S8 rho) (mMul rho S8))) := by
    have e1 : mEq
        (mAdd (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho))
              (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8)))
        (mAdd (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho))
              (mNeg (mScale (gMul gI (gOfRat (qMul c s))) (mMul rho S8)))) :=
      it3_mAdd_congr (fun _ _ => bt3_gEq_refl _)
        (it3_mEq_symm (it3_mNeg_scale (gMul gI (gOfRat (qMul c s))) (mMul rho S8)))
    exact it3_mEq_trans e1
      (it3_mEq_symm (it3_mScale_mSub (gMul gI (gOfRat (qMul c s)))
        (mMul S8 rho) (mMul rho S8)))
  have h6 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho)
                  (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)))
            (mAdd (mScale (gMul gI (gOfRat (qMul c s))) (mMul S8 rho))
                  (mScale (gNeg (gMul gI (gOfRat (qMul c s)))) (mMul rho S8))))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho)
                  (mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)))
            (mScale (gMul gI (gOfRat (qMul c s)))
                    (mSub (mMul S8 rho) (mMul rho S8)))) :=
    it3_mAdd_congr (fun _ _ => bt3_gEq_refl _) h5
  exact it3_mEq_trans h1 (it3_mEq_trans h2 (it3_mEq_trans h3 (it3_mEq_trans h4 h6)))

/-! ### partial-trace linearity and concrete evaluations -/

theorem it3_pTraceO_add (A B : GMat 8) :
    mEq (pTraceO (mAdd A B)) (mAdd (pTraceO A) (pTraceO B)) := by
  intro k l
  exact qb1_gAdd4_swap (A (lift8lo k) (lift8lo l)) (B (lift8lo k) (lift8lo l))
    (A (lift8hi k) (lift8hi l)) (B (lift8hi k) (lift8hi l))

theorem it3_pTraceA_add (A B : GMat 8) :
    mEq (pTraceA (mAdd A B)) (mAdd (pTraceA A) (pTraceA B)) := by
  intro k l
  exact qb1_gAdd4_swap (A (obIdx k ⟨0, by decide⟩) (obIdx l ⟨0, by decide⟩))
    (B (obIdx k ⟨0, by decide⟩) (obIdx l ⟨0, by decide⟩))
    (A (obIdx k ⟨1, by decide⟩) (obIdx l ⟨1, by decide⟩))
    (B (obIdx k ⟨1, by decide⟩) (obIdx l ⟨1, by decide⟩))

theorem it3_pTraceB_add (A B : GMat 8) :
    mEq (pTraceB (mAdd A B)) (mAdd (pTraceB A) (pTraceB B)) := by
  intro k l
  exact qb1_gAdd4_swap (A (oaIdx k ⟨0, by decide⟩) (oaIdx l ⟨0, by decide⟩))
    (B (oaIdx k ⟨0, by decide⟩) (oaIdx l ⟨0, by decide⟩))
    (A (oaIdx k ⟨1, by decide⟩) (oaIdx l ⟨1, by decide⟩))
    (B (oaIdx k ⟨1, by decide⟩) (oaIdx l ⟨1, by decide⟩))

theorem it3_pTraceO_scale (a : GaussianRat) (A : GMat 8) :
    mEq (pTraceO (mScale a A)) (mScale a (pTraceO A)) := by
  intro k l
  exact bt3_gEq_symm (bt3_gMul_distrib_l a (A (lift8lo k) (lift8lo l))
    (A (lift8hi k) (lift8hi l)))

theorem it3_pTraceA_scale (a : GaussianRat) (A : GMat 8) :
    mEq (pTraceA (mScale a A)) (mScale a (pTraceA A)) := by
  intro k l
  exact bt3_gEq_symm (bt3_gMul_distrib_l a
    (A (obIdx k ⟨0, by decide⟩) (obIdx l ⟨0, by decide⟩))
    (A (obIdx k ⟨1, by decide⟩) (obIdx l ⟨1, by decide⟩)))

theorem it3_pTraceB_scale (a : GaussianRat) (A : GMat 8) :
    mEq (pTraceB (mScale a A)) (mScale a (pTraceB A)) := by
  intro k l
  exact bt3_gEq_symm (bt3_gMul_distrib_l a
    (A (oaIdx k ⟨0, by decide⟩) (oaIdx l ⟨0, by decide⟩))
    (A (oaIdx k ⟨1, by decide⟩) (oaIdx l ⟨1, by decide⟩)))

/-! ### congruence of the partial traces and the concrete evaluations -/

theorem it3_pTraceO_congr {A B : GMat 8} (h : mEq A B) : mEq (pTraceO A) (pTraceO B) :=
  fun k l => bt3_gAdd_congr (h _ _) (h _ _)

theorem it3_pTraceA_congr {A B : GMat 8} (h : mEq A B) : mEq (pTraceA A) (pTraceA B) :=
  fun k l => bt3_gAdd_congr (h _ _) (h _ _)

theorem it3_pTraceB_congr {A B : GMat 8} (h : mEq A B) : mEq (pTraceB A) (pTraceB B) :=
  fun k l => bt3_gAdd_congr (h _ _) (h _ _)

theorem it3_pO_phi_0 : mEq (pTraceO rho0Phi) bellPhi := by decide
theorem it3_pO_phi_1 : mEq (pTraceO (mMul (mMul S8 rho0Phi) S8)) rho_circ := by decide
theorem it3_pO_phi_2 :
    mEq (pTraceO (mSub (mMul S8 rho0Phi) (mMul rho0Phi S8))) (mZero 4) := by decide
theorem it3_pA_phi_0 : mEq (pTraceA rho0Phi) rho_circ := by decide
theorem it3_pA_phi_1 : mEq (pTraceA (mMul (mMul S8 rho0Phi) S8)) bellPhi := by decide
theorem it3_pA_phi_2 :
    mEq (pTraceA (mSub (mMul S8 rho0Phi) (mMul rho0Phi S8))) (mZero 4) := by decide
theorem it3_pB_phi_0 : mEq (pTraceB rho0Phi) rho_circ := by decide
theorem it3_pB_phi_1 : mEq (pTraceB (mMul (mMul S8 rho0Phi) S8)) rho_circ := by decide
theorem it3_pB_phi_2 :
    mEq (pTraceB (mSub (mMul S8 rho0Phi) (mMul rho0Phi S8))) (mZero 4) := by decide
theorem it3_pO_psi_0 : mEq (pTraceO rho0Psi) bellPsi := by decide
theorem it3_pO_psi_1 : mEq (pTraceO (mMul (mMul S8 rho0Psi) S8)) rho_circ := by decide
theorem it3_pO_psi_2 :
    mEq (pTraceO (mSub (mMul S8 rho0Psi) (mMul rho0Psi S8))) (mZero 4) := by decide
theorem it3_pA_psi_0 : mEq (pTraceA rho0Psi) rho_circ := by decide
theorem it3_pA_psi_1 : mEq (pTraceA (mMul (mMul S8 rho0Psi) S8)) bellPsi := by decide
theorem it3_pA_psi_2 :
    mEq (pTraceA (mSub (mMul S8 rho0Psi) (mMul rho0Psi S8))) (mZero 4) := by decide

/-! ### the trace of the expanded conjugation, generic in the partial trace -/

theorem it3_proj_trace_expand (X : GMat 8 → Mat4)
    (hcongr : ∀ A B, mEq A B → mEq (X A) (X B))
    (hadd : ∀ A B, mEq (X (mAdd A B)) (mAdd (X A) (X B)))
    (hscale : ∀ a A, mEq (X (mScale a A)) (mScale a (X A)))
    (c s : RatV3) (rho : GMat 8) :
    mEq (X (proj c s rho))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) (X rho))
                  (mScale (gOfRat (qMul s s)) (X (mMul (mMul S8 rho) S8))))
            (mScale (gMul gI (gOfRat (qMul c s)))
                    (X (mSub (mMul S8 rho) (mMul rho S8))))) := by
  let A : GMat 8 := mScale (gOfRat (qMul c c)) rho
  let B : GMat 8 := mScale (gOfRat (qMul s s)) (mMul (mMul S8 rho) S8)
  let C : GMat 8 := mScale (gMul gI (gOfRat (qMul c s)))
    (mSub (mMul S8 rho) (mMul rho S8))
  have h1 : mEq (X (proj c s rho)) (X (mAdd (mAdd A B) C)) :=
    hcongr _ _ (it3_proj_expand c s rho)
  have e1 : mEq (X (mAdd (mAdd A B) C)) (mAdd (X (mAdd A B)) (X C)) := hadd _ _
  have e2 : mEq (mAdd (X (mAdd A B)) (X C)) (mAdd (mAdd (X A) (X B)) (X C)) :=
    it3_mAdd_congr (hadd A B) (it3_mEq_refl (X C))
  have eA : mEq (X A) (mScale (gOfRat (qMul c c)) (X rho)) := hscale _ _
  have eB : mEq (X B) (mScale (gOfRat (qMul s s)) (X (mMul (mMul S8 rho) S8))) :=
    hscale _ _
  have eC : mEq (X C) (mScale (gMul gI (gOfRat (qMul c s)))
      (X (mSub (mMul S8 rho) (mMul rho S8)))) := hscale _ _
  have e3 : mEq (mAdd (mAdd (X A) (X B)) (X C))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) (X rho))
                  (mScale (gOfRat (qMul s s)) (X (mMul (mMul S8 rho) S8))))
            (mScale (gMul gI (gOfRat (qMul c s)))
                    (X (mSub (mMul S8 rho) (mMul rho S8))))) :=
    it3_mAdd_congr (it3_mAdd_congr eA eB) eC
  exact it3_mEq_trans h1 (it3_mEq_trans e1 (it3_mEq_trans e2 e3))

/-! ### scalar helpers -/

theorem it3_gNeg_eq_mul_negOne (x : GaussianRat) :
    gEq (gNeg x) (gMul (gNeg gOne) x) :=
  gRing_eq (fun _ => x) (RExpr.neg (RExpr.var 0))
    (RExpr.mul (RExpr.const (-1)) (RExpr.var 0)) rfl

theorem it3_mNeg_eq_scale_negOne {n : Nat} (A : GMat n) :
    mEq (mNeg A) (mScale (gNeg gOne) A) :=
  fun i j => it3_gNeg_eq_mul_negOne (A i j)

theorem it3_gSub_gOfRat (x y : RatV3) :
    gEq (gSub (gOfRat x) (gOfRat y)) (gOfRat (qSub x y)) :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (gneg_ofRat y))
    (gadd_ofRat x (qNeg y))

theorem it3_scalar_s_sub (c s : RatV3) (h : qEq (qAdd (qMul c c) (qMul s s)) qOne) :
    qEq (qAdd (qMul s s) (qNeg qOne)) (qNeg (qMul c c)) := by
  have hsum : qEq (qAdd (qMul c c) (qAdd (qMul s s) (qNeg qOne))) qZero := by
    have e1 : qEq (qAdd (qMul c c) (qAdd (qMul s s) (qNeg qOne)))
        (qSub (qAdd (qMul c c) (qMul s s)) qOne) :=
      qRing_eq (qenv2 c s)
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.neg (RExpr.const 1))))
        (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.const 1)) rfl
    have e2 : qEq (qSub (qAdd (qMul c c) (qMul s s)) qOne) (qSub qOne qOne) :=
      qEq_congr_sub h (qEq_refl qOne)
    have e3 : qEq (qSub qOne qOne) qZero := (it3_sub_zero_iff qOne qOne).mpr (qEq_refl qOne)
    exact qEq_trans e1 (qEq_trans e2 e3)
  exact SetoidRing.negEqOfAdd ratRing hsum

theorem it3_scalar_c_sub (c s : RatV3) (h : qEq (qAdd (qMul c c) (qMul s s)) qOne) :
    qEq (qAdd (qMul c c) (qNeg qOne)) (qNeg (qMul s s)) :=
  it3_scalar_s_sub s c (qEq_trans (qAdd_comm (qMul s s) (qMul c c)) h)

theorem it3_scalar_phi (c s : RatV3) (h : qEq (qAdd (qMul c c) (qMul s s)) qOne) :
    qEq (qAdd (qMul (qMul s s) qQuarter) (qMul (qMul c c) qQuarter)) qQuarter := by
  have hswap : qEq (qAdd (qMul (qMul s s) qQuarter) (qMul (qMul c c) qQuarter))
      (qMul (qAdd (qMul s s) (qMul c c)) qQuarter) :=
    qRing_eq (qenv3 s c qQuarter)
      (RExpr.add (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 2))
        (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.var 2)))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1))) (RExpr.var 2)) rfl
  have h1 : qEq (qMul (qAdd (qMul s s) (qMul c c)) qQuarter)
      (qMul (qAdd (qMul c c) (qMul s s)) qQuarter) :=
    qEq_congr_mul (qAdd_comm (qMul s s) (qMul c c)) (qEq_refl qQuarter)
  have h2 : qEq (qMul (qAdd (qMul c c) (qMul s s)) qQuarter)
      (qMul qOne qQuarter) :=
    qEq_congr_mul h (qEq_refl qQuarter)
  have h3 : qEq (qMul qOne qQuarter) qQuarter := by decide
  exact qEq_trans hswap (qEq_trans h1 (qEq_trans h2 h3))

theorem it3_scalar_psi (c s : RatV3) (h : qEq (qAdd (qMul c c) (qMul s s)) qOne) :
    qEq (qAdd (qAdd (qMul c c) (qMul (qMul s s) qQuarter))
              (qAdd (qMul s s) (qMul (qMul c c) qQuarter))) qFiveQuarters := by
  have hpoly : qEq
      (qAdd (qAdd (qMul c c) (qMul (qMul s s) qQuarter))
            (qAdd (qMul s s) (qMul (qMul c c) qQuarter)))
      (qMul (qAdd (qMul c c) (qMul s s)) (qAdd qOne qQuarter)) :=
    qRing_eq (qenv3 c s qQuarter)
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.var 2)))
        (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1))
          (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 2))))
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
        (RExpr.add (RExpr.const 1) (RExpr.var 2))) rfl
  have h1 : qEq (qMul (qAdd (qMul c c) (qMul s s)) (qAdd qOne qQuarter))
      (qMul qOne (qAdd qOne qQuarter)) :=
    qEq_congr_mul h (qEq_refl (qAdd qOne qQuarter))
  have h2 : qEq (qMul qOne (qAdd qOne qQuarter)) (qAdd qOne qQuarter) := by decide
  have h3 : qEq (qAdd qOne qQuarter) qFiveQuarters := by decide
  exact qEq_trans hpoly (qEq_trans h1 (qEq_trans h2 h3))

theorem it3_scalar_ds2_one (a : RatV3) :
    qEq (qMul qTwo (qMul (qMul a a) qThreeQuarters))
        (qMul qThreeHalves (qMul a a)) := by
  have hpoly : qEq (qMul qTwo (qMul (qMul a a) qThreeQuarters))
      (qMul (qMul qTwo qThreeQuarters) (qMul a a)) :=
    qRing_eq (qenv2 a qThreeQuarters)
      (RExpr.mul (RExpr.const 2)
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 1)))
      (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
        (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl
  have hc : qEq (qMul qTwo qThreeQuarters) qThreeHalves := by decide
  exact qEq_trans hpoly (qEq_congr_mul hc (qEq_refl (qMul a a)))

theorem it3_scalar_defect_exact (c s : RatV3)
    (h : qEq (qAdd (qMul c c) (qMul s s)) qOne) :
    qEq (qSub qThreeHalves
          (qAdd (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
                (qMul qThreeHalves (qMul (qMul s s) (qMul s s)))))
        (qMul (qMul qThree (qMul c c)) (qMul s s)) := by
  have hdiff : qEq
      (qSub (qSub qThreeHalves
              (qAdd (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
                    (qMul qThreeHalves (qMul (qMul s s) (qMul s s)))))
            (qMul (qMul qThree (qMul c c)) (qMul s s))) qZero := by
    have hpoly : qEq
        (qSub (qSub qThreeHalves
                (qAdd (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
                      (qMul qThreeHalves (qMul (qMul s s) (qMul s s)))))
              (qMul (qMul qThree (qMul c c)) (qMul s s)))
        (qAdd (qMul qThreeHalves
                (qSub qOne (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))))
              (qMul (qSub (qAdd qThreeHalves qThreeHalves) qThree)
                (qMul (qMul c c) (qMul s s)))) :=
      qRing_eq (qenv3 c s qThreeHalves)
        (RExpr.sub
          (RExpr.sub (RExpr.var 2)
            (RExpr.add
              (RExpr.mul (RExpr.var 2)
                (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                  (RExpr.mul (RExpr.var 0) (RExpr.var 0))))
              (RExpr.mul (RExpr.var 2)
                (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1))
                  (RExpr.mul (RExpr.var 1) (RExpr.var 1))))))
          (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
            (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
        (RExpr.add
          (RExpr.mul (RExpr.var 2)
            (RExpr.sub (RExpr.const 1)
              (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                  (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
                (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                  (RExpr.mul (RExpr.var 1) (RExpr.var 1))))))
          (RExpr.mul (RExpr.sub (RExpr.add (RExpr.var 2) (RExpr.var 2))
              (RExpr.const 3))
            (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
              (RExpr.mul (RExpr.var 1) (RExpr.var 1))))) rfl
    have hsq1 : qEq (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))
        qOne := qEq_congr_mul h h
    have hz1 : qEq
        (qMul qThreeHalves
          (qSub qOne (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))))
        qZero := by
      have e1 : qEq (qSub qOne (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s))))
          (qSub qOne qOne) := qEq_congr_sub (qEq_refl qOne) hsq1
      have e2 : qEq (qSub qOne qOne) qZero := (it3_sub_zero_iff qOne qOne).mpr (qEq_refl qOne)
      have e3 : qEq (qMul qThreeHalves qZero) qZero :=
        qRing_eq (qenv1 qThreeHalves)
          (RExpr.mul (RExpr.var 0) (RExpr.const 0)) (RExpr.const 0) rfl
      exact qEq_trans (qEq_congr_mul (qEq_refl qThreeHalves) (qEq_trans e1 e2)) e3
    have hz2 : qEq
        (qMul (qSub (qAdd qThreeHalves qThreeHalves) qThree)
          (qMul (qMul c c) (qMul s s))) qZero := by
      have hconst : qEq (qSub (qAdd qThreeHalves qThreeHalves) qThree) qZero := by decide
      have e1 : qEq (qMul (qSub (qAdd qThreeHalves qThreeHalves) qThree)
            (qMul (qMul c c) (qMul s s)))
          (qMul qZero (qMul (qMul c c) (qMul s s))) :=
        qEq_congr_mul hconst (qEq_refl _)
      have e2 : qEq (qMul qZero (qMul (qMul c c) (qMul s s))) qZero :=
        qRing_eq (qenv1 (qMul (qMul c c) (qMul s s)))
          (RExpr.mul (RExpr.const 0) (RExpr.var 0)) (RExpr.const 0) rfl
      exact qEq_trans e1 e2
    have hfin : qEq (qAdd
        (qMul qThreeHalves
          (qSub qOne (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))))
        (qMul (qSub (qAdd qThreeHalves qThreeHalves) qThree)
          (qMul (qMul c c) (qMul s s)))) qZero := by
      have e1 : qEq (qAdd
          (qMul qThreeHalves
            (qSub qOne (qMul (qAdd (qMul c c) (qMul s s)) (qAdd (qMul c c) (qMul s s)))))
          (qMul (qSub (qAdd qThreeHalves qThreeHalves) qThree)
            (qMul (qMul c c) (qMul s s))))
          (qAdd qZero qZero) :=
        qEq_congr_add hz1 hz2
      have e2 : qEq (qAdd qZero qZero) qZero := qZero_add qZero
      exact qEq_trans e1 e2
    exact qEq_trans hpoly hfin
  exact (it3_sub_zero_iff _ _).mp hdiff

/-! ### the Werner reductions -/

theorem it3_werner_AB_general (bell : Mat4) (rho : GMat 8)
    (h0 : mEq (pTraceO rho) bell)
    (h1 : mEq (pTraceO (mMul (mMul S8 rho) S8)) rho_circ)
    (h2 : mEq (pTraceO (mSub (mMul S8 rho) (mMul rho S8))) (mZero 4))
    (c s : RatV3) :
    mEq (pTraceO (proj c s rho))
      (fun i j => gAdd (gMul (gOfRat (qMul c c)) (bell i j))
                        (gMul (gOfRat (qMul s s)) (rho_circ i j))) := by
  have base := it3_proj_trace_expand pTraceO (fun A B h => it3_pTraceO_congr h)
    it3_pTraceO_add it3_pTraceO_scale c s rho
  have e1 : mEq (pTraceO (proj c s rho))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) bell)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mScale (gMul gI (gOfRat (qMul c s))) (mZero 4))) :=
    it3_mEq_trans base
      (it3_mAdd_congr
        (it3_mAdd_congr
          (it3_mScale_congr (bt3_gEq_refl _) h0)
          (it3_mScale_congr (bt3_gEq_refl _) h1))
        (it3_mScale_congr (bt3_gEq_refl _) h2))
  have e2 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) bell)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mScale (gMul gI (gOfRat (qMul c s))) (mZero 4)))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) bell)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mZero 4)) :=
    it3_mAdd_congr (fun _ _ => bt3_gEq_refl _) (it3_mScale_zero _)
  exact it3_mEq_trans e1 (it3_mEq_trans e2
    (it3_mAdd_zero_r (mAdd (mScale (gOfRat (qMul c c)) bell)
      (mScale (gOfRat (qMul s s)) rho_circ))))

theorem it3_werner_OB_general (bell : Mat4) (rho : GMat 8)
    (h0 : mEq (pTraceA rho) rho_circ)
    (h1 : mEq (pTraceA (mMul (mMul S8 rho) S8)) bell)
    (h2 : mEq (pTraceA (mSub (mMul S8 rho) (mMul rho S8))) (mZero 4))
    (c s : RatV3) :
    mEq (pTraceA (proj c s rho))
      (fun i j => gAdd (gMul (gOfRat (qMul s s)) (bell i j))
                        (gMul (gOfRat (qMul c c)) (rho_circ i j))) := by
  have base := it3_proj_trace_expand pTraceA (fun A B h => it3_pTraceA_congr h)
    it3_pTraceA_add it3_pTraceA_scale c s rho
  have e1 : mEq (pTraceA (proj c s rho))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) bell))
            (mScale (gMul gI (gOfRat (qMul c s))) (mZero 4))) :=
    it3_mEq_trans base
      (it3_mAdd_congr
        (it3_mAdd_congr
          (it3_mScale_congr (bt3_gEq_refl _) h0)
          (it3_mScale_congr (bt3_gEq_refl _) h1))
        (it3_mScale_congr (bt3_gEq_refl _) h2))
  have e2 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) bell))
            (mScale (gMul gI (gOfRat (qMul c s))) (mZero 4)))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) bell))
            (mZero 4)) :=
    it3_mAdd_congr (fun _ _ => bt3_gEq_refl _) (it3_mScale_zero _)
  have e3 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) bell))
            (mZero 4))
      (mAdd (mAdd (mScale (gOfRat (qMul s s)) bell)
                  (mScale (gOfRat (qMul c c)) rho_circ))
            (mZero 4)) :=
    it3_mAdd_congr (it3_mAdd_comm _ _) (fun _ _ => bt3_gEq_refl _)
  have e4 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul s s)) bell)
                  (mScale (gOfRat (qMul c c)) rho_circ))
            (mZero 4))
      (mAdd (mScale (gOfRat (qMul s s)) bell)
            (mScale (gOfRat (qMul c c)) rho_circ)) :=
    it3_mAdd_zero_r _
  exact it3_mEq_trans e1 (it3_mEq_trans e2 (it3_mEq_trans e3 e4))

theorem it3_werner_OA_general (rho : GMat 8)
    (h0 : mEq (pTraceB rho) rho_circ)
    (h1 : mEq (pTraceB (mMul (mMul S8 rho) S8)) rho_circ)
    (h2 : mEq (pTraceB (mSub (mMul S8 rho) (mMul rho S8))) (mZero 4))
    (c s : RatV3) (hcs : qEq (qAdd (qMul c c) (qMul s s)) qOne) :
    mEq (pTraceB (proj c s rho)) rho_circ := by
  have base := it3_proj_trace_expand pTraceB (fun A B h => it3_pTraceB_congr h)
    it3_pTraceB_add it3_pTraceB_scale c s rho
  have e1 : mEq (pTraceB (proj c s rho))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mScale (gMul gI (gOfRat (qMul c s))) (mZero 4))) :=
    it3_mEq_trans base
      (it3_mAdd_congr
        (it3_mAdd_congr
          (it3_mScale_congr (bt3_gEq_refl _) h0)
          (it3_mScale_congr (bt3_gEq_refl _) h1))
        (it3_mScale_congr (bt3_gEq_refl _) h2))
  have e2 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mScale (gMul gI (gOfRat (qMul c s))) (mZero 4)))
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mZero 4)) :=
    it3_mAdd_congr (fun _ _ => bt3_gEq_refl _) (it3_mScale_zero _)
  have e3 : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
                  (mScale (gOfRat (qMul s s)) rho_circ))
            (mZero 4))
      (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
            (mScale (gOfRat (qMul s s)) rho_circ)) :=
    it3_mAdd_zero_r _
  have e4 : mEq
      (mAdd (mScale (gOfRat (qMul c c)) rho_circ)
            (mScale (gOfRat (qMul s s)) rho_circ))
      (mScale (gAdd (gOfRat (qMul c c)) (gOfRat (qMul s s))) rho_circ) :=
    it3_mScale_add_coeff (gOfRat (qMul c c)) (gOfRat (qMul s s)) rho_circ
  have e5 : mEq
      (mScale (gAdd (gOfRat (qMul c c)) (gOfRat (qMul s s))) rho_circ)
      (mScale (gOfRat (qAdd (qMul c c) (qMul s s))) rho_circ) :=
    it3_mScale_congr (gadd_ofRat (qMul c c) (qMul s s)) (fun _ _ => bt3_gEq_refl _)
  have e6 : mEq
      (mScale (gOfRat (qAdd (qMul c c) (qMul s s))) rho_circ)
      (mScale (gOfRat qOne) rho_circ) :=
    it3_mScale_congr (Qubiticks.QB2.qb2_gOfRat_congr hcs) (fun _ _ => bt3_gEq_refl _)
  have e7 : mEq (mScale (gOfRat qOne) rho_circ) (mScale gOne rho_circ) :=
    it3_mScale_congr (bt3_gEq_refl gOne) (fun _ _ => bt3_gEq_refl _)
  have e8 : mEq (mScale gOne rho_circ) rho_circ := it3_mScale_one rho_circ
  exact it3_mEq_trans e1 (it3_mEq_trans e2 (it3_mEq_trans e3
    (it3_mEq_trans e4 (it3_mEq_trans e5 (it3_mEq_trans e6 (it3_mEq_trans e7 e8))))))

/-! ### pV bilinearity -/

theorem it3_tr4_add (A B : Mat4) : gEq (tr4 (mAdd A B)) (gAdd (tr4 A) (tr4 B)) := by
  rw [qb1_tr4_entry (mAdd A B), qb1_tr4_entry A, qb1_tr4_entry B]
  exact qb1_gsum_map_add (fun i : Fin 4 => A i i) (fun i : Fin 4 => B i i)
    (List.finRange 4)

theorem it3_tr4_scale (a : GaussianRat) (A : Mat4) :
    gEq (tr4 (mScale a A)) (gMul a (tr4 A)) := by
  rw [qb1_tr4_entry (mScale a A), qb1_tr4_entry A]
  exact qb1_gsum_distrib_left a (fun i : Fin 4 => A i i) (List.finRange 4)

theorem it3_pV_congr {A B : Mat4} (h : mEq A B) : gEq (pV A) (pV B) :=
  qb1_tr4_congr (it3_mMul_congr (it3_mEq_refl PiV) h)

theorem it3_pV_add (A B : Mat4) : gEq (pV (mAdd A B)) (gAdd (pV A) (pV B)) := by
  unfold pV
  have h1 : mEq (mMul PiV (mAdd A B)) (mAdd (mMul PiV A) (mMul PiV B)) :=
    it3_mMul_add_r PiV A B
  exact bt3_gEq_trans (qb1_tr4_congr h1) (it3_tr4_add (mMul PiV A) (mMul PiV B))

theorem it3_pV_scale (a : GaussianRat) (A : Mat4) :
    gEq (pV (mScale a A)) (gMul a (pV A)) := by
  unfold pV
  have h1 : mEq (mMul PiV (mScale a A)) (mScale a (mMul PiV A)) :=
    it3_mMul_scale_r a PiV A
  exact bt3_gEq_trans (qb1_tr4_congr h1) (it3_tr4_scale a (mMul PiV A))

theorem it3_pV_bilinear (X Y : Mat4) (a b : GaussianRat) :
    gEq (pV (fun i j => gAdd (gMul a (X i j)) (gMul b (Y i j))))
        (gAdd (gMul a (pV X)) (gMul b (pV Y))) := by
  have hdef : mEq (fun i j => gAdd (gMul a (X i j)) (gMul b (Y i j)))
      (mAdd (mScale a X) (mScale b Y)) :=
    fun _ _ => bt3_gEq_refl _
  exact bt3_gEq_trans (it3_pV_congr hdef)
    (bt3_gEq_trans (it3_pV_add (mScale a X) (mScale b Y))
      (bt3_gAdd_congr (it3_pV_scale a X) (it3_pV_scale b Y)))

theorem it3_pV_circ : gEq (pV rho_circ) (gOfRat qQuarter) := by decide
theorem it3_pV_bellPhi : gEq (pV bellPhi) gZero := by decide
theorem it3_pV_bellPsi : gEq (pV bellPsi) gOne := by decide

theorem it3_pV_werner_AB_phi (c s : RatV3) :
    gEq (pV (fun i j => gAdd (gMul (gOfRat (qMul c c)) (bellPhi i j))
                                  (gMul (gOfRat (qMul s s)) (rho_circ i j))))
        (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)) := by
  have b := it3_pV_bilinear bellPhi rho_circ (gOfRat (qMul c c)) (gOfRat (qMul s s))
  have h1 : gEq (gAdd (gMul (gOfRat (qMul c c)) (pV bellPhi))
                        (gMul (gOfRat (qMul s s)) (pV rho_circ)))
                (gAdd (gMul (gOfRat (qMul c c)) gZero)
                      (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_bellPhi)
      (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_circ)
  have h2 : gEq (gAdd (gMul (gOfRat (qMul c c)) gZero)
                        (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)))
                (gAdd gZero (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_zero_r _) (bt3_gEq_refl _)
  have h3 : gEq (gAdd gZero (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)))
                (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)) :=
    bt3_gAdd_zero_l _
  exact bt3_gEq_trans b (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3))

theorem it3_pV_werner_OB_phi (c s : RatV3) :
    gEq (pV (fun i j => gAdd (gMul (gOfRat (qMul s s)) (bellPhi i j))
                                  (gMul (gOfRat (qMul c c)) (rho_circ i j))))
        (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)) := by
  have b := it3_pV_bilinear bellPhi rho_circ (gOfRat (qMul s s)) (gOfRat (qMul c c))
  have h1 : gEq (gAdd (gMul (gOfRat (qMul s s)) (pV bellPhi))
                        (gMul (gOfRat (qMul c c)) (pV rho_circ)))
                (gAdd (gMul (gOfRat (qMul s s)) gZero)
                      (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_bellPhi)
      (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_circ)
  have h2 : gEq (gAdd (gMul (gOfRat (qMul s s)) gZero)
                        (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)))
                (gAdd gZero (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_zero_r _) (bt3_gEq_refl _)
  have h3 : gEq (gAdd gZero (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)))
                (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)) :=
    bt3_gAdd_zero_l _
  exact bt3_gEq_trans b (bt3_gEq_trans h1 (bt3_gEq_trans h2 h3))

theorem it3_pV_werner_AB_psi (c s : RatV3) :
    gEq (pV (fun i j => gAdd (gMul (gOfRat (qMul c c)) (bellPsi i j))
                                  (gMul (gOfRat (qMul s s)) (rho_circ i j))))
        (gAdd (gOfRat (qMul c c))
              (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))) := by
  have b := it3_pV_bilinear bellPsi rho_circ (gOfRat (qMul c c)) (gOfRat (qMul s s))
  have h1 : gEq (gAdd (gMul (gOfRat (qMul c c)) (pV bellPsi))
                        (gMul (gOfRat (qMul s s)) (pV rho_circ)))
                (gAdd (gMul (gOfRat (qMul c c)) gOne)
                      (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_bellPsi)
      (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_circ)
  have h2 : gEq (gAdd (gMul (gOfRat (qMul c c)) gOne)
                        (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)))
                (gAdd (gOfRat (qMul c c))
                      (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_one_r _) (bt3_gEq_refl _)
  exact bt3_gEq_trans b (bt3_gEq_trans h1 h2)

theorem it3_pV_werner_OB_psi (c s : RatV3) :
    gEq (pV (fun i j => gAdd (gMul (gOfRat (qMul s s)) (bellPsi i j))
                                  (gMul (gOfRat (qMul c c)) (rho_circ i j))))
        (gAdd (gOfRat (qMul s s))
              (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) := by
  have b := it3_pV_bilinear bellPsi rho_circ (gOfRat (qMul s s)) (gOfRat (qMul c c))
  have h1 : gEq (gAdd (gMul (gOfRat (qMul s s)) (pV bellPsi))
                        (gMul (gOfRat (qMul c c)) (pV rho_circ)))
                (gAdd (gMul (gOfRat (qMul s s)) gOne)
                      (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_bellPsi)
      (bt3_gMul_congr (bt3_gEq_refl _) it3_pV_circ)
  have h2 : gEq (gAdd (gMul (gOfRat (qMul s s)) gOne)
                        (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)))
                (gAdd (gOfRat (qMul s s))
                      (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr (bt3_gMul_one_r _) (bt3_gEq_refl _)
  exact bt3_gEq_trans b (bt3_gEq_trans h1 h2)

/-! ### deltaS2 of the marginals -/

theorem it3_deltaS2_congr {A B : Mat4} (h : mEq A B) : gEq (deltaS2 A) (deltaS2 B) := by
  unfold deltaS2
  have h1 : mEq (mSub A rho_circ) (mSub B rho_circ) :=
    it3_mAdd_congr h (it3_mEq_refl (mNeg rho_circ))
  have h2 : mEq (mMul (mSub A rho_circ) (mSub A rho_circ))
      (mMul (mSub B rho_circ) (mSub B rho_circ)) := it3_mMul_congr h1 h1
  exact bt3_gMul_congr (bt3_gEq_refl (gOfRat qTwo)) (qb1_tr4_congr h2)

theorem it3_defect_trace_concrete :
    gEq (tr4 (mMul (mSub bellPhi rho_circ) (mSub bellPhi rho_circ)))
        (gOfRat qThreeQuarters) := by decide

theorem it3_ds2_general (a b : RatV3) (h : qEq (qAdd a b) qOne)
    (hsub_scalar : qEq (qAdd b (qNeg qOne)) (qNeg a)) :
    gEq (deltaS2 (fun i j => gAdd (gMul (gOfRat a) (bellPhi i j))
                                      (gMul (gOfRat b) (rho_circ i j))))
        (gOfRat (qMul qThreeHalves (qMul a a))) := by
  have hsub : mEq
      (mSub (fun i j => gAdd (gMul (gOfRat a) (bellPhi i j))
                                (gMul (gOfRat b) (rho_circ i j))) rho_circ)
      (mScale (gOfRat a) (mSub bellPhi rho_circ)) := by
    have e1 : mEq
        (mSub (fun i j => gAdd (gMul (gOfRat a) (bellPhi i j))
                                  (gMul (gOfRat b) (rho_circ i j))) rho_circ)
        (mAdd (mAdd (mScale (gOfRat a) bellPhi)
                    (mScale (gOfRat b) rho_circ))
              (mNeg rho_circ)) := fun _ _ => bt3_gEq_refl _
    have hneg : mEq (mNeg rho_circ) (mScale (gNeg gOne) rho_circ) :=
      it3_mNeg_eq_scale_negOne rho_circ
    have e2 : mEq
        (mAdd (mAdd (mScale (gOfRat a) bellPhi) (mScale (gOfRat b) rho_circ))
              (mNeg rho_circ))
        (mAdd (mAdd (mScale (gOfRat a) bellPhi) (mScale (gOfRat b) rho_circ))
              (mScale (gNeg gOne) rho_circ)) :=
      it3_mAdd_congr (fun _ _ => bt3_gEq_refl _) hneg
    have e3 : mEq
        (mAdd (mAdd (mScale (gOfRat a) bellPhi) (mScale (gOfRat b) rho_circ))
              (mScale (gNeg gOne) rho_circ))
        (mAdd (mScale (gOfRat a) bellPhi)
              (mAdd (mScale (gOfRat b) rho_circ) (mScale (gNeg gOne) rho_circ))) :=
      it3_mAdd_assoc (mScale (gOfRat a) bellPhi) (mScale (gOfRat b) rho_circ)
        (mScale (gNeg gOne) rho_circ)
    have e4 : mEq
        (mAdd (mScale (gOfRat b) rho_circ) (mScale (gNeg gOne) rho_circ))
        (mScale (gAdd (gOfRat b) (gNeg gOne)) rho_circ) :=
      it3_mScale_add_coeff (gOfRat b) (gNeg gOne) rho_circ
    have e5 : mEq
        (mScale (gAdd (gOfRat b) (gNeg gOne)) rho_circ)
        (mScale (gOfRat (qAdd b (qNeg qOne))) rho_circ) := by
      refine it3_mScale_congr ?_ (it3_mEq_refl rho_circ)
      have hgn : gEq (gNeg gOne) (gOfRat (qNeg qOne)) := by decide
      exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gOfRat b)) hgn)
        (gadd_ofRat b (qNeg qOne))
    have e6 : mEq
        (mScale (gOfRat (qAdd b (qNeg qOne))) rho_circ)
        (mScale (gOfRat (qNeg a)) rho_circ) :=
      it3_mScale_congr (Qubiticks.QB2.qb2_gOfRat_congr hsub_scalar) (fun _ _ => bt3_gEq_refl _)
    have e7 : mEq (mScale (gOfRat (qNeg a)) rho_circ)
        (mScale (gNeg (gOfRat a)) rho_circ) :=
      it3_mScale_congr (bt3_gEq_symm (gneg_ofRat a)) (fun _ _ => bt3_gEq_refl _)
    have e8 : mEq (mScale (gNeg (gOfRat a)) rho_circ)
        (mNeg (mScale (gOfRat a) rho_circ)) :=
      it3_mScale_neg (gOfRat a) rho_circ
    have e9 : mEq (mNeg (mScale (gOfRat a) rho_circ))
        (mScale (gOfRat a) (mNeg rho_circ)) :=
      it3_mEq_symm (it3_mScale_mNeg (gOfRat a) rho_circ)
    have hinner : mEq
        (mAdd (mScale (gOfRat b) rho_circ) (mScale (gNeg gOne) rho_circ))
        (mScale (gOfRat a) (mNeg rho_circ)) :=
      it3_mEq_trans e4 (it3_mEq_trans e5 (it3_mEq_trans e6 (it3_mEq_trans e7
        (it3_mEq_trans e8 e9))))
    have e10 : mEq
        (mAdd (mScale (gOfRat a) bellPhi)
              (mAdd (mScale (gOfRat b) rho_circ) (mScale (gNeg gOne) rho_circ)))
        (mAdd (mScale (gOfRat a) bellPhi) (mScale (gOfRat a) (mNeg rho_circ))) :=
      it3_mAdd_congr (fun _ _ => bt3_gEq_refl _) hinner
    have e11 : mEq
        (mAdd (mScale (gOfRat a) bellPhi) (mScale (gOfRat a) (mNeg rho_circ)))
        (mScale (gOfRat a) (mAdd bellPhi (mNeg rho_circ))) :=
      it3_mEq_symm (it3_mScale_add (gOfRat a) bellPhi (mNeg rho_circ))
    have e12 : mEq (mScale (gOfRat a) (mAdd bellPhi (mNeg rho_circ)))
        (mScale (gOfRat a) (mSub bellPhi rho_circ)) :=
      it3_mScale_congr (bt3_gEq_refl _) (it3_mEq_refl (mSub bellPhi rho_circ))
    exact it3_mEq_trans e1 (it3_mEq_trans e2 (it3_mEq_trans e3
      (it3_mEq_trans e10 (it3_mEq_trans e11 e12))))
  have t0 : gEq (deltaS2 (fun i j => gAdd (gMul (gOfRat a) (bellPhi i j))
                                            (gMul (gOfRat b) (rho_circ i j))))
      (gMul (gOfRat qTwo)
        (tr4 (mMul (mScale (gOfRat a) (mSub bellPhi rho_circ))
                   (mScale (gOfRat a) (mSub bellPhi rho_circ))))) := by
    unfold deltaS2
    exact bt3_gMul_congr (bt3_gEq_refl _) (qb1_tr4_congr (it3_mMul_congr hsub hsub))
  have t1 : mEq (mMul (mScale (gOfRat a) (mSub bellPhi rho_circ))
                      (mScale (gOfRat a) (mSub bellPhi rho_circ)))
      (mScale (gMul (gOfRat a) (gOfRat a))
        (mMul (mSub bellPhi rho_circ) (mSub bellPhi rho_circ))) :=
    it3_mScale_mMul (gOfRat a) (gOfRat a) (mSub bellPhi rho_circ)
      (mSub bellPhi rho_circ)
  have t2 : gEq
      (tr4 (mMul (mScale (gOfRat a) (mSub bellPhi rho_circ))
                 (mScale (gOfRat a) (mSub bellPhi rho_circ))))
      (gMul (gMul (gOfRat a) (gOfRat a))
        (tr4 (mMul (mSub bellPhi rho_circ) (mSub bellPhi rho_circ)))) :=
    bt3_gEq_trans (qb1_tr4_congr t1)
      (it3_tr4_scale (gMul (gOfRat a) (gOfRat a))
        (mMul (mSub bellPhi rho_circ) (mSub bellPhi rho_circ)))
  have t3 : gEq (gMul (gMul (gOfRat a) (gOfRat a))
        (tr4 (mMul (mSub bellPhi rho_circ) (mSub bellPhi rho_circ))))
      (gMul (gMul (gOfRat a) (gOfRat a)) (gOfRat qThreeQuarters)) :=
    bt3_gMul_congr (bt3_gEq_refl _) it3_defect_trace_concrete
  have t4 : gEq (gMul (gOfRat a) (gOfRat a)) (gOfRat (qMul a a)) :=
    Qubiticks.QB2.qb2_gMul_gOfRat a a
  have t5 : gEq (gMul (gMul (gOfRat a) (gOfRat a)) (gOfRat qThreeQuarters))
      (gMul (gOfRat (qMul a a)) (gOfRat qThreeQuarters)) :=
    bt3_gMul_congr t4 (bt3_gEq_refl _)
  have t6 : gEq (gMul (gOfRat (qMul a a)) (gOfRat qThreeQuarters))
      (gOfRat (qMul (qMul a a) qThreeQuarters)) :=
    Qubiticks.QB2.qb2_gMul_gOfRat (qMul a a) qThreeQuarters
  have t7 : gEq (gMul (gOfRat qTwo)
        (tr4 (mMul (mScale (gOfRat a) (mSub bellPhi rho_circ))
                   (mScale (gOfRat a) (mSub bellPhi rho_circ)))))
      (gMul (gOfRat qTwo) (gOfRat (qMul (qMul a a) qThreeQuarters))) :=
    bt3_gMul_congr (bt3_gEq_refl _)
      (bt3_gEq_trans t2 (bt3_gEq_trans t3 (bt3_gEq_trans t5 t6)))
  have t8 : gEq (gMul (gOfRat qTwo) (gOfRat (qMul (qMul a a) qThreeQuarters)))
      (gOfRat (qMul qTwo (qMul (qMul a a) qThreeQuarters))) :=
    Qubiticks.QB2.qb2_gMul_gOfRat qTwo (qMul (qMul a a) qThreeQuarters)
  have t9 : gEq (gOfRat (qMul qTwo (qMul (qMul a a) qThreeQuarters)))
      (gOfRat (qMul qThreeHalves (qMul a a))) :=
    Qubiticks.QB2.qb2_gOfRat_congr (it3_scalar_ds2_one a)
  exact bt3_gEq_trans t0 (bt3_gEq_trans t7 (bt3_gEq_trans t8 t9))

/-! ## Pillar VI — inductive N-body saturation -/

theorem T_IT3_regime_total : T_IT3_regime_total_stmt := by
  intro n
  cases n with
  | zero => exact Regime.zero
  | succ k =>
      by_cases h : k + 1 ≤ 3
      · exact Regime.sub (k + 1) (by omega) h
      · exact Regime.overflow (k + 1) (by omega)

theorem it3_two_pow_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have h : 2 ^ (k + 1) = 2 ^ k * 2 ^ 1 := Nat.pow_add 2 k 1
      rw [h]
      have h1 : 2 ^ 1 = 2 := by decide
      rw [h1]
      exact Nat.mul_pos (it3_two_pow_pos k) (by decide)

theorem T_IT3_overflow_pos : T_IT3_overflow_pos_stmt := by
  intro n hn
  have hge : 32 ≤ 2 ^ (n + 1) := by
    have hn' : n + 1 = (n - 4) + 5 := by omega
    rw [hn']
    rw [Nat.pow_add]
    have hp : 1 ≤ 2 ^ (n - 4) := it3_two_pow_pos (n - 4)
    have h32 : 2 ^ 5 = 32 := by decide
    rw [h32]
    calc 32 = 1 * 32 := by decide
      _ ≤ 2 ^ (n - 4) * 32 := Nat.mul_le_mul_right 32 hp
  show 0 < 2 ^ (n + 1) - 16
  omega

theorem T_IT3_dim_cap : T_IT3_dim_cap_stmt := by
  constructor
  · intro n
    unfold accessibleDim
    split <;> omega
  · intro n hn
    unfold accessibleDim
    split
    · rfl
    · omega

theorem T_IT3_saturation : T_IT3_saturation_stmt := by
  intro n hn
  exact ⟨T_IT3_overflow_pos n hn, T_IT3_dim_cap.1 n⟩

/-! ### the Werner reductions, the vacuum weights and the defect as theorems -/

theorem T_IT3_werner_AB : T_IT3_werner_AB_stmt := by
  intro c s
  exact it3_werner_AB_general bellPhi rho0Phi it3_pO_phi_0 it3_pO_phi_1 it3_pO_phi_2 c s

theorem T_IT3_werner_OB : T_IT3_werner_OB_stmt := by
  intro c s
  exact it3_werner_OB_general bellPhi rho0Phi it3_pA_phi_0 it3_pA_phi_1 it3_pA_phi_2 c s

theorem T_IT3_werner_AB_psi : T_IT3_werner_AB_psi_stmt := by
  intro c s
  exact it3_werner_AB_general bellPsi rho0Psi it3_pO_psi_0 it3_pO_psi_1 it3_pO_psi_2 c s

theorem T_IT3_werner_OB_psi : T_IT3_werner_OB_psi_stmt := by
  intro c s
  exact it3_werner_OB_general bellPsi rho0Psi it3_pA_psi_0 it3_pA_psi_1 it3_pA_psi_2 c s

theorem T_IT3_werner_OA : T_IT3_werner_OA_stmt := by
  intro c s h
  exact it3_werner_OA_general rho0Phi it3_pB_phi_0 it3_pB_phi_1 it3_pB_phi_2 c s h

theorem T_IT3_pv_conserve_phi : T_IT3_pv_conserve_phi_stmt := by
  intro c s h
  have pAB : gEq (pV (pTraceO (proj c s rho0Phi)))
      (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)) :=
    bt3_gEq_trans (it3_pV_congr (T_IT3_werner_AB c s)) (it3_pV_werner_AB_phi c s)
  have pOB : gEq (pV (pTraceA (proj c s rho0Phi)))
      (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)) :=
    bt3_gEq_trans (it3_pV_congr (T_IT3_werner_OB c s)) (it3_pV_werner_OB_phi c s)
  have s1 : gEq (gAdd (pV (pTraceO (proj c s rho0Phi)))
        (pV (pTraceA (proj c s rho0Phi))))
      (gAdd (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))
            (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) :=
    bt3_gAdd_congr pAB pOB
  have s2 : gEq (gAdd (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))
                        (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)))
      (gOfRat (qAdd (qMul (qMul s s) qQuarter) (qMul (qMul c c) qQuarter))) := by
    have m1 : gEq (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))
        (gOfRat (qMul (qMul s s) qQuarter)) :=
      Qubiticks.QB2.qb2_gMul_gOfRat (qMul s s) qQuarter
    have m2 : gEq (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))
        (gOfRat (qMul (qMul c c) qQuarter)) :=
      Qubiticks.QB2.qb2_gMul_gOfRat (qMul c c) qQuarter
    exact bt3_gEq_trans (bt3_gAdd_congr m1 m2)
      (gadd_ofRat (qMul (qMul s s) qQuarter) (qMul (qMul c c) qQuarter))
  have s3 : gEq (gOfRat (qAdd (qMul (qMul s s) qQuarter) (qMul (qMul c c) qQuarter)))
      (gOfRat qQuarter) :=
    Qubiticks.QB2.qb2_gOfRat_congr (it3_scalar_phi c s h)
  exact bt3_gEq_trans s1 (bt3_gEq_trans s2 s3)

theorem T_IT3_pv_conserve_psi : T_IT3_pv_conserve_psi_stmt := by
  intro c s h
  have pAB : gEq (pV (pTraceO (proj c s rho0Psi)))
      (gAdd (gOfRat (qMul c c)) (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))) :=
    bt3_gEq_trans (it3_pV_congr (T_IT3_werner_AB_psi c s)) (it3_pV_werner_AB_psi c s)
  have pOB : gEq (pV (pTraceA (proj c s rho0Psi)))
      (gAdd (gOfRat (qMul s s)) (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))) :=
    bt3_gEq_trans (it3_pV_congr (T_IT3_werner_OB_psi c s)) (it3_pV_werner_OB_psi c s)
  have s1 : gEq (gAdd (pV (pTraceO (proj c s rho0Psi)))
        (pV (pTraceA (proj c s rho0Psi))))
      (gAdd (gAdd (gOfRat (qMul c c)) (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)))
            (gAdd (gOfRat (qMul s s)) (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)))) :=
    bt3_gAdd_congr pAB pOB
  have s2 : gEq
      (gAdd (gAdd (gOfRat (qMul c c)) (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)))
            (gAdd (gOfRat (qMul s s)) (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))))
      (gOfRat (qAdd (qAdd (qMul c c) (qMul (qMul s s) qQuarter))
                 (qAdd (qMul s s) (qMul (qMul c c) qQuarter)))) := by
    have m1 : gEq (gMul (gOfRat (qMul s s)) (gOfRat qQuarter))
        (gOfRat (qMul (qMul s s) qQuarter)) :=
      Qubiticks.QB2.qb2_gMul_gOfRat (qMul s s) qQuarter
    have m2 : gEq (gMul (gOfRat (qMul c c)) (gOfRat qQuarter))
        (gOfRat (qMul (qMul c c) qQuarter)) :=
      Qubiticks.QB2.qb2_gMul_gOfRat (qMul c c) qQuarter
    have a1 : gEq (gAdd (gOfRat (qMul c c)) (gMul (gOfRat (qMul s s)) (gOfRat qQuarter)))
        (gAdd (gOfRat (qMul c c)) (gOfRat (qMul (qMul s s) qQuarter))) :=
      bt3_gAdd_congr (bt3_gEq_refl _) m1
    have a2 : gEq (gAdd (gOfRat (qMul s s)) (gMul (gOfRat (qMul c c)) (gOfRat qQuarter)))
        (gAdd (gOfRat (qMul s s)) (gOfRat (qMul (qMul c c) qQuarter))) :=
      bt3_gAdd_congr (bt3_gEq_refl _) m2
    have b1 : gEq (gAdd (gOfRat (qMul c c)) (gOfRat (qMul (qMul s s) qQuarter)))
        (gOfRat (qAdd (qMul c c) (qMul (qMul s s) qQuarter))) :=
      gadd_ofRat (qMul c c) (qMul (qMul s s) qQuarter)
    have b2 : gEq (gAdd (gOfRat (qMul s s)) (gOfRat (qMul (qMul c c) qQuarter)))
        (gOfRat (qAdd (qMul s s) (qMul (qMul c c) qQuarter))) :=
      gadd_ofRat (qMul s s) (qMul (qMul c c) qQuarter)
    exact bt3_gEq_trans (bt3_gAdd_congr a1 a2)
      (bt3_gEq_trans (bt3_gAdd_congr b1 b2)
        (gadd_ofRat (qAdd (qMul c c) (qMul (qMul s s) qQuarter))
          (qAdd (qMul s s) (qMul (qMul c c) qQuarter))))
  have s3 : gEq
      (gOfRat (qAdd (qAdd (qMul c c) (qMul (qMul s s) qQuarter))
                 (qAdd (qMul s s) (qMul (qMul c c) qQuarter))))
      (gOfRat qFiveQuarters) :=
    Qubiticks.QB2.qb2_gOfRat_congr (it3_scalar_psi c s h)
  exact bt3_gEq_trans s1 (bt3_gEq_trans s2 s3)

theorem T_IT3_ds2_AB : T_IT3_ds2_AB_stmt := by
  intro c s h
  have w := T_IT3_werner_AB c s
  have hd := it3_ds2_general (qMul c c) (qMul s s) h (it3_scalar_s_sub c s h)
  exact bt3_gEq_trans (it3_deltaS2_congr w) hd

theorem T_IT3_ds2_OB : T_IT3_ds2_OB_stmt := by
  intro c s h
  have w := T_IT3_werner_OB c s
  have hswap : qEq (qAdd (qMul s s) (qMul c c)) qOne :=
    qEq_trans (qAdd_comm (qMul s s) (qMul c c)) h
  have hd := it3_ds2_general (qMul s s) (qMul c c) hswap (it3_scalar_c_sub c s h)
  exact bt3_gEq_trans (it3_deltaS2_congr w) hd

theorem T_IT3_defect_exact : T_IT3_defect_exact_stmt := by
  intro c s h
  have dAB := T_IT3_ds2_AB c s h
  have dOB := T_IT3_ds2_OB c s h
  have hg : gEq
      (gAdd (deltaS2 (pTraceO (proj c s rho0Phi)))
            (deltaS2 (pTraceA (proj c s rho0Phi))))
      (gAdd (gOfRat (qMul qThreeHalves (qMul (qMul c c) (qMul c c))))
            (gOfRat (qMul qThreeHalves (qMul (qMul s s) (qMul s s))))) :=
    bt3_gAdd_congr dAB dOB
  have e1 : gEq
      (gSub (gOfRat qThreeHalves)
        (gAdd (deltaS2 (pTraceO (proj c s rho0Phi)))
              (deltaS2 (pTraceA (proj c s rho0Phi)))))
      (gSub (gOfRat qThreeHalves)
        (gAdd (gOfRat (qMul qThreeHalves (qMul (qMul c c) (qMul c c))))
              (gOfRat (qMul qThreeHalves (qMul (qMul s s) (qMul s s)))))) :=
    bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gNeg_congr hg)
  have e2 : gEq
      (gSub (gOfRat qThreeHalves)
        (gAdd (gOfRat (qMul qThreeHalves (qMul (qMul c c) (qMul c c))))
              (gOfRat (qMul qThreeHalves (qMul (qMul s s) (qMul s s))))))
      (gOfRat (qSub qThreeHalves
        (qAdd (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
              (qMul qThreeHalves (qMul (qMul s s) (qMul s s)))))) :=
    bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gNeg_congr (gadd_ofRat
          (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
          (qMul qThreeHalves (qMul (qMul s s) (qMul s s))))))
      (it3_gSub_gOfRat qThreeHalves
        (qAdd (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
              (qMul qThreeHalves (qMul (qMul s s) (qMul s s)))))
  have e3 : gEq
      (gOfRat (qSub qThreeHalves
        (qAdd (qMul qThreeHalves (qMul (qMul c c) (qMul c c)))
              (qMul qThreeHalves (qMul (qMul s s) (qMul s s))))))
      (gOfRat (qMul (qMul qThree (qMul c c)) (qMul s s))) :=
    Qubiticks.QB2.qb2_gOfRat_congr (it3_scalar_defect_exact c s h)
  exact bt3_gEq_trans e1 (bt3_gEq_trans e2 e3)

/-! ## The six pillar packages and the capstone -/

theorem T_IT3_Pillar1 : T_IT3_Pillar1_stmt :=
  ⟨T_IT3_sr_deficit_cross, T_IT3_sr_mass_sq_pos, T_IT3_sr_subluminal_pos,
    T_IT3_sr_unwind_cancel⟩

theorem T_IT3_Pillar2 : T_IT3_Pillar2_stmt :=
  ⟨T_IT3_ep_lapse, T_IT3_ep_projector, T_IT3_ep_shift⟩

theorem T_IT3_Pillar3 : T_IT3_Pillar3_stmt :=
  ⟨T_IT3_frame_orth, T_IT3_frame_trace, T_IT3_split_total,
    T_IT3_involution_bijective, T_IT3_schur⟩

theorem T_IT3_Pillar4 : T_IT3_Pillar4_stmt :=
  ⟨T_IT3_pigeonhole3, T_IT3_pigeonhole2, T_IT3_rung3_floor⟩

theorem T_IT3_Pillar5 : T_IT3_Pillar5_stmt :=
  ⟨T_IT3_vac_locality, T_IT3_s8_invol, T_IT3_werner_AB, T_IT3_werner_OB,
    T_IT3_werner_AB_psi, T_IT3_werner_OB_psi, T_IT3_werner_OA,
    T_IT3_pv_conserve_phi, T_IT3_pv_conserve_psi, T_IT3_ds2_AB,
    T_IT3_ds2_OB, T_IT3_defect_exact, T_IT3_defect_identity,
    T_IT3_defect_nonneg, T_IT3_defect_zero_iff, T_IT3_defect_max,
    T_IT3_defect_epsilon, T_IT3_defect_peak, T_IT3_gibbs⟩

theorem T_IT3_Pillar6 : T_IT3_Pillar6_stmt :=
  ⟨T_IT3_regime_total, T_IT3_overflow_pos, T_IT3_dim_cap, T_IT3_saturation⟩

theorem T_IT3_AbsoluteRelativity : T_IT3_AbsoluteRelativity_stmt :=
  ⟨T_IT3_Pillar1, T_IT3_Pillar2, T_IT3_Pillar3, T_IT3_Pillar4,
    T_IT3_Pillar5, T_IT3_Pillar6⟩

end IT3

end Qubiticks
