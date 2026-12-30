import Qubiticks.Era0.Strata1_Qubitic.QB1_CayleyBeltrami_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — Cayley / Beltrami readout dictionary, PROOFS.

All four quick-bank statements are proved by exact ring arithmetic over RatV3
and GaussianRat.  Polynomial identities are closed by the reflective
normaliser of RingKit; the rational order comparisons are closed by omega on
the integer numerator representations; the closed Q(sqrt 2) sign comparisons
are closed by decide.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks
namespace QB1CB

open Qubiticks
open Qubiticks.RingKit

/-! ## elementary share helpers -/

/-- A share times one on the left is itself. -/
theorem qb1cb_qMul_one_l (a : RatV3) : qEq (qMul qOne a) a :=
  qEq_trans (qMul_comm qOne a) (qMul_one a)

/-- Square of a share is nonnegative. -/
theorem qb1cb_sq_nonneg (a : RatV3) : qLe qZero (qMul a a) := by
  rw [qLe_qZero_iff]
  show (0 : Int) ≤ a.num * a.num
  exact Qubiticks.QB1.qb1_int_sq_nonneg a.num

/-- A share whose square vanishes vanishes. -/
theorem qb1cb_sq_zero_iff (a : RatV3) : qEq (qMul a a) qZero ↔ qEq a qZero := by
  constructor
  · intro h
    have hn : (qMul a a).num = 0 := (qEq_zero_iff _).mp h
    have h' : a.num * a.num = 0 := hn
    rw [qEq_zero_iff]
    rcases Int.mul_eq_zero.mp h' with h2 | h2
    · exact h2
    · exact h2
  · intro h
    have hz : a.num = 0 := (qEq_zero_iff a).mp h
    rw [qEq_zero_iff]
    show a.num * a.num = 0
    rw [hz]
    decide

/-- Two shares are equal exactly when their difference vanishes. -/
theorem qb1cb_qEq_iff_sub_zero (a b : RatV3) : qEq a b ↔ qEq (qSub b a) qZero := by
  rw [qEq_zero_iff]
  have hn : (qSub b a).num = b.num * (a.den : Int) + (-a.num) * (b.den : Int) := rfl
  show a.num * (b.den : Int) = b.num * (a.den : Int) ↔ (qSub b a).num = 0
  rw [hn, Int.neg_mul]
  constructor <;> intro h <;> omega

/-- Four times a share is nonnegative only if the share is. -/
theorem qb1cb_qLe_qZero_of_four_mul (z : RatV3) (h : qLe qZero (qMul qFour z)) :
    qLe qZero z := by
  rw [qLe_qZero_iff] at h ⊢
  have h' : (0 : Int) ≤ 4 * z.num := h
  omega

/-- 1 - 4 z = 4 (1/4 - z). -/
theorem qb1cb_one_sub_four_mul (z : RatV3) :
    qEq (qSub qOne (qMul qFour z)) (qMul qFour (qSub qQuarter z)) := by
  have d : qEq (qMul qFour (qSub qQuarter z))
      (qSub (qMul qFour qQuarter) (qMul qFour z)) :=
    qRing_eq (fun i => if i = 0 then qQuarter else z)
      (RExpr.mul (RExpr.const 4) (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
      (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0))
                 (RExpr.mul (RExpr.const 4) (RExpr.var 1))) rfl
  have c : qEq (qMul qFour qQuarter) qOne := by decide
  have e : qEq (qSub (qMul qFour qQuarter) (qMul qFour z))
      (qSub qOne (qMul qFour z)) :=
    qEq_congr_sub c (qEq_refl _)
  exact qEq_symm (qEq_trans d e)

/-! ## 1. the pair-variance identity -/

/-- The pair variance is varpi (1 - varpi). -/
theorem qb1cb_Wpair_varpi (eps : RatV3) :
    qEq (Wpair eps) (qMul (varpiR eps) (qSub qOne (varpiR eps))) :=
  qRing_eq (fun _ => eps)
    (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0))
       (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
    (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
       (RExpr.sub (RExpr.const 1)
         (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))) rfl

/-- The scaled square identity 1 - 4 W = (8 eps - 1)^2. -/
theorem qb1cb_Wpair_square (eps : RatV3) :
    qEq (qSub qOne (qMul qFour (Wpair eps)))
        (qMul (qSub (qMul qTwo (qMul qFour eps)) qOne)
              (qSub (qMul qTwo (qMul qFour eps)) qOne)) :=
  qRing_eq (fun _ => eps)
    (RExpr.sub (RExpr.const 1)
      (RExpr.mul (RExpr.const 4)
        (RExpr.mul (RExpr.mul (RExpr.const 4) (RExpr.var 0))
          (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))))
    (RExpr.mul
      (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
        (RExpr.const 1))
      (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
        (RExpr.const 1))) rfl


/-- W_pair is at most one quarter. -/
theorem qb1cb_Wpair_le (eps : RatV3) : qLe (Wpair eps) qQuarter := by
  have hsq : qLe qZero (qMul (qSub (qMul qTwo (qMul qFour eps)) qOne)
                              (qSub (qMul qTwo (qMul qFour eps)) qOne)) :=
    qb1cb_sq_nonneg _
  have h1 : qLe qZero (qSub qOne (qMul qFour (Wpair eps))) :=
    qLe_congr_left (qEq_symm (qb1cb_Wpair_square eps)) hsq
  have h2 : qLe qZero (qMul qFour (qSub qQuarter (Wpair eps))) :=
    qLe_congr_left (qb1cb_one_sub_four_mul (Wpair eps)) h1
  have h3 : qLe qZero (qSub qQuarter (Wpair eps)) :=
    qb1cb_qLe_qZero_of_four_mul _ h2
  exact qLe_of_qLe_qZero_qSub h3

/-- W_pair equals one quarter exactly at eps = 1/8. -/
theorem qb1cb_Wpair_eq_iff (eps : RatV3) :
    qEq (Wpair eps) qQuarter ↔ qEq eps qEighth := by
  constructor
  · intro h
    have hsub : qEq (qSub qQuarter (Wpair eps)) qZero := by
      have hh : qEq (qSub qQuarter (Wpair eps)) (qSub qQuarter qQuarter) :=
        qEq_congr_sub (qEq_refl qQuarter) h
      exact qEq_trans hh (qSub_self qQuarter)
    have h4 : qEq (qMul qFour (qSub qQuarter (Wpair eps))) qZero := by
      have hh : qEq (qMul qFour (qSub qQuarter (Wpair eps))) (qMul qFour qZero) :=
        qEq_congr_mul (qEq_refl qFour) hsub
      exact qEq_trans hh (qMul_zero qFour)
    have h1 : qEq (qSub qOne (qMul qFour (Wpair eps))) qZero :=
      qEq_trans (qb1cb_one_sub_four_mul (Wpair eps)) h4
    have h2 : qEq (qMul (qSub (qMul qTwo (qMul qFour eps)) qOne)
                        (qSub (qMul qTwo (qMul qFour eps)) qOne)) qZero :=
      qEq_trans (qEq_symm (qb1cb_Wpair_square eps)) h1
    have h3 : qEq (qSub (qMul qTwo (qMul qFour eps)) qOne) qZero :=
      (qb1cb_sq_zero_iff _).mp h2
    have hn : (qSub (qMul qTwo (qMul qFour eps)) qOne).num = 0 :=
      (qEq_zero_iff _).mp h3
    show eps.num * ((8 : Nat) : Int) = (1 : Int) * (eps.den : Int)
    simp only [qSub, qAdd, qNeg, qMul, qTwo, qFour, qOne] at hn
    omega
  · intro h
    have a1 : qEq (qMul qFour eps) (qMul qFour qEighth) :=
      qEq_congr_mul (qEq_refl qFour) h
    have a2 : qEq (qSub qOne (qMul qFour eps)) (qSub qOne (qMul qFour qEighth)) :=
      qEq_congr_sub (qEq_refl qOne) a1
    have hW : qEq (Wpair eps) (Wpair qEighth) :=
      qEq_congr_mul a1 a2
    have hc : qEq (Wpair qEighth) qQuarter := by decide
    exact qEq_trans hW hc

theorem QB1CB_pair_variance : QB1CB_pair_variance_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro eps; exact qb1cb_Wpair_varpi eps
  · intro eps; exact qb1cb_Wpair_le eps
  · intro eps; exact qb1cb_Wpair_eq_iff eps

/-! ## 2. the strict three-angle ordering -/

theorem QB1CB_angle_ordering : QB1CB_angle_ordering_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 3. the dilatation–Janus detailed-balance bridge -/

theorem qb1cb_janus_bridge (eps K : RatV3)
    (h : qEq (qMul (qSub qOne (qMul qFour eps)) K) qOne) :
    qEq (qMul (qSub qOne (qMul qFour eps)) (qSub K qOne)) (qMul qFour eps) := by
  have hid : qEq (qMul (qSub qOne (qMul qFour eps)) (qSub K qOne))
      (qSub (qMul (qSub qOne (qMul qFour eps)) K) (qSub qOne (qMul qFour eps))) :=
    qRing_eq (fun i => if i = 0 then qSub qOne (qMul qFour eps) else K)
      (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 1) (RExpr.const 1)))
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 0)) rfl
  have hstep : qEq (qSub (qMul (qSub qOne (qMul qFour eps)) K) (qSub qOne (qMul qFour eps)))
      (qSub qOne (qSub qOne (qMul qFour eps))) :=
    qEq_congr_sub h (qEq_refl _)
  have hfin : qEq (qSub qOne (qSub qOne (qMul qFour eps))) (qMul qFour eps) :=
    qRing_eq (fun _ => eps)
      (RExpr.sub (RExpr.const 1)
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      (RExpr.mul (RExpr.const 4) (RExpr.var 0)) rfl
  exact qEq_trans hid (qEq_trans hstep hfin)

theorem qb1cb_janus_eighth (K : RatV3)
    (h : qEq (qMul (qSub qOne (qMul qFour qEighth)) K) qOne) :
    qEq K qTwo ∧ qEq (qMul qFour qEighth) (qSub qOne (qMul qFour qEighth)) := by
  have hx : qEq (qSub qOne (qMul qFour qEighth)) qHalf := by decide
  have hh : qEq (qMul qHalf K) qOne := by
    have hc : qEq (qMul (qSub qOne (qMul qFour qEighth)) K) (qMul qHalf K) :=
      qEq_congr_mul hx (qEq_refl K)
    exact qEq_trans (qEq_symm hc) h
  have h1 : qEq (qMul qTwo (qMul qHalf K)) qTwo := by
    have hc : qEq (qMul qTwo (qMul qHalf K)) (qMul qTwo qOne) :=
      qEq_congr_mul (qEq_refl qTwo) hh
    exact qEq_trans hc (qMul_one qTwo)
  have h2 : qEq K (qMul qTwo (qMul qHalf K)) := by
    have a : qEq (qMul qTwo (qMul qHalf K)) (qMul (qMul qTwo qHalf) K) :=
      qEq_symm (qMul_assoc qTwo qHalf K)
    have b : qEq (qMul qTwo qHalf) qOne := by decide
    have c : qEq (qMul (qMul qTwo qHalf) K) K :=
      qEq_trans (qEq_congr_mul b (qEq_refl K)) (qb1cb_qMul_one_l K)
    exact qEq_symm (qEq_trans a c)
  exact ⟨qEq_trans h2 h1, by decide⟩

theorem QB1CB_dilatation_janus : QB1CB_dilatation_janus_stmt := by
  constructor
  · intro eps K hne h
    exact qb1cb_janus_bridge eps K h
  · intro K h
    exact qb1cb_janus_eighth K h

/-! ## 4. the exact Cayley readout trichotomy -/

/-- 0 < 1 - 4 x iff x < 1/4. -/
theorem qb1cb_lt_zero_one_sub_four_iff (x : RatV3) :
    qLt qZero (qSub qOne (qMul qFour x)) ↔ qLt x qQuarter := by
  constructor <;> intro h
  · dsimp only [qLt, qSub, qAdd, qNeg, qMul, qOne, qFour, qZero, qQuarter] at h ⊢
    omega
  · dsimp only [qLt, qSub, qAdd, qNeg, qMul, qOne, qFour, qZero, qQuarter] at h ⊢
    omega

/-- 1 - 4 x = 0 iff x = 1/4. -/
theorem qb1cb_eq_zero_one_sub_four_iff (x : RatV3) :
    qEq (qSub qOne (qMul qFour x)) qZero ↔ qEq x qQuarter := by
  constructor <;> intro h
  · dsimp only [qEq, qSub, qAdd, qNeg, qMul, qOne, qFour, qZero, qQuarter] at h ⊢
    omega
  · dsimp only [qEq, qSub, qAdd, qNeg, qMul, qOne, qFour, qZero, qQuarter] at h ⊢
    omega

/-- 0 < 4 x - 1 iff 1/4 < x. -/
theorem qb1cb_quarter_lt_four_iff (x : RatV3) :
    qLt qZero (qSub (qMul qFour x) qOne) ↔ qLt qQuarter x := by
  constructor <;> intro h
  · dsimp only [qLt, qSub, qAdd, qNeg, qMul, qOne, qFour, qZero, qQuarter] at h ⊢
    omega
  · dsimp only [qLt, qSub, qAdd, qNeg, qMul, qOne, qFour, qZero, qQuarter] at h ⊢
    omega

/-- |N|^2 for N = 2 eps. -/
theorem qb1cb_normN (eps : GaussianRat) :
    qEq (gNormSq (cbN eps)) (qMul qFour (qAdd (qMul eps.1 eps.1) (qMul eps.2 eps.2))) :=
  qRing_eq (fun i => if i = 0 then eps.1 else eps.2)
    (RExpr.add
      (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0))
                 (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
      (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
                 (RExpr.mul (RExpr.const 2) (RExpr.var 1))))
    (RExpr.mul (RExpr.const 4)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                 (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

/-- |D|^2 for D = 1 - 2 eps. -/
theorem qb1cb_normD (eps : GaussianRat) :
    qEq (gNormSq (cbD eps))
        (qAdd (qMul (qSub qOne (qMul qTwo eps.1)) (qSub qOne (qMul qTwo eps.1)))
              (qMul qFour (qMul eps.2 eps.2))) :=
  qRing_eq (fun i => if i = 0 then eps.1 else eps.2)
    (RExpr.add
      (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
                 (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
      (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))
                 (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))
    (RExpr.add
      (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
                 (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
      (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

/-- |D|^2 - |N|^2 = 1 - 4 eps_R. -/
theorem qb1cb_normdiff (eps : GaussianRat) :
    qEq (qSub (gNormSq (cbD eps)) (gNormSq (cbN eps)))
        (qSub qOne (qMul qFour eps.1)) :=
  qRing_eq (fun i => if i = 0 then eps.1 else eps.2)
    (RExpr.sub
      (RExpr.add
        (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
                   (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
        (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))
                   (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))
      (RExpr.add
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0))
                   (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
                   (RExpr.mul (RExpr.const 2) (RExpr.var 1)))))
    (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) rfl

/-- |N|^2 - |D|^2 = 4 eps_R - 1. -/
theorem qb1cb_normdiff' (eps : GaussianRat) :
    qEq (qSub (gNormSq (cbN eps)) (gNormSq (cbD eps)))
        (qSub (qMul qFour eps.1) qOne) :=
  qRing_eq (fun i => if i = 0 then eps.1 else eps.2)
    (RExpr.sub
      (RExpr.add
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0))
                   (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
                   (RExpr.mul (RExpr.const 2) (RExpr.var 1))))
      (RExpr.add
        (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
                   (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
        (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1)))
                   (RExpr.neg (RExpr.mul (RExpr.const 2) (RExpr.var 1))))))
    (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 1)) rfl

/-- Re(1 - 4 eps) = 1 - 4 eps_R, independent of eps_I. -/
theorem qb1cb_lapse_re (eps : GaussianRat) :
    qEq (cbLapse eps).1 (qSub qOne (qMul qFour eps.1)) :=
  qRing_eq (fun i => if i = 0 then eps.1 else eps.2)
    (RExpr.add (RExpr.const 1)
      (RExpr.neg (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0))
                            (RExpr.mul (RExpr.const 0) (RExpr.var 1)))))
    (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))) rfl

theorem QB1CB_cayley_trichotomy : QB1CB_cayley_trichotomy_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro eps
    exact ⟨qb1cb_normN eps, qb1cb_normD eps⟩
  · intro eps hne
    have hd := qb1cb_normdiff eps
    have hd' := qb1cb_normdiff' eps
    refine ⟨?_, ?_, ?_⟩
    · have a1 : qLt (gNormSq (cbN eps)) (gNormSq (cbD eps)) ↔
          qLt qZero (qSub (gNormSq (cbD eps)) (gNormSq (cbN eps))) :=
        ⟨qLt_qZero_qSub, qLt_of_qLt_qZero_qSub⟩
      have a2 : qLt qZero (qSub (gNormSq (cbD eps)) (gNormSq (cbN eps))) ↔
          qLt qZero (qSub qOne (qMul qFour eps.1)) :=
        qLt_congr (qEq_refl qZero) hd
      exact a1.trans (a2.trans (qb1cb_lt_zero_one_sub_four_iff eps.1))
    · have a1 : qEq (gNormSq (cbN eps)) (gNormSq (cbD eps)) ↔
          qEq (qSub (gNormSq (cbD eps)) (gNormSq (cbN eps))) qZero :=
        qb1cb_qEq_iff_sub_zero _ _
      have a2 : qEq (qSub (gNormSq (cbD eps)) (gNormSq (cbN eps))) qZero ↔
          qEq (qSub qOne (qMul qFour eps.1)) qZero :=
        ⟨fun h => qEq_trans (qEq_symm hd) h, fun h => qEq_trans hd h⟩
      exact a1.trans (a2.trans (qb1cb_eq_zero_one_sub_four_iff eps.1))
    · have a1 : qLt (gNormSq (cbD eps)) (gNormSq (cbN eps)) ↔
          qLt qZero (qSub (gNormSq (cbN eps)) (gNormSq (cbD eps))) :=
        ⟨qLt_qZero_qSub, qLt_of_qLt_qZero_qSub⟩
      have a2 : qLt qZero (qSub (gNormSq (cbN eps)) (gNormSq (cbD eps))) ↔
          qLt qZero (qSub (qMul qFour eps.1) qOne) :=
        qLt_congr (qEq_refl qZero) hd'
      exact a1.trans (a2.trans (qb1cb_quarter_lt_four_iff eps.1))
  · intro eps
    exact qb1cb_lapse_re eps

end QB1CB
end Qubiticks
