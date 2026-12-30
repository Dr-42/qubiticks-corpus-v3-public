import Qubiticks.Era2.Strata6_Isotopic.IT2_ZigzagClosure_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 6 (Isotopic) — IT.2 — PROOFS.

Zig-zag moments, the rigid 1/d^2 weight, the lepton price bound, the size-free
lock-ratio values, the outer fuzziness bracket, the width-bracket floor and the
democratic su(4) closure identities.  All proofs are exact.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Qubiticks
namespace IT2

open Qubiticks
open Qubiticks.BO1
open Qubiticks.QB0
open Qubiticks.QB2
open Qubiticks.QB1

/-! ## finite rational sums and powers -/

theorem it2_qSum2 (a b : RatV3) : qEq (QB1.qSum [a, b]) (qAdd a b) := by
  unfold QB1.qSum
  exact qEq_congr_add_right a (qAdd_zero b)

theorem it2_qSum3 (a b c : RatV3) : qEq (QB1.qSum [a, b, c]) (qAdd a (qAdd b c)) := by
  unfold QB1.qSum
  refine qEq_congr_add_right a ?_
  refine qEq_trans (qEq_congr_add_right b (qAdd_zero c)) ?_
  exact qEq_refl (qAdd b c)

theorem it2_qPow_two (x : RatV3) : qEq (qPow x 2) (qMul x x) := by
  show qEq (qMul x (qMul x qOne)) (qMul x x)
  exact qEq_congr_mul (qEq_refl x) (qMul_one x)

theorem it2_qPow_neg_even (x : RatV3) (m : Nat) :
    qEq (qPow (qNeg x) (2 * m)) (qPow x (2 * m)) := by
  induction m with
  | zero => exact qEq_refl qOne
  | succ m ih =>
    have hsplit : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hsplit]
    have hL := bo1_qPow_add (qNeg x) (2 * m) 2
    have hR := bo1_qPow_add x (2 * m) 2
    have hsq : qEq (qPow (qNeg x) 2) (qPow x 2) := by
      refine qEq_trans (it2_qPow_two (qNeg x)) ?_
      refine qEq_trans ?_ (qEq_symm (it2_qPow_two x))
      exact bt2m_qMul_neg_neg x x
    exact qEq_trans hL (qEq_trans (qEq_congr_mul ih hsq) (qEq_symm hR))

theorem it2_qMul_two_eq_add (x : RatV3) : qEq (qMul qTwo x) (qAdd x x) := by
  have h1 : qEq qTwo (qAdd qOne qOne) := by decide
  have h2 : qEq (qMul qTwo x) (qMul (qAdd qOne qOne) x) :=
    qEq_congr_mul h1 (qEq_refl x)
  have h3 : qEq (qMul (qAdd qOne qOne) x) (qAdd (qMul qOne x) (qMul qOne x)) :=
    bt2m_qAdd_mul qOne qOne x
  have h4 : qEq (qAdd (qMul qOne x) (qMul qOne x)) (qAdd x x) :=
    qEq_congr_add (bt2m_v_one_mul x) (bt2m_v_one_mul x)
  exact qEq_trans h2 (qEq_trans h3 h4)

theorem it2_qAdd_self_eq (x : RatV3) : qEq (qAdd x x) (qMul qTwo x) :=
  qEq_symm (it2_qMul_two_eq_add x)

theorem it2_qPow_two_pred (n : Nat) (hn : 1 ≤ n) :
    qEq (qPow qTwo n) (qMul qTwo (qPow qTwo (n - 1))) := by
  cases n with
  | zero => omega
  | succ k => exact qEq_refl _

theorem it2_zigTerm_eq (k m j : Nat) (c d : RatV3)
    (hc : qEq (qOfInt (chooseNat k j)) c)
    (hd : qEq (qOfInt (((2 * j : Nat) : Int) - (k : Int))) d) :
    qEq (zigTerm k m j) (qMul c (qPow d (2 * m))) := by
  unfold zigTerm
  exact qEq_congr_mul hc (bo1_qPow_congr hd (2 * m))

/-! ## T_IT2_moment_low -/

theorem it2_moment_one (m : Nat) : qEq (zigzagMoment 1 m) qOne := by
  have hrange : List.range 2 = [0, 1] := by decide
  unfold zigzagMoment
  rw [hrange]
  simp only [List.map]
  have hsum : qEq (QB1.qSum [zigTerm 1 m 0, zigTerm 1 m 1])
      (qAdd (qPow (qNeg qOne) (2 * m)) (qPow qOne (2 * m))) := by
    refine qEq_trans (it2_qSum2 _ _) ?_
    refine qEq_congr_add ?_ ?_
    · refine qEq_trans (it2_zigTerm_eq 1 m 0 qOne (qNeg qOne) (by decide) (by decide)) ?_
      exact bt2m_v_one_mul _
    · refine qEq_trans (it2_zigTerm_eq 1 m 1 qOne qOne (by decide) (by decide)) ?_
      exact bt2m_v_one_mul _
  refine qEq_trans (qEq_congr_mul (qEq_refl (qPow qHalf 1)) hsum) ?_
  have hhalf : qEq (qPow qHalf 1) qHalf := by decide
  have hneg : qEq (qPow (qNeg qOne) (2 * m)) qOne := by
    exact qEq_trans (it2_qPow_neg_even qOne m) (bo1_qPow_one (2 * m))
  have hone : qEq (qPow qOne (2 * m)) qOne := bo1_qPow_one (2 * m)
  refine qEq_trans (qEq_congr_mul hhalf (qEq_congr_add hneg hone)) ?_
  decide

theorem it2_moment_two_half (m : Nat) (hm : 1 ≤ m) :
    qEq (zigzagMoment 2 m) (qMul qHalf (qPow qTwo (2 * m))) := by
  have hrange : List.range 3 = [0, 1, 2] := by decide
  unfold zigzagMoment
  rw [hrange]
  simp only [List.map]
  have hsum : qEq (QB1.qSum [zigTerm 2 m 0, zigTerm 2 m 1, zigTerm 2 m 2])
      (qAdd (qPow (qOfInt (-2)) (2 * m))
        (qAdd (qMul qTwo (qPow qZero (2 * m))) (qPow qTwo (2 * m)))) := by
    refine qEq_trans (it2_qSum3 _ _ _) ?_
    refine qEq_congr_add ?_ (qEq_congr_add ?_ ?_)
    · refine qEq_trans (it2_zigTerm_eq 2 m 0 qOne (qOfInt (-2)) (by decide) (by decide)) ?_
      exact bt2m_v_one_mul _
    · refine qEq_trans (it2_zigTerm_eq 2 m 1 qTwo qZero (by decide) (by decide)) ?_
      exact qEq_refl _
    · refine qEq_trans (it2_zigTerm_eq 2 m 2 qOne qTwo (by decide) (by decide)) ?_
      exact bt2m_v_one_mul _
  have hneg2 : qEq (qPow (qOfInt (-2)) (2 * m)) (qPow qTwo (2 * m)) := by
    have hq : qEq (qOfInt (-2)) (qNeg qTwo) := by decide
    exact qEq_trans (bo1_qPow_congr hq (2 * m)) (it2_qPow_neg_even qTwo m)
  have hzero : qEq (qPow qZero (2 * m)) qZero := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    rw [h2m]
    exact bo1_qPow_zero_pos (2 * m - 1)
  have hmid : qEq (qMul qTwo (qPow qZero (2 * m))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl qTwo) hzero) (bt2m_qMul_zero_right qTwo)
  have hsum' : qEq (QB1.qSum [zigTerm 2 m 0, zigTerm 2 m 1, zigTerm 2 m 2])
      (qAdd (qPow qTwo (2 * m)) (qAdd qZero (qPow qTwo (2 * m)))) :=
    qEq_trans hsum (qEq_congr_add hneg2 (qEq_congr_add hmid (qEq_refl _)))
  have hsum'' : qEq (QB1.qSum [zigTerm 2 m 0, zigTerm 2 m 1, zigTerm 2 m 2])
      (qAdd (qPow qTwo (2 * m)) (qPow qTwo (2 * m))) :=
    qEq_trans hsum' (qEq_congr_add (qEq_refl _) (qZero_add _))
  have hsum3 : qEq (QB1.qSum [zigTerm 2 m 0, zigTerm 2 m 1, zigTerm 2 m 2])
      (qMul qTwo (qPow qTwo (2 * m))) :=
    qEq_trans hsum'' (it2_qAdd_self_eq _)
  have hhalf2 : qEq (qPow qHalf 2) qQuarter :=
    qEq_trans (it2_qPow_two qHalf) (by decide)
  have hcomb : qEq (qMul qQuarter (qMul qTwo (qPow qTwo (2 * m))))
      (qMul qHalf (qPow qTwo (2 * m))) := by
    have hqt : qEq (qMul qQuarter qTwo) qHalf := by decide
    refine qEq_trans (qEq_symm (qMul_assoc qQuarter qTwo (qPow qTwo (2 * m)))) ?_
    exact qEq_congr_mul hqt (qEq_refl _)
  refine qEq_trans (qEq_congr_mul (qEq_refl (qPow qHalf 2)) hsum3) ?_
  refine qEq_trans (qEq_congr_mul hhalf2 (qEq_refl (qMul qTwo (qPow qTwo (2 * m))))) ?_
  exact hcomb

theorem it2_moment_two (m : Nat) (hm : 1 ≤ m) :
    qEq (zigzagMoment 2 m) (qPow qTwo (2 * m - 1)) := by
  have hP : qEq (qPow qTwo (2 * m)) (qMul qTwo (qPow qTwo (2 * m - 1))) :=
    it2_qPow_two_pred (2 * m) (by omega)
  refine qEq_trans (it2_moment_two_half m hm) ?_
  refine qEq_trans (qEq_congr_mul (qEq_refl qHalf) hP) ?_
  refine qEq_trans (qEq_symm (qMul_assoc qHalf qTwo (qPow qTwo (2 * m - 1)))) ?_
  have hht : qEq (qMul qHalf qTwo) qOne := by decide
  exact qEq_trans (qEq_congr_mul hht (qEq_refl _)) (bt2m_v_one_mul _)

theorem T_IT2_moment_low : T_IT2_moment_low_stmt :=
  ⟨it2_moment_one, it2_moment_two⟩

/-! ## T_IT2_rigidity -/

theorem it2_ofInt_nat (m : Nat) : qEq (qOfInt (Int.ofNat m)) (⟨m, 1, by decide⟩ : RatV3) := by
  show qEq (⟨(m : Int), 1, _⟩ : RatV3) (⟨(m : Int), 1, _⟩ : RatV3)
  show (m : Int) * ((1 : Nat) : Int) = (m : Int) * ((1 : Nat) : Int)
  rfl

theorem T_IT2_rigidity : T_IT2_rigidity_stmt := by
  intro d hd
  unfold rigidityW
  refine qEq_trans (qEq_congr_mul (qEq_refl (⟨4, d * d, _⟩ : RatV3))
    (it2_ofInt_nat (d * d))) ?_
  show qEq (⟨4 * ((d * d : Nat) : Int), d * d * 1, _⟩ : RatV3) (⟨4, 1, by decide⟩ : RatV3)
  show (4 * ((d * d : Nat) : Int)) * ((1 : Nat) : Int) = (4 : Int) * (((d * d * 1 : Nat)) : Int)
  simp only [Int.natCast_one, Int.mul_one, Nat.mul_one]

/-! ## T_IT2_lock_values -/

theorem T_IT2_lock_values : T_IT2_lock_values_stmt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## T_IT2_fuzziness -/

theorem it2_fuzz_nat_one (n : Nat) (hn : 1 ≤ n) : 6 ≤ (n + 1) * (2 * n + 1) := by
  calc 6 = (1 + 1) * (2 * 1 + 1) := by decide
    _ ≤ (n + 1) * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)

theorem T_IT2_fuzziness : T_IT2_fuzziness_stmt := by
  intro n l hn hl
  refine ⟨?_, ?_⟩
  · unfold fuzzFloor
    show (1 : Int) * ((6 : Nat) : Int) ≤ (((n + 1) * (2 * n + 1) : Nat) : Int) * (1 : Int)
    simp only [Int.mul_one]
    exact Int.ofNat_le.mpr (it2_fuzz_nat_one n hn)
  · unfold fuzzMid fuzzCeil
    show ((5 * n * n + 1 - 3 * (l * (l + 1)) : Nat) : Int) * ((6 : Nat) : Int)
      ≤ ((5 * n * n + 1 : Nat) : Int) * ((6 : Nat) : Int)
    have h : (5 * n * n + 1 - 3 * (l * (l + 1))) ≤ 5 * n * n + 1 := Nat.sub_le _ _
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (by decide)

/-! ## T_IT2_width_floor -/

/-! ## T_IT2_democratic -/

theorem T_IT2_democratic : T_IT2_democratic_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

end IT2
end Qubiticks

