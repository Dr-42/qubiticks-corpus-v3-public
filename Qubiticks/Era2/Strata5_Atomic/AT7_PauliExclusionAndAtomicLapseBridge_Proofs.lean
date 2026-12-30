import Qubiticks.Era2.Strata5_Atomic.AT7_PauliExclusionAndAtomicLapseBridge_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

/-!
# AT.7 proofs - the Pauli exclusion and the atomic lapse bridge

The universal identities are proved by reflection (qRing_eq on the rational
shares); the ordered-field consequences of the phase-to-pole bracket ride the
corpus q-lemma library (qLt_trans, qLt_congr, qAdd_qLt and a private
positive-integer scale lemma); the natural closures close by induction with
ac_rfl and omega, or by kernel decide.  No lemma, no Mathlib, no qInv and no
decimal literal enters; the axiom footprint stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace AT7

open Qubiticks
open Qubiticks.RingKit

/-! ## Reflection environments -/

private def qenv3 (a b c : RatV3) : Nat → RatV3
  | 0 => a
  | 1 => b
  | _ => c

private def qenv5 (a b c d e : RatV3) : Nat → RatV3
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private def qenv6 (a b c d e f : RatV3) : Nat → RatV3
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

/-! ## The share-order scale lemma -/

/-- Scaling a strict share inequality by a positive integer is strict. -/
private theorem qLt_qMul_qOfInt (q : Int) (hq : 0 < q) (a b : RatV3)
    (h : qLt a b) : qLt (qMul (qOfInt q) a) (qMul (qOfInt q) b) := by
  have h' : a.num * (b.den : Int) < b.num * (a.den : Int) := h
  have hm := Int.mul_lt_mul_of_pos_left h' hq
  have hm2 : (q * a.num) * (b.den : Int) < (q * b.num) * (a.den : Int) := by
    calc (q * a.num) * (b.den : Int) = q * (a.num * (b.den : Int)) := by
          rw [Int.mul_assoc]
      _ < q * (b.num * (a.den : Int)) := hm
      _ = (q * b.num) * (a.den : Int) := by rw [Int.mul_assoc]
  unfold qLt qMul qOfInt
  simp only [Nat.one_mul, Int.natCast_mul, Int.natCast_one, Int.mul_one]
  exact hm2

/-! ## Section 1: the four-pillar exclusion -/

/-- The exterior-wedge vanishing of the share-line determinant. -/
private theorem det2_skew {a b c d : RatV3} :
    qEq (det2 c d a b) (qNeg (det2 a b c d)) := by
  unfold det2
  exact qRing_eq (qenv5 a b c d qZero)
    (RExpr.sub (RExpr.mul (rV 2) (rV 1)) (RExpr.mul (rV 3) (rV 0)))
    (RExpr.neg (RExpr.sub (RExpr.mul (rV 0) (rV 3)) (RExpr.mul (rV 1) (rV 2))))
    rfl

private theorem det2_self_zero {a b : RatV3} :
    qEq (det2 a b a b) qZero := by
  unfold det2
  exact qRing_eq (qenv3 a b qZero)
    (RExpr.sub (RExpr.mul (rV 0) (rV 1)) (RExpr.mul (rV 1) (rV 0)))
    (rC 0)
    rfl

private theorem det2_scale_zero {a b k : RatV3} :
    qEq (det2 (qMul k a) (qMul k b) a b) qZero := by
  unfold det2
  exact qRing_eq (qenv5 a b k qZero qZero)
    (RExpr.sub (RExpr.mul (RExpr.mul (rV 2) (rV 0)) (rV 1))
      (RExpr.mul (RExpr.mul (rV 2) (rV 1)) (rV 0)))
    (rC 0)
    rfl

private theorem det2_zero_column {a c : RatV3} :
    qEq (det2 a qZero c qZero) qZero := by
  unfold det2
  have h1 : qEq (qMul a qZero) qZero := qMul_zero a
  have h2 : qEq (qMul qZero c) qZero :=
    qEq_trans (qMul_comm qZero c) (qMul_zero c)
  have hs : qEq (qSub (qMul a qZero) (qMul qZero c)) (qSub qZero qZero) :=
    qEq_congr_sub h1 h2
  exact qEq_trans hs (by
    unfold qSub
    exact qAdd_neg qZero)

/-- The exact shell-capacity closure by induction. -/
private theorem shell_closed (n : Nat) : shellSum n = 2 * n * n := by
  induction n with
  | zero => unfold shellSum; decide
  | succ n ih =>
      rw [shellSum.eq_2, AT6.subCap]
      rw [ih]
      have h2 : n + n = 2 * n := by omega
      have hq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        calc
          (n + 1) * (n + 1) = (n + 1) * n + (n + 1) * 1 := by rw [Nat.mul_add]
          _ = (n + 1) * n + (n + 1) := by rw [Nat.mul_one]
          _ = (n * n + 1 * n) + (n + 1) := by rw [Nat.add_mul]
          _ = (n * n + n) + (n + 1) := by rw [Nat.one_mul]
          _ = n * n + (n + n) + 1 := by ac_rfl
          _ = n * n + 2 * n + 1 := by rw [h2]
      rw [Nat.mul_assoc]
      rw [← Nat.mul_add]
      rw [Nat.mul_assoc]
      rw [hq]
      omega

/-- **`T.AT.7.1`** the four-pillar native Pauli exclusion and the exact
shell sum. -/
theorem AT7_four_pillar_pauli_exclusion_and_shell_sum :
    AT7_four_pillar_pauli_exclusion_and_shell_sum_stmt := by
  unfold AT7_four_pillar_pauli_exclusion_and_shell_sum_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d k
    exact ⟨det2_skew, det2_self_zero, det2_scale_zero, det2_zero_column⟩
  · intro s u d b p q
    exact qRing_eq (qenv6 s u d b p q)
      (RExpr.sub
        (RExpr.mul (RExpr.mul (rV 0) (RExpr.add (rV 4) (rV 5)))
          (RExpr.mul (rV 0) (RExpr.add (rV 4) (rV 5))))
        (RExpr.add
          (RExpr.mul (RExpr.mul (RExpr.mul (rC 2) (rV 1)) (rV 2))
            (RExpr.mul (RExpr.mul (rC 2) (rV 1)) (rV 2)))
          (RExpr.mul (RExpr.mul (rC 4) (rV 0))
            (RExpr.add (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 3) (rV 3))))))
      (RExpr.add
        (RExpr.mul
          (RExpr.sub (RExpr.mul (rV 0) (RExpr.sub (rV 4) (rV 5)))
            (RExpr.mul (RExpr.mul (rC 2) (rV 1)) (rV 2)))
          (RExpr.add (RExpr.mul (rV 0) (RExpr.sub (rV 4) (rV 5)))
            (RExpr.mul (RExpr.mul (rC 2) (rV 1)) (rV 2))))
        (RExpr.mul (RExpr.mul (rC 4) (rV 0))
          (RExpr.sub (RExpr.mul (rV 0) (RExpr.mul (rV 4) (rV 5)))
            (RExpr.add (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 3) (rV 3))))))
      rfl
  · decide
  · intro x hl hu
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact qLt_trans qZero (⟨17, 100, by decide⟩ : RatV3) x (by decide) hl
    · exact qLt_trans x (⟨18, 100, by decide⟩ : RatV3) qOne hu (by decide)
    · exact qLt_trans qZero (qMul (qOfInt 2) ⟨17, 100, by decide⟩)
        (qMul (qOfInt 2) x) (by decide)
        (qLt_qMul_qOfInt 2 (by decide) ⟨17, 100, by decide⟩ x hl)
    · exact qLt_trans (qMul (qOfInt 2) x) (qMul (qOfInt 2) ⟨18, 100, by decide⟩)
        qOne (qLt_qMul_qOfInt 2 (by decide) x ⟨18, 100, by decide⟩ hu) (by decide)
    · exact qLt_trans qZero (qMul (qOfInt 3) ⟨17, 100, by decide⟩)
        (qMul (qOfInt 3) x) (by decide)
        (qLt_qMul_qOfInt 3 (by decide) ⟨17, 100, by decide⟩ x hl)
    · exact qLt_trans (qMul (qOfInt 3) x) (qMul (qOfInt 3) ⟨18, 100, by decide⟩)
        qOne (qLt_qMul_qOfInt 3 (by decide) x ⟨18, 100, by decide⟩ hu) (by decide)
    · exact qLt_trans qZero (qMul (qOfInt 4) ⟨17, 100, by decide⟩)
        (qMul (qOfInt 4) x) (by decide)
        (qLt_qMul_qOfInt 4 (by decide) ⟨17, 100, by decide⟩ x hl)
    · exact qLt_trans (qMul (qOfInt 4) x) (qMul (qOfInt 4) ⟨18, 100, by decide⟩)
        qOne (qLt_qMul_qOfInt 4 (by decide) x ⟨18, 100, by decide⟩ hu) (by decide)
    · exact qLt_trans qZero (qMul (qOfInt 5) ⟨17, 100, by decide⟩)
        (qMul (qOfInt 5) x) (by decide)
        (qLt_qMul_qOfInt 5 (by decide) ⟨17, 100, by decide⟩ x hl)
    · exact qLt_trans (qMul (qOfInt 5) x) (qMul (qOfInt 5) ⟨18, 100, by decide⟩)
        qOne (qLt_qMul_qOfInt 5 (by decide) x ⟨18, 100, by decide⟩ hu) (by decide)
    · have h6l : qLt (⟨102, 100, by decide⟩ : RatV3) (qMul (qOfInt 6) x) :=
        qLt_congr_right
          (by decide : qEq (qMul (qOfInt 6) ⟨17, 100, by decide⟩) ⟨102, 100, by decide⟩)
          (qLt_qMul_qOfInt 6 (by decide) ⟨17, 100, by decide⟩ x hl)
      have hsub := qAdd_qLt (⟨102, 100, by decide⟩ : RatV3) (qMul (qOfInt 6) x) (qNeg qOne) h6l
      exact qLt_congr_right
        (by decide : qEq (qSub ⟨102, 100, by decide⟩ qOne) ⟨1, 50, by decide⟩) hsub
    · have h6u : qLt (qMul (qOfInt 6) x) (⟨108, 100, by decide⟩ : RatV3) :=
        qLt_congr_left
          (by decide : qEq (qMul (qOfInt 6) ⟨18, 100, by decide⟩) ⟨108, 100, by decide⟩)
          (qLt_qMul_qOfInt 6 (by decide) x ⟨18, 100, by decide⟩ hu)
      have hsub := qAdd_qLt (qMul (qOfInt 6) x) (⟨108, 100, by decide⟩ : RatV3) (qNeg qOne) h6u
      exact qLt_congr_left
        (by decide : qEq (qSub ⟨108, 100, by decide⟩ qOne) ⟨2, 25, by decide⟩) hsub
  · exact shell_closed
  · decide

/-! ## Section 2: the AR-Dirac atomic lapse -/

/-- **`T.AT.7.2`** the exact cleared derivation of the (Z alpha)^2 ladder
and the relativistic binding / Balmer law. -/
theorem AT7_ar_dirac_atomic_lapse_from_floor_twist :
    AT7_ar_dirac_atomic_lapse_from_floor_twist_stmt := by
  unfold AT7_ar_dirac_atomic_lapse_from_floor_twist_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m b z n e v r w
    exact qRing_eq (qenv5 n v z r m)
      (RExpr.sub (RExpr.mul (rV 0) (rV 1)) (rV 2))
      (RExpr.add (RExpr.mul (rV 1)
          (RExpr.sub (rV 0) (RExpr.mul (RExpr.mul (rV 3) (rV 4)) (rV 1))))
        (RExpr.sub (RExpr.mul (RExpr.mul (rV 3) (rV 4)) (RExpr.mul (rV 1) (rV 1))) (rV 2)))
      rfl
  · intro n e z v
    unfold lorentzLapse
    exact qRing_eq (qenv5 n e z v qZero)
      (RExpr.sub (RExpr.mul (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0))) (rV 1))
        (RExpr.mul (rV 2) (rV 2)))
      (RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 0))
          (RExpr.sub (RExpr.mul (rC 4) (rV 1)) (RExpr.mul (rV 3) (rV 3))))
        (RExpr.mul (RExpr.sub (RExpr.mul (rV 0) (rV 3)) (rV 2))
          (RExpr.add (RExpr.mul (rV 0) (rV 3)) (rV 2))))
      rfl
  · intro n w z e
    unfold floorBridge
    exact qRing_eq (qenv5 n w z e qZero)
      (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 1))
          (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 1)))
        (RExpr.mul (rV 2) (rV 2)))
      (RExpr.add (RExpr.mul (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0)))
          (RExpr.sub (RExpr.mul (rV 1) (rV 1)) (rV 3)))
        (RExpr.sub (RExpr.mul (RExpr.mul (rC 4) (RExpr.mul (rV 0) (rV 0))) (rV 3))
          (RExpr.mul (rV 2) (rV 2))))
      rfl
  · intro m b z n e
    unfold balmerSplit
    exact qRing_eq (qenv5 m b z n e)
      (RExpr.add
        (RExpr.sub (RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 3) (rV 3))) (RExpr.mul (rV 0) (rV 1)))
          (RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 2) (rV 2)))
            (RExpr.mul (RExpr.mul (rV 3) (rV 3)) (RExpr.mul (rV 1) (rV 1)))))
        (RExpr.mul (RExpr.mul (rV 3) (rV 3))
          (RExpr.sub (RExpr.mul (RExpr.sub (rV 0) (rV 1)) (RExpr.sub (rV 0) (rV 1)))
            (RExpr.mul (RExpr.mul (rV 0) (rV 0))
              (RExpr.sub (rC 1) (RExpr.mul (rC 4) (rV 4)))))))
      (RExpr.mul (RExpr.mul (rV 0) (rV 0))
        (RExpr.sub (RExpr.mul (RExpr.mul (rC 4) (RExpr.mul (rV 3) (rV 3))) (rV 4))
          (RExpr.mul (rV 2) (rV 2))))
      rfl
  · decide

/-! ## Section 3: the Madelung diagonal law -/

/-- The universal Madelung diagonal capacity law. -/
private theorem diag_cap_closed (K : Nat) : diagCap K = 2 * ((K + 1) / 2) * ((K + 1) / 2) := by
  unfold diagCap
  exact shell_closed ((K + 1) / 2)

/-- The exact K <= 8 iff max l <= 3 closure. -/
private theorem maxl_iff (K : Nat) (hK : 1 ≤ K) : (K - 1) / 2 ≤ 3 ↔ K ≤ 8 := by
  have hqr : (K - 1) % 2 + 2 * ((K - 1) / 2) = K - 1 := by
    exact Nat.mod_add_div (K - 1) 2
  have hr : (K - 1) % 2 ≤ 1 := by
    have hlt := Nat.mod_lt (K - 1) (by decide : 0 < 2)
    omega
  constructor
  · intro hq3
    omega
  · intro hK8
    omega

/-- **`T.AT.7.3`** the Madelung diagonal law, the K <= 8 closure and the
exact potassium 4s < 3d penetration witness. -/
theorem AT7_madelung_diagonal_law_and_penetration_crossing :
    AT7_madelung_diagonal_law_and_penetration_crossing_stmt := by
  unfold AT7_madelung_diagonal_law_and_penetration_crossing_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K
    exact diag_cap_closed K
  · intro K hK
    exact maxl_iff K hK
  · decide
  · unfold AT6.subCap
    decide
  · unfold QB14.ar2
    decide
  · unfold zEff3d zEff4s
    decide

end AT7

end Qubiticks
