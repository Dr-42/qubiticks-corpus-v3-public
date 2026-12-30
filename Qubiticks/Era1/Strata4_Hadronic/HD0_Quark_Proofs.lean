import Qubiticks.Era1.Strata4_Hadronic.HD0_Quark_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs
import Qubiticks.Era1.Strata3_Leptonic.LP2_Cut_Proofs

set_option maxHeartbeats 4000000

namespace Qubiticks
namespace HD0
open Qubiticks.RingKit
open Qubiticks.QB0
open Qubiticks.QB1

@[reducible] def hd0rV (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i
@[reducible] def hd0rC (k : Int) : RingKit.RExpr := RingKit.RExpr.const k
@[reducible] def hd0rA (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b
@[reducible] def hd0rS (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.sub a b
@[reducible] def hd0rM (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b

theorem hd0_qOne_mul (a : RatV3) : qEq (qMul qOne a) a :=
  qEq_trans (qMul_comm qOne a) (qMul_one a)

theorem hd0_sq_emod_two (a : Int) : (a * a) % 2 = a % 2 := by
  rw [Int.mul_emod]
  rcases Int.emod_two_eq a with h | h <;> rw [h] <;> decide

def hd0_intRing : RingKit.SetoidRing Int where
  eq := fun a b => a = b
  refl := by intro a; rfl
  symm := by intro a b h; exact h.symm
  trans := by intro a b c h1 h2; exact h1.trans h2
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  sub := fun a b => a - b
  mul := fun a b => a * b
  ofInt := fun k => k
  congrAdd := by intro a a' b b' h1 h2; rw [h1, h2]
  congrNeg := by intro a a' h; rw [h]
  congrMul := by intro a a' b b' h1 h2; rw [h1, h2]
  subDef := by intro a b; rfl
  ofIntZero := rfl
  ofIntOne := rfl
  ofIntAdd := by intro a b; rfl
  ofIntMul := by intro a b; rfl
  ofIntNeg := by intro a; rfl
  addComm := fun a b => Int.add_comm a b
  addAssoc := fun a b c => Int.add_assoc a b c
  addZero := fun a => Int.add_zero a
  addNeg := fun a => Int.add_right_neg a
  mulComm := fun a b => Int.mul_comm a b
  mulAssoc := fun a b c => Int.mul_assoc a b c
  mulOne := fun a => Int.mul_one a
  mulZero := fun a => Int.mul_zero a
  leftDistrib := fun a b c => Int.mul_add a b c

@[reducible] def iV (i : Nat) : RExpr := RExpr.var i
@[reducible] def iC (k : Int) : RExpr := RExpr.const k
@[reducible] def iA (a b : RExpr) : RExpr := RExpr.add a b
@[reducible] def iS (a b : RExpr) : RExpr := RExpr.sub a b
@[reducible] def iM (a b : RExpr) : RExpr := RExpr.mul a b
@[reducible] def iN (a : RExpr) : RExpr := RExpr.neg a

theorem hd0_int_ring (env : Nat → Int) (e1 e2 : RExpr) (h : normR e1 = normR e2) :
    evalR hd0_intRing env e1 = evalR hd0_intRing env e2 :=
  RingKit.ring_eq hd0_intRing env e1 e2 h

theorem hd0_no_sq_eq_2sq : ∀ N (a b : Int),
    a.natAbs + b.natAbs ≤ N → b ≠ 0 → a * a ≠ 2 * (b * b) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b hN hb h
    rcases Int.emod_two_eq a with ha | ha
    · have hsplit : a % 2 + a / 2 * 2 = a := Int.emod_add_ediv_mul a 2
      have ha2 : a = 2 * (a / 2) := by omega
      have h4 : (2 * (a / 2)) * (2 * (a / 2)) = 4 * ((a / 2) * (a / 2)) := by
        exact hd0_int_ring (fun i => if i = 0 then a / 2 else 0)
          (iM (iM (iC 2) (iV 0)) (iM (iC 2) (iV 0)))
          (iM (iC 4) (iM (iV 0) (iV 0))) rfl
      rw [ha2] at h
      rw [h4] at h
      have hb2 : b * b = 2 * ((a / 2) * (a / 2)) := by omega
      have hbmod : b % 2 = 0 := by
        have h1 : (b * b) % 2 = 0 := by
          rw [hb2]
          exact Int.emod_eq_zero_of_dvd ⟨(a / 2) * (a / 2), rfl⟩
        rw [hd0_sq_emod_two b] at h1
        exact h1
      have hsplitb : b % 2 + b / 2 * 2 = b := Int.emod_add_ediv_mul b 2
      have hb2eq : b = 2 * (b / 2) := by omega
      have h4b : (2 * (b / 2)) * (2 * (b / 2)) = 4 * ((b / 2) * (b / 2)) := by
        exact hd0_int_ring (fun i => if i = 0 then b / 2 else 0)
          (iM (iM (iC 2) (iV 0)) (iM (iC 2) (iV 0)))
          (iM (iC 4) (iM (iV 0) (iV 0))) rfl
      have hk2 : (a / 2) * (a / 2) = 2 * ((b / 2) * (b / 2)) := by
        rw [hb2eq] at hb2
        rw [h4b] at hb2
        omega
      have hm : b / 2 ≠ 0 := by
        intro hm0
        apply hb
        rw [hb2eq, hm0]
        rfl
      have haN : a.natAbs = 2 * (a / 2).natAbs := by
        have h1 : a.natAbs = (2 * (a / 2)).natAbs := congrArg Int.natAbs ha2
        rw [h1, Int.natAbs_mul]
        have h2 : (2 : Int).natAbs = 2 := by decide
        rw [h2]
      have hbN : b.natAbs = 2 * (b / 2).natAbs := by
        have h1 : b.natAbs = (2 * (b / 2)).natAbs := congrArg Int.natAbs hb2eq
        rw [h1, Int.natAbs_mul]
        have h2 : (2 : Int).natAbs = 2 := by decide
        rw [h2]
      have hmpos : 1 ≤ (b / 2).natAbs := by
        have hnz : (b / 2).natAbs ≠ 0 := by
          intro hz
          apply hm
          exact Int.natAbs_eq_zero.mp hz
        omega
      have hlt : (a / 2).natAbs + (b / 2).natAbs < N := by omega
      exact ih ((a / 2).natAbs + (b / 2).natAbs) hlt (a / 2) (b / 2)
        (Nat.le_refl _) hm hk2
    · have hL : (a * a) % 2 = 1 := by
        rw [hd0_sq_emod_two a, ha]
      have hmod : (a * a) % 2 = (2 * (b * b)) % 2 := by rw [h]
      have hR : (2 * (b * b)) % 2 = 0 :=
        Int.emod_eq_zero_of_dvd ⟨b * b, rfl⟩
      rw [hL, hR] at hmod
      exact absurd hmod (by decide)


theorem hd0_sq_emod_three (a : Int) : (a * a) % 3 = 0 ↔ a % 3 = 0 := by
  rw [Int.mul_emod]
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h1 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> decide

theorem hd0_no_sq_eq_3sq : ∀ N (a b : Int),
    a.natAbs + b.natAbs ≤ N → b ≠ 0 → a * a ≠ 3 * (b * b) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b hN hb h
    have hL : (a * a) % 3 = 0 := by
      rw [h]
      exact Int.emod_eq_zero_of_dvd ⟨b * b, rfl⟩
    have ha3 : a % 3 = 0 := (hd0_sq_emod_three a).mp hL
    have hsplit : a % 3 + a / 3 * 3 = a := Int.emod_add_ediv_mul a 3
    have ha3eq : a = 3 * (a / 3) := by omega
    have h9 : (3 * (a / 3)) * (3 * (a / 3)) = 9 * ((a / 3) * (a / 3)) := by
      exact hd0_int_ring (fun i => if i = 0 then a / 3 else 0)
        (iM (iM (iC 3) (iV 0)) (iM (iC 3) (iV 0)))
        (iM (iC 9) (iM (iV 0) (iV 0))) (by decide)
    rw [ha3eq] at h
    rw [h9] at h
    have hb2 : b * b = 3 * ((a / 3) * (a / 3)) := by omega
    have hbL : (b * b) % 3 = 0 := by
      rw [hb2]
      exact Int.emod_eq_zero_of_dvd ⟨(a / 3) * (a / 3), rfl⟩
    have hb3 : b % 3 = 0 := (hd0_sq_emod_three b).mp hbL
    have hsplitb : b % 3 + b / 3 * 3 = b := Int.emod_add_ediv_mul b 3
    have hb3eq : b = 3 * (b / 3) := by omega
    have h9b : (3 * (b / 3)) * (3 * (b / 3)) = 9 * ((b / 3) * (b / 3)) := by
      exact hd0_int_ring (fun i => if i = 0 then b / 3 else 0)
        (iM (iM (iC 3) (iV 0)) (iM (iC 3) (iV 0)))
        (iM (iC 9) (iM (iV 0) (iV 0))) (by decide)
    have hk2 : (a / 3) * (a / 3) = 3 * ((b / 3) * (b / 3)) := by
      rw [hb3eq] at hb2
      rw [h9b] at hb2
      omega
    have hm : b / 3 ≠ 0 := by
      intro hm0
      apply hb
      rw [hb3eq, hm0]
      rfl
    have haN : a.natAbs = 3 * (a / 3).natAbs := by
      have h1 : a.natAbs = (3 * (a / 3)).natAbs := congrArg Int.natAbs ha3eq
      rw [h1, Int.natAbs_mul]
      have h2 : (3 : Int).natAbs = 3 := by decide
      rw [h2]
    have hbN : b.natAbs = 3 * (b / 3).natAbs := by
      have h1 : b.natAbs = (3 * (b / 3)).natAbs := congrArg Int.natAbs hb3eq
      rw [h1, Int.natAbs_mul]
      have h2 : (3 : Int).natAbs = 3 := by decide
      rw [h2]
    have hmpos : 1 ≤ (b / 3).natAbs := by
      have hnz : (b / 3).natAbs ≠ 0 := by
        intro hz
        apply hm
        exact Int.natAbs_eq_zero.mp hz
      omega
    have hlt : (a / 3).natAbs + (b / 3).natAbs < N := by omega
    exact ih ((a / 3).natAbs + (b / 3).natAbs) hlt (a / 3) (b / 3)
      (Nat.le_refl _) hm hk2

theorem hd0_four_emod_five (a : Int) : (a * a * a * a) % 5 = 0 ↔ a % 5 = 0 := by
  have h4 : a * a * a * a = (a * a) * (a * a) := by
    rw [Int.mul_assoc (a * a) a a]
  rw [h4, Int.mul_emod, Int.mul_emod a a 5]
  have h0 : 0 ≤ a % 5 := Int.emod_nonneg a (by decide)
  have h1 : a % 5 < 5 := Int.emod_lt_of_pos a (by decide)
  have hcases : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

theorem hd0_eis_norm (a b : Int) :
    (a * a * a * a - 5 * a * a * b * b) + 5 * b * b * b * b
      = (a * a * a * a - 5 * (a * a * b * b)) + 5 * (b * b * b * b) := by
  exact hd0_int_ring (fun i => if i = 0 then a else b)
    (iA (iS (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0))
            (iM (iM (iM (iM (iC 5) (iV 0)) (iV 0)) (iV 1)) (iV 1)))
        (iM (iM (iM (iM (iC 5) (iV 1)) (iV 1)) (iV 1)) (iV 1)))
    (iA (iS (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0))
            (iM (iC 5) (iM (iM (iM (iV 0) (iV 0)) (iV 1)) (iV 1))))
        (iM (iC 5) (iM (iM (iM (iV 1) (iV 1)) (iV 1)) (iV 1))))
    (by decide)

theorem hd0_eis_subst_a (k b : Int) :
    ((5 * k) * (5 * k) * (5 * k) * (5 * k) - 5 * ((5 * k) * (5 * k) * b * b))
        + 5 * (b * b * b * b)
      = 5 * (125 * (k * k * k * k) - 25 * ((k * k) * (b * b)) + b * b * b * b) := by
  exact hd0_int_ring (fun i => if i = 0 then k else b)
    (iA (iS (iM (iM (iM (iM (iC 5) (iV 0)) (iM (iC 5) (iV 0))) (iM (iC 5) (iV 0))) (iM (iC 5) (iV 0)))
            (iM (iC 5) (iM (iM (iM (iM (iC 5) (iV 0)) (iM (iC 5) (iV 0))) (iV 1)) (iV 1))))
        (iM (iC 5) (iM (iM (iM (iV 1) (iV 1)) (iV 1)) (iV 1))))
    (iM (iC 5)
      (iA (iS (iM (iC 125) (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0)))
              (iM (iC 25) (iM (iM (iV 0) (iV 0)) (iM (iV 1) (iV 1)))))
          (iM (iM (iM (iV 1) (iV 1)) (iV 1)) (iV 1))))
    (by decide)

theorem hd0_eis_factor5 (k b : Int) :
    25 * ((k * k) * (b * b)) - 125 * (k * k * k * k)
      = 5 * (5 * ((k * k) * (b * b)) - 25 * (k * k * k * k)) := by
  exact hd0_int_ring (fun i => if i = 0 then k else b)
    (iS (iM (iC 25) (iM (iM (iV 0) (iV 0)) (iM (iV 1) (iV 1))))
        (iM (iC 125) (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0))))
    (iM (iC 5)
      (iS (iM (iC 5) (iM (iM (iV 0) (iV 0)) (iM (iV 1) (iV 1))))
          (iM (iC 25) (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0)))))
    (by decide)

theorem hd0_eis_subst_b (k m : Int) :
    125 * (k * k * k * k) - 25 * ((k * k) * ((5 * m) * (5 * m)))
        + (5 * m) * (5 * m) * (5 * m) * (5 * m)
      = 125 * (k * k * k * k - 5 * (k * k * m * m) + 5 * (m * m * m * m)) := by
  exact hd0_int_ring (fun i => if i = 0 then k else m)
    (iA (iS (iM (iC 125) (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0)))
            (iM (iC 25) (iM (iM (iV 0) (iV 0)) (iM (iM (iC 5) (iV 1)) (iM (iC 5) (iV 1))))))
        (iM (iM (iM (iM (iC 5) (iV 1)) (iM (iC 5) (iV 1))) (iM (iC 5) (iV 1))) (iM (iC 5) (iV 1))))
    (iM (iC 125)
      (iA (iS (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0))
              (iM (iC 5) (iM (iM (iM (iV 0) (iV 0)) (iV 1)) (iV 1))))
          (iM (iC 5) (iM (iM (iM (iV 1) (iV 1)) (iV 1)) (iV 1)))))
    (by decide)

theorem hd0_no_eisenstein5 : ∀ N (a b : Int),
    a.natAbs + b.natAbs ≤ N → b ≠ 0 →
    a * a * a * a - 5 * a * a * b * b + 5 * b * b * b * b ≠ 0 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b hN hb h
    rw [hd0_eis_norm a b] at h
    have hAeq : a * a * a * a = 5 * (a * a * b * b) - 5 * (b * b * b * b) := by omega
    have hmodA : (a * a * a * a) % 5 = 0 := by
      rw [hAeq, ← Int.mul_sub]
      exact Int.emod_eq_zero_of_dvd ⟨(a * a * b * b) - (b * b * b * b), rfl⟩
    have ha5 : a % 5 = 0 := (hd0_four_emod_five a).mp hmodA
    have hsplit : a % 5 + a / 5 * 5 = a := Int.emod_add_ediv_mul a 5
    have ha5eq : a = 5 * (a / 5) := by omega
    have hsn : (5 * (a / 5)) * (5 * (a / 5)) * (5 * (a / 5)) * (5 * (a / 5))
        - 5 * ((5 * (a / 5)) * (5 * (a / 5)) * b * b) + 5 * (b * b * b * b)
        = 5 * (125 * ((a / 5) * (a / 5) * (a / 5) * (a / 5))
          - 25 * (((a / 5) * (a / 5)) * (b * b)) + b * b * b * b) :=
      hd0_eis_subst_a (a / 5) b
    rw [ha5eq] at h
    rw [hsn] at h
    have hP : 125 * ((a / 5) * (a / 5) * (a / 5) * (a / 5))
        - 25 * (((a / 5) * (a / 5)) * (b * b)) + b * b * b * b = 0 := by
      rcases Int.mul_eq_zero.mp h with h5 | hP
      · exact absurd h5 (by decide)
      · exact hP
    have hBeq : b * b * b * b
        = 25 * (((a / 5) * (a / 5)) * (b * b))
          - 125 * ((a / 5) * (a / 5) * (a / 5) * (a / 5)) := by omega
    have hmodB : (b * b * b * b) % 5 = 0 := by
      rw [hBeq, hd0_eis_factor5 (a / 5) b]
      exact Int.emod_eq_zero_of_dvd ⟨_, rfl⟩
    have hb5 : b % 5 = 0 := (hd0_four_emod_five b).mp hmodB
    have hsplitb : b % 5 + b / 5 * 5 = b := Int.emod_add_ediv_mul b 5
    have hb5eq : b = 5 * (b / 5) := by omega
    have hsnb : 125 * ((a / 5) * (a / 5) * (a / 5) * (a / 5))
        - 25 * (((a / 5) * (a / 5)) * ((5 * (b / 5)) * (5 * (b / 5))))
          + (5 * (b / 5)) * (5 * (b / 5)) * (5 * (b / 5)) * (5 * (b / 5))
        = 125 * ((a / 5) * (a / 5) * (a / 5) * (a / 5)
          - 5 * ((a / 5) * (a / 5) * (b / 5) * (b / 5))
          + 5 * ((b / 5) * (b / 5) * (b / 5) * (b / 5))) :=
      hd0_eis_subst_b (a / 5) (b / 5)
    rw [hb5eq] at hP
    rw [hsnb] at hP
    have hQ : (a / 5) * (a / 5) * (a / 5) * (a / 5)
        - 5 * ((a / 5) * (a / 5) * (b / 5) * (b / 5))
        + 5 * ((b / 5) * (b / 5) * (b / 5) * (b / 5)) = 0 := by
      rcases Int.mul_eq_zero.mp hP with h125 | hQ
      · exact absurd h125 (by decide)
      · exact hQ
    have hm : b / 5 ≠ 0 := by
      intro hm0
      apply hb
      rw [hb5eq, hm0]
      rfl
    have haN : a.natAbs = 5 * (a / 5).natAbs := by
      have h1 : a.natAbs = (5 * (a / 5)).natAbs := congrArg Int.natAbs ha5eq
      rw [h1, Int.natAbs_mul]
      have h2 : (5 : Int).natAbs = 5 := by decide
      rw [h2]
    have hbN : b.natAbs = 5 * (b / 5).natAbs := by
      have h1 : b.natAbs = (5 * (b / 5)).natAbs := congrArg Int.natAbs hb5eq
      rw [h1, Int.natAbs_mul]
      have h2 : (5 : Int).natAbs = 5 := by decide
      rw [h2]
    have hmpos : 1 ≤ (b / 5).natAbs := by
      have hnz : (b / 5).natAbs ≠ 0 := by
        intro hz
        apply hm
        exact Int.natAbs_eq_zero.mp hz
      omega
    have hlt : (a / 5).natAbs + (b / 5).natAbs < N := by omega
    have hQstd : (a / 5) * (a / 5) * (a / 5) * (a / 5)
        - 5 * (a / 5) * (a / 5) * (b / 5) * (b / 5)
        + 5 * (b / 5) * (b / 5) * (b / 5) * (b / 5) = 0 := by
      rw [hd0_eis_norm (a / 5) (b / 5)]
      exact hQ
    exact ih ((a / 5).natAbs + (b / 5).natAbs) hlt (a / 5) (b / 5)
      (Nat.le_refl _) hm hQstd

theorem hd0_chooseNat_gt : ∀ (m k : Nat), m < k → BO1.chooseNat m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      show BO1.chooseNat m k + BO1.chooseNat m (k + 1) = 0
      rw [ih k (by omega), ih (k + 1) (by omega)]

theorem hd0_chooseNat_zero (m : Nat) : BO1.chooseNat m 0 = 1 := by
  cases m <;> rfl

theorem hd0_chooseNat_self (m : Nat) : BO1.chooseNat m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show BO1.chooseNat m m + BO1.chooseNat m (m + 1) = 1
    rw [ih, hd0_chooseNat_gt m (m + 1) (by omega)]

def hd0_rowSum (m : Nat) : Nat :=
  BO2.natSum ((List.range (m + 1)).map (fun k => BO1.chooseNat m k))

theorem hd0_natSum_append : ∀ (l1 l2 : List Nat),
    BO2.natSum (l1 ++ l2) = BO2.natSum l1 + BO2.natSum l2 := by
  intro l1 l2
  induction l1 with
  | nil => show BO2.natSum l2 = 0 + BO2.natSum l2; omega
  | cons x xs ih =>
    show x + BO2.natSum (xs ++ l2) = (x + BO2.natSum xs) + BO2.natSum l2
    rw [ih]; omega

theorem hd0_natSum_map_add (l : List Nat) (f g : Nat → Nat) :
    BO2.natSum (l.map (fun k => f k + g k)) =
      BO2.natSum (l.map f) + BO2.natSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show f x + g x + BO2.natSum (List.map (fun k => f k + g k) xs) =
      (f x + BO2.natSum (List.map f xs)) + (g x + BO2.natSum (List.map g xs))
    rw [ih]; omega

theorem hd0_rowSum_succ (m : Nat) : hd0_rowSum (m + 1) = 2 * hd0_rowSum m := by
  show BO2.natSum ((List.range (m + 1 + 1)).map (fun k => BO1.chooseNat (m + 1) k))
      = 2 * BO2.natSum ((List.range (m + 1)).map (fun k => BO1.chooseNat m k))
  rw [show m + 1 + 1 = Nat.succ (m + 1) from rfl]
  rw [List.range_succ_eq_map, List.map_cons]
  show BO1.chooseNat (m + 1) 0 +
      BO2.natSum (List.map (fun k => BO1.chooseNat (m + 1) k)
        (List.map Nat.succ (List.range (m + 1)))) = _
  rw [List.map_map]
  have hsplit : BO2.natSum (List.map
        ((fun k => BO1.chooseNat (m + 1) k) ∘ Nat.succ) (List.range (m + 1)))
      = BO2.natSum (List.map (fun k => BO1.chooseNat m k) (List.range (m + 1)))
        + BO2.natSum (List.map (fun k => BO1.chooseNat m (k + 1)) (List.range (m + 1))) := by
    rw [← hd0_natSum_map_add (List.range (m + 1))
      (fun k => BO1.chooseNat m k) (fun k => BO1.chooseNat m (k + 1))]
    rfl
  rw [hsplit]
  have hT : BO2.natSum (List.map (fun k => BO1.chooseNat m (k + 1)) (List.range (m + 1)))
      = BO2.natSum (List.map (fun k => BO1.chooseNat m (k + 1)) (List.range m)) := by
    rw [List.range_succ, List.map_append, hd0_natSum_append]
    have hfm : BO1.chooseNat m (m + 1) = 0 := hd0_chooseNat_gt m (m + 1) (by omega)
    have hn : BO2.natSum (List.map (fun k => BO1.chooseNat m (k + 1)) [m]) = 0 := by
      show BO1.chooseNat m (m + 1) + 0 = 0
      rw [hfm]
    rw [hn]
    omega
  have hrow : hd0_rowSum m =
      1 + BO2.natSum (List.map (fun k => BO1.chooseNat m (k + 1)) (List.range m)) := by
    show BO2.natSum ((List.range (m + 1)).map (fun k => BO1.chooseNat m k)) = _
    rw [List.range_succ_eq_map, List.map_cons]
    show BO1.chooseNat m 0 + BO2.natSum (List.map (fun k => BO1.chooseNat m k)
        (List.map Nat.succ (List.range m))) = _
    rw [List.map_map]
    rw [hd0_chooseNat_zero m]
    rfl
  rw [hd0_chooseNat_zero (m + 1)]
  rw [hT]
  change 1 + (hd0_rowSum m +
      BO2.natSum (List.map (fun k => BO1.chooseNat m (k + 1)) (List.range m)))
      = 2 * hd0_rowSum m
  rw [hrow]
  omega

theorem hd0_rowSum_eq (m : Nat) : hd0_rowSum m = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hd0_rowSum_succ m, ih]
    omega


theorem hd0_chargeWeight_zero (Q : Int) (hQ : ¬ (-3 ≤ Q ∧ Q ≤ 3)) :
    chargeWeight 3 Q = 0 := by
  unfold chargeWeight
  have hC : ¬ ((0 : Int) ≤ Q + (3 : Int) ∧ Q + (3 : Int) ≤ (2 * 3 : Int)) := by
    intro hc
    apply hQ
    constructor
    · omega
    · omega
  exact ite_eq_right hC

theorem hd0_chargeWeight_symm3 (Q : Int) :
    chargeWeight 3 Q = chargeWeight 3 (-Q) := by
  by_cases h : -3 ≤ Q ∧ Q ≤ 3
  · by_cases h1 : Q = -3
    · rw [h1]; decide
    · by_cases h2 : Q = -2
      · rw [h2]; decide
      · by_cases h3 : Q = -1
        · rw [h3]; decide
        · by_cases h4 : Q = 0
          · rw [h4]; decide
          · by_cases h5 : Q = 1
            · rw [h5]; decide
            · by_cases h6 : Q = 2
              · rw [h6]; decide
              · have h7 : Q = 3 := by omega
                rw [h7]; decide
  · have hneg : ¬ (-3 ≤ -Q ∧ -Q ≤ 3) := by
      intro hc
      apply h
      constructor
      · omega
      · omega
    rw [hd0_chargeWeight_zero Q h, hd0_chargeWeight_zero (-Q) hneg]

theorem T_HD_0_3_charge_weights : T_HD_0_3_charge_weights_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro Q
    exact hd0_chargeWeight_symm3 Q
  · decide
  · intro n
    exact hd0_rowSum_eq (2 * n)
  · decide
  · exact (qEqB_iff _ _).mp (by decide)

theorem T_HD_0_3_composite_charges : T_HD_0_3_composite_charges_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · intro a b c
    cases a <;> cases b <;> cases c
    all_goals first
      | exact ⟨2, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨0, by decide⟩
      | exact ⟨-1, by decide⟩
  · intro a b
    cases a <;> cases b
    all_goals first
      | exact ⟨1, by decide⟩
      | exact ⟨0, by decide⟩
      | exact ⟨-1, by decide⟩

theorem T_HD_0_1_quark_sector : T_HD_0_1_quark_sector_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · exact (qEqB_iff _ _).mp (by decide)
  · intro q
    cases q <;> decide
  · intro q
    cases q <;> decide
  · exact (qEqB_iff _ _).mp (by decide)
  · decide

theorem T_HD_0_1_su3_decomp : T_HD_0_1_su3_decomp_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem T_HD_0_1_koide_colour_bridge : T_HD_0_1_koide_colour_bridge_stmt := by
  unfold T_HD_0_1_koide_colour_bridge_stmt
  unfold QB2.nColour QB2.dimK1 QB1.dimPair C_q QB2.dimFamilyCarrier
    QB2.c3TransferTrace QB2.dimRotationTriple QB2.familyTransferTrace
    QB2.familyTransfer QB2.transferStateWeight QB0.mpDim
    nColors mesonRepDim baryonRepDim
  decide

theorem T_HD_0_2_platonic_euler : T_HD_0_2_platonic_euler_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    cases P <;> decide
  · intro P
    cases P <;> decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · intro P
      cases P <;> decide
  · decide

theorem hd0_cAdd_located (A B : Cut) (hA : IsReal A) (hB : IsReal B) :
    Located (cAdd A B) := by
  refine btl9_near_located (cAdd A B) ?_
  intro eps heps
  have he : qLt qZero (qMul qHalf eps) := (bt2_qLt_zero_half eps).mpr heps
  obtain ⟨x, hx1, hx2⟩ := locate_bracket A hA (qMul qHalf eps) he
  obtain ⟨y, hy1, hy2⟩ := locate_bracket B hB (qMul qHalf eps) he
  have hb := cAdd_bracket hx1 hx2 hy1 hy2
  refine ⟨qAdd (qAdd x y) eps, ?_, ?_⟩
  · have hqx : qLe (qSub (qAdd (qAdd x y) eps) eps) (qAdd x y) :=
      bt2m_qLe_of_qEq (bspx_qSub_add_cancel (qAdd x y) eps)
    exact btl_cLe_trans (ofRat (qSub (qAdd (qAdd x y) eps) eps)) (ofRat (qAdd x y))
      (cAdd A B) (T_BT_2_2_ofRat_le _ _ hqx) hb.1
  · have e1 : qEq (qAdd (qAdd x (qMul qHalf eps)) (qAdd y (qMul qHalf eps)))
        (qAdd (qAdd x y) (qAdd (qMul qHalf eps) (qMul qHalf eps))) := by
      refine qRing_eq (fun i => if i = 0 then x else if i = 1 then y
          else qMul qHalf eps)
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2))
          (RExpr.add (RExpr.var 1) (RExpr.var 2)))
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1))
          (RExpr.add (RExpr.var 2) (RExpr.var 2))) (by decide)
    have e2 : qEq (qAdd (qAdd x y) (qAdd (qMul qHalf eps) (qMul qHalf eps)))
        (qAdd (qAdd x y) eps) :=
      qEq_congr_add (qEq_refl (qAdd x y)) (bt2_qAdd_half_sum eps)
    have hqa : qLe (qAdd (qAdd x (qMul qHalf eps)) (qAdd y (qMul qHalf eps)))
        (qAdd (qAdd x y) eps) :=
      bt2m_qLe_of_qEq (qEq_trans e1 e2)
    have hqb : qLe (qAdd (qAdd x y) eps)
        (qAdd (qAdd (qAdd x y) eps) eps) :=
      bt2m_qLe_self_add (bt2m_qLe_of_lt heps)
    have hle : qLe (qAdd (qAdd x (qMul qHalf eps)) (qAdd y (qMul qHalf eps)))
        (qAdd (qAdd (qAdd x y) eps) eps) := qLe_trans _ _ _ hqa hqb
    exact btl_cLe_trans (cAdd A B)
      (ofRat (qAdd (qAdd x (qMul qHalf eps)) (qAdd y (qMul qHalf eps))))
      (ofRat (qAdd (qAdd (qAdd x y) eps) eps)) hb.2 (T_BT_2_2_ofRat_le _ _ hle)

theorem hd0_cNeg_located (A : Cut) (hA : IsReal A) : Located (cNeg A) := by
  refine btl9_near_located (cNeg A) ?_
  intro eps heps
  have he : qLt qZero (qMul qHalf eps) := (bt2_qLt_zero_half eps).mpr heps
  obtain ⟨x, hx1, hx2⟩ := locate_bracket A hA (qMul qHalf eps) he
  have hb := cNeg_bracket hx1 hx2
  refine ⟨qNeg (qAdd x (qMul qHalf eps)), ?_, ?_⟩
  · have hself := bt2m_qLe_self_add (a := qSub (qNeg (qAdd x (qMul qHalf eps))) eps)
      (d := eps) (bt2m_qLe_of_lt heps)
    have heq : qEq (qAdd (qSub (qNeg (qAdd x (qMul qHalf eps))) eps) eps)
        (qNeg (qAdd x (qMul qHalf eps))) :=
      qAdd_sub_cancel (qNeg (qAdd x (qMul qHalf eps))) eps
    have hle : qLe (qSub (qNeg (qAdd x (qMul qHalf eps))) eps)
        (qNeg (qAdd x (qMul qHalf eps))) :=
      (qLe_congr (qEq_refl _) (qEq_symm heq)).mpr hself
    exact btl_cLe_trans
      (ofRat (qSub (qNeg (qAdd x (qMul qHalf eps))) eps))
      (ofRat (qNeg (qAdd x (qMul qHalf eps)))) (cNeg A)
      (T_BT_2_2_ofRat_le _ _ hle) hb.1
  · have hself := bt2m_qLe_self_add (a := qNeg x) (d := qMul qHalf eps)
      (bt2m_qLe_of_lt he)
    have eA : qEq (qAdd (qNeg (qAdd x (qMul qHalf eps))) eps)
        (qAdd (qNeg (qAdd x (qMul qHalf eps)))
          (qAdd (qMul qHalf eps) (qMul qHalf eps))) :=
      qEq_congr_add (qEq_refl _) (qEq_symm (bt2_qAdd_half_sum eps))
    have eB : qEq (qAdd (qNeg (qAdd x (qMul qHalf eps)))
          (qAdd (qMul qHalf eps) (qMul qHalf eps)))
        (qAdd (qNeg x) (qMul qHalf eps)) := by
      refine qRing_eq (fun i => if i = 0 then x else qMul qHalf eps)
        (RExpr.add (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 1)))
          (RExpr.add (RExpr.var 1) (RExpr.var 1)))
        (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.var 1)) (by decide)
    have heq : qEq (qAdd (qNeg (qAdd x (qMul qHalf eps))) eps)
        (qAdd (qNeg x) (qMul qHalf eps)) := qEq_trans eA eB
    have hle : qLe (qNeg x) (qAdd (qNeg (qAdd x (qMul qHalf eps))) eps) :=
      (qLe_congr (qEq_refl _) (qEq_symm heq)).mp hself
    exact btl_cLe_trans (cNeg A) (ofRat (qNeg x))
      (ofRat (qAdd (qNeg (qAdd x (qMul qHalf eps))) eps)) hb.2
      (T_BT_2_2_ofRat_le _ _ hle)

theorem hd0_cLt_ofRat_neg (A : Cut) (hAcut : IsCut A) (U : RatV3)
    (h : cLt A (ofRat U)) : cLt (ofRat (qNeg U)) (cNeg A) := by
  obtain ⟨q, hq, hnq⟩ := h
  have hup : upper A q := by
    intro s hs
    rcases bt2n_qLt_trichotomy s q with hlt | heq | hgt
    · exact hlt
    · exact absurd ((hAcut.1 s q heq).mp hs) hnq
    · exact absurd (hAcut.2.2.2.1 s q hs hgt) hnq
  refine ⟨qNeg U, ?_, ?_⟩
  · exact ⟨q, hup, bt2_qNeg_lt_neg hq⟩
  · exact fun hlt => qLt_irrefl (qNeg U) hlt

theorem hd0_cLt_cNeg_of_cLt_ofRat (A : Cut) (hAcut : IsCut A) (L : RatV3)
    (h : cLt (ofRat L) A) : cLt (cNeg A) (ofRat (qNeg L)) := by
  obtain ⟨q, hqA, hnqL⟩ := h
  have hqL : qLe L q := bt2_qLe_of_not_lt hnqL
  obtain ⟨s, hsA, hqs⟩ := hAcut.2.2.2.2 q hqA
  have hsL : qLt L s := qLt_of_qLe_of_qLt L q s hqL hqs
  refine ⟨qNeg s, ?_, ?_⟩
  · exact bt2_qNeg_lt_neg hsL
  · intro hmem
    obtain ⟨r, hrup, hrs⟩ := hmem
    have hsr : qLt s r := hrup s hsA
    have hrs' : qLt r s := by
      have h := bt2_qNeg_lt_neg hrs
      exact (qLt_congr (qNeg_neg r) (qNeg_neg s)).mp h
    exact qLt_irrefl r (qLt_trans r s r hrs' hsr)


def hd0_qTwoFifths : RatV3 := ⟨2, 5, by decide⟩

theorem T_HD_0_4_sigmaB_cut : T_HD_0_4_sigmaB_cut_stmt := by
  have h2R : IsReal ln2Cut := T_BT_3_1_ln2_isReal
  have h3R : IsReal ln3Cut := T_BT_3_1_ln3_isReal
  have h2br := T_BT_3_1_ln2_bracket
  have h3br := T_BT_3_1_ln3_bracket
  have hneg3R : IsReal (cNeg ln3Cut) :=
    ⟨T_BT_2_2_cNeg_isCut ln3Cut h3R.1, hd0_cNeg_located ln3Cut h3R⟩
  have hX2R : IsReal (cAdd ln2Cut ln2Cut) := qb1_cAdd_isReal ln2Cut h2R
  have hsigR : IsReal sigmaBCut :=
    ⟨T_BT_2_2_cAdd_isCut (cAdd ln2Cut ln2Cut) (cNeg ln3Cut) hX2R.1 hneg3R.1,
      hd0_cAdd_located (cAdd ln2Cut ln2Cut) (cNeg ln3Cut) hX2R hneg3R⟩
  refine ⟨hsigR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlow : cLt (ofRat q28c) sigmaBCut := by
      have hXlow : cLt (ofRat (qAdd (bt3Ratio 69 100 (by decide)) (bt3Ratio 69 100 (by decide))))
          (cAdd ln2Cut ln2Cut) :=
        qb1_cLt_cAdd_left (bt3Ratio 69 100 (by decide)) (bt3Ratio 69 100 (by decide))
          ln2Cut ln2Cut h2R.1 h2R.1 h2br.1 h2br.1
      have hneg : cLt (ofRat (qNeg (bt3Ratio 110 100 (by decide)))) (cNeg ln3Cut) :=
        hd0_cLt_ofRat_neg ln3Cut h3R.1 (bt3Ratio 110 100 (by decide)) h3br.2
      have hsum : cLt (ofRat (qAdd (qAdd (bt3Ratio 69 100 (by decide))
            (bt3Ratio 69 100 (by decide))) (qNeg (bt3Ratio 110 100 (by decide)))))
          (cAdd (cAdd ln2Cut ln2Cut) (cNeg ln3Cut)) :=
        qb1_cLt_cAdd_left (qAdd (bt3Ratio 69 100 (by decide)) (bt3Ratio 69 100 (by decide)))
          (qNeg (bt3Ratio 110 100 (by decide)))
          (cAdd ln2Cut ln2Cut) (cNeg ln3Cut) hX2R.1 hneg3R.1 hXlow hneg
      exact qb1_cLt_congr_left (bt2m_ofRat_congr (by decide)) hsum
    have hz : cLt zero (ofRat q28c) :=
      T_BT_2_2_ofRat_lt qZero q28c (by decide)
    exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero)
      (T_BT_2_2_ofRat_isCut q28c) hz hlow
  · have hlow : cLt (ofRat q28c) sigmaBCut := by
      have hXlow : cLt (ofRat (qAdd (bt3Ratio 69 100 (by decide)) (bt3Ratio 69 100 (by decide))))
          (cAdd ln2Cut ln2Cut) :=
        qb1_cLt_cAdd_left (bt3Ratio 69 100 (by decide)) (bt3Ratio 69 100 (by decide))
          ln2Cut ln2Cut h2R.1 h2R.1 h2br.1 h2br.1
      have hneg : cLt (ofRat (qNeg (bt3Ratio 110 100 (by decide)))) (cNeg ln3Cut) :=
        hd0_cLt_ofRat_neg ln3Cut h3R.1 (bt3Ratio 110 100 (by decide)) h3br.2
      have hsum : cLt (ofRat (qAdd (qAdd (bt3Ratio 69 100 (by decide))
            (bt3Ratio 69 100 (by decide))) (qNeg (bt3Ratio 110 100 (by decide)))))
          (cAdd (cAdd ln2Cut ln2Cut) (cNeg ln3Cut)) :=
        qb1_cLt_cAdd_left (qAdd (bt3Ratio 69 100 (by decide)) (bt3Ratio 69 100 (by decide)))
          (qNeg (bt3Ratio 110 100 (by decide)))
          (cAdd ln2Cut ln2Cut) (cNeg ln3Cut) hX2R.1 hneg3R.1 hXlow hneg
      exact qb1_cLt_congr_left (bt2m_ofRat_congr (by decide)) hsum
    exact hlow
  · have hXup : cLt (cAdd ln2Cut ln2Cut)
        (ofRat (qAdd (bt3Ratio 70 100 (by decide)) (bt3Ratio 70 100 (by decide)))) :=
      qb1_cLt_cAdd_right (bt3Ratio 70 100 (by decide)) (bt3Ratio 70 100 (by decide))
        ln2Cut ln2Cut h2R.1 h2R.1 h2br.2 h2br.2
    have hnegup : cLt (cNeg ln3Cut) (ofRat (qNeg (bt3Ratio 109 100 (by decide)))) :=
      hd0_cLt_cNeg_of_cLt_ofRat ln3Cut h3R.1 (bt3Ratio 109 100 (by decide)) h3br.1
    have hsumup : cLt (cAdd (cAdd ln2Cut ln2Cut) (cNeg ln3Cut))
        (ofRat (qAdd (qAdd (bt3Ratio 70 100 (by decide)) (bt3Ratio 70 100 (by decide)))
          (qNeg (bt3Ratio 109 100 (by decide))))) :=
      qb1_cLt_cAdd_right (qAdd (bt3Ratio 70 100 (by decide)) (bt3Ratio 70 100 (by decide)))
        (qNeg (bt3Ratio 109 100 (by decide)))
        (cAdd ln2Cut ln2Cut) (cNeg ln3Cut) hX2R.1 hneg3R.1 hXup hnegup
    exact qb1_cLt_congr_right (bt2m_ofRat_congr (by decide)) hsumup
  · decide
  · decide
  · decide
  · decide

theorem T_HD_0_4_np_threshold : T_HD_0_4_np_threshold_stmt := by
  have hGR : IsReal (log2Cut 3) := T_BT_3_1_log2_isReal
  have hAR : IsReal (ofRat qTwo) := qb1_ofRat_isReal qTwo
  have hnegGR : IsReal (cNeg (log2Cut 3)) :=
    ⟨T_BT_2_2_cNeg_isCut (log2Cut 3) hGR.1, hd0_cNeg_located (log2Cut 3) hGR⟩
  have hWR : IsReal (cSub (ofRat qTwo) (log2Cut 3)) := by
    show IsReal (cAdd (ofRat qTwo) (cNeg (log2Cut 3)))
    exact ⟨T_BT_2_2_cAdd_isCut (ofRat qTwo) (cNeg (log2Cut 3)) hAR.1 hnegGR.1,
      hd0_cAdd_located (ofRat qTwo) (cNeg (log2Cut 3)) hAR hnegGR⟩
  have hGbr := T_BT_3_1_log2_bracket
  have hWlow : cLt (ofRat hd0_qTwoFifths) (cSub (ofRat qTwo) (log2Cut 3)) := by
    have hneg : cLt (ofRat (qNeg (bt3Ratio 8 5 (by decide)))) (cNeg (log2Cut 3)) :=
      hd0_cLt_ofRat_neg (log2Cut 3) hGR.1 (bt3Ratio 8 5 (by decide)) hGbr.2
    have hadd := LP2.lp2_cLt_cAdd_right (T_BT_2_2_ofRat_isCut (qNeg (bt3Ratio 8 5 (by decide))))
      hnegGR.1 hAR hneg
    have hL : cEq (ofRat (qAdd (qNeg (bt3Ratio 8 5 (by decide))) qTwo))
        (cAdd (ofRat (qNeg (bt3Ratio 8 5 (by decide)))) (ofRat qTwo)) :=
      T_BT_2_2_ofRat_add (qNeg (bt3Ratio 8 5 (by decide))) qTwo
    have h1 := qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hL) hadd
    have hcomm : cEq (cAdd (cNeg (log2Cut 3)) (ofRat qTwo))
        (cAdd (ofRat qTwo) (cNeg (log2Cut 3))) :=
      T_BT_2_2_cAdd_comm (cNeg (log2Cut 3)) (ofRat qTwo)
    have h2 := qb1_cLt_congr_right hcomm h1
    have hEq : cEq (ofRat (qAdd (qNeg (bt3Ratio 8 5 (by decide))) qTwo))
        (ofRat hd0_qTwoFifths) := bt2m_ofRat_congr (by decide)
    exact qb1_cLt_congr_left hEq h2
  have hWup : cLt (cSub (ofRat qTwo) (log2Cut 3)) (ofRat qHalf) := by
    have hneg : cLt (cNeg (log2Cut 3)) (ofRat (qNeg (bt3Ratio 3 2 (by decide)))) :=
      hd0_cLt_cNeg_of_cLt_ofRat (log2Cut 3) hGR.1 (bt3Ratio 3 2 (by decide)) hGbr.1
    have hadd := LP2.lp2_cLt_cAdd_right hnegGR.1
      (T_BT_2_2_ofRat_isCut (qNeg (bt3Ratio 3 2 (by decide)))) hAR hneg
    have hcomm : cEq (cAdd (cNeg (log2Cut 3)) (ofRat qTwo))
        (cSub (ofRat qTwo) (log2Cut 3)) :=
      T_BT_2_2_cAdd_comm (cNeg (log2Cut 3)) (ofRat qTwo)
    have h1 := qb1_cLt_congr_left hcomm hadd
    have hR : cEq (cAdd (ofRat (qNeg (bt3Ratio 3 2 (by decide)))) (ofRat qTwo))
        (ofRat (qAdd (qNeg (bt3Ratio 3 2 (by decide))) qTwo)) :=
      T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_add _ _)
    have h2 := qb1_cLt_congr_right hR h1
    have hEq : cEq (ofRat (qAdd (qNeg (bt3Ratio 3 2 (by decide))) qTwo))
        (ofRat qHalf) := bt2m_ofRat_congr (by decide)
    exact qb1_cLt_congr_right hEq h2
  have hWpos : cLt zero (cSub (ofRat qTwo) (log2Cut 3)) := by
    have h0 : cLt zero (ofRat hd0_qTwoFifths) :=
      T_BT_2_2_ofRat_lt qZero hd0_qTwoFifths (by decide)
    exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero)
      (T_BT_2_2_ofRat_isCut hd0_qTwoFifths) h0 hWlow
  have hthirdPos : qLt qZero qThird := by decide
  have hred : cEq (cMul (ofRat qThird) (cSub (ofRat qTwo) (log2Cut 3)))
      (cMulNonneg (ofRat qThird) (cSub (ofRat qTwo) (log2Cut 3))) :=
    qb1_cMul_pos_eq qThird hthirdPos (cSub (ofRat qTwo) (log2Cut 3)) hWR.1 hWpos
  have hlowT : cLt (ofRat qTwoFifteenths) npThresholdCut := by
    obtain ⟨q, hqW, hnq⟩ := hWlow
    have hqLb : qLe hd0_qTwoFifths q := bt2_qLe_of_not_lt hnq
    obtain ⟨q', hq'W, hqq'⟩ := hWR.1.2.2.2.2 q hqW
    have hLbq' : qLt hd0_qTwoFifths q' := qLt_of_qLe_of_qLt _ _ _ hqLb hqq'
    have hq'nonneg : qLe qZero q' :=
      qLe_trans qZero hd0_qTwoFifths q'
        (qLe_of_qLt qZero hd0_qTwoFifths (by decide))
        (qLe_of_qLt hd0_qTwoFifths q' hLbq')
    have h1 : cLt (ofRat q') (cSub (ofRat qTwo) (log2Cut 3)) :=
      ⟨q', hq'W, qLt_irrefl q'⟩
    have hmulq := qb1_qMul_lt_mul_right hd0_qTwoFifths q' qThird hLbq' hthirdPos
    have hmulq2 : qLt (qMul qThird hd0_qTwoFifths) (qMul qThird q') := by
      have hr1 : qEq (qMul hd0_qTwoFifths qThird) (qMul qThird hd0_qTwoFifths) :=
        qMul_comm hd0_qTwoFifths qThird
      have hr2 : qEq (qMul q' qThird) (qMul qThird q') :=
        qMul_comm q' qThird
      exact (qLt_congr hr1 hr2).mp hmulq
    have hEqL : qEq (qMul qThird hd0_qTwoFifths) qTwoFifteenths := by decide
    have hU : qLt qTwoFifteenths (qMul qThird q') :=
      (qLt_congr hEqL (qEq_refl (qMul qThird q'))).mp hmulq2
    have hp := qb1_cMulNonneg_lower qThird q' qTwoFifteenths hthirdPos hq'nonneg
      (cSub (ofRat qTwo) (log2Cut 3)) hWR.1 h1 hU
    exact qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hred) hp
  have hupT : cLt npThresholdCut (ofRat QB1.qSixth) := by
    obtain ⟨q, hq_half, hnqW⟩ := hWup
    obtain ⟨w, hwW, hnw0⟩ := hWpos
    have hupW : upper (cSub (ofRat qTwo) (log2Cut 3)) q := by
      intro s hs
      rcases bt2n_qLt_trichotomy s q with hlt | heq | hgt
      · exact hlt
      · exact absurd ((hWR.1.1 s q heq).mp hs) hnqW
      · exact absurd (hWR.1.2.2.2.1 s q hs hgt) hnqW
    have hwq : qLt w q := hupW w hwW
    have hw0 : qLe qZero w := bt2_qLe_of_not_lt hnw0
    have hqpos : qLt qZero q := qLt_of_qLe_of_qLt qZero w q hw0 hwq
    obtain ⟨ub, hqub, hubhalf⟩ := bt2_qLt_mid hq_half
    have hubpos : qLt qZero ub := qLt_trans qZero q ub hqpos hqub
    have h1 : cLt (cSub (ofRat qTwo) (log2Cut 3)) (ofRat ub) :=
      ⟨q, hqub, hnqW⟩
    have hmul := qb1_qMul_lt_mul_right ub qHalf qThird hubhalf hthirdPos
    have hmul2 : qLt (qMul qThird ub) (qMul qThird qHalf) := by
      have hr1 : qEq (qMul ub qThird) (qMul qThird ub) :=
        qMul_comm ub qThird
      have hr2 : qEq (qMul qHalf qThird) (qMul qThird qHalf) :=
        qMul_comm qHalf qThird
      exact (qLt_congr hr1 hr2).mp hmul
    have hEqR : qEq (qMul qThird qHalf) QB1.qSixth := by decide
    have hU : qLt (qMul qThird ub) QB1.qSixth :=
      (qLt_congr (qEq_refl (qMul qThird ub)) hEqR).mp hmul2
    have hp := qb1_cMulNonneg_upper qThird ub QB1.qSixth hthirdPos hubpos
      (cSub (ofRat qTwo) (log2Cut 3)) hWR.1 h1 hU
    exact qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hred) hp
  have hrat : cLt (ofRat npSufficientEps) (ofRat qTwoFifteenths) :=
    T_BT_2_2_ofRat_lt npSufficientEps qTwoFifteenths (by decide)
  have hchain : cLt (ofRat npSufficientEps) npThresholdCut :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut npSufficientEps)
      (T_BT_2_2_ofRat_isCut qTwoFifteenths) hrat hlowT
  refine ⟨?_, ?_, ?_, ?_, ?_, hlowT, hchain, hupT⟩
  · decide
  · decide
  · decide
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qLtB_iff _ _).mp (by decide)

theorem hd0_qSub_eq_zero {a r : RatV3} (h : qEq (qSub a r) qZero) : qEq a r := by
  have h1 : qEq (qAdd (qSub a r) r) (qAdd qZero r) :=
    qEq_congr_add h (qEq_refl r)
  have h2 : qEq (qAdd (qSub a r) r) a := qAdd_sub_cancel a r
  have h3 : qEq (qAdd qZero r) r := qEq_trans (qAdd_comm qZero r) (qAdd_zero r)
  exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)

theorem hd0_polyCube_eq (x : RatV3) :
    qEq (polyCubeDS x) (qSub (qMul (qSub x qTwo) (qSub x qTwo)) qTwo) := by
  refine qRing_eq (fun i => if i = 0 then x else qZero)
    (iA (iS (iM (iV 0) (iV 0)) (iM (iC 4) (iV 0))) (iC 2))
    (iS (iM (iS (iV 0) (iC 2)) (iS (iV 0) (iC 2))) (iC 2)) (by decide)

theorem hd0_polyIcosa_eq (x : RatV3) :
    qEq (polyIcosaDS x) (qSub (qMul (qSub x qTwo) (qSub x qTwo)) qThree) := by
  refine qRing_eq (fun i => if i = 0 then x else qZero)
    (iA (iS (iM (iV 0) (iV 0)) (iM (iC 4) (iV 0))) (iC 1))
    (iS (iM (iS (iV 0) (iC 2)) (iS (iV 0) (iC 2))) (iC 3)) (by decide)

theorem hd0_polyDodeca_eq (x : RatV3) :
    qEq (polyDodecaDS x)
      (qAdd (qSub (qMul (qMul (qSub x qTwo) (qSub x qTwo))
          (qMul (qSub x qTwo) (qSub x qTwo)))
        (qMul (qOfInt 5) (qMul (qSub x qTwo) (qSub x qTwo)))) (qOfInt 5)) := by
  refine qRing_eq (fun i => if i = 0 then qSub x qTwo else qZero)
    (iA (iS (iM (iV 0) (iM (iV 0) (iM (iV 0) (iM (iV 0) (iC 1)))))
        (iM (iC 5) (iM (iV 0) (iV 0)))) (iC 5))
    (iA (iS (iM (iM (iV 0) (iV 0)) (iM (iV 0) (iV 0)))
        (iM (iC 5) (iM (iV 0) (iV 0)))) (iC 5)) (by decide)

theorem hd0_no_polyCube_root (x : RatV3) : ¬ qEq (polyCubeDS x) qZero := by
  intro h
  have hEq := hd0_polyCube_eq x
  have h1 : qEq (qSub (qMul (qSub x qTwo) (qSub x qTwo)) qTwo) qZero :=
    qEq_trans (qEq_symm hEq) h
  have h2 : qEq (qMul (qSub x qTwo) (qSub x qTwo)) qTwo := hd0_qSub_eq_zero h1
  have hnum : (qSub x qTwo).num * (qSub x qTwo).num
      = 2 * (((qSub x qTwo).den : Int) * ((qSub x qTwo).den : Int)) := by
    dsimp only [qEq, qMul, qTwo] at h2
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at h2
    exact h2
  have hb : ((qSub x qTwo).den : Int) ≠ 0 := by
    intro hz
    have hpos : 0 < (qSub x qTwo).den := (qSub x qTwo).den_pos
    omega
  exact hd0_no_sq_eq_2sq ((qSub x qTwo).num.natAbs + ((qSub x qTwo).den : Int).natAbs)
    (qSub x qTwo).num ((qSub x qTwo).den : Int) (Nat.le_refl _) hb hnum

theorem hd0_no_polyIcosa_root (x : RatV3) : ¬ qEq (polyIcosaDS x) qZero := by
  intro h
  have hEq := hd0_polyIcosa_eq x
  have h1 : qEq (qSub (qMul (qSub x qTwo) (qSub x qTwo)) qThree) qZero :=
    qEq_trans (qEq_symm hEq) h
  have h2 : qEq (qMul (qSub x qTwo) (qSub x qTwo)) qThree := hd0_qSub_eq_zero h1
  have hnum : (qSub x qTwo).num * (qSub x qTwo).num
      = 3 * (((qSub x qTwo).den : Int) * ((qSub x qTwo).den : Int)) := by
    dsimp only [qEq, qMul, qThree] at h2
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at h2
    exact h2
  have hb : ((qSub x qTwo).den : Int) ≠ 0 := by
    intro hz
    have hpos : 0 < (qSub x qTwo).den := (qSub x qTwo).den_pos
    omega
  exact hd0_no_sq_eq_3sq ((qSub x qTwo).num.natAbs + ((qSub x qTwo).den : Int).natAbs)
    (qSub x qTwo).num ((qSub x qTwo).den : Int) (Nat.le_refl _) hb hnum

theorem hd0_dodeca_num (y : RatV3) :
    (qAdd (qSub (qMul (qMul y y) (qMul y y)) (qMul (qOfInt 5) (qMul y y))) (qOfInt 5)).num
      = (y.den : Int) * (y.den : Int) *
        (y.num * y.num * y.num * y.num
          - 5 * y.num * y.num * (y.den : Int) * (y.den : Int)
          + 5 * (y.den : Int) * (y.den : Int) * (y.den : Int) * (y.den : Int)) := by
  dsimp only [qAdd, qSub, qMul, qNeg, qOfInt]
  simp only [Int.natCast_mul, Int.natCast_one]
  have h := hd0_int_ring (fun i => if i = 0 then y.num else (y.den : Int))
    (iA (iM
        (iA
          (iM (iM (iM (iV 0) (iV 0)) (iM (iV 0) (iV 0))) (iM (iC 1) (iM (iV 1) (iV 1))))
          (iM (iN (iM (iC 5) (iM (iV 0) (iV 0)))) (iM (iM (iV 1) (iV 1)) (iM (iV 1) (iV 1)))))
        (iC 1))
      (iM (iC 5)
        (iM (iM (iM (iV 1) (iV 1)) (iM (iV 1) (iV 1))) (iM (iC 1) (iM (iV 1) (iV 1))))))
    (iM (iM (iV 1) (iV 1))
      (iA
        (iS
          (iM (iM (iM (iV 0) (iV 0)) (iV 0)) (iV 0))
          (iM (iM (iM (iM (iC 5) (iV 0)) (iV 0)) (iV 1)) (iV 1)))
        (iM (iM (iM (iM (iC 5) (iV 1)) (iV 1)) (iV 1)) (iV 1))))
    (by decide)
  exact h

theorem hd0_no_polyDodeca_root (x : RatV3) : ¬ qEq (polyDodecaDS x) qZero := by
  intro h
  have hEq := hd0_polyDodeca_eq x
  have hEd : qEq (qAdd (qSub (qMul (qMul (qSub x qTwo) (qSub x qTwo))
        (qMul (qSub x qTwo) (qSub x qTwo)))
      (qMul (qOfInt 5) (qMul (qSub x qTwo) (qSub x qTwo)))) (qOfInt 5)) qZero :=
    qEq_trans (qEq_symm hEq) h
  have hnum : (qAdd (qSub (qMul (qMul (qSub x qTwo) (qSub x qTwo))
        (qMul (qSub x qTwo) (qSub x qTwo)))
      (qMul (qOfInt 5) (qMul (qSub x qTwo) (qSub x qTwo)))) (qOfInt 5)).num = 0 :=
    (qEq_zero_iff _).mp hEd
  rw [hd0_dodeca_num (qSub x qTwo)] at hnum
  have hb : ((qSub x qTwo).den : Int) ≠ 0 := by
    intro hz
    have hpos : 0 < (qSub x qTwo).den := (qSub x qTwo).den_pos
    omega
  have hbb : ((qSub x qTwo).den : Int) * ((qSub x qTwo).den : Int) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h1
    · exact hb h1
    · exact hb h1
  rcases Int.mul_eq_zero.mp hnum with h1 | hpoly
  · exact hbb h1
  · exact hd0_no_eisenstein5 ((qSub x qTwo).num.natAbs + ((qSub x qTwo).den : Int).natAbs)
      (qSub x qTwo).num ((qSub x qTwo).den : Int) (Nat.le_refl _) hb hpoly

theorem T_HD_0_2_defect_field : T_HD_0_2_defect_field_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro x
    exact hd0_no_polyCube_root x
  · intro x
    exact hd0_no_polyIcosa_root x
  · intro x
    exact hd0_no_polyDodeca_root x
  · refine ⟨?_, ?_⟩ <;> decide

theorem T_HD_0_1_fractional_charges_unique : T_HD_0_1_fractional_charges_unique_stmt := by
  unfold T_HD_0_1_fractional_charges_unique_stmt QuarkChargeBridge
  intro _hbridge qu qd _hsplit hdiff hanom
  have hnu : qEq (LP1.legQ .nuBarR) qZero := by decide
  have hlb : qEq (LP1.legQ .lBarR) (qNeg qOne) := by decide
  have hpair : qEq (qAdd (LP1.legQ .nuBarR) (LP1.legQ .lBarR)) (qNeg qOne) :=
    qEq_trans (qEq_congr_add hnu hlb) (by decide)
  have hn3 : qEq qThree (qOfInt (nColors : Int)) := by decide
  have hanom3 : qEq (qAdd (qMul qThree (qAdd qu qd))
      (qAdd (LP1.legQ .nuBarR) (LP1.legQ .lBarR))) qZero :=
    qEq_trans (qEq_congr_add (qEq_congr_mul hn3 (qEq_refl (qAdd qu qd)))
      (qEq_refl _)) hanom
  have hA1 : qEq (qAdd (qMul qThree (qAdd qu qd)) (qNeg qOne)) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) (qEq_symm hpair)) hanom3
  have hAdd : qEq (qAdd (qAdd (qMul qThree (qAdd qu qd)) (qNeg qOne)) qOne)
      (qAdd qZero qOne) := qEq_congr_add_left hA1 qOne
  have hleft : qEq (qAdd (qAdd (qMul qThree (qAdd qu qd)) (qNeg qOne)) qOne)
      (qMul qThree (qAdd qu qd)) :=
    RingKit.qRing_eq (fun i => if i = 0 then (qMul qThree (qAdd qu qd)) else qOne)
      (hd0rA (hd0rS (hd0rV 0) (hd0rC 1)) (hd0rC 1)) (hd0rV 0) rfl
  have hright : qEq (qAdd qZero qOne) qOne := by decide
  have h3 : qEq (qMul qThree (qAdd qu qd)) qOne :=
    qEq_trans (qEq_symm hleft) (qEq_trans hAdd hright)
  have hinv3 : qEq (qInv qThree (by decide)) qThird := by decide
  have hmul3 : qEq (qMul (qInv qThree (by decide)) qThree) qOne :=
    qEq_trans (qMul_comm (qInv qThree (by decide)) qThree) (qMul_inv qThree (by decide))
  have hmulleft : qEq (qMul (qInv qThree (by decide)) (qMul qThree (qAdd qu qd)))
      (qAdd qu qd) :=
    qEq_trans (qEq_symm (qMul_assoc (qInv qThree (by decide)) qThree (qAdd qu qd)))
      (qEq_trans (qEq_congr_mul hmul3 (qEq_refl (qAdd qu qd)))
        (hd0_qOne_mul (qAdd qu qd)))
  have hmulright : qEq (qMul (qInv qThree (by decide)) qOne) qThird :=
    qEq_trans (qMul_one (qInv qThree (by decide))) hinv3
  have hS : qEq (qAdd qu qd) qThird :=
    qEq_trans (qEq_symm hmulleft)
      (qEq_trans (qEq_congr_mul (qEq_refl (qInv qThree (by decide))) h3) hmulright)
  have hq2 : qEq (qOfInt (2 : Int)) qTwo := by decide
  have hring2qu : qEq (qAdd (qAdd qu qd) (qSub qu qd)) (qMul (qOfInt (2 : Int)) qu) :=
    RingKit.qRing_eq (fun i => if i = 0 then qu else qd)
      (hd0rA (hd0rA (hd0rV 0) (hd0rV 1)) (hd0rS (hd0rV 0) (hd0rV 1)))
      (hd0rM (hd0rC 2) (hd0rV 0)) rfl
  have h2qu : qEq (qMul qTwo qu) (qAdd (qAdd qu qd) (qSub qu qd)) :=
    qEq_trans (qEq_symm (qEq_congr_mul hq2 (qEq_refl qu))) (qEq_symm hring2qu)
  have h2qu_val : qEq (qMul qTwo qu) (qAdd qThird qOne) :=
    qEq_trans h2qu (qEq_congr_add hS hdiff)
  have hinv2 : qEq (qMul (qInv qTwo (by decide)) qTwo) qOne :=
    qEq_trans (qMul_comm (qInv qTwo (by decide)) qTwo) (qMul_inv qTwo (by decide))
  have hleft2 : qEq (qMul (qInv qTwo (by decide)) (qMul qTwo qu)) qu :=
    qEq_trans (qEq_symm (qMul_assoc (qInv qTwo (by decide)) qTwo qu))
      (qEq_trans (qEq_congr_mul hinv2 (qEq_refl qu)) (hd0_qOne_mul qu))
  have hright2 : qEq (qMul (qInv qTwo (by decide)) (qAdd qThird qOne)) qUpCharge := by
    decide
  have hqu : qEq qu qUpCharge :=
    qEq_trans (qEq_symm hleft2)
      (qEq_trans (qEq_congr_mul (qEq_refl (qInv qTwo (by decide))) h2qu_val) hright2)
  have hring2qd : qEq (qSub (qAdd qu qd) (qSub qu qd)) (qMul (qOfInt (2 : Int)) qd) :=
    RingKit.qRing_eq (fun i => if i = 0 then qu else qd)
      (hd0rS (hd0rA (hd0rV 0) (hd0rV 1)) (hd0rS (hd0rV 0) (hd0rV 1)))
      (hd0rM (hd0rC 2) (hd0rV 1)) rfl
  have h2qd : qEq (qMul qTwo qd) (qSub (qAdd qu qd) (qSub qu qd)) :=
    qEq_trans (qEq_symm (qEq_congr_mul hq2 (qEq_refl qd))) (qEq_symm hring2qd)
  have h2qd_val : qEq (qMul qTwo qd) (qSub qThird qOne) :=
    qEq_trans h2qd (qEq_congr_sub hS hdiff)
  have hleft2d : qEq (qMul (qInv qTwo (by decide)) (qMul qTwo qd)) qd :=
    qEq_trans (qEq_symm (qMul_assoc (qInv qTwo (by decide)) qTwo qd))
      (qEq_trans (qEq_congr_mul hinv2 (qEq_refl qd)) (hd0_qOne_mul qd))
  have hright2d : qEq (qMul (qInv qTwo (by decide)) (qSub qThird qOne)) qDownCharge := by
    decide
  have hqd : qEq qd qDownCharge :=
    qEq_trans (qEq_symm hleft2d)
      (qEq_trans (qEq_congr_mul (qEq_refl (qInv qTwo (by decide))) h2qd_val) hright2d)
  have hYu : qEq (qSub qu (qLegT3 .uL)) QB1.qSixth :=
    qEq_trans (qEq_congr_sub hqu (qEq_refl (qLegT3 .uL))) (by decide)
  have hYd : qEq (qSub qd (qLegT3 .dL)) QB1.qSixth :=
    qEq_trans (qEq_congr_sub hqd (qEq_refl (qLegT3 .dL))) (by decide)
  exact ⟨hqu, hqd, hYu, hYd⟩

theorem T_HD_0_4_pole_reads : T_HD_0_4_pole_reads_stmt := by
  unfold T_HD_0_4_pole_reads_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EIntTetra platE QB1.E_int
    decide
  · unfold EIntTetra platE
    decide
  · unfold poleN EIntTetra platE chargeWeight
    decide
  · unfold poleP EIntTetra platE chargeWeight
    decide
  · unfold poleN EIntTetra platE chargeWeight
    decide
  · unfold poleP EIntTetra platE chargeWeight
    decide
  · unfold poleN poleP EIntTetra platE chargeWeight
    decide

end HD0
end Qubiticks
