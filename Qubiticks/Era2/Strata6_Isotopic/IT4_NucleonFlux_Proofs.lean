import Qubiticks.Era2.Strata6_Isotopic.IT4_NucleonFlux_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

/-!
Era 2 • Strata 6 (Isotopic) — IT.4 — Nucleon Flux — PROOFS.

Every T_IT4_* statement of IT4_NucleonFlux_Spec is proved here, exactly and
choice-free.  Closed finite facts (the neutron and proton instances, the Pauli
weights, the beta kernel, the 64 sign assignments, the non-backtracking matrix)
are decided; the parametric polynomial identities are closed by the reflective
normaliser of RingKit (qRing_eq / gRing_eq); the alpha valve is a cross-multiplied
integer computation.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT4

open Qubiticks
open Qubiticks.RingKit

/-! ## Reflection environments and if-lemmas -/

def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a
def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b
def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c
def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else e

def genv1 (a : GaussianRat) : Nat → GaussianRat := fun _ => a
def genv4 (a b c d : GaussianRat) : Nat → GaussianRat :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem it4_if_pos {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem it4_if_neg {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Group 1 — the nucleon matrix -/

theorem Mnuc_00 (N Z : RatV3) : Mnuc N Z 0 0 = N := rfl
theorem Mnuc_01 (N Z : RatV3) : Mnuc N Z 0 1 = Z := rfl
theorem Mnuc_10 (N Z : RatV3) : Mnuc N Z 1 0 = Z := rfl
theorem Mnuc_11 (N Z : RatV3) : Mnuc N Z 1 1 = qOne := rfl

theorem T_IT4_nuc_trace : T_IT4_nuc_trace_stmt := by
  intro N Z
  show qEq (qAdd (Mnuc N Z 0 0) (Mnuc N Z 1 1)) (qAdd N qOne)
  rw [Mnuc_00, Mnuc_11]

theorem T_IT4_nuc_det : T_IT4_nuc_det_stmt := by
  intro N Z
  show qEq (qSub (qMul (Mnuc N Z 0 0) (Mnuc N Z 1 1))
    (qMul (Mnuc N Z 0 1) (Mnuc N Z 1 0))) (qSub N (qMul Z Z))
  rw [Mnuc_00, Mnuc_01, Mnuc_10, Mnuc_11]
  exact qRing_eq (qenv2 N Z)
    (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.const 1))
      (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
    (RExpr.sub (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl

theorem T_IT4_nuc_disc : T_IT4_nuc_disc_stmt := by
  intro N Z
  show qEq (qSub (qMul (qAdd (Mnuc N Z 0 0) (Mnuc N Z 1 1))
      (qAdd (Mnuc N Z 0 0) (Mnuc N Z 1 1)))
    (qMul (qOfInt 4) (qSub (qMul (Mnuc N Z 0 0) (Mnuc N Z 1 1))
      (qMul (Mnuc N Z 0 1) (Mnuc N Z 1 0)))))
    (qAdd (qMul (qSub N qOne) (qSub N qOne)) (qMul (qOfInt 4) (qMul Z Z)))
  rw [Mnuc_00, Mnuc_01, Mnuc_10, Mnuc_11]
  exact qRing_eq (qenv2 N Z)
    (RExpr.sub
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
        (RExpr.add (RExpr.var 0) (RExpr.const 1)))
      (RExpr.mul (RExpr.const 4)
        (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.const 1))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))
    (RExpr.add
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1))
        (RExpr.sub (RExpr.var 0) (RExpr.const 1)))
      (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

theorem T_IT4_neutron : T_IT4_neutron_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem T_IT4_proton : T_IT4_proton_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem T_IT4_pauli : T_IT4_pauli_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-! ## Group 1b — the Gaussian lift and phase invariance -/

theorem GMnuc_00 (N Z : GaussianRat) : GMnuc N Z 0 0 = N := rfl
theorem GMnuc_01 (N Z : GaussianRat) : GMnuc N Z 0 1 = Z := rfl
theorem GMnuc_10 (N Z : GaussianRat) : GMnuc N Z 1 0 = gConj Z := rfl
theorem GMnuc_11 (N Z : GaussianRat) : GMnuc N Z 1 1 = gOne := rfl

theorem T_IT4_gauss_det : T_IT4_gauss_det_stmt := by
  intro N Z
  show gEq (gSub (gMul (GMnuc (gOfRat N) Z 0 0) (GMnuc (gOfRat N) Z 1 1))
    (gMul (GMnuc (gOfRat N) Z 0 1) (GMnuc (gOfRat N) Z 1 0)))
    (gOfRat (qSub N (gModSq Z)))
  rw [GMnuc_00, GMnuc_01, GMnuc_10, GMnuc_11]
  constructor
  · exact qRing_eq (qenv3 N (gRe Z) (gIm Z))
      (RExpr.add
        (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.const 1))
          (RExpr.mul (RExpr.const 0) (RExpr.const 0)))
        (RExpr.neg (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1))
          (RExpr.mul (RExpr.var 2) (RExpr.neg (RExpr.var 2))))))
      (RExpr.sub (RExpr.var 0)
        (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1))
          (RExpr.mul (RExpr.var 2) (RExpr.var 2)))) rfl
  · exact qRing_eq (qenv3 N (gRe Z) (gIm Z))
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 0))
          (RExpr.mul (RExpr.const 0) (RExpr.const 1)))
        (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.neg (RExpr.var 2)))
          (RExpr.mul (RExpr.var 2) (RExpr.var 1)))))
      (RExpr.const 0) rfl

/-- Conjugation is multiplicative on the Gaussian shares (anti-linear in the
second factor): conj(Z u) = conj u * conj Z. -/
theorem gConj_mul (Z u : GaussianRat) :
    gEq (gConj (gMul Z u)) (gMul (gConj u) (gConj Z)) := by
  constructor
  · exact qRing_eq (qenv4 (gRe Z) (gIm Z) (gRe u) (gIm u))
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
      (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 0))
        (RExpr.mul (RExpr.neg (RExpr.var 3)) (RExpr.neg (RExpr.var 1))))
      rfl
  · exact qRing_eq (qenv4 (gRe Z) (gIm Z) (gRe u) (gIm u))
      (RExpr.neg (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3))
        (RExpr.mul (RExpr.var 1) (RExpr.var 2))))
      (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.neg (RExpr.var 1)))
        (RExpr.mul (RExpr.neg (RExpr.var 3)) (RExpr.var 0)))
      rfl

theorem T_IT4_gauss_phase : T_IT4_gauss_phase_stmt := by
  intro Z u hu
  have h1 : gEq (gMul (gMul Z u) (gConj (gMul Z u)))
      (gMul (gMul Z u) (gMul (gConj u) (gConj Z))) :=
    bt3_gMul_congr (bt3_gEq_refl (gMul Z u)) (gConj_mul Z u)
  have h2 : gEq (gMul (gMul Z u) (gMul (gConj u) (gConj Z)))
      (gMul (gMul Z (gConj Z)) (gMul u (gConj u))) :=
    gRing_eq (genv4 Z (gConj Z) u (gConj u))
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2))
        (RExpr.mul (RExpr.var 3) (RExpr.var 1)))
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.var 2) (RExpr.var 3))) rfl
  have h3 : gEq (gMul (gMul Z (gConj Z)) (gMul u (gConj u)))
      (gMul (gMul Z (gConj Z)) gOne) :=
    bt3_gMul_congr (bt3_gEq_refl (gMul Z (gConj Z))) hu
  have h4 : gEq (gMul (gMul Z (gConj Z)) gOne) (gMul Z (gConj Z)) :=
    gRing_eq (genv1 (gMul Z (gConj Z)))
      (RExpr.mul (RExpr.var 0) (RExpr.const 1)) (RExpr.var 0) rfl
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4))

/-! ## Group 1c — the beta kernel -/

theorem T_IT4_beta_orth : T_IT4_beta_orth_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem T_IT4_beta_conj : T_IT4_beta_conj_stmt := by
  unfold T_IT4_beta_conj_stmt
  decide

/-! ## Group 1d — the characteristic polynomial -/

theorem T_IT4_charpoly : T_IT4_charpoly_stmt := by
  intro lam a b c d
  show qEq (qSub (qMul (qSub lam a) (qSub lam d)) (qMul (qNeg b) (qNeg c)))
    (qAdd (qSub (qMul lam lam) (qMul (qAdd a d) lam)) (qSub (qMul a d) (qMul b c)))
  exact qRing_eq (qenv5 lam a b c d)
    (RExpr.sub
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
        (RExpr.sub (RExpr.var 0) (RExpr.var 4)))
      (RExpr.mul (RExpr.neg (RExpr.var 2)) (RExpr.neg (RExpr.var 3))))
    (RExpr.add
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 4)) (RExpr.var 0)))
      (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 4))
        (RExpr.mul (RExpr.var 2) (RExpr.var 3)))) rfl

theorem T_IT4_charpoly_proton : T_IT4_charpoly_proton_stmt := by
  intro lam
  show qEq (qSub (qMul (qSub lam qZero) (qSub lam qOne))
    (qMul (qNeg qOne) (qNeg qOne)))
    (qSub (qSub (qMul lam lam) lam) qOne)
  exact qRing_eq (qenv1 lam)
    (RExpr.sub
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 0))
        (RExpr.sub (RExpr.var 0) (RExpr.const 1)))
      (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.neg (RExpr.const 1))))
    (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 0))
      (RExpr.const 1)) rfl

theorem T_IT4_charpoly_dmbeta : T_IT4_charpoly_dmbeta_stmt := by
  intro lam
  show qEq (qSub (qMul (qSub lam qOne) (qSub lam qZero))
    (qMul (qNeg (qNeg qOne)) (qNeg (qNeg qOne))))
    (qSub (qSub (qMul lam lam) lam) qOne)
  exact qRing_eq (qenv1 lam)
    (RExpr.sub
      (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.const 1))
        (RExpr.sub (RExpr.var 0) (RExpr.const 0)))
      (RExpr.mul (RExpr.neg (RExpr.neg (RExpr.const 1)))
        (RExpr.neg (RExpr.neg (RExpr.const 1)))))
    (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 0))
      (RExpr.const 1)) rfl

/-! ## Group 2 — the 64 sign assignments on K_4 -/

theorem T_IT4_flux_coverage : T_IT4_flux_coverage_stmt := by
  unfold T_IT4_flux_coverage_stmt
  decide

theorem T_IT4_flux_census : T_IT4_flux_census_stmt := by
  unfold T_IT4_flux_census_stmt
  decide

theorem T_IT4_flux_tr2 : T_IT4_flux_tr2_stmt := by
  unfold T_IT4_flux_tr2_stmt
  decide

theorem T_IT4_flux_tr3 : T_IT4_flux_tr3_stmt := by
  unfold T_IT4_flux_tr3_stmt
  decide

theorem T_IT4_nb_rowsum : T_IT4_nb_rowsum_stmt := by
  unfold T_IT4_nb_rowsum_stmt
  decide

/-! ## Group 3 — gluing immunity -/

theorem T_IT4_b1_bridge : T_IT4_b1_bridge_stmt := by
  intro E V c
  simp [b1]
  omega

theorem T_IT4_b1_classes : T_IT4_b1_classes_stmt := by
  refine ⟨?_, ?_⟩
  · intro A
    simp [b1]
    omega
  · intro A
    simp [b1]
    omega

theorem T_IT4_b1_double : T_IT4_b1_double_stmt := by
  intro A
  refine ⟨?_, ?_⟩
  · simp [b1]
    omega
  · rfl

/-! ## Group 3b — the alpha valve -/

theorem T_IT4_alpha_neg : T_IT4_alpha_neg_stmt := by
  intro A hA
  have hAnz : A ≠ 0 := by omega
  have hnum : (pD A).num = (A : Int) - 4 := rfl
  have hden : (pD A).den = 4 * A := by
    simp [pD, ite_eq_right hAnz]
  constructor
  · intro hlt
    rw [qLt, hnum, hden] at hlt
    simp only [qZero, Int.natCast_one, Int.natCast_mul, Int.zero_mul, Int.one_mul,
      Int.mul_one] at hlt
    have hle3 : A ≤ 3 := by omega
    cases A with
    | zero => omega
    | succ A0 =>
      cases A0 with
      | zero => exact Or.inl rfl
      | succ A1 =>
        cases A1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ A2 =>
          cases A2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ A3 => omega
  · intro hA123
    rw [qLt, hnum, hden]
    simp only [qZero, Int.natCast_one, Int.natCast_mul, Int.zero_mul, Int.one_mul,
      Int.mul_one]
    rcases hA123 with h1 | h2 | h3
    · omega
    · omega
    · omega

theorem T_IT4_alpha_zero : T_IT4_alpha_zero_stmt := by
  unfold T_IT4_alpha_zero_stmt
  decide

theorem T_IT4_alpha_pos : T_IT4_alpha_pos_stmt := by
  intro A hA
  have hAnz : A ≠ 0 := by omega
  have hnum : (pD A).num = (A : Int) - 4 := rfl
  have hden : (pD A).den = 4 * A := by
    simp [pD, ite_eq_right hAnz]
  constructor
  · intro hlt
    rw [qLt, hnum, hden] at hlt
    simp only [qZero, Int.natCast_one, Int.natCast_mul, Int.zero_mul, Int.one_mul,
      Int.mul_one] at hlt
    omega
  · intro hge
    rw [qLt, hnum, hden]
    simp only [qZero, Int.natCast_one, Int.natCast_mul, Int.zero_mul, Int.one_mul,
      Int.mul_one]
    have hI : (4 : Int) < (A : Int) := by omega
    have hNat : 4 < A := Int.ofNat_lt.mp hI
    omega

/- The numerator of the alpha valve increment is exactly 16, by a direct
expansion of the cross-multiplied integer arithmetic. -/
theorem it4_num_expand (A : Nat) :
    ((A : Int) + 1 - 4) * (4 * (A : Int)) + (-((A : Int) - 4)) * (4 * ((A : Int) + 1))
      = 16 := by
  have h1 : ((A : Int) + 1 - 4) = ((A : Int) - 3) := by omega
  have h2 : (-((A : Int) - 4)) = (4 - (A : Int)) := by omega
  have h3 : (4 * ((A : Int) + 1)) = (4 * (A : Int) + 4) := by
    rw [Int.mul_add, Int.mul_one]
  rw [h1, h2, h3]
  simp only [Int.sub_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, Int.mul_one,
    Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hc4 : (A : Int) * 4 = 4 * (A : Int) := by rw [Int.mul_comm]
  have hc12 : (A : Int) * (3 * 4) = 12 * (A : Int) := by
    rw [show (3 : Int) * 4 = 12 by rfl, Int.mul_comm]
  have hc16 : (A : Int) * (4 * 4) = 16 * (A : Int) := by
    rw [show (4 : Int) * 4 = 16 by rfl, Int.mul_comm]
  rw [hc4, hc12, hc16]
  omega

theorem it4_pD_step_num (A : Nat) (hA : 1 ≤ A) :
    (qSub (pD (A + 1)) (pD A)).num = 16 := by
  have hAnz : A ≠ 0 := by omega
  have hA1nz : A + 1 ≠ 0 := by omega
  simp only [pD, qSub, qAdd, qNeg, ite_eq_right hAnz, ite_eq_right hA1nz,
    Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  exact it4_num_expand A

theorem T_IT4_alpha_step : T_IT4_alpha_step_stmt := by
  intro A hA
  have hAnz : A ≠ 0 := by omega
  have hA1nz : A + 1 ≠ 0 := by omega
  have hden_r : (A * (A + 1) - 1) + 1 = A * (A + 1) := by
    have hprod : 0 < A * (A + 1) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hAnz) (Nat.pos_of_ne_zero hA1nz)
    omega
  rw [qEq]
  rw [it4_pD_step_num A hA]
  simp only [recip, pD, qSub, qAdd, qNeg, ite_eq_right hAnz, ite_eq_right hA1nz]
  rw [hden_r]
  have hprod1 : (4 * (A + 1)) * (4 * A) = 16 * (A * (A + 1)) := by
    calc (4 * (A + 1)) * (4 * A)
        = 4 * ((A + 1) * (4 * A)) := by rw [Nat.mul_assoc]
      _ = 4 * (4 * ((A + 1) * A)) := by
        exact congrArg (fun x : Nat => 4 * x) (Nat.mul_left_comm (A + 1) 4 A)
      _ = 4 * (4 * (A * (A + 1))) := by
        exact congrArg (fun x : Nat => 4 * (4 * x)) (Nat.mul_comm (A + 1) A)
      _ = (4 * 4) * (A * (A + 1)) := by rw [← Nat.mul_assoc]
      _ = 16 * (A * (A + 1)) := rfl
  rw [hprod1]
  simp only [Int.natCast_mul, Int.one_mul, Int.mul_one]
  have h16 : ((16 : Nat) : Int) = 16 := by decide
  rw [h16]

theorem T_IT4_alpha_step_pos : T_IT4_alpha_step_pos_stmt := by
  intro A hA
  rw [qLt]
  rw [it4_pD_step_num A hA]
  simp [qZero, Int.natCast_one, Int.zero_mul, Int.one_mul, Int.mul_one]

/-! ## The three packages and the capstone -/

theorem IT4_nucleon_matrix : IT4_nucleon_matrix_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact T_IT4_nuc_trace
  · exact T_IT4_nuc_det
  · exact T_IT4_nuc_disc
  · exact T_IT4_neutron
  · exact T_IT4_proton
  · exact T_IT4_pauli
  · exact T_IT4_gauss_det
  · exact T_IT4_gauss_phase
  · exact T_IT4_beta_orth
  · exact T_IT4_beta_conj
  · exact T_IT4_charpoly
  · exact T_IT4_charpoly_proton
  · exact T_IT4_charpoly_dmbeta

theorem IT4_flux_classes : IT4_flux_classes_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact T_IT4_flux_coverage
  · exact T_IT4_flux_census
  · exact T_IT4_flux_tr2
  · exact T_IT4_flux_tr3
  · exact T_IT4_nb_rowsum

theorem IT4_gluing_alpha : IT4_gluing_alpha_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact T_IT4_b1_bridge
  · exact T_IT4_b1_classes
  · exact T_IT4_b1_double
  · exact T_IT4_alpha_neg
  · exact T_IT4_alpha_zero
  · exact T_IT4_alpha_pos
  · exact T_IT4_alpha_step
  · exact T_IT4_alpha_step_pos

theorem IT4_NucleonFlux : IT4_NucleonFlux_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · exact IT4_nucleon_matrix
  · exact IT4_flux_classes
  · exact IT4_gluing_alpha

end IT4

end Qubiticks
