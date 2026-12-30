import Qubiticks.Era2.Strata5_Atomic.AT4_NuclearShellTower_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.4 - Ihara tower, nuclear shell gaps and
liquid-drop skeleton: PROOFS.

Everything is proved over exact natural numbers and rational shares; the
polynomial identities go through the reflective normaliser of RingKit.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace AT4

open Qubiticks
open Qubiticks.RingKit

/-! ## 1. Sealed tower partial sum and Ihara radius -/

/-- The elementary bound `4(n+4) <= 2^(n+4)`. -/
private theorem four_mul_le_two_pow (n : Nat) : 4 * (n + 4) ≤ 2 ^ (n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 4 ≤ 2 ^ (n + 4) := by omega
    have hsucc : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.pow_succ']
    rw [hsucc]
    omega

/-- `16 <= 2^(n+4)`. -/
private theorem sixteen_le_two_pow (n : Nat) : 16 ≤ 2 ^ (n + 4) := by
  have h := four_mul_le_two_pow n
  omega

/-- The step of the tower sum. -/
private theorem Stower_succ (n : Nat) :
    Stower (n + 5) = Stower (n + 4) + (2 ^ (n + 6) - 16) := rfl

/-- Subtraction-free form of the tower sum: `S(N) + 16 N = 2^(N+2) + 16`. -/
private theorem Stower_sum_form (n : Nat) :
    Stower (n + 4) + 16 * (n + 4) = 2 ^ (n + 6) + 16 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec : Stower (n + 5) + 16 = Stower (n + 4) + 2 ^ (n + 6) := by
      have hle : 16 ≤ 2 ^ (n + 6) := sixteen_le_two_pow (n + 2)
      rw [Stower_succ n, Nat.add_assoc, Nat.sub_add_cancel hle]
    have h16 : 16 * (n + 5) = 16 + 16 * (n + 4) := by omega
    have hpow : 2 ^ (n + 7) = 2 ^ (n + 6) + 2 ^ (n + 6) := by
      rw [show n + 7 = (n + 6) + 1 by omega, Nat.pow_succ']
      omega
    change Stower (n + 5) + 16 * (n + 5) = 2 ^ (n + 7) + 16
    omega

/-- The closed form of the tower sum in the shifted variable `n + 4`. -/
private theorem Stower_closed_shift (n : Nat) :
    Stower (n + 4) = 4 * (2 ^ (n + 4) - 4 * (n + 4) + 4) := by
  have hS : Stower (n + 4) = (2 ^ (n + 6) + 16) - 16 * (n + 4) :=
    Nat.eq_sub_of_add_eq (Stower_sum_form n)
  have hpow2 : (2 : Nat) ^ 2 = 4 := rfl
  have h4 : 2 ^ (n + 6) = 4 * 2 ^ (n + 4) := by
    rw [show n + 6 = (n + 4) + 2 by omega, Nat.pow_add]
    show 2 ^ (n + 4) * 2 ^ 2 = 4 * 2 ^ (n + 4)
    rw [hpow2, Nat.mul_comm]
  have h16 : 16 * (n + 4) = 4 * (4 * (n + 4)) := by
    rw [show (16 : Nat) = 4 * 4 by decide, Nat.mul_assoc]
  have hmuladd : 4 * 2 ^ (n + 4) + 16 = 4 * (2 ^ (n + 4) + 4) := by
    rw [Nat.mul_add]
  have hsub : (2 ^ (n + 4) + 4) - 4 * (n + 4) =
      (2 ^ (n + 4) - 4 * (n + 4)) + 4 :=
    Nat.sub_add_comm (four_mul_le_two_pow n)
  rw [hS, h4, h16, hmuladd, ← Nat.mul_sub_left_distrib, hsub]

/-- The closed form of the tower sum for every `N >= 4`. -/
private theorem Stower_closed (N : Nat) (hN : 4 ≤ N) :
    Stower N = 4 * (2 ^ N - 4 * N + 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact Stower_closed_shift k

/-- Strict growth of the elementary bound: `4(k+5) < 2^(k+5)`. -/
private theorem four_mul_lt_two_pow_shift (k : Nat) :
    4 * (k + 5) < 2 ^ (k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h4 : 4 < 2 ^ (k + 5) := by omega
    have hsucc : 2 ^ (k + 1 + 5) = 2 * 2 ^ (k + 5) := by
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, Nat.pow_succ']
    rw [hsucc]
    omega

/-- The tower strictly exceeds its value at `N = 4` after `N = 4`. -/
private theorem Stower_gt (N : Nat) (hN : 4 < N) : 16 < Stower N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ N by omega)
  have hcl : Stower (k + 5) = 4 * (2 ^ (k + 5) - 4 * (k + 5) + 4) :=
    Stower_closed (k + 5) (by omega)
  have hlt : 4 * (k + 5) < 2 ^ (k + 5) := four_mul_lt_two_pow_shift k
  have hpos : 0 < 2 ^ (k + 5) - 4 * (k + 5) := Nat.sub_pos_iff_lt.mpr hlt
  have hmuladd : 4 * (2 ^ (k + 5) - 4 * (k + 5) + 4) =
      4 * (2 ^ (k + 5) - 4 * (k + 5)) + 16 := by
    have h44 : (4 : Nat) * 4 = 16 := by decide
    rw [Nat.mul_add, h44]
  rw [hcl, hmuladd]
  omega

/-- The polynomial factorisation of the Ihara radius over the rational shares. -/
private theorem ihara_factor (u d : RatV3) :
    qEq (qAdd (qSub qOne (qMul d u)) (qMul (qSub d qOne) (qMul u u)))
        (qMul (qSub qOne u) (qSub qOne (qMul (qSub d qOne) u))) :=
  qRing_eq (fun i => match i with | 0 => u | 1 => d | _ => qZero)
    (RExpr.add
      (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
      (RExpr.mul (RExpr.sub (RExpr.var 1) (RExpr.const 1))
        (RExpr.mul (RExpr.var 0) (RExpr.var 0))))
    (RExpr.mul
      (RExpr.sub (RExpr.const 1) (RExpr.var 0))
      (RExpr.sub (RExpr.const 1)
        (RExpr.mul (RExpr.sub (RExpr.var 1) (RExpr.const 1)) (RExpr.var 0))))
    rfl

/-- The cross-multiplied radius condition `(d-1)/2 = 1 <-> d = 3`. -/
private theorem ihara_radius (d : RatV3) :
    (qEq (qMul (qSub d qOne) qHalf) qOne ↔ qEq d qThree) := by
  unfold qEq qMul qSub qAdd qNeg qOne qHalf qThree
  simp only [Int.natCast_mul, Int.natCast_one, Nat.ToInt.natCast_ofNat, Int.mul_one, Int.one_mul]
  constructor <;> intro h <;> omega

/-- AT.4 theorem: the Ihara tower and radius. -/
theorem AT4_ihara_tower : AT4_ihara_tower_stmt :=
  ⟨by decide, Stower_closed, Stower_gt, ihara_factor, ihara_radius⟩

/-! ## 2. Shell capacities, magic closures and the neutrino angle -/

/-- AT.4 theorem: the shell capacities and magic closures. -/
theorem AT4_shell_magic : AT4_shell_magic_stmt := by
  unfold AT4_shell_magic_stmt
  decide

/-- AT.4 theorem: the neutrino angle. -/
theorem AT4_neutrino_angle : AT4_neutrino_angle_stmt := by
  unfold AT4_neutrino_angle_stmt
  decide

/-! ## 3. Liquid-drop ratios, proton fraction and axial generator -/

/-- The Coulomb coefficient ratio `a_c/a_s = 6 eps_EM`, cross-multiplied. -/
private theorem liquid_ac_ratio (eps : RatV3) :
    qEq (aC eps) (qMul aS (qMul q6 eps)) :=
  qMul_comm (qMul q6 eps) aS

/-- The fissile line `2 a_s / a_c = 1/(3 eps_EM)`, cross-multiplied. -/
private theorem liquid_fissile (eps : RatV3) :
    qEq (qMul (qMul qTwo aS) (qMul qThree eps)) (aC eps) :=
  qRing_eq (fun i => match i with | 0 => eps | 1 => aS | _ => qZero)
    (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
      (RExpr.mul (RExpr.const 3) (RExpr.var 0)))
    (RExpr.mul (RExpr.mul (RExpr.const 6) (RExpr.var 0)) (RExpr.var 1))
    rfl

/-- AT.4 theorem: the liquid-drop ratios and the Coulomb radius prefactor. -/
theorem AT4_liquid_drop : AT4_liquid_drop_stmt :=
  ⟨by decide, liquid_ac_ratio, liquid_fissile, by decide, by decide, by decide, by decide⟩

/-- The proton-fraction identity in cross-multiplied form. -/
private theorem proton_fraction (N Z : RatV3) (h : (qAdd N Z).num ≠ 0) :
    qEq
      (qMul
        (qMul
          (qMul (qAdd N Z) (qAdd N Z))
          (qSub qOne (qMul qFour (qMul (fu N Z h) (qSub qOne (fu N Z h))))))
        (qOfInt 9))
      (qMul (qSub N Z) (qSub N Z)) := by
  let S : RatV3 := qAdd N Z
  let A : RatV3 := fuNum N Z
  let B : RatV3 := fuDen N Z
  have hBne : B.num ≠ 0 := Int.mul_ne_zero (by decide : (3 : Int) ≠ 0) h
  let inv : RatV3 := qInv B hBne
  have hB : qEq (qMul B inv) qOne := qMul_inv B hBne
  have hB' : qEq (qMul (qMul qThree S) inv) qOne := hB
  let W : RatV3 := qMul (qMul qThree S) (qSub qOne (qMul qTwo (qMul A inv)))
  -- W = (3S) (1 - 2 A inv) equals 3S - 2A = N - Z once (3S) inv = 1.
  have h1 : qEq W (qSub (qMul (qMul qThree S) qOne)
      (qMul (qMul qTwo A) (qMul (qMul qThree S) inv))) :=
    qRing_eq (fun i => match i with | 0 => S | 1 => A | _ => inv)
      (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0))
        (RExpr.sub (RExpr.const 1)
          (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))))
      (RExpr.sub
        (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.const 1))
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
          (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.var 2))))
      rfl
  have h2a : qEq (qSub (qMul (qMul qThree S) qOne)
      (qMul (qMul qTwo A) (qMul (qMul qThree S) inv)))
      (qSub (qMul qThree S) (qMul qTwo A)) :=
    qEq_congr_sub (qMul_one (qMul qThree S))
      (qEq_trans (qEq_congr_mul (qEq_refl (qMul qTwo A)) hB')
        (qMul_one (qMul qTwo A)))
  have h2b : qEq (qSub (qMul qThree S) (qMul qTwo A)) (qSub N Z) :=
    qRing_eq (fun i => match i with | 0 => N | 1 => Z | _ => qZero)
      (RExpr.sub
        (RExpr.mul (RExpr.const 3) (RExpr.add (RExpr.var 0) (RExpr.var 1)))
        (RExpr.mul (RExpr.const 2)
          (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 0))))
      (RExpr.sub (RExpr.var 0) (RExpr.var 1))
      rfl
  have hD : qEq W (qSub N Z) := qEq_trans h1 (qEq_trans h2a h2b)
  -- The square of W equals `9 S^2 (1 - 4 f (1 - f))` with `f = A inv`.
  have hGW : qEq
      (qMul (qMul (qMul S S)
        (qSub qOne (qMul qFour (qMul (qMul A inv) (qSub qOne (qMul A inv))))))
        (qOfInt 9))
      (qMul W W) :=
    qRing_eq (fun i => match i with | 0 => S | 1 => A | _ => inv)
      (RExpr.mul
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.sub (RExpr.const 1)
            (RExpr.mul (RExpr.const 4)
              (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 2))
                (RExpr.sub (RExpr.const 1)
                  (RExpr.mul (RExpr.var 1) (RExpr.var 2)))))))
        (RExpr.const 9))
      (RExpr.mul
        (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0))
          (RExpr.sub (RExpr.const 1)
            (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))))
        (RExpr.mul (RExpr.mul (RExpr.const 3) (RExpr.var 0))
          (RExpr.sub (RExpr.const 1)
            (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 2))))))
      rfl
  have hWD : qEq (qMul W W) (qMul (qSub N Z) (qSub N Z)) :=
    qEq_congr_mul hD hD
  exact qEq_trans hGW hWD

/-- AT.4 theorem: the proton-fraction identity. -/
theorem AT4_proton_fraction : AT4_proton_fraction_stmt :=
  fun N Z h => proton_fraction N Z h

/-- The trace of the axial generator is zero. -/
private theorem hAx_trace_zero (b : RatV3) : qEq (tr3 (hAx b)) qZero := by
  let U : RatV3 := qMul qHalf b
  have hQ : qEq (qAdd (qMul qHalf b) (qMul qHalf b)) b := by
    have h1 : qEq (qAdd (qMul qHalf b) (qMul qHalf b)) (qMul (qAdd qHalf qHalf) b) :=
      qRing_eq (fun i => match i with | 0 => b | _ => qHalf)
        (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
        (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 1)) (RExpr.var 0))
        rfl
    have h2 : qEq (qAdd qHalf qHalf) qOne := by decide
    have h3 : qEq (qMul (qAdd qHalf qHalf) b) b :=
      qEq_trans (qEq_congr_mul h2 (qEq_refl b))
        (qEq_trans (qMul_comm qOne b) (qMul_one b))
    exact qEq_trans h1 h3
  have hneg : qEq (qAdd (qNeg U) (qNeg U)) (qNeg (qAdd U U)) :=
    qRing_eq (fun _ => U)
      (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 0)))
      (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 0)))
      rfl
  have hnegU : qEq (qAdd (qNeg U) (qNeg U)) (qNeg b) :=
    qEq_trans hneg (qEq_congr_neg hQ)
  have hzero : qEq (qAdd (qNeg b) b) qZero :=
    qEq_trans (qAdd_comm (qNeg b) b) (qAdd_neg b)
  exact qEq_trans (qEq_congr_add_left hnegU b) hzero

/-- The trace of the square of the axial generator is `(3/2) b^2`. -/
private theorem hAx_trace_sq (b : RatV3) :
    qEq (tr3 (mul3 (hAx b) (hAx b))) (qMul (qMul qThree qHalf) (qMul b b)) := by
  let U : RatV3 := qMul qHalf b
  let X : RatV3 := qMul b b
  let z : RExpr := RExpr.mul (RExpr.const 0) (RExpr.const 0)
  let u2 : RExpr := RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 0))
  let b2 : RExpr := RExpr.mul (RExpr.var 1) (RExpr.var 1)
  let m0 : RExpr := RExpr.add (RExpr.add u2 z) z
  let m1 : RExpr := RExpr.add (RExpr.add z u2) z
  let m2 : RExpr := RExpr.add (RExpr.add z z) b2
  have hsq : qEq (tr3 (mul3 (hAx b) (hAx b)))
      (qAdd (qAdd (qMul U U) (qMul U U)) (qMul b b)) :=
    qRing_eq (fun i => match i with | 0 => U | _ => b)
      (RExpr.add (RExpr.add m0 m1) m2)
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
        (RExpr.mul (RExpr.var 0) (RExpr.var 0))) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      rfl
  have hUU : qEq (qMul U U) (qMul qQuarter X) := by
    have h1 : qEq (qMul U U) (qMul (qMul qHalf qHalf) X) :=
      qRing_eq (fun i => match i with | 0 => b | _ => qHalf)
        (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
        (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 1))
          (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
        rfl
    have h2 : qEq (qMul qHalf qHalf) qQuarter := by decide
    exact qEq_trans h1 (qEq_congr_mul h2 (qEq_refl X))
  have hSUM : qEq (qAdd (qMul U U) (qMul U U)) (qMul qHalf X) := by
    have h1 : qEq (qAdd (qMul U U) (qMul U U))
        (qAdd (qMul qQuarter X) (qMul qQuarter X)) := qEq_congr_add hUU hUU
    have h2 : qEq (qAdd (qMul qQuarter X) (qMul qQuarter X))
        (qMul (qAdd qQuarter qQuarter) X) :=
      qRing_eq (fun i => match i with | 0 => X | _ => qQuarter)
        (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
        (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 1)) (RExpr.var 0))
        rfl
    have h3 : qEq (qAdd qQuarter qQuarter) qHalf := by decide
    have h4 : qEq (qMul (qAdd qQuarter qQuarter) X) (qMul qHalf X) :=
      qEq_congr_mul h3 (qEq_refl X)
    exact qEq_trans (qEq_trans h1 h2) h4
  have hTR : qEq (qAdd (qAdd (qMul U U) (qMul U U)) X) (qMul (qMul qThree qHalf) X) := by
    have h1 : qEq (qAdd (qAdd (qMul U U) (qMul U U)) X) (qAdd (qMul qHalf X) X) :=
      qEq_congr_add_left hSUM X
    have h2 : qEq (qAdd (qMul qHalf X) X) (qMul (qAdd qHalf qOne) X) :=
      qRing_eq (fun i => match i with | 0 => X | _ => qHalf)
        (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 0)) (RExpr.var 0))
        (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.const 1)) (RExpr.var 0))
        rfl
    have h3 : qEq (qAdd qHalf qOne) (qMul qThree qHalf) := by decide
    have h4 : qEq (qMul (qAdd qHalf qOne) X) (qMul (qMul qThree qHalf) X) :=
      qEq_congr_mul h3 (qEq_refl X)
    exact qEq_trans (qEq_trans h1 h2) h4
  exact qEq_trans hsq hTR

/-- AT.4 theorem: the axial generator. -/
theorem AT4_axial_generator : AT4_axial_generator_stmt :=
  ⟨hAx_trace_zero, hAx_trace_sq⟩

end AT4

end Qubiticks

