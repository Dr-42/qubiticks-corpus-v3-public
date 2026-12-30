import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec
import Qubiticks.Core.RingKit

/-!
Era 0 • Strata 1 (Qubitic) — QB.7 — PROOFS.

The two-boost, silver-ring, ladder and tower identities are closed exact
integer, rational or natural-number identities; each finite conjunction closes
by one closed `decide` over the opened definitions.  The universal CPT sum rule
is a polynomial consequence of its vanishing-sum hypothesis, proved
division-free through the RingKit reflection `qRing_eq` and the `qEq`
congruence lemmas.  The two tower identities are proved for all natural numbers
by structural induction on the shell index, with explicit natural-number
arithmetic only.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB7

open Qubiticks
open Qubiticks.RingKit

/-! ## A. the closed rapidity and Wigner triangles -/

/-- The rapidity-doubling, silver-ratio and Wigner-triangle block. -/
theorem QB7_rapidity_doubling_and_wigner_triangles :
    QB7_rapidity_doubling_and_wigner_triangles_stmt := by
  unfold QB7_rapidity_doubling_and_wigner_triangles_stmt
  unfold betaJsq betaBsq sin2ThetaJ cos2ThetaJ cosThetaB sinThetaB muBeltrami
  unfold s2MulA s2MulB s2Norm
  decide

/-! ## B. the universal CPT sum rule -/

/-- A three-variable reflection environment. -/
def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-- The universal CPT Pythagorean generation sum rule: a vanishing three-term
share sum makes the first share the sum of the two negated others. -/
theorem qb7_cpt_sum (c0 c1 c2 : RatV3)
    (h : qEq (qAdd (qAdd c0 c1) c2) qZero) :
    qEq c0 (qAdd (qNeg c1) (qNeg c2)) := by
  have hA : qEq (qAdd (qAdd c0 c1) c2) (qAdd c0 (qAdd c1 c2)) :=
    qRing_eq (qenv3 c0 c1 c2)
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
      (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2))) rfl
  have hB : qEq (qAdd c0 (qAdd c1 c2)) qZero := qEq_trans (qEq_symm hA) h
  have hC : qEq
      (qAdd (qAdd c0 (qAdd c1 c2)) (qAdd (qNeg c1) (qNeg c2)))
      (qAdd qZero (qAdd (qNeg c1) (qNeg c2))) :=
    qEq_congr_add hB (qEq_refl (qAdd (qNeg c1) (qNeg c2)))
  have hD : qEq
      (qAdd (qAdd c0 (qAdd c1 c2)) (qAdd (qNeg c1) (qNeg c2))) c0 :=
    qRing_eq (qenv3 c0 c1 c2)
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
        (RExpr.add (RExpr.neg (RExpr.var 1)) (RExpr.neg (RExpr.var 2))))
      (RExpr.var 0) rfl
  have hE : qEq (qAdd qZero (qAdd (qNeg c1) (qNeg c2)))
                (qAdd (qNeg c1) (qNeg c2)) :=
    qZero_add (qAdd (qNeg c1) (qNeg c2))
  exact qEq_trans (qEq_symm hD) (qEq_trans hC hE)

/-- The step-four ladder, the CKM tilt, the CP triangle and the universal CPT
sum rule. -/
theorem QB7_ew_step4_ladder_ckm_and_cpt_sum :
    QB7_ew_step4_ladder_ckm_and_cpt_sum_stmt := by
  unfold QB7_ew_step4_ladder_ckm_and_cpt_sum_stmt
  refine ⟨?_, ?_⟩
  · unfold g2Ladder yt0Sq ckmTilt cos2Delta sin2Delta tan2Delta cosThetaB
    decide
  · intro c0 c1 c2
    unfold cptSum
    exact qb7_cpt_sum c0 c1 c2

/-! ## C. the four-dimensional spacetime nuclear magic tower -/

/-- A natural product of three consecutive integers starting at `n + 1` is
divisible by three. -/
theorem qb7_three_dvd_shell (n : Nat) : 3 ∣ (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => exact ⟨2, by decide⟩
  | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + (n + 2) * (n + 3), ?_⟩
      -- the shell step: P(n) + 3(n+2)(n+3) = P(n+1)
      have hstep : (n + 1) * (n + 2) * (n + 3) + 3 * ((n + 2) * (n + 3))
          = (n + 2) * (n + 3) * (n + 4) := by
        calc
          (n + 1) * (n + 2) * (n + 3) + 3 * ((n + 2) * (n + 3))
              = (n + 2) * (n + 3) * (n + 1) + (n + 2) * (n + 3) * 3 := by ac_rfl
          _ = (n + 2) * (n + 3) * ((n + 1) + 3) := by rw [← Nat.mul_add]
          _ = (n + 2) * (n + 3) * (n + 4) := rfl
      rw [← hstep, hk]
      exact (Nat.mul_add 3 k ((n + 2) * (n + 3))).symm

/-- The cleared three-dimensional cumulative sum: three times the recursive
cumulative sum is the four-dimensional shell product. -/
theorem qb7_sum3D_closed (n : Nat) :
    3 * sum3D n = (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
      show 3 * (sum3D n + d3 (n + 1)) =
        (n + 1 + 1) * (n + 1 + 2) * (n + 1 + 3)
      rw [Nat.mul_add 3 (sum3D n) (d3 (n + 1)), ih]
      unfold d3
      have hstep : (n + 1) * (n + 2) * (n + 3) + 3 * ((n + 2) * (n + 3))
          = (n + 2) * (n + 3) * (n + 4) := by
        calc
          (n + 1) * (n + 2) * (n + 3) + 3 * ((n + 2) * (n + 3))
              = (n + 2) * (n + 3) * (n + 1) + (n + 2) * (n + 3) * 3 := by ac_rfl
          _ = (n + 2) * (n + 3) * ((n + 1) + 3) := by rw [← Nat.mul_add]
          _ = (n + 2) * (n + 3) * (n + 4) := rfl
      exact hstep

/-- Three times the four-dimensional shell is its cleared triple product. -/
theorem qb7_three_mul_shell (n : Nat) :
    3 * shell4D n = (n + 1) * (n + 2) * (n + 3) := by
  obtain ⟨k, hk⟩ := qb7_three_dvd_shell n
  unfold shell4D
  rw [hk]
  rw [Nat.mul_div_right k (by decide : 0 < 3)]

/-- The quadratic shift `(n + 1)(n + 3) + 6 = n^2 + 4n + 9`. -/
theorem qb7_quad_shift (n : Nat) :
    (n + 1) * (n + 3) + 6 = n * n + 4 * n + 9 := by
  have h3 : n * 3 = n + n + n := by
    calc
      n * 3 = n * 2 + n := Nat.mul_succ n 2
      _ = (n + n) + n := by rw [Nat.mul_two n]
  have h4 : 4 * n = n + n + n + n := by
    calc
      4 * n = n * 4 := Nat.mul_comm 4 n
      _ = n * 3 + n := Nat.mul_succ n 3
      _ = (n + n + n) + n := by rw [h3]
  calc
    (n + 1) * (n + 3) + 6
        = ((n + 1) * n + (n + 1) * 3) + 6 := by rw [Nat.mul_add]
    _ = ((n * n + n) + (n * 3 + 3)) + 6 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    _ = ((n * n + n) + ((n + n + n) + 3)) + 6 := by rw [h3]
    _ = (n * n + n) + ((n + n + n) + 9) := by
        rw [Nat.add_assoc (n * n + n) ((n + n + n) + 3) 6,
            Nat.add_assoc (n + n + n) 3 6]
    _ = n * n + (n + n + n + n) + 9 := by ac_rfl
    _ = n * n + 4 * n + 9 := by rw [h4]

/-- The cleared spin-orbit closure: the shell product plus six times `n + 2`
factors as `(n + 2)(n^2 + 4n + 9)`. -/
theorem qb7_magic_factor (n : Nat) :
    (n + 1) * (n + 2) * (n + 3) + 6 * (n + 2)
      = (n + 2) * (n * n + 4 * n + 9) := by
  have hP : (n + 1) * (n + 2) * (n + 3)
      = (n + 2) * ((n + 1) * (n + 3)) := by ac_rfl
  have h6 : 6 * (n + 2) = (n + 2) * 6 := Nat.mul_comm 6 (n + 2)
  rw [hP, h6, ← Nat.mul_add]
  rw [qb7_quad_shift n]

/-- The cleared spin-orbit magic identity. -/
theorem qb7_magicSO_closed (n : Nat) :
    3 * magicSO n = (n + 2) * (n * n + 4 * n + 9) := by
  calc
    3 * magicSO n = 3 * (shell4D n + 2 * (n + 2)) := rfl
    _ = 3 * shell4D n + 3 * (2 * (n + 2)) := by rw [Nat.mul_add]
    _ = (n + 1) * (n + 2) * (n + 3) + 3 * (2 * (n + 2)) := by
        rw [qb7_three_mul_shell n]
    _ = (n + 1) * (n + 2) * (n + 3) + 6 * (n + 2) := by
        rw [← Nat.mul_assoc 3 2 (n + 2)]
    _ = (n + 2) * (n * n + 4 * n + 9) := qb7_magic_factor n

/-- The four-dimensional spacetime nuclear magic tower: the two universal
identities and the concrete shells, closures and capacities. -/
theorem QB7_4d_spacetime_nuclear_magic_tower :
    QB7_4d_spacetime_nuclear_magic_tower_stmt := by
  unfold QB7_4d_spacetime_nuclear_magic_tower_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact qb7_sum3D_closed
  · exact qb7_magicSO_closed
  · unfold shell4D magicSO
    decide
  · unfold QB1.nClosureBase QB1.nClosureTotal Qubiticks.QB1.stratum5ShellRef magicSO shell4D
    decide

end QB7

end Qubiticks
