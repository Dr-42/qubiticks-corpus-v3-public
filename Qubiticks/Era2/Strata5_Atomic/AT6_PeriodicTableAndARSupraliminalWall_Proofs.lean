import Qubiticks.Era2.Strata5_Atomic.AT6_PeriodicTableAndARSupraliminalWall_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 5 (Atomic) - AT.6 - Periodic table, Slater table and the
AR supraliminal wall:
PROOFS.

The closed rational tables and natural-number ladders are kernel decisions.
The all-orders AR-Dirac circular bridge is certified by the RingKit
reflection qRing_eq.  No choice, no division, no floats.
-/

set_option maxHeartbeats 32000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace AT6

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments -/

private def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else e

private def rV (i : Nat) : RExpr := RExpr.var i

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-! ## Section 1: the exact Slater table, Aufbau and Hund kink -/

/-- **`T.AT.6.1`** the exact n = 1, 2 Slater table, the 2s < 2p Aufbau
penetration gap, the same-shell ordering, and the exact Hund 2p^k exchange
ladder with the zero-gain N -> O kink.  Every conjunct is closed, so the
kernel decides it. -/
theorem AT6_slater_table_aufbau_and_hund_kink :
    AT6_slater_table_aufbau_and_hund_kink_stmt := by
  unfold AT6_slater_table_aufbau_and_hund_kink_stmt
  decide

/-! ## Section 2: the Madelung ladder and the capacity wall -/

/-- **`T.AT.6.2`** the universal A.2 capacity wall, the allowed subshell
sum, the Madelung period lengths and cumulative closers, and the 5g endpoint. -/
theorem AT6_madelung_ladder_and_capacity_wall :
    AT6_madelung_ladder_and_capacity_wall_stmt := by
  unfold AT6_madelung_ladder_and_capacity_wall_stmt
  constructor
  · intro l
    constructor
    · intro h
      have hnot : ¬ 4 ≤ l := by
        intro h4
        have hmono : 2 * (2 * 4 + 1) ≤ 2 * (2 * l + 1) :=
          Nat.mul_le_mul_left 2
            (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h4) 1)
        have h18 : 2 * (2 * 4 + 1) ≤ C_q := Nat.le_trans hmono h
        exact (by decide : ¬ (2 * (2 * 4 + 1) ≤ C_q)) h18
      exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnot)
    · intro h
      have hfin : ∀ k : Fin 4, subCap k.val ≤ C_q := by decide
      exact hfin ⟨l, Nat.lt_succ_of_le h⟩
  · decide

/-! ## Section 3: the all-orders AR-Dirac circular law -/

/-- **`T.AT.6.3`** the all-orders AR-Dirac circular bridge over symbolic
m, B, Za, n and eps, the eight electronic 1s landmarks from the QB.14
inverse-alpha bracket, and the strict Z = 137 / Z = 138 horizon flip. -/
theorem AT6_ar_dirac_circular_law_and_supraliminal_wall :
    AT6_ar_dirac_circular_law_and_supraliminal_wall_stmt := by
  refine ⟨?_, by decide⟩
  intro m B Za n eps
  unfold arDiracLHS arDiracRHS
  exact qRing_eq (qenv5 m B Za n eps)
    (RExpr.sub
      (RExpr.mul (RExpr.mul (rV 3) (rV 3))
        (RExpr.sub (rSq (RExpr.sub (rV 0) (rV 1)))
          (RExpr.mul (RExpr.mul (rV 0) (rV 0))
            (RExpr.sub (RExpr.const 1)
              (RExpr.mul (RExpr.const 4) (rV 4))))))
      (RExpr.sub
        (RExpr.mul (RExpr.mul (rV 3) (rV 3))
          (rSq (RExpr.sub (rV 0) (rV 1))))
        (RExpr.mul (RExpr.mul (rV 0) (rV 0))
          (RExpr.sub (RExpr.mul (rV 3) (rV 3))
            (RExpr.mul (rV 2) (rV 2))))))
    (RExpr.mul (RExpr.mul (rV 0) (rV 0))
      (RExpr.sub
        (RExpr.mul (RExpr.mul (RExpr.const 4)
          (RExpr.mul (rV 3) (rV 3))) (rV 4))
        (RExpr.mul (rV 2) (rV 2))))
    rfl

end AT6

end Qubiticks
