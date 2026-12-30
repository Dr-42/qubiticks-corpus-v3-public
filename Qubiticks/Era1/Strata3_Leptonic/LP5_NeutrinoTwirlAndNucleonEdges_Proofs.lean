import Qubiticks.Era1.Strata3_Leptonic.LP5_NeutrinoTwirlAndNucleonEdges_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.5 — PROOFS.

Every claim is a closed computation over naturals and rational shares.  The scaled
witness lives on `Nat`, so each of its four inequalities closes by decision; the
two structural relations that are not pure integers are cleared through `qEq`,
which is a cross-multiplied equation of integers.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace Qubiticks

namespace LP5

open Qubiticks

/-- The Rung-1 Pauli-twirl window: structural relations, the exact twirl shift, and
the bare and twirled mass-squared ratios on the k = 3, delta_nu = 1/8 tripod. -/
theorem LP5_neutrino_pauli_twirl_window : LP5_neutrino_pauli_twirl_window_stmt := by
  unfold LP5_neutrino_pauli_twirl_window_stmt C_q scale shift z1 z2 z3 s1 s2 s3
  refine ⟨by decide, by decide, ?_, ?_, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  · -- 2 * (1/16) = 1/8
    decide
  · -- 1/16 = 1/C_q, read on C_q = 16
    decide

/-- The nucleon edge combinatorics: binomial state sums, line-graph degree totals
and the 6/7 colour weighting of Down's 4/3 shift. -/
theorem LP5_nucleon_edge_combinatorics : LP5_nucleon_edge_combinatorics_stmt := by
  unfold LP5_nucleon_edge_combinatorics_stmt BO1.chooseNat
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, by decide, ?_⟩
  · -- (6/7) * (4/3) = 8/7
    decide
  · -- 4/3 - 8/7 = 4/21
    decide

/-- The non-EM interacting counts and the one-hop-per-tick capacity ladder. -/
theorem LP5_non_em_fractions_and_five_hop_horizon :
    LP5_non_em_fractions_and_five_hop_horizon_stmt := by
  unfold LP5_non_em_fractions_and_five_hop_horizon_stmt D_tau C_q
  refine ⟨by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end LP5

end Qubiticks
