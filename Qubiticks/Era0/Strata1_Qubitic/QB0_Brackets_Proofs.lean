import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 2: the bracket table and the
arithmetic of the split.

The bracket entries are nine or twenty-seven cases each, so they close by
deciding the quantified statement directly once the wrapper is unfolded; the
heartbeat budget is raised per theorem, never globally.  The split is decided by
the constructive disjunction of a decidable proposition, not by an appeal to
excluded middle in its classical form.
-/

namespace Qubiticks

namespace QB0

/-! ### T.QB.0.2 — the bracket table -/

set_option maxHeartbeats 3000000 in
theorem T_QB_0_2_W_alg : T_QB_0_2_W_alg_stmt := by
  unfold T_QB_0_2_W_alg_stmt
  decide

set_option maxHeartbeats 3000000 in
theorem T_QB_0_2_J_alg : T_QB_0_2_J_alg_stmt := by
  unfold T_QB_0_2_J_alg_stmt
  decide

set_option maxHeartbeats 3000000 in
theorem T_QB_0_2_K_alg : T_QB_0_2_K_alg_stmt := by
  unfold T_QB_0_2_K_alg_stmt
  decide

set_option maxHeartbeats 4000000 in
theorem T_QB_0_2_Sigma_alg : T_QB_0_2_Sigma_alg_stmt := by
  unfold T_QB_0_2_Sigma_alg_stmt
  decide

set_option maxHeartbeats 3000000 in
theorem T_QB_0_2_W_J : T_QB_0_2_W_J_stmt := by
  unfold T_QB_0_2_W_J_stmt
  decide

set_option maxHeartbeats 3000000 in
theorem T_QB_0_2_W_K : T_QB_0_2_W_K_stmt := by
  unfold T_QB_0_2_W_K_stmt
  decide

set_option maxHeartbeats 3000000 in
theorem T_QB_0_2_J_K : T_QB_0_2_J_K_stmt := by
  unfold T_QB_0_2_J_K_stmt
  decide

set_option maxHeartbeats 8000000 in
theorem T_QB_0_2_W_Ehat : T_QB_0_2_W_Ehat_stmt := by
  unfold T_QB_0_2_W_Ehat_stmt
  decide

/-! ### T.QB.0.4 — the window, the split and the ceiling -/

-- T_QB_0_4_window is the one arithmetic statement that does not close this way:
-- omega sees qHalf and qQuarter as opaque records because the Nat-to-Int
-- coercion inside den does not reduce, so the numeral facts have to be injected
-- as rewrite lemmas first.  It moves to the arithmetic module rather than being
-- forced here.

theorem T_QB_0_4_split : T_QB_0_4_split_stmt := by
  unfold T_QB_0_4_split_stmt IsVirtualPair
  exact ⟨fun eps rho => Decidable.em (IsRealPair eps rho),
         fun eps rho h => h.2 h.1⟩

end QB0

end Qubiticks
