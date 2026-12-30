import Qubiticks

/-!
Axiom & sorry audit for the Era 0 corpus. The #print axioms output below
is validated by tools/check_all.sh gate 4 via Qubiticks/Tools/DumpBlocks
(verified_blocks.json): T.* theorems must be [], helpers and witnesses at
most {propext, Quot.sound} (+ Classical.choice in witnesses); sorryAx,
Lean.ofReduceBool and Lean.trustCompiler are banned outright.
-/

#print axioms Qubiticks.A2.sigma_bridge
#print axioms Qubiticks.A2.sigma_equal
#print axioms Qubiticks.A2.sigma_comm
#print axioms Qubiticks.A2.sigma_assoc
#print axioms Qubiticks.A2.sigma_self
#print axioms Qubiticks.A2.sigma_zero
#print axioms Qubiticks.T_BT_0_1_sd_empty_left
#print axioms Qubiticks.T_BT_0_1_sd_empty_right
#print axioms Qubiticks.T_BT_0_1_sd_comm
#print axioms Qubiticks.T_BT_0_1_sd_assoc
#print axioms Qubiticks.T_BT_0_1_sd_self
#print axioms Qubiticks.T_BT_0_1_inter_comm
#print axioms Qubiticks.T_BT_0_1_inter_empty
#print axioms Qubiticks.T_BT_0_1_ledger_monotone
#print axioms Qubiticks.T_BT_0_1_ledger_bounded
#print axioms Qubiticks.T_BT_0_1_present_disjoint
#print axioms Qubiticks.T_BT_0_1_present_cover
#print axioms Qubiticks.T_BT_0_1_future_antitone
#print axioms Qubiticks.T_BT_0_2_census
#print axioms Qubiticks.T_BT_1_1_capacity
#print axioms Qubiticks.T_BT_1_1_enum_length
#print axioms Qubiticks.T_BT_1_1_enum_complete
#print axioms Qubiticks.T_BT_1_2_fit
#print axioms Qubiticks.T_BT_1_2_bound
#print axioms Qubiticks.T_BT_1_2_iff
#print axioms Qubiticks.T_BT_1_2_O4
#print axioms Qubiticks.T_BT_1_2_O4_eq_Cq
#print axioms Qubiticks.A6_two_models
#print axioms Qubiticks.A6_satisfiable
#print axioms Qubiticks.Witness.modelA2
#print axioms Qubiticks.Witness.modelB2
