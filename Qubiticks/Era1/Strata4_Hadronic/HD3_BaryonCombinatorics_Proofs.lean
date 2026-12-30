import Qubiticks.Era1.Strata4_Hadronic.HD3_BaryonCombinatorics_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace HD3

theorem HD3_topology_conservation : HD3_topology_conservation_stmt := by
  unfold HD3_topology_conservation_stmt
  decide

theorem HD3_orientation_census : HD3_orientation_census_stmt := by
  unfold HD3_orientation_census_stmt
  decide

theorem HD3_meson_cloud : HD3_meson_cloud_stmt := by
  unfold HD3_meson_cloud_stmt
  decide

theorem HD3_charge_weight_closure : HD3_charge_weight_closure_stmt := by
  unfold HD3_charge_weight_closure_stmt
  decide

end HD3

end Qubiticks
