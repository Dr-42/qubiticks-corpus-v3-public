import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Sum
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Powers
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Cyclo
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Eis
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_PingRead

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — PROOFS.

The new measurement-horizon / n-fold radar / cyclotomic DFT bedrock:
general cyclic DFT (orthogonality, inversion, shift transport, Parseval),
exact n = 2 and n = 3 transforms over the rational shares and the Eisenstein
ring, receiver relativity (81 ternary reads, no read distinguishes equal
rung-2 signatures), kinematic pings, and the tuned trivalent boundary star.
-/

namespace Qubiticks

namespace IT1

theorem T_IT1_cyclo_orthogonality : T_IT1_cyclo_orthogonality_stmt :=
  IT1_cyclo_orthogonality

theorem T_IT1_cyclo_inversion : T_IT1_cyclo_inversion_stmt :=
  IT1_cyclo_inversion

theorem T_IT1_cyclo_shift : T_IT1_cyclo_shift_stmt :=
  IT1_cyclo_shift

theorem T_IT1_cyclo_parseval : T_IT1_cyclo_parseval_stmt :=
  IT1_cyclo_parseval

theorem T_IT1_dft2_exact : T_IT1_dft2_exact_stmt :=
  IT1_dft2_exact

theorem T_IT1_dft3_exact : T_IT1_dft3_exact_stmt :=
  IT1_dft3_exact

theorem T_IT1_read_count : T_IT1_read_count_stmt :=
  IT1_read_count

theorem T_IT1_read_relativity : T_IT1_read_relativity_stmt :=
  IT1_read_relativity

theorem T_IT1_ping_kinematics : T_IT1_ping_kinematics_stmt :=
  IT1_ping_kinematics

theorem T_IT1_graph_tuning : T_IT1_graph_tuning_stmt :=
  IT1_graph_tuning

end IT1

end Qubiticks
