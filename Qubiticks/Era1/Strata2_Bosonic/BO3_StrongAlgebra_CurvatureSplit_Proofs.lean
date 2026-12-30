import Qubiticks.Era1.Strata2_Bosonic.BO3_StrongAlgebra_Curvature_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.3 — split gluon curvature proof.

Separate proof module for the exact root/Cartan split of the curvature:
curvRootRoot = -5 P_root - 3 P_cartan, curvMixed = -4 P_root - 6 P_cartan,
curvCartanCartan = 0.  The trace averages of the first two pieces are each
-9/2, which is the scalar figure recorded by the probe.
-/

namespace Qubiticks.BO3

open Qubiticks

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

theorem T_BO_3_2_curvature_split : T_BO_3_2_curvature_split_stmt := by decide

end Qubiticks.BO3
