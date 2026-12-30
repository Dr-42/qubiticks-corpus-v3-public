import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - auxiliary proof file: the two-site and
three-site spin Casimirs and the first six Catalan numbers.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace Qubiticks

namespace AT2

theorem casimir2 : casimir2_stmt := by
  unfold casimir2_stmt
  exact (QB0.mEqB_iff _ _).mp (by decide)

theorem casimir3 : casimir3_stmt := by
  unfold casimir3_stmt
  exact (QB0.mEqB_iff _ _).mp (by decide)

theorem catalan_values : catalan_values_stmt := by
  unfold catalan_values_stmt catalan
  decide

end AT2

end Qubiticks
