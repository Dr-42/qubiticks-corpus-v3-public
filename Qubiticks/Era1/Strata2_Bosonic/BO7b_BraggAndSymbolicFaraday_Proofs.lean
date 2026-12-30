import Qubiticks.Era1.Strata2_Bosonic.BO7b_BraggAndSymbolicFaraday_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.7b — PROOFS.

The Bragg amplitudes are finite Gaussian sums over explicit coordinate lists, so
every claim is a closed exact computation.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace Qubiticks

namespace BO7b

open Qubiticks

theorem BO7b_gaussian_bragg_selection : BO7b_gaussian_bragg_selection_stmt := by
  unfold BO7b_gaussian_bragg_selection_stmt bragg k4 q3 hc16 dc24 Wv J2v chi mod2
    gMulB unitPow unit
  decide

end BO7b

end Qubiticks
