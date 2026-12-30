import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Spec
import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Group
import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Twirl
import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Measure
import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Casimir
import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Statistics

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - PROOFS (re-export).

The proof chain is split by topic:
  AT2_TwirlStatistics_Group        the 24 elements of 2T, length, distinctness,
                                   unitarity and closure;
  AT2_TwirlStatistics_Twirl        linearity of the twirl and of the
                                   projector-combination map and the sixteen
                                   basis rows, hence the symbolic twirl identity;
  AT2_TwirlStatistics_Measure      projector facts, commutant, idempotence and
                                   the bit-volume conjugate;
  AT2_TwirlStatistics_Casimir      the two-site and three-site spin Casimirs and
                                   the first six Catalan numbers;
  AT2_TwirlStatistics_Statistics   exchange signs, baryon parity, exterior
                                   exclusion, shell sums and the drag
                                   statistics-flip law.

Every statement ending in _stmt in AT2_TwirlStatistics_Spec is proved by the
theorem of the same name without the _stmt suffix (this file supplies the one
proof not already named that way in an auxiliary module).
-/

set_option maxHeartbeats 16000000

namespace Qubiticks

namespace AT2

theorem twoT_unitary : twoT_unitary_stmt := twoT_unitary_aux

end AT2

end Qubiticks
