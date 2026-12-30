import Qubiticks.Era0.Strata1_Qubitic.QB6_KerrErgoregionAndDecayShares_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.6 — PROOFS.

Every statement is a closed conjunction of exact integer or rational identities:
the Kerr landmark relations are cleared rational equations over the six
Pythagorean pairs, the Born and Buchdahl kinematics are rational identities, and
the W/Z shares are integer-cleared.  Each theorem closes by one closed decision
over the opened definitions; `qEq` and `qLt` are reducible integer
cross-multiplications, so `decide` reads them directly.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 20000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB6

open Qubiticks

/-- The six Kerr horizon landmarks, the cleared horizon relation across each
one, and the strict ordering of the horizon phase across the Bloch
hemisphere. -/
theorem QB6_kerr_ergoregion_bloch_bridge :
    QB6_kerr_ergoregion_bloch_bridge_stmt := by
  unfold QB6_kerr_ergoregion_bloch_bridge_stmt
  unfold kerrRel
  decide

/-- The two-torus real-floor conservation, the Born-helix triangle and the
Buchdahl kinematics. -/
theorem QB6_2t_real_floor_entropy_and_born_helix :
    QB6_2t_real_floor_entropy_and_born_helix_stmt := by
  unfold QB6_2t_real_floor_entropy_and_born_helix_stmt
  unfold pBornSq eBornSq betaBornSq omegaBornSq epsBorn gABornSq gtWeight
  unfold gammaH omegaH betaPerpSq epsBuchdahl omegaSqBuchdahl
  decide

/-- The exact W/Z decay shares at both electroweak anchors. -/
theorem QB6_wz_exact_rational_decay_shares :
    QB6_wz_exact_rational_decay_shares_stmt := by
  unfold QB6_wz_exact_rational_decay_shares_stmt
  unfold wNu wLept24 wUp24 wDown24 wHad24 wTot24
  unfold wLept26 wUp26 wDown26 wHad26 wTot26
  decide

end QB6

end Qubiticks
