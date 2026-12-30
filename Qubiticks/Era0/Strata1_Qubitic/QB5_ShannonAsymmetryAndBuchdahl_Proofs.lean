import Qubiticks.Era0.Strata1_Qubitic.QB5_ShannonAsymmetryAndBuchdahl_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.5 — PROOFS.

Every statement is a closed identity of exact rational shares or a closed
comparison of naturals, so both blocks close by one closed decision over the
opened definitions.  `qEq` and `qLt` are reducible definitions over integer
cross-multiplication, so `decide` reads them directly and never exposes an
opaque `den_pos` field.

The two `QB2` bridges (`deltaNu = 1/8` at the Janus balance and `deltaL = 2/9` at
the Buchdahl limit) are closed definitions as well; the kernel reduces them on
its own, so they are deliberately not unfolded here — unfolding them first would
expose the family-transfer chain and make the goal harder to read, not easier.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB5

open Qubiticks

/-- The `2:1` Shannon asymmetry and the exact directional splitting at the
boundary.  The floor read is `4/3`, the boundary ratios are `2` and `2/3` with
unit total weight on each side and ratio product `4/3`, and the two directional
arguments `16/9` and `27/16` are compared by `256 > 243`. -/
theorem QB5_shannon_2_to_1_and_directional_kl :
    QB5_shannon_2_to_1_and_directional_kl_stmt := by
  unfold QB5_shannon_2_to_1_and_directional_kl_stmt
  unfold wVec wRef vecW refW ratioC
  unfold klForwardArg klReverseArg klFloorArg
  unfold qTwoThirds qThreeHalvesQB5
  decide

/-- The Buchdahl–Koide ambient ladder at the five canonical landmarks, with the
strict monotonicity of the quark share and the strict anti-monotonicity of the
matter weight. -/
theorem QB5_buchdahl_koide_and_ambient_ladder :
    QB5_buchdahl_koide_and_ambient_ladder_stmt := by
  unfold QB5_buchdahl_koide_and_ambient_ladder_stmt
  unfold epsQ omSq wMatC wPairC
  unfold cFloor cJanus cPhoton cBuchdahl cHorizon
  unfold wArg qTwoThirds
  unfold w1 w4_7 w9_19 w81_217 w1_3
  decide

end QB5

end Qubiticks
