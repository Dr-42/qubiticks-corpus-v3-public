import Qubiticks.Era1.Strata2_Bosonic.BO9_CoreRotationAndPoleAdjoint_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.9 — PROOFS.

Every statement is a closed identity of exact integers: the core sign matrix and
its three parts are four-by-four integer tables, and the pole census is a finite
fold over the `BO.7` node list.  The kernel evaluates both outright, so no
decision procedure ever branches on a proposition and nothing quantifies over a
finite type at the twenty-six-node scale.

The `unfold` lists are ordered by dependency, because a helper that appears only
inside another definition cannot be unfolded before the definition that contains
it has been opened.  The two long `decide` calls need a larger instance-search
budget: the statements are conjunctions of several hundred integer equations, and
`synthesizeInstance` counts against its own heartbeat limit, not the tactic's.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 20000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO9

open Qubiticks

/-- The `F_core` sign rotation algebra: the sign matrix, its trace, squared trace
and determinant, the exact three-way split, the order-three Janus rotation, its
action on the two sector rays and on the `D+` and `W` directions, the static
eigenvectors, and the two commutators. -/
theorem BO9_fcore_sign_rotation_algebra : BO9_fcore_sign_rotation_algebra_stmt := by
  unfold BO9_fcore_sign_rotation_algebra_stmt
  unfold f0 f1 f2 f3 SCore DDiag OSym OAnti OOff
  unfold mul4 tr4i mv4 ad4 cm4 det4 signSum
  unfold v2A v2S vDp4 vW4 uA uB uC uD
  decide

/-- The orthogonal block grammar and the quadratic minimal polynomial of the Gram
matrix.  The blocks and the Gram matrix are opened first, so that the sign matrix
and the transpose that they contain can be unfolded afterwards. -/
theorem BO9_fcore_orthogonal_blocks_and_gram :
    BO9_fcore_orthogonal_blocks_and_gram_stmt := by
  unfold BO9_fcore_orthogonal_blocks_and_gram_stmt
  unfold blkGram blkDet GCore
  unfold blk
  unfold mul4 tr4i tr4T SCore
  unfold f0 f1 f2 f3
  decide

/-- The twenty-six node pole loop census, node by node, with the four global
traces.  The census is a fold over the explicit `BO.7` node list, so the kernel
reduces it without ever quantifying over a finite type. -/
theorem BO9_pole_adjoint_loop_census : BO9_pole_adjoint_loop_census_stmt := by
  unfold BO9_pole_adjoint_loop_census_stmt
  unfold ac2 ac4 ag2 ag3 trAC2 trAC4 trAG2 trAG3
  unfold sum26 ACoset AG26
  unfold lumP lumM posCore negLum sOct isEM isDp isDm
  unfold BO7.sum26 BO7.all26 BO7.adj BO7.cls
  decide

/-- The electroweak rational identities tying the `u(8)` subspace dimensions and
the `24 -> 26` split to the couplings. -/
theorem BO9_electroweak_rational_identities :
    BO9_electroweak_rational_identities_stmt := by
  unfold BO9_electroweak_rational_identities_stmt
  unfold u16 u20 u28 u36 c24 c26 shareBeforeNum shareAfterNum
  decide

end BO9

end Qubiticks
