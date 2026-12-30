import Qubiticks.Era0.Strata1_Qubitic.QB4_ThreeQubitChannelProjection_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB4P5_Tangles
import Qubiticks.Core.MatKit

/-!
Era 0 • Strata 1 (Qubitic) — QB.4 — PROOFS.

The census is a closed comparison of naturals.  The matrix statements are closed
decisions over the explicit 4x4 Gaussian entries: every state is a literal matrix,
so each entry is a concrete rational share and each comparison an integer equation.
The one-body tangle readouts (T.QB.4.5) are closed decisions over the literal 8x1
vectors of the QB4P5 companion module.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB4

open Qubiticks

/-- The u(8) Cartan census, the tr_3 image/kernel split, the S_3-invariant Schur
split and the 44-item register collapse. -/
theorem QB4_u8_cartan_and_tr3_projection : QB4_u8_cartan_and_tr3_projection_stmt := by
  simp only [QB4_u8_cartan_and_tr3_projection_stmt, C_q]
  decide

/-- The 1-body tangle sums of the four canonical orbits. -/
theorem QB4_slocc_tangles : QB4_slocc_tangles_stmt := by
  simp only [QB4_slocc_tangles_stmt]
  decide

/-- The Swap-mirror duality of the two chirality legs and the Werner two-form
identity. -/
theorem QB4_three_qubit_pair_mirror : QB4_three_qubit_pair_mirror_stmt := by
  simp only [QB4_three_qubit_pair_mirror_stmt,
    rho_W_diag, rho_W_proj, rho_2A, rho_2S, rho_4S, rho_GHZ, K3, gQuarter, gTwelfth, gSixth, gThird, gHalf, gZero, gOne, gI, PiR, PiV, S_mat, mOne, mScale, mAdd, mSub, mEq, mMul, P, kron, sigma, sigma0, sigma1, sigma2, sigma3, ki4, kj4, tr4, pV, rho_circ, mTr]
  decide

/-- The exact traces and pair-vacuum weights of the five reduced states. -/
theorem QB4_pair_traces_and_purities : QB4_pair_traces_and_purities_stmt := by
  simp only [QB4_pair_traces_and_purities_stmt,
    rho_W_diag, rho_W_proj, rho_2A, rho_2S, rho_4S, rho_GHZ, K3, gQuarter, gTwelfth, gSixth, gThird, gHalf, gZero, gOne, gI, PiR, PiV, S_mat, mOne, mScale, mAdd, mSub, mEq, mMul, P, kron, sigma, sigma0, sigma1, sigma2, sigma3, ki4, kj4, tr4, pV, rho_circ, mTr]
  decide

/-- The quadratic negentropy of the five reduced states and its 10/6 split. -/
theorem QB4_pair_negentropy_10_6_split : QB4_pair_negentropy_10_6_split_stmt := by
  simp only [QB4_pair_negentropy_10_6_split_stmt,
    nez4, nez10, nez6, dSym, dAnti,
    rho_W_diag, rho_W_proj, rho_2A, rho_2S, rho_4S, rho_GHZ, K3, gQuarter, gTwelfth, gSixth, gThird, gHalf, gZero, gOne, gI, PiR, PiV, S_mat, mOne, mScale, mAdd, mSub, mEq, mMul, P, kron, sigma, sigma0, sigma1, sigma2, sigma3, ki4, kj4, tr4, pV, rho_circ, mTr]
  decide

/-- The literal one-body tangle triples of the four 8-dimensional states, decided
over the QB4P5 vectors and the MatKit partial traces. -/
theorem QB4_literal_tangle_triples : QB4p5.QB4_literal_tangle_triples_stmt := by
  unfold QB4p5.QB4_literal_tangle_triples_stmt
  unfold QB4p5.v2A QB4p5.v2S QB4p5.v4S QB4p5.vGHZ
  unfold MatKit.tangle1Clear MatKit.vNorm2 MatKit.tr2 MatKit.rho1Of8 MatKit.rho2Of8 MatKit.rho3Of8
  decide

end QB4

end Qubiticks
