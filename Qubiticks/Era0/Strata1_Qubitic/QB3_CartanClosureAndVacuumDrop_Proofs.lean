import Qubiticks.Era0.Strata1_Qubitic.QB3_CartanClosureAndVacuumDrop_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.3 — PROOFS.

Every bracket identity is a finite entrywise computation on closed Gaussian
shares, so the kernel decides each block outright.  No decision procedure
branches on a proposition anywhere in the terms.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB3

open Qubiticks

theorem QB3_cartan_swap_closure : QB3_cartan_swap_closure_stmt := by
  unfold QB3_cartan_swap_closure_stmt u4Br Sig Wv Kv Jv Esym suc3
  decide

theorem QB3_chiral_so4_split : QB3_chiral_so4_split_stmt := by
  unfold QB3_chiral_so4_split_stmt Lc Rc Wv Kv u4Br suc3
  decide

theorem QB3_bo4_cp_phase : QB3_bo4_cp_phase_stmt := by
  unfold QB3_bo4_cp_phase_stmt DF0
  decide

theorem qb3_piR_idem : mEq (mMul PiR PiR) PiR := by
  unfold PiR S_mat
  decide

theorem qb3_piV_idem : mEq (mMul PiV PiV) PiV := by
  unfold PiV S_mat
  decide

theorem qb3_piRV_zero : mEq (mMul PiR PiV) (mZero 4) := by
  unfold PiR PiV S_mat
  decide

theorem qb3_piR_add_piV : mEq (mAdd PiR PiV) (mOne 4) := by
  unfold PiR PiV S_mat
  decide

theorem qb3_tr_piR : gEq (tr4 PiR) (gOfRat qThree) := by
  unfold PiR S_mat tr4 mTr
  decide

theorem qb3_tr_piV : gEq (tr4 PiV) (gOfRat qOne) := by
  unfold PiV S_mat tr4 mTr
  decide

theorem qb3_sq_trace :
    gEq (tr4 (mMul (mSub (mScale (gOfRat qTwo) S_mat) (mOne 4))
                  (mSub (mScale (gOfRat qTwo) S_mat) (mOne 4))))
      (gOfRat (⟨12, 1, by decide⟩ : RatV3)) := by
  unfold S_mat tr4 mTr
  decide

theorem qb3_nezM_matter : gEq (nezM qZero) (gOfRat (nez qZero)) := by
  unfold nezM nez gap diffVac werner aRho qThird3 PiR PiV rho_circ S_mat I4 tr4 mTr
  decide

theorem qb3_nezM_quarter : gEq (nezM qQuarter) (gOfRat (nez qQuarter)) := by
  unfold nezM nez gap diffVac werner aRho qThird3 PiR PiV rho_circ S_mat I4 tr4 mTr
  decide

theorem qb3_nezM_half :
    gEq (nezM (⟨1, 2, by decide⟩ : RatV3))
        (gOfRat (nez (⟨1, 2, by decide⟩ : RatV3))) := by
  unfold nezM nez gap diffVac werner aRho qThird3 PiR PiV rho_circ S_mat I4 tr4 mTr
  decide

theorem qb3_nezM_one : gEq (nezM qOne) (gOfRat (nez qOne)) := by
  unfold nezM nez gap diffVac werner aRho qThird3 PiR PiV rho_circ S_mat I4 tr4 mTr
  decide

theorem qb3_nezM_eighth :
    gEq (nezM (⟨1, 8, by decide⟩ : RatV3))
        (gOfRat (nez (⟨1, 8, by decide⟩ : RatV3))) := by
  unfold nezM nez gap diffVac werner aRho qThird3 PiR PiV rho_circ S_mat I4 tr4 mTr
  decide

theorem qb3_nez_zero : qEq (nez qZero) (⟨1, 6, by decide⟩ : RatV3) := by
  unfold nez gap
  decide

theorem qb3_nez_quarter : qEq (nez qQuarter) qZero := by
  unfold nez gap
  decide

theorem qb3_c2 : qEq klC2 (⟨8, 3, by decide⟩ : RatV3) := by
  unfold klC2
  decide

theorem qb3_c3 : qEq klC3 (⟨-64, 27, by decide⟩ : RatV3) := by
  unfold klC3
  decide

theorem qb3_ratio : qEq (qMul (⟨9, 1, by decide⟩ : RatV3) klC3)
    (qMul (⟨-8, 1, by decide⟩ : RatV3) klC2) := by
  unfold klC2 klC3
  decide

theorem qb3_boundary :
    qEq (qMul (⟨16, 1, by decide⟩ : RatV3) (qInv (⟨12, 1, by decide⟩ : RatV3) (by decide)))
      (qMul (⟨4, 1, by decide⟩ : RatV3) (qInv (⟨3, 1, by decide⟩ : RatV3) (by decide))) := by
  decide

theorem QB3_vacuum_drop_negentropy : QB3_vacuum_drop_negentropy_stmt := by
  unfold QB3_vacuum_drop_negentropy_stmt
  exact ⟨qb3_piR_idem, qb3_piV_idem, qb3_piRV_zero, qb3_piR_add_piV,
    qb3_tr_piR, qb3_tr_piV, qb3_sq_trace,
    qb3_nezM_matter, qb3_nezM_quarter, qb3_nezM_half, qb3_nezM_one, qb3_nezM_eighth,
    qb3_nez_zero, qb3_nez_quarter, qb3_c2, qb3_c3, qb3_ratio, qb3_boundary⟩

end QB3

end Qubiticks