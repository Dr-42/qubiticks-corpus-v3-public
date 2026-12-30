import Qubiticks.Era1.Strata2_Bosonic.BO6_LuminousCarrierAndRelativisticEM_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.6 — PROOFS.

The luminous-carrier census, the Schur complement, the Faraday bivector,
the conformal weight and the hydrogen window, closed on exact arithmetic.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO6

open Qubiticks
open Qubiticks.RingKit

theorem BO6_luminous_carrier_split : BO6_luminous_carrier_split_stmt := by
  unfold BO6_luminous_carrier_split_stmt
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold qEq qNeg
    decide
  · unfold qEq
    decide

theorem BO6_em_dark_schur : BO6_em_dark_schur_stmt := by
  unfold BO6_em_dark_schur_stmt dNum dDen
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo6_far_comm_mag :
    mEq (mMul (faraday qZero qZero qZero qOne qZero qZero) (P 0 3))
        (mMul (P 0 3) (faraday qZero qZero qZero qOne qZero qZero)) := by
  unfold faraday
  decide

theorem bo6_far_sq_elec :
    mEq (mMul (faraday qOne qZero qZero qZero qZero qZero)
              (faraday qOne qZero qZero qZero qZero qZero))
        (mAdd (mScale (gOfRat (qSub (invB qZero qZero qZero) (invE qOne qZero qZero))) (mOne 4))
              (mScale (gMul (gOfRat qTwo)
                            (gMul gI (gOfRat (invEB qOne qZero qZero qZero qZero qZero))))
                      (P 0 3))) := by
  unfold faraday invB invE invEB
  decide

theorem bo6_far_sq_null :
    mEq (mMul (faraday qOne qZero qZero qOne qZero qZero)
              (faraday qOne qZero qZero qOne qZero qZero))
        (mAdd (mScale (gOfRat (qSub (invB qOne qZero qZero) (invE qOne qZero qZero))) (mOne 4))
              (mScale (gMul (gOfRat qTwo)
                            (gMul gI (gOfRat (invEB qOne qZero qZero qOne qZero qZero))))
                      (P 0 3))) := by
  unfold faraday invB invE invEB
  decide

theorem bo6_far_sq_gen :
    mEq (mMul (faraday qOne qTwo qThree qOne qTwo qThree)
              (faraday qOne qTwo qThree qOne qTwo qThree))
        (mAdd (mScale (gOfRat (qSub (invB qOne qTwo qThree) (invE qOne qTwo qThree))) (mOne 4))
              (mScale (gMul (gOfRat qTwo)
                            (gMul gI (gOfRat (invEB qOne qTwo qThree qOne qTwo qThree))))
                      (P 0 3))) := by
  unfold faraday invB invE invEB
  decide

theorem bo6_far_comm_elec :
    mEq (mMul (faraday qOne qZero qZero qZero qZero qZero) (P 0 3))
        (mMul (P 0 3) (faraday qOne qZero qZero qZero qZero qZero)) := by
  unfold faraday
  decide

theorem bo6_far_comm_gen :
    mEq (mMul (faraday qOne qTwo qThree qOne qTwo qThree) (P 0 3))
        (mMul (P 0 3) (faraday qOne qTwo qThree qOne qTwo qThree)) := by
  unfold faraday
  decide

theorem BO6_relativistic_faraday : BO6_relativistic_faraday_stmt := by
  unfold BO6_relativistic_faraday_stmt
  exact ⟨bo6_far_comm_mag, bo6_far_comm_elec, bo6_far_comm_gen,
    bo6_far_sq_elec, bo6_far_sq_null, bo6_far_sq_gen⟩

theorem BO6_conformal_one (w : RatV3) (h : w.num ≠ 0) :
    qEq (qMul (qMul w w) (qMul (qInv w h) (qInv w h))) qOne := by
  have hre : qEq (qMul (qMul w w) (qMul (qInv w h) (qInv w h)))
      (qMul (qMul w (qInv w h)) (qMul w (qInv w h))) :=
    qRing_eq (fun i => if i = 0 then w else qInv w h)
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
                (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  have hinv : qEq (qMul w (qInv w h)) qOne := qMul_inv w h
  refine qEq_trans hre ?_
  refine qEq_trans (qEq_congr_mul hinv hinv) ?_
  unfold qEq qOne qMul
  decide

theorem BO6_maxwell_conformal_invariance : BO6_maxwell_conformal_invariance_stmt := by
  unfold BO6_maxwell_conformal_invariance_stmt
  refine ⟨BO6_conformal_one, fun w h => qMul_inv w h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold confExponent; decide
  · unfold confExponent; decide
  · unfold confExponent; decide
  · unfold confExponent; decide
  · unfold confExponent; decide
  · intro d hd
    unfold confExponent at hd
    omega

theorem BO6_photon_alpha_hydrogen_window : BO6_photon_alpha_hydrogen_window_stmt := by
  unfold BO6_photon_alpha_hydrogen_window_stmt
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

end BO6

end Qubiticks
