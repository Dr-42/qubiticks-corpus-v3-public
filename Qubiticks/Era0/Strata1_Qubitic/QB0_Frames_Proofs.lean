import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 1: the frames and the sectors.

A statement quantified over the thirty frames is closed in two steps: one Bool
test over the whole list (`by decide`, fast because it never synthesizes an
instance for a reducible Prop), then `List.all_eq_true` to reach the quantified
form.  Stated directly as a Prop the same test makes the kernel unfold every
product twice and the whnf budget runs out.
-/

namespace Qubiticks

namespace QB0

/-! ### The frame checks, as single Bool tests -/

theorem fchk_herm : (allFrames.all (fun g => hermB (gammaF g))) = true := by decide

theorem fchk_sq : (allFrames.all (fun g => mEqB (mMul (gammaF g) (gammaF g)) I4)) = true := by decide

theorem fchk_tr : (allFrames.all (fun g => gEqB (tr4 (gammaF g)) gZero)) = true := by decide

theorem fchk_pp : (allFrames.all (fun g => gEqB (tr4 (P_plus g)) (gOfRat qTwo))) = true := by decide

theorem fchk_pm : (allFrames.all (fun g => gEqB (tr4 (P_minus g)) (gOfRat qTwo))) = true := by decide

set_option maxHeartbeats 3000000 in
theorem fchk_anticomm :
    (allFrames.all (fun g =>
      (List.finRange 4).all (fun j => anticomm4B (gammaF g) (pauliP (frameMember g j))))) = true := by
  decide

/-- Every chirality operator is Hermitian, an involution and traceless, and its
two projectors carry trace two. -/
theorem T_QB_0_3_chirality : T_QB_0_3_chirality_stmt := by
  unfold T_QB_0_3_chirality_stmt
  intro f hf
  exact ⟨(hermB_iff (gammaF f)).mp ((List.all_eq_true.mp fchk_herm) f hf),
         (mEqB_iff (mMul (gammaF f) (gammaF f)) I4).mp ((List.all_eq_true.mp fchk_sq) f hf),
         (gEqB_iff (tr4 (gammaF f)) gZero).mp ((List.all_eq_true.mp fchk_tr) f hf),
         (gEqB_iff (tr4 (P_plus f)) (gOfRat qTwo)).mp ((List.all_eq_true.mp fchk_pp) f hf),
         (gEqB_iff (tr4 (P_minus f)) (gOfRat qTwo)).mp ((List.all_eq_true.mp fchk_pm) f hf)⟩

/-- Each chirality operator anticommutes with the four directions of its frame. -/
theorem T_QB_0_3_chirality_anticomm : T_QB_0_3_chirality_anticomm_stmt := by
  unfold T_QB_0_3_chirality_anticomm_stmt
  intro f hf k
  have hrow := (List.all_eq_true.mp fchk_anticomm) f hf
  exact (mEqB_iff (mAdd (mMul (gammaF f) (pauliP (frameMember f k)))
                          (mMul (pauliP (frameMember f k)) (gammaF f))) (mZero 4)).mp
    ((List.all_eq_true.mp hrow) k (List.mem_finRange k))

/-- The double cover of the fifteen directions by the thirty frames. -/
theorem T_QB_0_3_double_cover : T_QB_0_3_double_cover_stmt := by
  unfold T_QB_0_3_double_cover_stmt
  decide

/-- The sixteen generators lie in their own sectors. -/
theorem T_QB_0_1_generator_sectors : T_QB_0_1_generator_sectors_stmt := by
  unfold T_QB_0_1_generator_sectors_stmt E_pp E_pm E_mp E_mm
  decide

end QB0

end Qubiticks
