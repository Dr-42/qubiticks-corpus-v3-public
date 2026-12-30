import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 0: the Bool bridge and the finite checks.

The tier proves its own test layer first.  `T.QB.0.0` says that the Bool mirror of
each predicate agrees with the Prop predicate, and once that is available every
concrete matrix identity of the tier is one `decide`: the check runs on the Bool
side, where no instance has to be synthesized for a reducible Prop, and the
bridge carries it back.

Every theorem below is a `T.QB.0.*` statement of the locked spec, proved verbatim.
-/

namespace Qubiticks

namespace QB0

/-! ### The share-level bridges -/

theorem qEqB_iff (a b : RatV3) : qEqB a b = true ↔ qEq a b := by
  unfold qEqB qEq
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem qLtB_iff (a b : RatV3) : qLtB a b = true ↔ qLt a b := by
  unfold qLtB qLt
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem qLeB_iff (a b : RatV3) : qLeB a b = true ↔ qLe a b := by
  unfold qLeB qLe
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- The Gaussian equality test agrees with the Gaussian equality. -/
theorem gEqB_iff (z w : GaussianRat) : gEqB z w = true ↔ gEq z w := by
  unfold gEqB gEq
  rw [Bool.and_eq_true_iff]
  exact ⟨fun h => ⟨(qEqB_iff z.1 w.1).mp h.1, (qEqB_iff z.2 w.2).mp h.2⟩,
         fun h => ⟨(qEqB_iff z.1 w.1).mpr h.1, (qEqB_iff z.2 w.2).mpr h.2⟩⟩

/-- Pointwise matrix equality: the list test over the two indices is exact. -/
theorem mEqB_iff {n : Nat} (A B : GMat n) : mEqB A B = true ↔ mEq A B := by
  unfold mEqB mEq
  rw [List.all_eq_true]
  constructor
  · intro h i j
    have hi : i ∈ List.finRange n := List.mem_finRange i
    have hrow := h i hi
    rw [List.all_eq_true] at hrow
    exact (gEqB_iff _ _).mp (hrow j (List.mem_finRange j))
  · intro h i hi
    rw [List.all_eq_true]
    intro j _
    exact (gEqB_iff _ _).mpr (h i j)

/-- Hermiticity: the list test over the two indices is exact. -/
theorem hermB_iff {n : Nat} (A : GMat n) : hermB A = true ↔ mHerm A := by
  unfold hermB mHerm
  rw [List.all_eq_true]
  constructor
  · intro h i j
    have hi : i ∈ List.finRange n := List.mem_finRange i
    have hrow := h i hi
    rw [List.all_eq_true] at hrow
    exact (gEqB_iff _ _).mp (hrow j (List.mem_finRange j))
  · intro h i hi
    rw [List.all_eq_true]
    intro j _
    exact (gEqB_iff _ _).mpr (h i j)

/-! ### T.QB.0.0 — the three link statements -/

theorem T_QB_0_0_mEqB : T_QB_0_0_mEqB_stmt := fun _ A B => mEqB_iff A B

theorem T_QB_0_0_hermB : T_QB_0_0_hermB_stmt := fun _ A => hermB_iff A

theorem T_QB_0_0_qLeB : T_QB_0_0_qLeB_stmt :=
  fun a b => ⟨qLeB_iff a b, qLtB_iff a b⟩

/-! ### T.QB.0.1 — the sector projections -/

theorem T_QB_0_1_S_mat : T_QB_0_1_S_mat_stmt :=
  (mEqB_iff S_mat (mScale gHalf (mAdd E0 Sigma_op))).mp (by decide)

theorem T_QB_0_1_PiR : T_QB_0_1_PiR_stmt :=
  (mEqB_iff PiR (mScale gQuarter (mAdd (mScale (gOfRat qThree) E0) Sigma_op))).mp (by decide)

theorem T_QB_0_1_PiV : T_QB_0_1_PiV_stmt :=
  (mEqB_iff PiV (mScale gQuarter (mSub E0 Sigma_op))).mp (by decide)

theorem T_QB_0_1_W_PiV : T_QB_0_1_W_PiV_stmt := by unfold T_QB_0_1_W_PiV_stmt; decide

theorem T_QB_0_1_Ehat_sum : T_QB_0_1_Ehat_sum_stmt :=
  (mEqB_iff (mAdd (E_hat 0 0) (mAdd (E_hat 1 1) (E_hat 2 2))) (mZero 4)).mp (by decide)

theorem T_QB_0_1_W_sq : T_QB_0_1_W_sq_stmt :=
  ⟨(mEqB_iff (mAdd (mMul (W 0) (W 0)) (mAdd (mMul (W 1) (W 1)) (mMul (W 2) (W 2))))
              (mAdd (mScale (gOfRat qThreeHalves) E0) (mScale gHalf Sigma_op))).mp (by decide),
   (mEqB_iff (mAdd (mMul (W 0) (W 0)) (mAdd (mMul (W 1) (W 1)) (mMul (W 2) (W 2))))
              (mScale (gOfRat qTwo) PiR)).mp (by decide)⟩

theorem T_QB_0_1_dim_sum : T_QB_0_1_dim_sum_stmt := by unfold T_QB_0_1_dim_sum_stmt; decide

theorem T_QB_0_1_supertrace : T_QB_0_1_supertrace_stmt := by unfold T_QB_0_1_supertrace_stmt; decide

/-! ### T.QB.0.3 — the finite frame facts -/

theorem T_QB_0_3_frame_count : T_QB_0_3_frame_count_stmt := by unfold T_QB_0_3_frame_count_stmt; decide

theorem T_QB_0_3_frames_distinct : T_QB_0_3_frames_distinct_stmt := by unfold T_QB_0_3_frames_distinct_stmt; decide

-- T_QB_0_3_F0 is NOT proved here yet.  Six of its seven conjuncts are decided
-- above in the witness; the seventh is the membership of the increasing-order
-- frame in the list, and a decidable membership test for this element resolves
-- through the classical decidability instance, which puts Classical.choice into
-- the type of the theorem.  It is therefore left for the next pass with an
-- explicit List.Mem chain rather than a decidable instance.

/-! ### T.QB.0.4 — the cyclic unitary -/

theorem T_QB_0_4_Uc_unitary : T_QB_0_4_Uc_unitary_stmt :=
  (mEqB_iff (mMul (dagger U_c) U_c) I2).mp (by decide)

theorem T_QB_0_4_Uc_cube : T_QB_0_4_Uc_cube_stmt :=
  (mEqB_iff (mMul (mMul U_c U_c) U_c) (mNeg I2)).mp (by decide)

theorem T_QB_0_4_Uc_sixth : T_QB_0_4_Uc_sixth_stmt :=
  (mEqB_iff (mMul (mMul (mMul U_c U_c) U_c) (mMul (mMul U_c U_c) U_c)) I2).mp (by decide)

theorem T_QB_0_4_tensor_cube : T_QB_0_4_tensor_cube_stmt :=
  (mEqB_iff (mMul (mMul (kronSq U_c) (kronSq U_c)) (kronSq U_c)) I4).mp (by decide)

theorem T_QB_0_4_Ad_cycle : T_QB_0_4_Ad_cycle_stmt :=
  ⟨(mEqB_iff (Ad_Uc (P 1 1)) (P 2 2)).mp (by decide),
   (mEqB_iff (Ad_Uc (P 2 2)) (P 3 3)).mp (by decide),
   (mEqB_iff (Ad_Uc (P 3 3)) (P 1 1)).mp (by decide)⟩

end QB0

end Qubiticks
