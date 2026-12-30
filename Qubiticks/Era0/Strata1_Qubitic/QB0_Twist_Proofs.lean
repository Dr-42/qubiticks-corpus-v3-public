import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 8: the twist orbit.

Three statements of T.QB.0.4 relate the twist family to the twist of BT.3b and to
the cyclic conjugation.  Both sides of each are linear in the matrix, so the
extension lemma of part 6 applies: it is enough to check the sixteen elementary
unit matrices, and every one of those rows is a closed computation.  The
linearity of the composites is spelled out first, so that the extension lemma is
applied to a bare function and needs no binder of its own.
-/

namespace Qubiticks

namespace QB0

/-! ### Linearity of the composites, in the shape the extension lemma wants -/

theorem qb0_id_congr {A B : Mat4} (h : mEq A B) : mEq A B := h

theorem qb0_pC_congr {A B : Mat4} (h : mEq A B) :
    mEq (pCombG (pauliCoef A)) (pCombG (pauliCoef B)) :=
  qb0_pCombG_congr _ _ (fun mu nu => qb0_pauliCoef_congr h mu nu)

theorem qb0_pC_add (A B : Mat4) :
    mEq (pCombG (pauliCoef (mAdd A B)))
      (mAdd (pCombG (pauliCoef A)) (pCombG (pauliCoef B))) :=
  bt3_mEq_trans (qb0_pCombG_congr _ _ (fun mu nu => qb0_pauliCoef_add A B mu nu))
    (qb0_pCombG_add (fun mu nu => pauliCoef A mu nu) (fun mu nu => pauliCoef B mu nu))

theorem qb0_pC_scale (k : GaussianRat) (A : Mat4) :
    mEq (pCombG (pauliCoef (mScale k A))) (mScale k (pCombG (pauliCoef A))) :=
  bt3_mEq_trans (qb0_pCombG_congr _ _ (fun mu nu => qb0_pauliCoef_scale k A mu nu))
    (qb0_pCombG_scale k (fun mu nu => pauliCoef A mu nu))

theorem qb0_pC_zero : mEq (pCombG (pauliCoef (mZero 4))) (mZero 4) :=
  bt3_mEq_trans (qb0_pCombG_congr _ _ (fun mu nu => qb0_pauliCoef_zero mu nu))
    qb0_pCombG_zero

theorem qb0_T_eta_Ad_Uc_congr (o : Fin 4) {A B : Mat4} (h : mEq A B) :
    mEq (T_eta o (Ad_Uc A)) (T_eta o (Ad_Uc B)) :=
  qb0_T_eta_congr o (qb0_Ad_Uc_congr h)

theorem qb0_Ad_Uc_T_eta_congr (o : Fin 4) {A B : Mat4} (h : mEq A B) :
    mEq (Ad_Uc (T_eta o A)) (Ad_Uc (T_eta o B)) :=
  qb0_Ad_Uc_congr (qb0_T_eta_congr o h)

theorem qb0_T_eta_Ad_Uc_add (o : Fin 4) :
    ∀ A B, mEq (T_eta o (Ad_Uc (mAdd A B)))
      (mAdd (T_eta o (Ad_Uc A)) (T_eta o (Ad_Uc B))) :=
  qb0_lin_comp_add (qb0_T_eta_congr o) (qb0_T_eta_add o) qb0_Ad_Uc_add

theorem qb0_T_eta_Ad_Uc_scale (o : Fin 4) :
    ∀ (k : GaussianRat) A, mEq (T_eta o (Ad_Uc (mScale k A)))
      (mScale k (T_eta o (Ad_Uc A))) :=
  qb0_lin_comp_scale (qb0_T_eta_congr o) (qb0_T_eta_scale o) qb0_Ad_Uc_scale

theorem qb0_T_eta_Ad_Uc_zero (o : Fin 4) :
    mEq (T_eta o (Ad_Uc (mZero 4))) (mZero 4) :=
  qb0_lin_comp_zero (qb0_T_eta_congr o) (qb0_T_eta_zero_m o) qb0_Ad_Uc_zero

theorem qb0_Ad_Uc_T_eta_add (o : Fin 4) :
    ∀ A B, mEq (Ad_Uc (T_eta o (mAdd A B)))
      (mAdd (Ad_Uc (T_eta o A)) (Ad_Uc (T_eta o B))) :=
  qb0_lin_comp_add (qb0_Ad_Uc_congr) qb0_Ad_Uc_add (qb0_T_eta_add o)

theorem qb0_Ad_Uc_T_eta_scale (o : Fin 4) :
    ∀ (k : GaussianRat) A, mEq (Ad_Uc (T_eta o (mScale k A)))
      (mScale k (Ad_Uc (T_eta o A))) :=
  qb0_lin_comp_scale (qb0_Ad_Uc_congr) qb0_Ad_Uc_scale (qb0_T_eta_scale o)

theorem qb0_Ad_Uc_T_eta_zero (o : Fin 4) :
    mEq (Ad_Uc (T_eta o (mZero 4))) (mZero 4) :=
  qb0_lin_comp_zero (qb0_Ad_Uc_congr) qb0_Ad_Uc_zero (qb0_T_eta_zero_m o)
/-! ### Every matrix is the recombination of its own sixteen coefficients -/

set_option maxHeartbeats 2000000 in
theorem qb0_row_expand : ∀ k l : Fin 4,
    mEqB (E_unit k l) (pCombG (pauliCoef (E_unit k l))) = true := by decide

theorem qb0_rows_expand : ∀ k l : Fin 4,
    mEq (E_unit k l) (pCombG (pauliCoef (E_unit k l))) :=
  fun k l => (mEqB_iff _ _).mp (qb0_row_expand k l)

theorem qb0_pauli_expand : ∀ X : Mat4, mEq X (pCombG (pauliCoef X)) :=
  lin_ext (L1 := fun X => X) (L2 := fun X => pCombG (pauliCoef X))
    qb0_id_congr qb0_pC_congr
    (fun A B => bt3_mEq_refl (mAdd A B)) qb0_pC_add
    (fun k A => bt3_mEq_refl (mScale k A)) qb0_pC_scale
    (bt3_mEq_refl (mZero 4)) qb0_pC_zero
    qb0_rows_expand

/-! ### The identity signature reproduces the twist of BT.3b -/

set_option maxHeartbeats 2000000 in
theorem qb0_row_eta0 : ∀ k l : Fin 4,
    mEqB (T_eta 0 (E_unit k l)) (T_op (E_unit k l)) = true := by decide

theorem qb0_rows_eta0 : ∀ k l : Fin 4,
    mEq (T_eta 0 (E_unit k l)) (T_op (E_unit k l)) :=
  fun k l => (mEqB_iff _ _).mp (qb0_row_eta0 k l)

theorem T_QB_0_4_T_eta_zero : T_QB_0_4_T_eta_zero_stmt :=
  lin_ext (L1 := T_eta 0) (L2 := T_op)
    (qb0_T_eta_congr 0) qb0_T_op_congr
    (qb0_T_eta_add 0) qb0_T_op_add (qb0_T_eta_scale 0) qb0_T_op_scale
    (qb0_T_eta_zero_m 0) qb0_T_op_zero
    qb0_rows_eta0

/-! ### The twist and the cyclic conjugation commute -/

set_option maxHeartbeats 2000000 in
theorem qb0_row_comm : ∀ k l : Fin 4,
    mEqB (T_eta 0 (Ad_Uc (E_unit k l))) (Ad_Uc (T_eta 0 (E_unit k l))) = true := by decide

theorem qb0_rows_comm : ∀ k l : Fin 4,
    mEq (T_eta 0 (Ad_Uc (E_unit k l))) (Ad_Uc (T_eta 0 (E_unit k l))) :=
  fun k l => (mEqB_iff _ _).mp (qb0_row_comm k l)

theorem T_QB_0_4_T_eta_comm : T_QB_0_4_T_eta_comm_stmt :=
  lin_ext (L1 := fun X => T_eta 0 (Ad_Uc X)) (L2 := fun X => Ad_Uc (T_eta 0 X))
    (qb0_T_eta_Ad_Uc_congr 0) (qb0_Ad_Uc_T_eta_congr 0)
    (qb0_T_eta_Ad_Uc_add 0) (qb0_Ad_Uc_T_eta_add 0)
    (qb0_T_eta_Ad_Uc_scale 0) (qb0_Ad_Uc_T_eta_scale 0)
    (qb0_T_eta_Ad_Uc_zero 0) (qb0_Ad_Uc_T_eta_zero 0)
    qb0_rows_comm

/-! ### The cyclic conjugation cycles the three spacelike signatures -/

set_option maxHeartbeats 2000000 in
theorem qb0_row_o12 : ∀ k l : Fin 4,
    mEqB (Ad_Uc (T_eta 1 (E_unit k l))) (T_eta 2 (Ad_Uc (E_unit k l))) = true := by decide

set_option maxHeartbeats 2000000 in
theorem qb0_row_o23 : ∀ k l : Fin 4,
    mEqB (Ad_Uc (T_eta 2 (E_unit k l))) (T_eta 3 (Ad_Uc (E_unit k l))) = true := by decide

set_option maxHeartbeats 2000000 in
theorem qb0_row_o31 : ∀ k l : Fin 4,
    mEqB (Ad_Uc (T_eta 3 (E_unit k l))) (T_eta 1 (Ad_Uc (E_unit k l))) = true := by decide

theorem qb0_orbit_leg (i j : Fin 4)
    (hrow : ∀ k l : Fin 4,
      mEqB (Ad_Uc (T_eta i (E_unit k l))) (T_eta j (Ad_Uc (E_unit k l))) = true) :
    ∀ X : Mat4, mEq (Ad_Uc (T_eta i X)) (T_eta j (Ad_Uc X)) :=
  lin_ext (L1 := fun X => Ad_Uc (T_eta i X)) (L2 := fun X => T_eta j (Ad_Uc X))
    (qb0_Ad_Uc_T_eta_congr i) (qb0_T_eta_Ad_Uc_congr j)
    (qb0_Ad_Uc_T_eta_add i) (qb0_T_eta_Ad_Uc_add j)
    (qb0_Ad_Uc_T_eta_scale i) (qb0_T_eta_Ad_Uc_scale j)
    (qb0_Ad_Uc_T_eta_zero i) (qb0_T_eta_Ad_Uc_zero j)
    (fun k l => (mEqB_iff _ _).mp (hrow k l))

theorem T_QB_0_4_T_eta_orbit : T_QB_0_4_T_eta_orbit_stmt :=
  ⟨qb0_orbit_leg 1 2 qb0_row_o12, qb0_orbit_leg 2 3 qb0_row_o23,
    qb0_orbit_leg 3 1 qb0_row_o31⟩

end QB0

end Qubiticks
