import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Twirl
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - auxiliary proof file: the projector facts,
the commutant, idempotence and the bit-volume conjugate.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace Qubiticks

namespace AT2

open QB0

/-! ### Scalar and matrix helpers -/

theorem mScale_gOne (A : Mat4) : mEq (mScale gOne A) A := by
  intro i j
  exact bt3_gMul_one_l (A i j)

/-- A natural number as a Gaussian rational by repeated addition. -/
def gNat : Nat -> GaussianRat
  | 0 => gZero
  | n + 1 => gAdd (gNat n) gOne

theorem gNat_succ (n : Nat) : gNat (n + 1) = gAdd (gNat n) gOne := rfl

theorem mSum_map_const {alpha : Type} (L : List alpha) (X : Mat4) :
    mEq (mSum 4 (L.map (fun _ => X))) (mScale (gNat L.length) X) := by
  induction L with
  | nil =>
    show mEq (mZero 4) (mScale gZero X)
    exact bt3_mEq_symm (mScale_gZero X)
  | cons a L ih =>
    show mEq (mAdd X (mSum 4 (L.map (fun _ => X))))
      (mScale (gAdd (gNat L.length) gOne) X)
    refine bt3_mEq_trans (qb0_mAdd_congr (bt3_mEq_refl X) ih) ?_
    refine bt3_mEq_trans (qb0_mAdd_comm X (mScale (gNat L.length) X)) ?_
    refine bt3_mEq_trans
      (qb0_mAdd_congr (bt3_mEq_refl (mScale (gNat L.length) X))
        (bt3_mEq_symm (mScale_gOne X))) ?_
    exact bt3_mEq_symm (qb0_mScale_distrib (gNat L.length) gOne X)

theorem gTwentyFourth_mul_gNat24 : gEq (gMul gTwentyFourth (gNat 24)) gOne := by
  decide

theorem gThird_mul_three : gEq (gMul gThird (gOfRat qThree)) gOne := by
  decide

theorem gMul_third_three (a : GaussianRat) :
    gEq (gMul (gMul gThird a) (gOfRat qThree)) a := by
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gMul_comm_l gThird a) (bt3_gEq_refl (gOfRat qThree))) ?_
  refine bt3_gEq_trans (bt3_gMul_assoc_l a gThird (gOfRat qThree)) ?_
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl a) gThird_mul_three) ?_
  exact bt3_gMul_one_r a

/-! ### The projector facts (concrete finite checks) -/

theorem PR_idem : mEq (mMul PR PR) PR := (QB0.mEqB_iff _ _).mp (by decide)
theorem PV_idem : mEq (mMul PV PV) PV := (QB0.mEqB_iff _ _).mp (by decide)
theorem PR_PV_zero : mEq (mMul PR PV) (mZero 4) := (QB0.mEqB_iff _ _).mp (by decide)
theorem PV_PR_zero : mEq (mMul PV PR) (mZero 4) := (QB0.mEqB_iff _ _).mp (by decide)
theorem PR_add_PV : mEq (mAdd PR PV) I4 := (QB0.mEqB_iff _ _).mp (by decide)
theorem tr4_PR : gEq (tr4 PR) (gOfRat qThree) := by decide
theorem tr4_PV : gEq (tr4 PV) (gOfRat qOne) := by decide
theorem tr4_PRP : gEq (tr4 (mMul PR PR)) (gOfRat qThree) := by decide
theorem tr4_PVP : gEq (tr4 (mMul PV PV)) (gOfRat qOne) := by decide
theorem tr4_PRV : gEq (tr4 (mMul PR PV)) gZero := by decide
theorem tr4_PVR : gEq (tr4 (mMul PV PR)) gZero :=
  bt3_gEq_trans (qb0_mTr_congr PV_PR_zero) qb0_mTr_zero

theorem PR_Sigma : PR_Sigma_stmt :=
  (QB0.mEqB_iff _ _).mp (by decide)

theorem projectors : projectors_stmt :=
  ⟨PR_idem, PV_idem, PR_PV_zero, PV_PR_zero, PR_add_PV, tr4_PR, tr4_PV⟩

theorem projector_trace_orth : projector_trace_orth_stmt :=
  ⟨tr4_PRP, tr4_PVP, tr4_PRV⟩

/-! ### Right unitarity of tensor squares and commutation of the projectors -/

theorem tensorSq_unitary_right_check :
    ∀ k : Fin 24,
      QB0.mEqB (mMul (tensorSq (twoTVal k)) (dagger (tensorSq (twoTVal k)))) I4 = true := by
  decide

theorem tensorSq_unitary_right : ∀ k : Fin 24,
    mEq (mMul (tensorSq (twoTVal k)) (dagger (tensorSq (twoTVal k)))) I4 := by
  intro k
  exact (QB0.mEqB_iff _ _).mp (tensorSq_unitary_right_check k)

theorem PR_PV_commute_check :
    ∀ k : Fin 24,
      (QB0.mEqB (mMul PR (tensorSq (twoTVal k))) (mMul (tensorSq (twoTVal k)) PR) &&
       QB0.mEqB (mMul PV (tensorSq (twoTVal k))) (mMul (tensorSq (twoTVal k)) PV)) = true := by
  decide

theorem PR_commutes_tensor (k : Fin 24) :
    mEq (mMul PR (tensorSq (twoTVal k))) (mMul (tensorSq (twoTVal k)) PR) :=
  (QB0.mEqB_iff _ _).mp (Bool.and_eq_true_iff.mp (PR_PV_commute_check k)).1

theorem PV_commutes_tensor (k : Fin 24) :
    mEq (mMul PV (tensorSq (twoTVal k))) (mMul (tensorSq (twoTVal k)) PV) :=
  (QB0.mEqB_iff _ _).mp (Bool.and_eq_true_iff.mp (PR_PV_commute_check k)).2

/-! ### Linearity of a product against a projector combination -/

theorem mMul_span_mul (V : Mat4) (a b : GaussianRat) (A B : Mat4) :
    mEq (mMul (mAdd (mScale a A) (mScale b B)) V)
      (mAdd (mScale a (mMul A V)) (mScale b (mMul B V))) := by
  refine bt3_mEq_trans (qb0_mMul_add_l (mScale a A) (mScale b B) V) ?_
  exact qb0_mAdd_congr (qb0_mMul_scale_m_l a A V) (qb0_mMul_scale_m_l b B V)

theorem mMul_mul_span (V : Mat4) (a b : GaussianRat) (A B : Mat4) :
    mEq (mMul V (mAdd (mScale a A) (mScale b B)))
      (mAdd (mScale a (mMul V A)) (mScale b (mMul V B))) := by
  refine bt3_mEq_trans (qb0_mMul_add_r V (mScale a A) (mScale b B)) ?_
  exact qb0_mAdd_congr (qb0_mMul_scale_m_r a V A) (qb0_mMul_scale_m_r b V B)

theorem spanPV_commutes : spanPV_commutes_stmt := by
  intro X hX k
  rcases hX with ⟨a, b, hX⟩
  have hL : mEq (mMul (tensorSq (twoTVal k)) X)
      (mAdd (mScale a (mMul (tensorSq (twoTVal k)) PR))
            (mScale b (mMul (tensorSq (twoTVal k)) PV))) :=
    bt3_mEq_trans (qb0_mMul_congr (bt3_mEq_refl (tensorSq (twoTVal k))) hX)
      (mMul_mul_span (tensorSq (twoTVal k)) a b PR PV)
  have hR : mEq (mMul X (tensorSq (twoTVal k)))
      (mAdd (mScale a (mMul PR (tensorSq (twoTVal k))))
            (mScale b (mMul PV (tensorSq (twoTVal k))))) :=
    bt3_mEq_trans (qb0_mMul_congr hX (bt3_mEq_refl (tensorSq (twoTVal k))))
      (mMul_span_mul (tensorSq (twoTVal k)) a b PR PV)
  have hPRv : mEq (mMul (tensorSq (twoTVal k)) PR)
      (mMul PR (tensorSq (twoTVal k))) :=
    bt3_mEq_symm (PR_commutes_tensor k)
  have hPVv : mEq (mMul (tensorSq (twoTVal k)) PV)
      (mMul PV (tensorSq (twoTVal k))) :=
    bt3_mEq_symm (PV_commutes_tensor k)
  have hL' : mEq (mMul (tensorSq (twoTVal k)) X)
      (mAdd (mScale a (mMul PR (tensorSq (twoTVal k))))
            (mScale b (mMul PV (tensorSq (twoTVal k))))) :=
    bt3_mEq_trans hL
      (qb0_mAdd_congr
        (qb0_mScale_congr (bt3_gEq_refl a) hPRv)
        (qb0_mScale_congr (bt3_gEq_refl b) hPVv))
  exact bt3_mEq_trans hL' (bt3_mEq_symm hR)

/-! ### A fixed point of the twirl -/

theorem ad2T_fixed_of_commutes (k : Fin 24) (X : Mat4)
    (h : mEq (mMul (tensorSq (twoTVal k)) X)
             (mMul X (tensorSq (twoTVal k)))) :
    mEq (ad2T (twoTVal k) X) X := by
  unfold ad2T
  refine bt3_mEq_trans
    (qb0_mMul_congr h (bt3_mEq_refl (dagger (tensorSq (twoTVal k))))) ?_
  refine bt3_mEq_trans
    (QB1.qb1_mMul_assoc X (tensorSq (twoTVal k))
      (dagger (tensorSq (twoTVal k)))) ?_
  refine bt3_mEq_trans
    (qb0_mMul_congr (bt3_mEq_refl X) (tensorSq_unitary_right k)) ?_
  exact qb0_mMul_I4_r X

theorem commutes_twirl_fixed (X : Mat4) (hX : commutes2T X) :
    mEq (twirl2T X) X := by
  unfold twirl2T
  have hmap_gen : ∀ L : List (Fin 24),
      L.map (fun k => ad2T (twoTVal k) X)
      = (L.map twoTVal).map (fun U => ad2T U X) := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      show ad2T (twoTVal a) X :: L.map (fun k => ad2T (twoTVal k) X)
        = ad2T (twoTVal a) X :: (L.map twoTVal).map (fun U => ad2T U X)
      rw [ih]
  have hmap : twoTList.map (fun U => ad2T U X)
      = (List.finRange 24).map (fun k => ad2T (twoTVal k) X) := by
    unfold twoTList
    exact (hmap_gen (List.finRange 24)).symm
  have hterms : ∀ k : Fin 24, mEq (ad2T (twoTVal k) X) X :=
    fun k => ad2T_fixed_of_commutes k X (hX k)
  have hsum1 : mEq (mSum 4 (twoTList.map (fun U => ad2T U X)))
      (mSum 4 ((List.finRange 24).map (fun k => ad2T (twoTVal k) X))) := by
    rw [hmap]
    exact bt3_mEq_refl _
  have hsum2 : mEq (mSum 4 ((List.finRange 24).map (fun k => ad2T (twoTVal k) X)))
      (mSum 4 ((List.finRange 24).map (fun _ => X))) :=
    qb0_mSum_map_congr (List.finRange 24)
      (fun k => ad2T (twoTVal k) X) (fun _ => X) hterms
  have hsum3 : mEq (mSum 4 ((List.finRange 24).map (fun _ => X)))
      (mScale (gNat 24) X) := by
    have h := mSum_map_const (List.finRange 24) X
    rw [List.length_finRange] at h
    exact h
  have hsum : mEq (mSum 4 (twoTList.map (fun U => ad2T U X)))
      (mScale (gNat 24) X) :=
    bt3_mEq_trans hsum1 (bt3_mEq_trans hsum2 hsum3)
  refine bt3_mEq_trans
    (qb0_mScale_congr (bt3_gEq_refl gTwentyFourth) hsum) ?_
  refine bt3_mEq_trans
    (bt3_mEq_symm (qb0_mScale_assoc gTwentyFourth (gNat 24) X)) ?_
  refine bt3_mEq_trans
    (qb0_mScale_congr gTwentyFourth_mul_gNat24 (bt3_mEq_refl X)) ?_
  exact mScale_gOne X

theorem commutes2T_span : commutes2T_span_stmt := by
  intro X hX
  have hfix := commutes_twirl_fixed X hX
  have hform := twirl2T_formula X
  have hXeq : mEq X
      (mAdd (mScale (gMul gThird (tr4 (mMul PR X))) PR)
            (mScale (tr4 (mMul PV X)) PV)) :=
    bt3_mEq_trans (bt3_mEq_symm hfix) hform
  exact ⟨gMul gThird (tr4 (mMul PR X)), tr4 (mMul PV X), hXeq⟩

theorem commutant : commutant_stmt :=
  fun X => ⟨commutes2T_span X, spanPV_commutes X⟩

/-! ### Traces of a projector combination -/

theorem tr_mul_span (A B C : Mat4) (c d : GaussianRat) :
    gEq (tr4 (mMul A (mAdd (mScale c B) (mScale d C))))
      (gAdd (gMul c (tr4 (mMul A B))) (gMul d (tr4 (mMul A C)))) := by
  have hR : gEq (tr4 (mMul A (mScale c B))) (gMul c (tr4 (mMul A B))) :=
    bt3_gEq_trans (qb0_mTr_congr (qb0_mMul_scale_m_r c A B))
      (qb0_mTr_scale c (mMul A B))
  have hD : gEq (tr4 (mMul A (mScale d C))) (gMul d (tr4 (mMul A C))) :=
    bt3_gEq_trans (qb0_mTr_congr (qb0_mMul_scale_m_r d A C))
      (qb0_mTr_scale d (mMul A C))
  exact bt3_gEq_trans
    (qb0_mTr_congr (qb0_mMul_add_r A (mScale c B) (mScale d C)))
    (bt3_gEq_trans (qb0_mTr_add (mMul A (mScale c B)) (mMul A (mScale d C)))
      (bt3_gAdd_congr hR hD))

theorem trPR_rhsMap (rho : Mat4) : gEq (trPR (rhsMap rho)) (trPR rho) := by
  unfold rhsMap trPR
  have hspan : gEq (tr4 (mMul PR (mAdd (mScale (gMul gThird (tr4 (mMul PR rho))) PR)
      (mScale (tr4 (mMul PV rho)) PV))))
      (gAdd (gMul (gMul gThird (tr4 (mMul PR rho))) (tr4 (mMul PR PR)))
        (gMul (tr4 (mMul PV rho)) (tr4 (mMul PR PV)))) :=
    tr_mul_span PR PR PV (gMul gThird (tr4 (mMul PR rho))) (tr4 (mMul PV rho))
  have h1 : gEq (gMul (gMul gThird (tr4 (mMul PR rho))) (tr4 (mMul PR PR)))
      (tr4 (mMul PR rho)) :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (gMul gThird (tr4 (mMul PR rho)))) tr4_PRP)
      (gMul_third_three (tr4 (mMul PR rho)))
  have h2 : gEq (gMul (tr4 (mMul PV rho)) (tr4 (mMul PR PV))) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (tr4 (mMul PV rho))) tr4_PRV)
      (bt3_gMul_zero_r (tr4 (mMul PV rho)))
  exact bt3_gEq_trans hspan
    (bt3_gEq_trans (bt3_gAdd_congr h1 h2) (bt3_gAdd_zero_r (tr4 (mMul PR rho))))

theorem trPV_rhsMap (rho : Mat4) : gEq (trPV (rhsMap rho)) (trPV rho) := by
  unfold rhsMap trPV
  have hspan : gEq (tr4 (mMul PV (mAdd (mScale (gMul gThird (tr4 (mMul PR rho))) PR)
      (mScale (tr4 (mMul PV rho)) PV))))
      (gAdd (gMul (gMul gThird (tr4 (mMul PR rho))) (tr4 (mMul PV PR)))
        (gMul (tr4 (mMul PV rho)) (tr4 (mMul PV PV)))) :=
    tr_mul_span PV PR PV (gMul gThird (tr4 (mMul PR rho))) (tr4 (mMul PV rho))
  have h1 : gEq (gMul (gMul gThird (tr4 (mMul PR rho))) (tr4 (mMul PV PR))) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (gMul gThird (tr4 (mMul PR rho)))) tr4_PVR)
      (bt3_gMul_zero_r (gMul gThird (tr4 (mMul PR rho))))
  have h2 : gEq (gMul (tr4 (mMul PV rho)) (tr4 (mMul PV PV)))
      (tr4 (mMul PV rho)) :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (tr4 (mMul PV rho))) tr4_PVP)
      (bt3_gMul_one_r (tr4 (mMul PV rho)))
  exact bt3_gEq_trans hspan
    (bt3_gEq_trans (bt3_gAdd_congr h1 h2) (bt3_gAdd_zero_l (tr4 (mMul PV rho))))

theorem rhsMap_idem (rho : Mat4) : mEq (rhsMap (rhsMap rho)) (rhsMap rho) := by
  unfold rhsMap
  have hR := trPR_rhsMap rho
  have hV := trPV_rhsMap rho
  exact qb0_mAdd_congr
    (qb0_mScale_congr (bt3_gMul_congr (bt3_gEq_refl gThird) hR) (bt3_mEq_refl PR))
    (qb0_mScale_congr hV (bt3_mEq_refl PV))

theorem twirl2T_idempotent : twirl2T_idempotent_stmt := by
  intro rho
  have hW : mEq (twirl2T rho) (rhsMap rho) := twirl2T_formula rho
  refine bt3_mEq_trans (twirl2T_congr hW) ?_
  refine bt3_mEq_trans (twirl2T_formula (rhsMap rho)) ?_
  refine bt3_mEq_trans (rhsMap_idem rho) ?_
  exact bt3_mEq_symm hW

/-! ### The bit-volume conjugate -/

theorem bitVolume : bitVolume_stmt := by
  intro rho
  unfold bVolume
  have h1 : mEq (mMul PR rho)
      (mMul (mAdd (mScale gThreeQuarters I4) (mScale gQuarter QB0.Sigma_op)) rho) :=
    qb0_mMul_congr PR_Sigma (bt3_mEq_refl rho)
  have h2 : mEq
      (mMul (mAdd (mScale gThreeQuarters I4) (mScale gQuarter QB0.Sigma_op)) rho)
      (mAdd (mMul (mScale gThreeQuarters I4) rho)
            (mMul (mScale gQuarter QB0.Sigma_op) rho)) :=
    qb0_mMul_add_l (mScale gThreeQuarters I4) (mScale gQuarter QB0.Sigma_op) rho
  have h3 : mEq (mMul (mScale gThreeQuarters I4) rho)
      (mScale gThreeQuarters rho) :=
    bt3_mEq_trans (qb0_mMul_scale_m_l gThreeQuarters I4 rho)
      (qb0_mScale_congr (bt3_gEq_refl gThreeQuarters) (qb0_mMul_I4_l rho))
  have h4 : mEq (mMul (mScale gQuarter QB0.Sigma_op) rho)
      (mScale gQuarter (mMul QB0.Sigma_op rho)) :=
    qb0_mMul_scale_m_l gQuarter QB0.Sigma_op rho
  refine bt3_gEq_trans (qb0_mTr_congr h1) ?_
  refine bt3_gEq_trans (qb0_mTr_congr h2) ?_
  refine bt3_gEq_trans (qb0_mTr_add _ _) ?_
  refine bt3_gAdd_congr ?_ ?_
  · exact bt3_gEq_trans (qb0_mTr_congr h3) (qb0_mTr_scale gThreeQuarters rho)
  · exact bt3_gEq_trans (qb0_mTr_congr h4) (qb0_mTr_scale gQuarter (mMul QB0.Sigma_op rho))

theorem bitVolume_invariant : bitVolume_invariant_stmt := by
  intro rho
  unfold bVolume
  refine bt3_gEq_trans
    (qb0_mTr_congr (qb0_mMul_congr (bt3_mEq_refl PR) (twirl2T_formula rho))) ?_
  exact trPR_rhsMap rho

end AT2

end Qubiticks
