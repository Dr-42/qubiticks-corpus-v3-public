import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Spec
import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Group
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Expand_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - auxiliary proof file: linearity of the 2T
twirl and of the projector-combination map, plus the sixteen basis rows.

The symbolic twirl identity is closed by the elementary-unit extension lemma
QB0.lin_ext: both maps are additive, homogeneous and vanish on zero, and they
agree on the sixteen matrix units E_unit k l.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace Qubiticks

namespace AT2

open QB0

/-! ### Matrix algebra helpers -/

theorem mScale_mAdd (c : GaussianRat) (A B : Mat4) :
    mEq (mScale c (mAdd A B)) (mAdd (mScale c A) (mScale c B)) := by
  intro i j
  exact bt3_gMul_distrib_l c (A i j) (B i j)

theorem mScale_mZero (c : GaussianRat) : mEq (mScale c (mZero 4)) (mZero 4) := by
  intro i j
  exact bt3_gMul_zero_r c

theorem mScale_gZero (A : Mat4) : mEq (mScale gZero A) (mZero 4) := by
  intro i j
  exact bt3_gMul_zero_l (A i j)

theorem mScale_scale (c d : GaussianRat) (A : Mat4) :
    mEq (mScale c (mScale d A)) (mScale (gMul c d) A) :=
  bt3_mEq_symm (qb0_mScale_assoc c d A)

theorem mAdd_mid (A B C D : Mat4) :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd (mAdd A C) (mAdd B D)) := by
  intro i j
  exact qb0_gAdd_mid (A i j) (B i j) (C i j) (D i j)

/-! ### Linearity of a single conjugation by U tensor U -/

theorem ad2T_add (U : Mat2) (X Y : Mat4) :
    mEq (ad2T U (mAdd X Y)) (mAdd (ad2T U X) (ad2T U Y)) := by
  unfold ad2T
  refine bt3_mEq_trans
    (qb0_mMul_congr (qb0_mMul_add_r (tensorSq U) X Y) (bt3_mEq_refl (dagger (tensorSq U))))
    ?_
  exact qb0_mMul_add_l (mMul (tensorSq U) X) (mMul (tensorSq U) Y)
    (dagger (tensorSq U))

theorem ad2T_scale (U : Mat2) (c : GaussianRat) (X : Mat4) :
    mEq (ad2T U (mScale c X)) (mScale c (ad2T U X)) := by
  unfold ad2T
  refine bt3_mEq_trans
    (qb0_mMul_congr
      (qb0_mMul_scale_m_r c (tensorSq U) X)
      (bt3_mEq_refl (dagger (tensorSq U))))
    ?_
  exact qb0_mMul_scale_m_l c (mMul (tensorSq U) X) (dagger (tensorSq U))

theorem ad2T_congr (U : Mat2) {X Y : Mat4} (h : mEq X Y) :
    mEq (ad2T U X) (ad2T U Y) :=
  qb0_mMul_congr (qb0_mMul_congr (bt3_mEq_refl (tensorSq U)) h)
    (bt3_mEq_refl (dagger (tensorSq U)))

theorem ad2T_zero (U : Mat2) : mEq (ad2T U (mZero 4)) (mZero 4) := by
  unfold ad2T
  refine bt3_mEq_trans
    (qb0_mMul_congr (qb0_mMul_zero_r (tensorSq U))
      (bt3_mEq_refl (dagger (tensorSq U))))
    ?_
  exact qb0_mMul_zero_l (dagger (tensorSq U))

/-! ### Finite sums of conjugations over a fixed list of group elements -/

theorem mSum_map_ad2T_add (L : List Mat2) (X Y : Mat4) :
    mEq (mSum 4 (L.map (fun U => ad2T U (mAdd X Y))))
      (mAdd (mSum 4 (L.map (fun U => ad2T U X)))
            (mSum 4 (L.map (fun U => ad2T U Y)))) := by
  refine bt3_mEq_trans
    (qb0_mSum_map_congr L
      (fun U => ad2T U (mAdd X Y))
      (fun U => mAdd (ad2T U X) (ad2T U Y))
      (fun U => ad2T_add U X Y))
    ?_
  exact qb0_mSum_map2_add L (fun U => ad2T U X) (fun U => ad2T U Y)

theorem mSum_map_ad2T_scale (L : List Mat2) (c : GaussianRat) (X : Mat4) :
    mEq (mSum 4 (L.map (fun U => ad2T U (mScale c X))))
      (mScale c (mSum 4 (L.map (fun U => ad2T U X)))) := by
  have hmap : (L.map (fun U => ad2T U X)).map (mScale c)
      = L.map (fun U => mScale c (ad2T U X)) :=
    qb0_map_map L (fun U => ad2T U X) (mScale c)
  refine bt3_mEq_trans
    (qb0_mSum_map_congr L
      (fun U => ad2T U (mScale c X))
      (fun U => mScale c (ad2T U X))
      (fun U => ad2T_scale U c X))
    ?_
  have h := bt3_mEq_symm (bt3_mScale_mSum c (L.map (fun U => ad2T U X)))
  rw [hmap] at h
  exact h

theorem mSum_map_ad2T_zero (L : List Mat2) :
    mEq (mSum 4 (L.map (fun U => ad2T U (mZero 4)))) (mZero 4) :=
  qb0_mSum_map_zero L (fun U => ad2T U (mZero 4)) (fun U => ad2T_zero U)

/-! ### Linearity of the exact 2T twirl -/

theorem twirl2T_add (X Y : Mat4) :
    mEq (twirl2T (mAdd X Y)) (mAdd (twirl2T X) (twirl2T Y)) := by
  unfold twirl2T
  refine bt3_mEq_trans
    (qb0_mScale_congr (bt3_gEq_refl gTwentyFourth)
      (mSum_map_ad2T_add twoTList X Y))
    ?_
  exact mScale_mAdd gTwentyFourth
    (mSum 4 (twoTList.map (fun U => ad2T U X)))
    (mSum 4 (twoTList.map (fun U => ad2T U Y)))

theorem twirl2T_scale (c : GaussianRat) (X : Mat4) :
    mEq (twirl2T (mScale c X)) (mScale c (twirl2T X)) := by
  unfold twirl2T
  refine bt3_mEq_trans
    (qb0_mScale_congr (bt3_gEq_refl gTwentyFourth)
      (mSum_map_ad2T_scale twoTList c X))
    ?_
  refine bt3_mEq_trans
    (bt3_mEq_symm (qb0_mScale_assoc gTwentyFourth c
      (mSum 4 (twoTList.map (fun U => ad2T U X)))))
    ?_
  refine bt3_mEq_trans
    (qb0_mScale_congr (bt3_gMul_comm_l gTwentyFourth c)
      (bt3_mEq_refl (mSum 4 (twoTList.map (fun U => ad2T U X)))))
    ?_
  exact qb0_mScale_assoc c gTwentyFourth
    (mSum 4 (twoTList.map (fun U => ad2T U X)))

theorem twirl2T_congr {X Y : Mat4} (h : mEq X Y) :
    mEq (twirl2T X) (twirl2T Y) := by
  unfold twirl2T
  refine qb0_mScale_congr (bt3_gEq_refl gTwentyFourth) ?_
  exact qb0_mSum_map_congr twoTList
    (fun U => ad2T U X) (fun U => ad2T U Y) (fun U => ad2T_congr U h)

theorem twirl2T_zero : mEq (twirl2T (mZero 4)) (mZero 4) := by
  unfold twirl2T
  refine bt3_mEq_trans
    (qb0_mScale_congr (bt3_gEq_refl gTwentyFourth)
      (mSum_map_ad2T_zero twoTList))
    ?_
  exact mScale_mZero gTwentyFourth

/-! ### The projector-combination map R(rho) -/

/-- The first trace entering the twirl right hand side. -/
def trPR (rho : Mat4) : GaussianRat := tr4 (mMul PR rho)

/-- The second trace entering the twirl right hand side. -/
def trPV (rho : Mat4) : GaussianRat := tr4 (mMul PV rho)

/-- The right hand side of the 2T twirl formula. -/
def rhsMap (rho : Mat4) : Mat4 :=
  mAdd
    (mScale (gMul gThird (trPR rho)) PR)
    (mScale (trPV rho) PV)

theorem rhsMap_congr {X Y : Mat4} (h : mEq X Y) :
    mEq (rhsMap X) (rhsMap Y) := by
  unfold rhsMap
  have hR : gEq (trPR X) (trPR Y) :=
    qb0_mTr_congr (qb0_mMul_congr (bt3_mEq_refl PR) h)
  have hV : gEq (trPV X) (trPV Y) :=
    qb0_mTr_congr (qb0_mMul_congr (bt3_mEq_refl PV) h)
  exact qb0_mAdd_congr
    (qb0_mScale_congr (bt3_gMul_congr (bt3_gEq_refl gThird) hR) (bt3_mEq_refl PR))
    (qb0_mScale_congr hV (bt3_mEq_refl PV))

theorem rhsMap_add (X Y : Mat4) :
    mEq (rhsMap (mAdd X Y)) (mAdd (rhsMap X) (rhsMap Y)) := by
  unfold rhsMap
  have htrR : gEq (trPR (mAdd X Y)) (gAdd (trPR X) (trPR Y)) :=
    bt3_gEq_trans
      (qb0_mTr_congr (qb0_mMul_add_r PR X Y))
      (qb0_mTr_add (mMul PR X) (mMul PR Y))
  have htrV : gEq (trPV (mAdd X Y)) (gAdd (trPV X) (trPV Y)) :=
    bt3_gEq_trans
      (qb0_mTr_congr (qb0_mMul_add_r PV X Y))
      (qb0_mTr_add (mMul PV X) (mMul PV Y))
  have hcoefR : gEq (gMul gThird (trPR (mAdd X Y)))
      (gAdd (gMul gThird (trPR X)) (gMul gThird (trPR Y))) :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl gThird) htrR)
      (bt3_gMul_distrib_l gThird (trPR X) (trPR Y))
  have htermR : mEq
      (mScale (gMul gThird (trPR (mAdd X Y))) PR)
      (mAdd (mScale (gMul gThird (trPR X)) PR) (mScale (gMul gThird (trPR Y)) PR)) :=
    bt3_mEq_trans
      (qb0_mScale_congr hcoefR (bt3_mEq_refl PR))
      (qb0_mScale_distrib (gMul gThird (trPR X)) (gMul gThird (trPR Y)) PR)
  have htermV : mEq
      (mScale (trPV (mAdd X Y)) PV)
      (mAdd (mScale (trPV X) PV) (mScale (trPV Y) PV)) :=
    bt3_mEq_trans
      (qb0_mScale_congr htrV (bt3_mEq_refl PV))
      (qb0_mScale_distrib (trPV X) (trPV Y) PV)
  exact bt3_mEq_trans (qb0_mAdd_congr htermR htermV)
    (mAdd_mid
      (mScale (gMul gThird (trPR X)) PR)
      (mScale (gMul gThird (trPR Y)) PR)
      (mScale (trPV X) PV) (mScale (trPV Y) PV))

theorem rhsMap_scale (c : GaussianRat) (X : Mat4) :
    mEq (rhsMap (mScale c X)) (mScale c (rhsMap X)) := by
  unfold rhsMap
  have htrR : gEq (trPR (mScale c X)) (gMul c (trPR X)) :=
    bt3_gEq_trans
      (qb0_mTr_congr (qb0_mMul_scale_m_r c PR X))
      (qb0_mTr_scale c (mMul PR X))
  have htrV : gEq (trPV (mScale c X)) (gMul c (trPV X)) :=
    bt3_gEq_trans
      (qb0_mTr_congr (qb0_mMul_scale_m_r c PV X))
      (qb0_mTr_scale c (mMul PV X))
  have hcoefR : gEq (gMul gThird (trPR (mScale c X)))
      (gMul c (gMul gThird (trPR X))) :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl gThird) htrR)
      (qb0_gMul_swap_assoc gThird c (trPR X))
  have htermR : mEq
      (mScale (gMul gThird (trPR (mScale c X))) PR)
      (mScale c (mScale (gMul gThird (trPR X)) PR)) :=
    bt3_mEq_trans
      (qb0_mScale_congr hcoefR (bt3_mEq_refl PR))
      (qb0_mScale_assoc c (gMul gThird (trPR X)) PR)
  have htermV : mEq
      (mScale (trPV (mScale c X)) PV)
      (mScale c (mScale (trPV X) PV)) :=
    bt3_mEq_trans
      (qb0_mScale_congr htrV (bt3_mEq_refl PV))
      (qb0_mScale_assoc c (trPV X) PV)
  exact bt3_mEq_trans (qb0_mAdd_congr htermR htermV)
    (bt3_mEq_symm (mScale_mAdd c
      (mScale (gMul gThird (trPR X)) PR) (mScale (trPV X) PV)))

theorem rhsMap_zero : mEq (rhsMap (mZero 4)) (mZero 4) := by
  unfold rhsMap
  have htrR : gEq (trPR (mZero 4)) gZero :=
    bt3_gEq_trans (qb0_mTr_congr (qb0_mMul_zero_r PR)) qb0_mTr_zero
  have htrV : gEq (trPV (mZero 4)) gZero :=
    bt3_gEq_trans (qb0_mTr_congr (qb0_mMul_zero_r PV)) qb0_mTr_zero
  have hcoefR : gEq (gMul gThird (trPR (mZero 4))) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl gThird) htrR)
      (bt3_gMul_zero_r gThird)
  have htermR : mEq
      (mScale (gMul gThird (trPR (mZero 4))) PR) (mZero 4) :=
    bt3_mEq_trans
      (qb0_mScale_congr hcoefR (bt3_mEq_refl PR))
      (mScale_gZero PR)
  have htermV : mEq
      (mScale (trPV (mZero 4)) PV) (mZero 4) :=
    bt3_mEq_trans
      (qb0_mScale_congr htrV (bt3_mEq_refl PV))
      (mScale_gZero PV)
  exact bt3_mEq_trans (qb0_mAdd_congr htermR htermV)
    (qb0_mAdd_zero_m (mZero 4))

/-! ### The sixteen basis rows -/

theorem twirl2T_basis_agree :
    ∀ k l : Fin 4, mEq (twirl2T (E_unit k l)) (rhsMap (E_unit k l)) := by
  have hall : ∀ k l : Fin 4,
      QB0.mEqB (twirl2T (E_unit k l)) (rhsMap (E_unit k l)) = true := by
    decide
  intro k l
  exact (QB0.mEqB_iff _ _).mp (hall k l)

/-! ### The symbolic twirl identity -/

theorem twirl2T_formula : twirl2T_formula_stmt := by
  intro rho
  have h := lin_ext
    (L1 := twirl2T) (L2 := rhsMap)
    twirl2T_congr rhsMap_congr
    twirl2T_add rhsMap_add
    twirl2T_scale rhsMap_scale
    twirl2T_zero rhsMap_zero
    twirl2T_basis_agree rho
  exact h

end AT2

end Qubiticks
