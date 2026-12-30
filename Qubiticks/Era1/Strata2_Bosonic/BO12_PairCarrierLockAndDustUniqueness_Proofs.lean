import Qubiticks.Era1.Strata2_Bosonic.BO12_PairCarrierLockAndDustUniqueness_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.12 — PROOFS.

Three theorems: the pair-carrier mean-field lock (§1), the universal
general-N cone-vertex Schur theorem with the Kirchhoff spanning-tree
invariance (§2), and the k-attachment quotient spectrum with the k=1
pressureless dust uniqueness (§3).  Every identity is division-free: the
symbolic identities are cleared against exact denominators and certified by
the RingKit reflection, the matrix algebra rides the QB0 linear toolkit, and
the concrete matrix and number checks close by kernel decision.  No choice.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO12

open Qubiticks

open Qubiticks.RingKit


/-! ## Section 1: the pair-carrier mean-field lock, the first card of BO.12 -/

/-! ### Part 1 — the universal lock -/

/-- The identity contracts on the right: `rho * I4 = rho`. -/
theorem p1_mMul_I4 (rho : Mat4) : mEq (mMul rho I4) rho := by
  intro i j
  have h0 : gEq (I4 j j) gOne := by
    have e : I4 j j = gOne := by simp [I4, mOne]
    rw [e]
    exact bt3_gEq_refl gOne
  have hz : ∀ l, l ≠ j → gEq (I4 l j) gZero := by
    intro l hl
    have e : I4 l j = gZero := by simp [I4, mOne, hl]
    rw [e]
    exact bt3_gEq_refl gZero
  exact bt3_gEq_trans
    (bt3_mMul_one_col rho I4 i j j gOne h0 hz)
    (bt3_gMul_one_r (rho i j))

/-- The universal lock: the carrier block traces to the first carrier share
times the state trace plus the second carrier share times the vector share. -/
theorem p1_lock (rho : Mat4) (Lij dij : RatV3) :
    gEq
      (tr4 (mMul rho (pairCarrierBlk Lij dij)))
      (gAdd
        (gMul (gOfRat Lij) (tr4 rho))
        (gMul (gOfRat dij) (tr4 (mMul rho PiV)))) := by
  -- (a) distribute on the right and pull the scalars out
  have hstep : mEq
      (mMul rho (pairCarrierBlk Lij dij))
      (mAdd
        (mScale (gOfRat Lij) (mMul rho I4))
        (mScale (gOfRat dij) (mMul rho PiV))) :=
    bt3_mEq_trans
      (QB0.qb0_mMul_add_r rho (mScale (gOfRat Lij) I4)
        (mScale (gOfRat dij) PiV))
      (QB0.qb0_mAdd_congr
        (QB0.qb0_mMul_scale_m_r (gOfRat Lij) rho I4)
        (QB0.qb0_mMul_scale_m_r (gOfRat dij) rho PiV))
  -- (b) trace congruence, additivity, scalar pull-out
  have h2 : gEq
      (tr4 (mMul rho (pairCarrierBlk Lij dij)))
      (tr4
        (mAdd
          (mScale (gOfRat Lij) (mMul rho I4))
          (mScale (gOfRat dij) (mMul rho PiV)))) :=
    QB0.qb0_mTr_congr hstep
  have h3 : gEq
      (tr4
        (mAdd
          (mScale (gOfRat Lij) (mMul rho I4))
          (mScale (gOfRat dij) (mMul rho PiV))))
      (gAdd
        (tr4 (mScale (gOfRat Lij) (mMul rho I4)))
        (tr4 (mScale (gOfRat dij) (mMul rho PiV)))) :=
    QB0.qb0_mTr_add (mScale (gOfRat Lij) (mMul rho I4))
      (mScale (gOfRat dij) (mMul rho PiV))
  -- (c) the identity contraction inside the first trace
  have h4 : gEq
      (tr4 (mScale (gOfRat Lij) (mMul rho I4)))
      (gMul (gOfRat Lij) (tr4 rho)) :=
    bt3_gEq_trans
      (QB0.qb0_mTr_scale (gOfRat Lij) (mMul rho I4))
      (bt3_gMul_congr (bt3_gEq_refl _) (QB0.qb0_mTr_congr (p1_mMul_I4 rho)))
  have h5 : gEq
      (tr4 (mScale (gOfRat dij) (mMul rho PiV)))
      (gMul (gOfRat dij) (tr4 (mMul rho PiV))) :=
    QB0.qb0_mTr_scale (gOfRat dij) (mMul rho PiV)
  exact bt3_gEq_trans h2
    (bt3_gEq_trans h3 (bt3_gAdd_congr h4 h5))

/-! ### Part 2 — the Werner instantiation -/

/-- The concrete reflection trace. -/
theorem p2_tr4_PiR : gEq (tr4 PiR) (gOfRat qThree) := by decide

/-- The concrete vector trace. -/
theorem p2_tr4_PiV : gEq (tr4 PiV) (gOfRat qOne) := by decide

/-- The concrete mixed trace. -/
theorem p2_tr4_PiR_PiV : gEq (tr4 (mMul PiR PiV)) gZero := by decide

/-- The concrete vector square trace. -/
theorem p2_tr4_PiV_PiV : gEq (tr4 (mMul PiV PiV)) gOne := by decide

/-- The Werner state has unit trace. -/
theorem p2_rhoW_tr (p : RatV3) : gEq (tr4 (rhoW p)) gOne := by
  have h1 : gEq
      (tr4 (rhoW p))
      (gAdd
        (gMul (gOfRat (qMul qThird (qSub qOne p))) (gOfRat qThree))
        (gMul (gOfRat p) (gOfRat qOne))) :=
    bt3_gEq_trans
      (QB0.qb0_mTr_add
        (mScale (gOfRat (qMul qThird (qSub qOne p))) PiR)
        (mScale (gOfRat p) PiV))
      (bt3_gAdd_congr
        (bt3_gEq_trans
          (QB0.qb0_mTr_scale (gOfRat (qMul qThird (qSub qOne p))) PiR)
          (bt3_gMul_congr (bt3_gEq_refl _) p2_tr4_PiR))
        (bt3_gEq_trans
          (QB0.qb0_mTr_scale (gOfRat p) PiV)
          (bt3_gMul_congr (bt3_gEq_refl _) p2_tr4_PiV)))
  have h2 : gEq
      (gAdd
        (gMul (gOfRat (qMul qThird (qSub qOne p))) (gOfRat qThree))
        (gMul (gOfRat p) (gOfRat qOne)))
      (gOfRat
        (qAdd
          (qMul (qMul qThird (qSub qOne p)) qThree)
          (qMul p qOne))) :=
    bt3_gEq_trans
      (bt3_gAdd_congr
        (QB2.qb2_gMul_gOfRat (qMul qThird (qSub qOne p)) qThree)
        (QB2.qb2_gMul_gOfRat p qOne))
      (gadd_ofRat
        (qMul (qMul qThird (qSub qOne p)) qThree)
        (qMul p qOne))
  have hmul : qEq (qMul (qMul qThird (qSub qOne p)) qThree) (qSub qOne p) :=
    qEq_trans
      (qMul_assoc qThird (qSub qOne p) qThree)
      (qEq_trans
        (qEq_congr_mul (qEq_refl qThird) (qMul_comm (qSub qOne p) qThree))
        (qEq_trans
          (qEq_symm (qMul_assoc qThird qThree (qSub qOne p)))
          (qEq_trans
            (qEq_congr_mul
              (show qEq (qMul qThird qThree) qOne from by decide)
              (qEq_refl (qSub qOne p)))
            (qEq_trans
              (qMul_comm qOne (qSub qOne p))
              (qMul_one (qSub qOne p))))))
  have hstep1 : qEq
      (qAdd
        (qMul (qMul qThird (qSub qOne p)) qThree)
        (qMul p qOne))
      (qAdd (qSub qOne p) (qMul p qOne)) :=
    qEq_congr_add hmul (qEq_refl _)
  have hstep3 : qEq (qAdd (qSub qOne p) (qMul p qOne)) (qOfInt 1) :=
    qRing_eq (fun i => if i = 0 then p else qZero)
      (RExpr.add
        (RExpr.sub (RExpr.const 1) (RExpr.var 0))
        (RExpr.mul (RExpr.var 0) (RExpr.const 1)))
      (RExpr.const 1) rfl
  have h3 : qEq
      (qAdd
        (qMul (qMul qThird (qSub qOne p)) qThree)
        (qMul p qOne))
      qOne :=
    qEq_trans hstep1 (qEq_trans hstep3 (by decide))
  exact bt3_gEq_trans h1
    (bt3_gEq_trans h2 (QB2.qb2_gOfRat_congr h3))

/-- The Werner state's vector share is `p`. -/
theorem p2_rhoW_trV (p : RatV3) : gEq (tr4 (mMul (rhoW p) PiV)) (gOfRat p) := by
  have hstep : mEq
      (mMul (rhoW p) PiV)
      (mAdd
        (mScale (gOfRat (qMul qThird (qSub qOne p))) (mMul PiR PiV))
        (mScale (gOfRat p) (mMul PiV PiV))) :=
    bt3_mEq_trans
      (QB0.qb0_mMul_add_l
        (mScale (gOfRat (qMul qThird (qSub qOne p))) PiR)
        (mScale (gOfRat p) PiV) PiV)
      (QB0.qb0_mAdd_congr
        (QB0.qb0_mMul_scale_m_l (gOfRat (qMul qThird (qSub qOne p))) PiR PiV)
        (QB0.qb0_mMul_scale_m_l (gOfRat p) PiV PiV))
  have h1 : gEq
      (tr4 (mMul (rhoW p) PiV))
      (gAdd
        (gMul (gOfRat (qMul qThird (qSub qOne p))) gZero)
        (gMul (gOfRat p) gOne)) :=
    bt3_gEq_trans
      (QB0.qb0_mTr_congr hstep)
      (bt3_gEq_trans
        (QB0.qb0_mTr_add
          (mScale (gOfRat (qMul qThird (qSub qOne p))) (mMul PiR PiV))
          (mScale (gOfRat p) (mMul PiV PiV)))
        (bt3_gAdd_congr
          (bt3_gEq_trans
            (QB0.qb0_mTr_scale
              (gOfRat (qMul qThird (qSub qOne p))) (mMul PiR PiV))
            (bt3_gMul_congr (bt3_gEq_refl _) p2_tr4_PiR_PiV))
          (bt3_gEq_trans
            (QB0.qb0_mTr_scale (gOfRat p) (mMul PiV PiV))
            (bt3_gMul_congr (bt3_gEq_refl _) p2_tr4_PiV_PiV))))
  exact bt3_gEq_trans h1
    (bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gMul_zero_r _) (bt3_gMul_one_r _))
      (bt3_gAdd_zero_l _))

/-- The Werner instantiation of the lock: the first share plus `p` times the
second share. -/
theorem p2_werner (Lij dij p : RatV3) :
    gEq
      (tr4 (mMul (rhoW p) (pairCarrierBlk Lij dij)))
      (gAdd (gOfRat Lij) (gMul (gOfRat p) (gOfRat dij))) := by
  have hlock : gEq
      (tr4 (mMul (rhoW p) (pairCarrierBlk Lij dij)))
      (gAdd
        (gMul (gOfRat Lij) (tr4 (rhoW p)))
        (gMul (gOfRat dij) (tr4 (mMul (rhoW p) PiV)))) :=
    p1_lock (rhoW p) Lij dij
  have hsub : gEq
      (gAdd
        (gMul (gOfRat Lij) (tr4 (rhoW p)))
        (gMul (gOfRat dij) (tr4 (mMul (rhoW p) PiV))))
      (gAdd (gOfRat Lij) (gMul (gOfRat p) (gOfRat dij))) :=
    bt3_gAdd_congr
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (p2_rhoW_tr p))
        (bt3_gMul_one_r _))
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (p2_rhoW_trV p))
        (bt3_gEq_trans
          (QB2.qb2_gMul_gOfRat dij p)
          (bt3_gEq_trans
            (QB2.qb2_gOfRat_congr (qMul_comm dij p))
            (bt3_gEq_symm (QB2.qb2_gMul_gOfRat p dij)))))
  exact bt3_gEq_trans hlock hsub

/-! ### Part 3 — the rung-1 instantiation -/

/-- The rung-1 diagonal entry at the upper pair of sites. -/
theorem p3_if00 (rz : RatV3) :
    iotaFut qZero qZero rz (0 : Fin 4) (0 : Fin 4)
      = gOfRat (qMul qQuarter (qAdd qOne rz)) := rfl

/-- The concrete entrywise products for the rung-1 vector trace. -/
theorem p3_mN_00 (rx ry rz : RatV3) :
    gEq (mMul (iotaFut rx ry rz) PiV 0 0) gZero := by
  simp only [mMul, bt3_finRange4, List.foldr]
  rw [show iotaFut rx ry rz 0 1 = gZero from rfl,
    show iotaFut rx ry rz 0 3 = gZero from rfl]
  have t0 : gEq (gMul (iotaFut rx ry rz 0 0) (PiV 0 0)) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl _) (by decide))
      (bt3_gMul_zero_r _)
  have t1 : gEq (gMul gZero (PiV 1 0)) gZero := bt3_gMul_zero_l _
  have t2 : gEq (gMul (iotaFut rx ry rz 0 2) (PiV 2 0)) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl _) (by decide))
      (bt3_gMul_zero_r _)
  have t3 : gEq
      (gAdd (gMul gZero (PiV 3 0)) gZero)
      gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_r _) (bt3_gMul_zero_l _)
  have i2 : gEq
      (gAdd
        (gMul (iotaFut rx ry rz 0 2) (PiV 2 0))
        (gAdd (gMul gZero (PiV 3 0)) gZero))
      gZero :=
    bt3_gEq_trans (bt3_gAdd_congr t2 t3) (bt3_gAdd_zero_l gZero)
  have i1 : gEq
      (gAdd
        (gMul gZero (PiV 1 0))
        (gAdd
          (gMul (iotaFut rx ry rz 0 2) (PiV 2 0))
          (gAdd (gMul gZero (PiV 3 0)) gZero)))
      gZero :=
    bt3_gEq_trans (bt3_gAdd_congr t1 i2) (bt3_gAdd_zero_l gZero)
  exact bt3_gEq_trans (bt3_gAdd_congr t0 i1) (bt3_gAdd_zero_l gZero)

theorem p3_mN_11 (rx ry rz : RatV3) :
    gEq (mMul (iotaFut rx ry rz) PiV 1 1)
      (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf) := by
  simp only [mMul, bt3_finRange4, List.foldr]
  rw [show iotaFut rx ry rz 1 0 = gZero from rfl,
    show iotaFut rx ry rz 1 2 = gZero from rfl,
    show iotaFut rx ry rz 1 1
      = gOfRat (qMul qQuarter (qAdd qOne rz)) from rfl]
  have t0 : gEq (gMul gZero (PiV 0 1)) gZero := bt3_gMul_zero_l _
  have tT : gEq
      (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) (PiV 1 1))
      (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf) :=
    bt3_gMul_congr (bt3_gEq_refl _) (by decide)
  have t2 : gEq (gMul gZero (PiV 2 1)) gZero := bt3_gMul_zero_l _
  have t3 : gEq
      (gAdd (gMul (iotaFut rx ry rz 1 3) (PiV 3 1)) gZero)
      gZero :=
    bt3_gEq_trans
      (bt3_gAdd_congr
        (bt3_gEq_trans
          (bt3_gMul_congr (bt3_gEq_refl _) (by decide))
          (bt3_gMul_zero_r _))
        (bt3_gEq_refl gZero))
      (bt3_gAdd_zero_r _)
  have i23 : gEq
      (gAdd
        (gMul gZero (PiV 2 1))
        (gAdd (gMul (iotaFut rx ry rz 1 3) (PiV 3 1)) gZero))
      gZero :=
    bt3_gEq_trans (bt3_gAdd_congr t2 t3) (bt3_gAdd_zero_l gZero)
  have i1T : gEq
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) (PiV 1 1))
        (gAdd
          (gMul gZero (PiV 2 1))
          (gAdd (gMul (iotaFut rx ry rz 1 3) (PiV 3 1)) gZero)))
      (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf) :=
    bt3_gEq_trans
      (bt3_gAdd_congr tT i23)
      (bt3_gAdd_zero_r _)
  exact bt3_gEq_trans (bt3_gAdd_congr t0 i1T) (bt3_gAdd_zero_l _)

theorem p3_mN_22 (rx ry rz : RatV3) :
    gEq (mMul (iotaFut rx ry rz) PiV 2 2)
      (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf) := by
  simp only [mMul, bt3_finRange4, List.foldr]
  rw [show iotaFut rx ry rz 2 1 = gZero from rfl,
    show iotaFut rx ry rz 2 3 = gZero from rfl,
    show iotaFut rx ry rz 2 2
      = gOfRat (qMul qQuarter (qSub qOne rz)) from rfl]
  have t0 : gEq (gMul (iotaFut rx ry rz 2 0) (PiV 0 2)) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl _) (by decide))
      (bt3_gMul_zero_r _)
  have t1 : gEq (gMul gZero (PiV 1 2)) gZero := bt3_gMul_zero_l _
  have tT : gEq
      (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) (PiV 2 2))
      (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf) :=
    bt3_gMul_congr (bt3_gEq_refl _) (by decide)
  have t3 : gEq
      (gAdd (gMul gZero (PiV 3 2)) gZero)
      gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_r _) (bt3_gMul_zero_l _)
  have i3T : gEq
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) (PiV 2 2))
        (gAdd (gMul gZero (PiV 3 2)) gZero))
      (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf) :=
    bt3_gEq_trans (bt3_gAdd_congr tT t3) (bt3_gAdd_zero_r _)
  have i1T : gEq
      (gAdd
        (gMul gZero (PiV 1 2))
        (gAdd
          (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) (PiV 2 2))
          (gAdd (gMul gZero (PiV 3 2)) gZero)))
      (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf) :=
    bt3_gEq_trans
      (bt3_gAdd_congr t1 i3T)
      (bt3_gAdd_zero_l _)
  exact bt3_gEq_trans (bt3_gAdd_congr t0 i1T) (bt3_gAdd_zero_l _)

theorem p3_mN_33 (rx ry rz : RatV3) :
    gEq (mMul (iotaFut rx ry rz) PiV 3 3) gZero := by
  simp only [mMul, bt3_finRange4, List.foldr]
  rw [show iotaFut rx ry rz 3 0 = gZero from rfl,
    show iotaFut rx ry rz 3 2 = gZero from rfl]
  have t0 : gEq (gMul gZero (PiV 0 3)) gZero := bt3_gMul_zero_l _
  have t1 : gEq (gMul (iotaFut rx ry rz 3 1) (PiV 1 3)) gZero :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl _) (by decide))
      (bt3_gMul_zero_r _)
  have t2 : gEq (gMul gZero (PiV 2 3)) gZero := bt3_gMul_zero_l _
  have t3 : gEq
      (gAdd (gMul (iotaFut rx ry rz 3 3) (PiV 3 3)) gZero)
      gZero :=
    bt3_gEq_trans
      (bt3_gAdd_congr
        (bt3_gEq_trans
          (bt3_gMul_congr (bt3_gEq_refl _) (by decide))
          (bt3_gMul_zero_r _))
        (bt3_gEq_refl gZero))
      (bt3_gAdd_zero_r _)
  have i2 : gEq
      (gAdd
        (gMul gZero (PiV 2 3))
        (gAdd (gMul (iotaFut rx ry rz 3 3) (PiV 3 3)) gZero))
      gZero :=
    bt3_gEq_trans (bt3_gAdd_congr t2 t3) (bt3_gAdd_zero_l gZero)
  have i1 : gEq
      (gAdd
        (gMul (iotaFut rx ry rz 3 1) (PiV 1 3))
        (gAdd
          (gMul gZero (PiV 2 3))
          (gAdd (gMul (iotaFut rx ry rz 3 3) (PiV 3 3)) gZero)))
      gZero :=
    bt3_gEq_trans (bt3_gAdd_congr t1 i2) (bt3_gAdd_zero_l gZero)
  exact bt3_gEq_trans (bt3_gAdd_congr t0 i1) (bt3_gAdd_zero_l gZero)

/-- The rational collapse for the rung-1 vector trace:
`(1/4)(1+rz)(1/2) + (1/4)(1-rz)(1/2) = 1/4`. -/
theorem p3_rationalB (rz : RatV3) :
    qEq
      (qAdd
        (qMul (qMul qQuarter (qAdd qOne rz)) qHalf)
        (qMul (qMul qQuarter (qSub qOne rz)) qHalf))
      (qMul qQuarter qOne) :=
  qEq_trans
    (qEq_congr_add
      (qMul_comm (qMul qQuarter (qAdd qOne rz)) qHalf)
      (qMul_comm (qMul qQuarter (qSub qOne rz)) qHalf))
    (qEq_trans
      (qEq_symm
        (qMul_distrib qHalf
          (qMul qQuarter (qAdd qOne rz))
          (qMul qQuarter (qSub qOne rz))))
      (qEq_trans
        (qEq_congr_mul (qEq_refl qHalf)
          (qEq_symm
            (qMul_distrib qQuarter (qAdd qOne rz) (qSub qOne rz))))
        (qEq_trans
          (qEq_congr_mul (qEq_refl qHalf)
            (qEq_congr_mul (qEq_refl qQuarter)
              (qRing_eq (fun i => if i = 0 then rz else qZero)
                (RExpr.add
                  (RExpr.add (RExpr.const 1) (RExpr.var 0))
                  (RExpr.sub (RExpr.const 1) (RExpr.var 0)))
                (RExpr.const 2) rfl)))
          (show qEq
              (qMul qHalf (qMul qQuarter (qOfInt 2)))
              (qMul qQuarter qOne) from by decide))))

/-- The rung-1 lift has unit trace. -/
theorem p3_iotaFut_tr (rx ry rz : RatV3) : gEq (tr4 (iotaFut rx ry rz)) gOne := by
  simp only [iotaFut, QB8.rung1, tr4, mTr, bt3_finRange4, List.foldr]
  have k1 : gEq
      (gAdd (gOfRat (qMul qQuarter (qSub qOne rz))) gZero)
      (gOfRat (qMul qQuarter (qSub qOne rz))) :=
    bt3_gAdd_zero_r _
  have k2 : gEq
      (gAdd
        (gOfRat (qMul qQuarter (qSub qOne rz)))
        (gOfRat (qMul qQuarter (qSub qOne rz))))
      (gOfRat
        (qAdd
          (qMul qQuarter (qSub qOne rz))
          (qMul qQuarter (qSub qOne rz)))) :=
    gadd_ofRat _ _
  have k3 : gEq
      (gAdd
        (gOfRat (qMul qQuarter (qAdd qOne rz)))
        (gAdd
          (gOfRat (qMul qQuarter (qSub qOne rz)))
          (gAdd
            (gOfRat (qMul qQuarter (qSub qOne rz)))
            gZero)))
      (gOfRat
        (qAdd
          (qMul qQuarter (qAdd qOne rz))
          (qAdd
            (qMul qQuarter (qSub qOne rz))
            (qMul qQuarter (qSub qOne rz))))) :=
    bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gEq_trans
          (bt3_gAdd_congr (bt3_gEq_refl _) k1)
          k2))
      (gadd_ofRat _ _)
  have k4 : gEq
      (gAdd
        (gOfRat (qMul qQuarter (qAdd qOne rz)))
        (gAdd
          (gOfRat (qMul qQuarter (qAdd qOne rz)))
          (gAdd
            (gOfRat (qMul qQuarter (qSub qOne rz)))
            (gAdd
              (gOfRat (qMul qQuarter (qSub qOne rz)))
              gZero))))
      (gOfRat
        (qAdd
          (qMul qQuarter (qAdd qOne rz))
          (qAdd
            (qMul qQuarter (qAdd qOne rz))
            (qAdd
              (qMul qQuarter (qSub qOne rz))
              (qMul qQuarter (qSub qOne rz)))))) :=
    bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl _) k3)
      (gadd_ofRat _ _)
  have a1 : qEq
      (qAdd
        (qMul qQuarter (qAdd qOne rz))
        (qAdd
          (qMul qQuarter (qAdd qOne rz))
          (qAdd
            (qMul qQuarter (qSub qOne rz))
            (qMul qQuarter (qSub qOne rz)))))
      (qAdd
        (qAdd
          (qMul qQuarter (qAdd qOne rz))
          (qMul qQuarter (qAdd qOne rz)))
        (qAdd
          (qMul qQuarter (qSub qOne rz))
          (qMul qQuarter (qSub qOne rz)))) :=
    qEq_symm
      (qAdd_assoc
        (qMul qQuarter (qAdd qOne rz))
        (qMul qQuarter (qAdd qOne rz))
        (qAdd
          (qMul qQuarter (qSub qOne rz))
          (qMul qQuarter (qSub qOne rz))))
  have a2 : qEq
      (qAdd
        (qAdd
          (qMul qQuarter (qAdd qOne rz))
          (qMul qQuarter (qAdd qOne rz)))
        (qAdd
          (qMul qQuarter (qSub qOne rz))
          (qMul qQuarter (qSub qOne rz))))
      (qAdd
        (qMul qQuarter
          (qAdd (qAdd qOne rz) (qAdd qOne rz)))
        (qMul qQuarter
          (qAdd (qSub qOne rz) (qSub qOne rz)))) :=
    qEq_congr_add
      (qEq_symm
        (qMul_distrib qQuarter (qAdd qOne rz) (qAdd qOne rz)))
      (qEq_symm
        (qMul_distrib qQuarter (qSub qOne rz) (qSub qOne rz)))
  have a3 : qEq
      (qAdd
        (qMul qQuarter
          (qAdd (qAdd qOne rz) (qAdd qOne rz)))
        (qMul qQuarter
          (qAdd (qSub qOne rz) (qSub qOne rz))))
      (qMul qQuarter
        (qAdd
          (qAdd (qAdd qOne rz) (qAdd qOne rz))
          (qAdd (qSub qOne rz) (qSub qOne rz)))) :=
    qEq_symm
      (qMul_distrib qQuarter
        (qAdd (qAdd qOne rz) (qAdd qOne rz))
        (qAdd (qSub qOne rz) (qSub qOne rz)))
  have a4 : qEq
      (qAdd
        (qAdd (qAdd qOne rz) (qAdd qOne rz))
        (qAdd (qSub qOne rz) (qSub qOne rz)))
      (qOfInt 4) :=
    qRing_eq (fun i => if i = 0 then rz else qZero)
      (RExpr.add
        (RExpr.add
          (RExpr.add (RExpr.const 1) (RExpr.var 0))
          (RExpr.add (RExpr.const 1) (RExpr.var 0)))
        (RExpr.add
          (RExpr.sub (RExpr.const 1) (RExpr.var 0))
          (RExpr.sub (RExpr.const 1) (RExpr.var 0))))
      (RExpr.const 4) rfl
  have a5 : qEq
      (qMul qQuarter
        (qAdd
          (qAdd (qAdd qOne rz) (qAdd qOne rz))
          (qAdd (qSub qOne rz) (qSub qOne rz))))
      (qMul qQuarter (qOfInt 4)) :=
    qEq_congr_mul (qEq_refl qQuarter) a4
  have a6 : qEq (qMul qQuarter (qOfInt 4)) qOne := by decide
  have rq : qEq
      (qAdd
        (qMul qQuarter (qAdd qOne rz))
        (qAdd
          (qMul qQuarter (qAdd qOne rz))
          (qAdd
            (qMul qQuarter (qSub qOne rz))
            (qMul qQuarter (qSub qOne rz)))))
      qOne :=
    qEq_trans a1
      (qEq_trans a2
        (qEq_trans a3 (qEq_trans a5 a6)))
  exact bt3_gEq_trans k4 (QB2.qb2_gOfRat_congr rq)

/-- The rung-1 vector trace: the exact quarter vector coefficient. -/
theorem p3_iotaFut_trV (rx ry rz : RatV3) :
    gEq (tr4 (mMul (iotaFut rx ry rz) PiV))
      (gOfRat (qMul qQuarter qOne)) := by
  simp only [tr4, mTr, bt3_finRange4, List.foldr]
  have h00 := p3_mN_00 rx ry rz
  have h11 := p3_mN_11 rx ry rz
  have h22 := p3_mN_22 rx ry rz
  have h33 := p3_mN_33 rx ry rz
  have c3 : gEq
      (gAdd (mMul (iotaFut rx ry rz) PiV 3 3) gZero)
      gZero :=
    bt3_gEq_trans
      (bt3_gAdd_congr h33 (bt3_gEq_refl gZero))
      (bt3_gAdd_zero_l gZero)
  have c2 : gEq
      (gAdd
        (mMul (iotaFut rx ry rz) PiV 2 2)
        (gAdd
          (mMul (iotaFut rx ry rz) PiV 3 3)
          gZero))
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf)
        gZero) :=
    bt3_gAdd_congr h22 c3
  have c2b : gEq
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf)
        gZero)
      (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf) :=
    bt3_gAdd_zero_r _
  have c1 : gEq
      (gAdd
        (mMul (iotaFut rx ry rz) PiV 1 1)
        (gAdd
          (mMul (iotaFut rx ry rz) PiV 2 2)
          (gAdd
            (mMul (iotaFut rx ry rz) PiV 3 3)
            gZero)))
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf)
        (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf)) :=
    bt3_gAdd_congr h11 (bt3_gEq_trans c2 c2b)
  have c0 : gEq
      (gAdd
        (mMul (iotaFut rx ry rz) PiV 0 0)
        (gAdd
          (mMul (iotaFut rx ry rz) PiV 1 1)
          (gAdd
            (mMul (iotaFut rx ry rz) PiV 2 2)
            (gAdd
              (mMul (iotaFut rx ry rz) PiV 3 3)
              gZero))))
      (gAdd
        gZero
        (gAdd
          (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf)
          (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf))) :=
    bt3_gAdd_congr h00 c1
  have c0b : gEq
      (gAdd
        gZero
        (gAdd
          (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf)
          (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf)))
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf)
        (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf)) :=
    bt3_gAdd_zero_l _
  have t1 : gEq
      (gAdd
        (gMul (gOfRat (qMul qQuarter (qAdd qOne rz))) gHalf)
        (gMul (gOfRat (qMul qQuarter (qSub qOne rz))) gHalf))
      (gOfRat
        (qAdd
          (qMul (qMul qQuarter (qAdd qOne rz)) qHalf)
          (qMul (qMul qQuarter (qSub qOne rz)) qHalf))) :=
    bt3_gEq_trans
      (bt3_gAdd_congr
        (QB2.qb2_gMul_gOfRat (qMul qQuarter (qAdd qOne rz)) qHalf)
        (QB2.qb2_gMul_gOfRat (qMul qQuarter (qSub qOne rz)) qHalf))
      (gadd_ofRat _ _)
  have t2 : gEq
      (gOfRat
        (qAdd
          (qMul (qMul qQuarter (qAdd qOne rz)) qHalf)
          (qMul (qMul qQuarter (qSub qOne rz)) qHalf)))
      (gOfRat (qMul qQuarter qOne)) :=
    QB2.qb2_gOfRat_congr (p3_rationalB rz)
  exact bt3_gEq_trans (bt3_gEq_trans (bt3_gEq_trans c0 c0b) t1) t2

/-- The rung-1 instantiation of the lock, cleared by the factor four:
`4 · tr(ι_fut · block) = 4 L_ij + d_ij`. -/
theorem p3_rung1 (rx ry rz Lij dij : RatV3) :
    gEq
      (gMul (gOfRat (qOfInt 4))
        (tr4 (mMul (iotaFut rx ry rz) (pairCarrierBlk Lij dij))))
      (gOfRat (qAdd (qMul (qOfInt 4) Lij) dij)) := by
  have hlock : gEq
      (tr4 (mMul (iotaFut rx ry rz) (pairCarrierBlk Lij dij)))
      (gAdd
        (gMul (gOfRat Lij) (tr4 (iotaFut rx ry rz)))
        (gMul (gOfRat dij) (tr4 (mMul (iotaFut rx ry rz) PiV)))) :=
    p1_lock (iotaFut rx ry rz) Lij dij
  have hsub : gEq
      (gAdd
        (gMul (gOfRat Lij) (tr4 (iotaFut rx ry rz)))
        (gMul (gOfRat dij) (tr4 (mMul (iotaFut rx ry rz) PiV))))
      (gAdd
        (gOfRat Lij)
        (gMul (gOfRat dij) (gOfRat (qMul qQuarter qOne)))) :=
    bt3_gAdd_congr
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gEq_refl _) (p3_iotaFut_tr rx ry rz))
        (bt3_gMul_one_r _))
      (bt3_gMul_congr (bt3_gEq_refl _) (p3_iotaFut_trV rx ry rz))
  have hA : gEq
      (gMul (gOfRat (qOfInt 4))
        (tr4 (mMul (iotaFut rx ry rz) (pairCarrierBlk Lij dij))))
      (gMul (gOfRat (qOfInt 4))
        (gAdd
          (gOfRat Lij)
          (gMul (gOfRat dij) (gOfRat (qMul qQuarter qOne))))) :=
    bt3_gMul_congr (bt3_gEq_refl _) (bt3_gEq_trans hlock hsub)
  have d1 : gEq
      (gMul (gOfRat (qOfInt 4)) (gOfRat Lij))
      (gOfRat (qMul (qOfInt 4) Lij)) :=
    QB2.qb2_gMul_gOfRat (qOfInt 4) Lij
  have q1 : qEq (qMul qQuarter qOne) qQuarter := by decide
  have q2 : qEq (qMul dij (qMul qQuarter qOne)) (qMul dij qQuarter) :=
    qEq_congr_mul (qEq_refl _) q1
  have q3 : qEq
      (qMul (qOfInt 4) (qMul dij (qMul qQuarter qOne)))
      (qMul (qOfInt 4) (qMul dij qQuarter)) :=
    qEq_congr_mul (qEq_refl _) q2
  have q4 : qEq
      (qMul (qOfInt 4) (qMul dij qQuarter))
      (qMul (qMul (qOfInt 4) dij) qQuarter) :=
    qEq_symm (qMul_assoc (qOfInt 4) dij qQuarter)
  have q5 : qEq
      (qMul (qMul (qOfInt 4) dij) qQuarter)
      (qMul (qMul dij (qOfInt 4)) qQuarter) :=
    qEq_congr_mul (qMul_comm (qOfInt 4) dij) (qEq_refl _)
  have q6 : qEq
      (qMul (qMul dij (qOfInt 4)) qQuarter)
      (qMul dij (qMul (qOfInt 4) qQuarter)) :=
    qMul_assoc dij (qOfInt 4) qQuarter
  have q7 : qEq (qMul dij (qMul (qOfInt 4) qQuarter)) (qMul dij qOne) :=
    qEq_congr_mul (qEq_refl _)
      (show qEq (qMul (qOfInt 4) qQuarter) qOne from by decide)
  have q8 : qEq (qMul dij qOne) dij := qMul_one dij
  have qr : qEq (qMul (qOfInt 4) (qMul dij (qMul qQuarter qOne))) dij :=
    qEq_trans q3
      (qEq_trans q4
        (qEq_trans q5
          (qEq_trans q6
            (qEq_trans q7 q8))))
  have e1 : gEq
      (gMul (gOfRat dij) (gOfRat (qMul qQuarter qOne)))
      (gOfRat (qMul dij (qMul qQuarter qOne))) :=
    QB2.qb2_gMul_gOfRat dij (qMul qQuarter qOne)
  have e2 : gEq
      (gMul (gOfRat (qOfInt 4))
        (gOfRat (qMul dij (qMul qQuarter qOne))))
      (gOfRat dij) :=
    bt3_gEq_trans
      (QB2.qb2_gMul_gOfRat (qOfInt 4) (qMul dij (qMul qQuarter qOne)))
      (QB2.qb2_gOfRat_congr qr)
  have d2 : gEq
      (gMul (gOfRat (qOfInt 4))
        (gMul (gOfRat dij) (gOfRat (qMul qQuarter qOne))))
      (gOfRat dij) :=
    bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl _) e1)
      e2
  have h4 : gEq
      (gMul (gOfRat (qOfInt 4))
        (gAdd
          (gOfRat Lij)
          (gMul (gOfRat dij) (gOfRat (qMul qQuarter qOne)))))
      (gAdd (gOfRat (qMul (qOfInt 4) Lij)) (gOfRat dij)) :=
    bt3_gEq_trans
      (bt3_gMul_distrib_l (gOfRat (qOfInt 4)) (gOfRat Lij)
        (gMul (gOfRat dij) (gOfRat (qMul qQuarter qOne))))
      (bt3_gAdd_congr d1 d2)
  exact bt3_gEq_trans hA
    (bt3_gEq_trans h4 (gadd_ofRat (qMul (qOfInt 4) Lij) dij))

/-! ### Parts 4–6 — the three cleared comparison identities -/

/-- Mean-field versus quenched: `(1 + p)(2 - p) - 2 = p(1 - p)`. -/
theorem p4_mfq (p : RatV3) :
    qEq
      (qSub (qMul (qAdd qOne p) (qSub (qOfInt 2) p)) (qOfInt 2))
      (qMul p (qSub qOne p)) :=
  qRing_eq (fun i => if i = 0 then p else p)
    (RExpr.sub
      (RExpr.mul
        (RExpr.add (RExpr.const 1) (RExpr.var 0))
        (RExpr.sub (RExpr.const 2) (RExpr.var 0)))
      (RExpr.const 2))
    (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.const 1) (RExpr.var 0)))
    rfl

/-- Quenched versus hard-Zeno: `1 - (1 - p)(1 + p) = p^2`. -/
theorem p5_quench (p : RatV3) :
    qEq
      (qSub qOne (qMul (qSub qOne p) (qAdd qOne p)))
      (qMul p p) :=
  qRing_eq (fun i => if i = 0 then p else p)
    (RExpr.sub
      (RExpr.const 1)
      (RExpr.mul
        (RExpr.sub (RExpr.const 1) (RExpr.var 0))
        (RExpr.add (RExpr.const 1) (RExpr.var 0))))
    (RExpr.mul (RExpr.var 0) (RExpr.var 0))
    rfl

/-- Hard-Zeno versus mean-field: `(2 - p) - 2(1 - p) = p`. -/
theorem p6_zeno (p : RatV3) :
    qEq
      (qSub (qSub (qOfInt 2) p) (qMul (qOfInt 2) (qSub qOne p)))
      p :=
  qRing_eq (fun i => if i = 0 then p else p)
    (RExpr.sub
      (RExpr.sub (RExpr.const 2) (RExpr.var 0))
      (RExpr.mul (RExpr.const 2)
        (RExpr.sub (RExpr.const 1) (RExpr.var 0))))
    (RExpr.var 0)
    rfl

/-! ### The theorem -/

theorem BO12_pair_carrier_lock : BO12_pair_carrier_lock_stmt := by
  unfold BO12_pair_carrier_lock_stmt
  refine ⟨fun rho Lij dij => p1_lock rho Lij dij,
    fun Lij dij p => p2_werner Lij dij p,
    fun rx ry rz Lij dij => p3_rung1 rx ry rz Lij dij,
    fun p => p4_mfq p,
    fun p => p5_quench p,
    fun p => p6_zeno p⟩



/-! ## BO.12 §2 — the universal general-N cone-vertex Schur theorem.

The five cleared shares are proved by RingKit reflection: each is a `qEq` over
`RatV3`, and `qRing_eq env e1 e2 rfl` closes it once the two `RExpr` trees
normalize to the same polynomial.  The Kirchhoff spanning-tree implication is
division-free: congruence of `qMul` on the two determinant equations, chained
with the cleared third equation by `qEq_symm` and `qEq_trans`.  The five `N = 25`
specializations are closed rational identities, decided by `decide`. -/

/-- The two-variable environment: variable `0` is the share `g`, variable `1`
is the vertex count `N`. -/
def envTwo (g N : RatV3) : Nat → RatV3 := fun i => if i = 0 then g else N

/-- The single-variable environment for the constant layer: every variable is
`N`. -/
def envOne (N : RatV3) : Nat → RatV3 := fun _ => N

/-! ### (a) `smClearEq` : `g(g + N)(g + 1) + g(g + 1) = g(g + 1)(g + N + 1)` -/

def smClearLE : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.var 0)
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
        (RExpr.add (RExpr.var 0) (RExpr.const 1))))
    (RExpr.mul (RExpr.var 0)
      (RExpr.add (RExpr.var 0) (RExpr.const 1)))

def smClearRE : RExpr :=
  RExpr.mul (RExpr.var 0)
    (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
      (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.const 1))))

theorem smClear_all (g N : RatV3) : smClearEq g N := by
  unfold smClearEq
  exact qRing_eq (envTwo g N) smClearLE smClearRE rfl

/-! ### (b) `luminousShiftEq` :
`(g + 1)(g + N)(g + N + 1) − N(N + 1) = g(g² + (2N + 2)g + (N² + 3N + 1))` -/

def luminousShiftLE : RExpr :=
  RExpr.sub
    (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
        (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.const 1)))))
    (RExpr.mul (RExpr.var 1)
      (RExpr.add (RExpr.var 1) (RExpr.const 1)))

def luminousShiftRE : RExpr :=
  RExpr.mul (RExpr.var 0)
    (RExpr.add
      (RExpr.mul (RExpr.var 0) (RExpr.var 0))
      (RExpr.add
        (RExpr.mul
          (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
          (RExpr.var 0))
        (RExpr.add
          (RExpr.mul (RExpr.var 1) (RExpr.var 1))
          (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.var 1))
            (RExpr.const 1)))))

theorem luminousShift_all (g N : RatV3) : luminousShiftEq g N := by
  unfold luminousShiftEq
  exact qRing_eq (envTwo g N) luminousShiftLE luminousShiftRE rfl

/-! ### (c) `coneConstEq` : `N² + 3N + 1 = (N + 1)² + N` -/

def coneConstLE : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.var 0) (RExpr.var 0))
    (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.const 1))

def coneConstRE : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
      (RExpr.add (RExpr.var 0) (RExpr.const 1)))
    (RExpr.var 0)

theorem coneConst_all (N : RatV3) : coneConstEq N := by
  unfold coneConstEq
  exact qRing_eq (envOne N) coneConstLE coneConstRE rfl

/-! ### (d) `gatewayRecoilEq` :
`(g + N)(g + N + 1) − N(N + 1)(g + 1) = g(g + 1 + N − N²)` -/

def gatewayRecoilLE : RExpr :=
  RExpr.sub
    (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
      (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.const 1))))
    (RExpr.mul
      (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 1) (RExpr.const 1)))
      (RExpr.add (RExpr.var 0) (RExpr.const 1)))

def gatewayRecoilRE : RExpr :=
  RExpr.mul (RExpr.var 0)
    (RExpr.sub
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.const 1)) (RExpr.var 1))
      (RExpr.mul (RExpr.var 1) (RExpr.var 1)))

theorem gatewayRecoil_all (g N : RatV3) : gatewayRecoilEq g N := by
  unfold gatewayRecoilEq
  exact qRing_eq (envTwo g N) gatewayRecoilLE gatewayRecoilRE rfl

/-! ### (e) `kirchhoffDetEq` : `(g + 1)(g + N + 1) = g(g + N + 2) + (N + 1)` -/

def kirchhoffDetLE : RExpr :=
  RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
    (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.const 1)))

def kirchhoffDetRE : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.var 0)
      (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.const 2))))
    (RExpr.add (RExpr.var 1) (RExpr.const 1))

theorem kirchhoffDet_all (g N : RatV3) : kirchhoffDetEq g N := by
  unfold kirchhoffDetEq
  exact qRing_eq (envTwo g N) kirchhoffDetLE kirchhoffDetRE rfl

/-! ### (f) the Kirchhoff spanning-tree implication, division-free -/

theorem kirchhoff_impl
    (N dN dN1 tN tN1 : RatV3)
    (h1 : qEq dN1 (qMul (qAdd N qOne) tN1))
    (h2 : qEq dN (qMul N tN))
    (h3 : qEq (qMul N dN1) (qMul (qAdd N qOne) dN)) :
    qEq (qMul N (qMul (qAdd N qOne) tN1))
      (qMul (qAdd N qOne) (qMul N tN)) :=
  qEq_trans (qEq_symm (qEq_congr_mul (qEq_refl N) h1))
    (qEq_trans h3 (qEq_congr_mul (qEq_refl (qAdd N qOne)) h2))

/-! ### (g) the five closed `N = 25` specializations -/

theorem closed52 :
    qEq (qAdd (qMul (qOfInt 2) (qOfInt 25)) (qOfInt 2)) (qOfInt 52) := by
  decide

theorem closed701 :
    qEq (qAdd (qMul (qOfInt 25) (qOfInt 25))
          (qAdd (qMul (qOfInt 3) (qOfInt 25)) (qOfInt 1)))
      (qOfInt 701) := by
  decide

theorem closed650 :
    qEq (qMul (qOfInt 25) (qOfInt 26)) (qOfInt 650) := by
  decide

theorem closedNeg599 :
    qEq (qSub (qAdd (qOfInt 1) (qOfInt 25)) (qMul (qOfInt 25) (qOfInt 25)))
      (qOfInt (-599)) := by
  decide

theorem closedRatio :
    qEq (⟨26, 25, by decide⟩ : RatV3)
      (qAdd qOne (⟨1, 25, by decide⟩ : RatV3)) := by
  decide

/-! ### the theorem -/

theorem BO12_general_cone_schur : BO12_general_cone_schur_stmt := by
  unfold BO12_general_cone_schur_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact smClear_all
  · exact luminousShift_all
  · exact coneConst_all
  · exact gatewayRecoil_all
  · exact kirchhoffDet_all
  · exact kirchhoff_impl
  · exact closed52
  · exact closed701
  · exact closed650
  · exact closedNeg599
  · exact closedRatio



/-! ## RExpr mirrors of the BO.12 k-attachment determinants

`RExpr` is the ring-expression language of `RingKit`; `evalR ratRing env e` reads an
expression into the exact rational shares, with `RExpr.const k` reading as `qOfInt k`,
`RExpr.var 0` as the share `g` and `RExpr.var 1` as the share `k`.  The mirrors below
reproduce the Spec's `det3R`/`det4R` row-4 Laplace structure exactly (same argument
order, same signs), so that `qRing_eq` closes each identity by reflection. -/

/-- The 3×3 determinant expression, mirroring the Spec's `det3R`.  `RingKit.detE` has
the identical argument order and signs, so it is the mirror directly. -/
def det3E : RExpr → RExpr → RExpr → RExpr → RExpr → RExpr → RExpr → RExpr → RExpr → RExpr :=
  detE

/-- The 4×4 row-4 Laplace determinant expression, mirroring the Spec's `det4R` exactly
(same sixteen-entry argument order, same row-4 signs), built from `det3E`. -/
def det4E
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : RExpr) :
    RExpr :=
  RExpr.add
    (RExpr.neg (RExpr.mul m30 (det3E m01 m02 m03 m11 m12 m13 m21 m22 m23)))
    (RExpr.add
      (RExpr.mul m31 (det3E m00 m02 m03 m10 m12 m13 m20 m22 m23))
      (RExpr.add
        (RExpr.neg (RExpr.mul m32 (det3E m00 m01 m03 m10 m11 m13 m20 m21 m23)))
        (RExpr.mul m33 (det3E m00 m01 m02 m10 m11 m12 m20 m21 m22))))

/-- The two symbolic shares as expressions: variable 0 is `g`, variable 1 is `k`. -/
def gE : RExpr := RExpr.var 0
def kE : RExpr := RExpr.var 1

/-- The integer constants used by the quotient entries. -/
def c0 : RExpr := RExpr.const 0
def c1 : RExpr := RExpr.const 1
def c8 : RExpr := RExpr.const 8
def c9 : RExpr := RExpr.const 9
def c16 : RExpr := RExpr.const 16
def c25 : RExpr := RExpr.const 25
def c26 : RExpr := RExpr.const 26
def c51 : RExpr := RExpr.const 51
def c400 : RExpr := RExpr.const 400
def c416 : RExpr := RExpr.const 416
def c650 : RExpr := RExpr.const 650
def c665 : RExpr := RExpr.const 665
def c666 : RExpr := RExpr.const 666

/-- The distinct quotient-matrix entries, mirroring the Spec's entry expressions. -/
def eG16 : RExpr := RExpr.add gE c16                     -- g + 16
def eNk : RExpr := RExpr.neg kE                          -- −k
def eN16mk : RExpr := RExpr.neg (RExpr.sub c16 kE)       -- −(16 − k)
def eZ : RExpr := c0                                     -- 0
def eN1 : RExpr := RExpr.neg c1                          -- −1  (= qNeg qOne)
def eG26mk : RExpr := RExpr.sub (RExpr.add gE c26) kE    -- g + 26 − k
def eN8 : RExpr := RExpr.neg c8                          -- −8
def eG9k : RExpr := RExpr.add (RExpr.add gE c9) kE       -- g + 9 + k

/-- Mirror of the Spec's `minor44`. -/
def minor44E : RExpr :=
  det4E eG16 eNk eN16mk eZ
    eN1 eG26mk eN16mk eN8
    eN1 eNk eG9k eN8
    eZ eNk eN16mk eG16

/-- Mirror of the Spec's `minor41`. -/
def minor41E : RExpr :=
  det4E eG16 eN16mk eZ eZ
    eN1 eN16mk eN8 eN1
    eN1 eG9k eN8 eZ
    eZ eN16mk eG16 eZ

/-- Mirror of the Spec's `detQ5 = (g + k)·minor44 + k·minor41`. -/
def detQ5E : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.add gE kE) minor44E)
    (RExpr.mul kE minor41E)

/-- Mirror of the Spec's `detSub33`. -/
def detSub33E : RExpr :=
  det3E eG26mk eN16mk eN8
    eNk eG9k eN8
    eNk eN16mk eG16

/-- Mirror of the Spec's `detSub30`. -/
def detSub30E : RExpr :=
  det3E eN16mk eN8 eN1
    eG9k eN8 eZ
    eN16mk eG16 eZ

/-- Mirror of the Spec's `cofQ4 = (g + k)·detSub33 + k·detSub30`. -/
def cofQ4E : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.add gE kE) detSub33E)
    (RExpr.mul kE detSub30E)

/-- Mirror of identity 1's right side `g·(g+k)·(g+16)·(g+25)·(g+26)`. -/
def fact1E : RExpr :=
  RExpr.mul gE
    (RExpr.mul (RExpr.add gE kE)
      (RExpr.mul eG16
        (RExpr.mul (RExpr.add gE c25) (RExpr.add gE c26))))

/-- Mirror of identity 2's right side, the `cofQ4` quartic expansion. -/
def fact2E : RExpr :=
  RExpr.add
    (RExpr.mul gE (RExpr.mul gE (RExpr.mul gE gE)))
    (RExpr.add
      (RExpr.mul (RExpr.mul gE (RExpr.mul gE gE)) kE)
      (RExpr.add
        (RExpr.mul c51 (RExpr.mul gE (RExpr.mul gE gE)))
        (RExpr.add
          (RExpr.mul c51 (RExpr.mul (RExpr.mul gE gE) kE))
          (RExpr.add
            (RExpr.mul c666 (RExpr.mul gE gE))
            (RExpr.add
              (RExpr.mul c665 (RExpr.mul gE kE))
              (RExpr.add (RExpr.mul c416 gE) (RExpr.mul c400 kE)))))))

/-- Mirror of identity 3's left side `cofQ4 − (g² + 25g + 16)·(g+k)·(g+26)`. -/
def em3LhsE : RExpr :=
  RExpr.sub cofQ4E
    (RExpr.mul
      (RExpr.add (RExpr.add (RExpr.mul gE gE) (RExpr.mul c25 gE)) c16)
      (RExpr.mul (RExpr.add gE kE) (RExpr.add gE c26)))

/-- Mirror of identity 3's right side `−k·(g+16)`. -/
def em3RhsE : RExpr := RExpr.neg (RExpr.mul kE eG16)

/-- Mirror of identity 4's left side `(g+k)·(g+25)·(g+26) − 650·k`. -/
def em4LhsE : RExpr :=
  RExpr.sub
    (RExpr.mul (RExpr.add gE kE)
      (RExpr.mul (RExpr.add gE c25) (RExpr.add gE c26)))
    (RExpr.mul c650 kE)

/-- Mirror of identity 4's right side `g·(g² + g·k + 51g + 51k + 650)`. -/
def em4RhsE : RExpr :=
  RExpr.mul gE
    (RExpr.add
      (RExpr.add (RExpr.mul gE gE) (RExpr.mul gE kE))
      (RExpr.add
        (RExpr.mul c51 gE)
        (RExpr.add (RExpr.mul c51 kE) c650)))

/-! ## The k-attachment dust uniqueness theorem -/

theorem BO12_k_attachment_dust : BO12_k_attachment_dust_stmt := by
  unfold BO12_k_attachment_dust_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- identity 1: the row-4 Laplace determinant factors as g(g+k)(g+16)(g+25)(g+26)
    intro g k
    unfold detQ5 minor44 minor41 det4R det3R
    exact qRing_eq (fun i => if i = 0 then g else k) detQ5E fact1E rfl
  · -- identity 2: the (0,0) cofactor quartic expansion
    intro g k
    unfold cofQ4 detSub33 detSub30 det3R
    exact qRing_eq (fun i => if i = 0 then g else k) cofQ4E fact2E rfl
  · -- identity 3: the cleared EM resolvent difference
    intro g k
    unfold cofQ4 detSub33 detSub30 det3R
    exact qRing_eq (fun i => if i = 0 then g else k) em3LhsE em3RhsE rfl
  · -- identity 4: the cleared non-zero finite EM shift
    intro g k
    exact qRing_eq (fun i => if i = 0 then g else k) em4LhsE em4RhsE rfl
  · -- identity 5: cubicD uniqueness, choice-free
    intro k hk
    unfold cubicD
    constructor
    · intro h
      rw [Nat.mul_eq_zero] at h
      cases h with
      | inl h0 =>
        subst h0
        exact absurd hk (Nat.not_succ_le_zero 0)
      | inr h1 =>
        have hle : k ≤ 1 := by omega
        exact Nat.le_antisymm hle hk
    · intro h
      subst h
      rfl
  · -- witness k = 1
    refine ⟨?_, ?_⟩
    · unfold cubicD
      rfl
    · decide
  · -- witness k = 5
    refine ⟨?_, ?_⟩
    · unfold cubicD
      rfl
    · decide
  · -- witness k = 6
    refine ⟨?_, ?_⟩
    · unfold cubicD
      rfl
    · decide
  · -- witness k = 16
    refine ⟨?_, ?_⟩
    · unfold cubicD
      rfl
    · decide


end BO12

end Qubiticks
