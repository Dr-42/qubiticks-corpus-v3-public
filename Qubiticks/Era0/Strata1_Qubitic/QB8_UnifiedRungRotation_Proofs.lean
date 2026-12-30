import Qubiticks.Era0.Strata1_Qubitic.QB8_UnifiedRungRotation_Spec
import Qubiticks.Core.RingKit

/-!
Era 0 • Strata 1 (Qubitic) — QB.8 — PROOFS.

The six-generator block and the concrete matrix anchors are closed
Gaussian computations, decided outright over the opened definitions.
The cleared rung-1 share identities, the cleared Janus share and the
cleared Werner collapse are polynomial identities over the exact
rational shares in fully cleared integer form, each proved
division-free through the RingKit reflection `qRing_eq`; the
unit-circle consequences and the corner corollaries are congruence
chains over the same reflection, with the zero factor isolated by
`qSub_self` and `qMul_zero`.  No decision procedure branches on a
proposition anywhere in the terms.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB8

open Qubiticks
open Qubiticks.RingKit

/-! ## A. the reflection environments -/

/-- The rung-1 reflection environment: 0 ↦ r_x, 1 ↦ r_y, 2 ↦ r_z. -/
def qenvRung (rx ry rz : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then rx else if i = 1 then ry else rz

/-- The Janus reflection environment: 0 ↦ r_x, 1 ↦ r_y, 2 ↦ r_z,
3 ↦ C, 4 ↦ S. -/
def qenvJanus (rx ry rz C S : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then rx else if i = 1 then ry else if i = 2 then rz
    else if i = 3 then C else S

/-- The Werner reflection environment: 0 ↦ p, 1 ↦ C, 2 ↦ S. -/
def qenvW (p C S : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then p else if i = 1 then C else S

/-- The Werner unit reflection environment: 0 ↦ p, 1 ↦ S. -/
def qenvWU (p S : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then p else S

/-! ## B. the six-generator block -/

theorem qb8_gen_J1 : mHerm (QB3.Jv 0) ∧
    mEq (mMul (QB3.Jv 0) (mMul (QB3.Jv 0) (QB3.Jv 0))) (QB3.Jv 0) ∧
    gEq (tr4 (mMul (QB3.Jv 0) (QB3.Jv 0))) (gOfRat qTwo) := by
  unfold QB3.Jv mHerm mEq gEq tr4 mTr mMul gOfRat
  decide

theorem qb8_gen_J2 : mHerm (QB3.Jv 1) ∧
    mEq (mMul (QB3.Jv 1) (mMul (QB3.Jv 1) (QB3.Jv 1))) (QB3.Jv 1) ∧
    gEq (tr4 (mMul (QB3.Jv 1) (QB3.Jv 1))) (gOfRat qTwo) := by
  unfold QB3.Jv mHerm mEq gEq tr4 mTr mMul gOfRat
  decide

theorem qb8_gen_J3 : mHerm (QB3.Jv 2) ∧
    mEq (mMul (QB3.Jv 2) (mMul (QB3.Jv 2) (QB3.Jv 2))) (QB3.Jv 2) ∧
    gEq (tr4 (mMul (QB3.Jv 2) (QB3.Jv 2))) (gOfRat qTwo) := by
  unfold QB3.Jv mHerm mEq gEq tr4 mTr mMul gOfRat
  decide

theorem qb8_gen_K1 : mHerm (QB3.Kv 0) ∧
    mEq (mMul (QB3.Kv 0) (mMul (QB3.Kv 0) (QB3.Kv 0))) (QB3.Kv 0) ∧
    gEq (tr4 (mMul (QB3.Kv 0) (QB3.Kv 0))) (gOfRat qTwo) := by
  unfold QB3.Kv QB3.suc3 mHerm mEq gEq tr4 mTr mMul gOfRat
  decide

theorem qb8_gen_K2 : mHerm (QB3.Kv 1) ∧
    mEq (mMul (QB3.Kv 1) (mMul (QB3.Kv 1) (QB3.Kv 1))) (QB3.Kv 1) ∧
    gEq (tr4 (mMul (QB3.Kv 1) (QB3.Kv 1))) (gOfRat qTwo) := by
  unfold QB3.Kv QB3.suc3 mHerm mEq gEq tr4 mTr mMul gOfRat
  decide

theorem qb8_gen_K3 : mHerm (QB3.Kv 2) ∧
    mEq (mMul (QB3.Kv 2) (mMul (QB3.Kv 2) (QB3.Kv 2))) (QB3.Kv 2) ∧
    gEq (tr4 (mMul (QB3.Kv 2) (QB3.Kv 2))) (gOfRat qTwo) := by
  unfold QB3.Kv QB3.suc3 mHerm mEq gEq tr4 mTr mMul gOfRat
  decide

/-! ## C. the cleared rung-1 trace identities -/

theorem qb8_rung1_tr4 (rx ry rz : RatV3) : qEq (rung1Tr4 rx ry rz) (qOfInt 4) := by
  unfold rung1Tr4
  exact qRing_eq (qenvRung rx ry rz)
    (RExpr.add (RExpr.add (RExpr.add (RExpr.const 1) (RExpr.var 2))
                  (RExpr.add (RExpr.const 1) (RExpr.var 2)))
      (RExpr.add (RExpr.sub (RExpr.const 1) (RExpr.var 2))
        (RExpr.sub (RExpr.const 1) (RExpr.var 2))))
    (RExpr.const 4) rfl

theorem qb8_rung1_trV8 (rx ry rz : RatV3) : qEq (rung1TrV8 rx ry rz) (qOfInt 2) := by
  unfold rung1TrV8
  exact qRing_eq (qenvRung rx ry rz)
    (RExpr.add (RExpr.add (RExpr.const 1) (RExpr.var 2))
      (RExpr.sub (RExpr.const 1) (RExpr.var 2)))
    (RExpr.const 2) rfl

theorem qb8_rung1_trR8 (rx ry rz : RatV3) : qEq (rung1TrR8 rx ry rz) (qOfInt 6) := by
  unfold rung1TrR8
  exact qRing_eq (qenvRung rx ry rz)
    (RExpr.add
      (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.const 1) (RExpr.var 2)))
        (RExpr.add (RExpr.const 1) (RExpr.var 2)))
      (RExpr.add (RExpr.sub (RExpr.const 1) (RExpr.var 2))
        (RExpr.mul (RExpr.const 2) (RExpr.sub (RExpr.const 1) (RExpr.var 2)))))
    (RExpr.const 6) rfl

theorem qb8_rung1_sq (rx ry rz : RatV3) :
    qEq (rung1Sq8 rx ry rz)
      (qAdd (qOfInt 2)
        (qMul (qOfInt 2) (qAdd (qMul rx rx) (qAdd (qMul ry ry) (qMul rz rz))))) := by
  unfold rung1Sq8
  exact qRing_eq (qenvRung rx ry rz)
    (RExpr.add
      (RExpr.add (RExpr.mul (RExpr.add (RExpr.const 1) (RExpr.var 2)) (RExpr.add (RExpr.const 1) (RExpr.var 2)))
        (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 2)) (RExpr.sub (RExpr.const 1) (RExpr.var 2))))
      (RExpr.mul (RExpr.const 2)
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))
    (RExpr.add (RExpr.const 2)
      (RExpr.mul (RExpr.const 2)
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2))))))
    rfl

/-! ## D. the concrete rung-1 anchors -/

theorem qb8_rung1_circ : mEq (rung1 qZero qZero qZero) (mScale gQuarter (mOne 4)) := by
  unfold rung1 mScale gQuarter mOne gMul gOfRat qQuarter gOne gZero
  decide

theorem qb8_rung1_pure :
    mEq (rung1 qOne qZero qZero) (mScale gQuarter (mAdd (mOne 4) (P 1 0))) := by
  unfold rung1 mScale gQuarter mOne mAdd P sigma kron ki4 kj4
  decide

theorem qb8_rung1_pure_sq :
    gEq (tr4 (mMul (rung1 qOne qZero qZero) (rung1 qOne qZero qZero)))
      (gOfRat (⟨1, 2, by decide⟩ : RatV3)) := by
  unfold rung1 tr4 mTr mMul gOfRat
  decide

/-! ## E. the unified Janus rotation -/

/-- The reflection tree of the ×32-cleared Janus share, mirroring the
let structure of `janusTrace8` slot for slot. -/
def janusTree8L : RExpr :=
  let dpl := RExpr.add (RExpr.const 1) (RExpr.var 2)
  let dml := RExpr.sub (RExpr.const 1) (RExpr.var 2)
  let a0 := RExpr.neg (RExpr.var 4)
  let a1 := RExpr.add (RExpr.var 3) (RExpr.const 1)
  let a2 := RExpr.sub (RExpr.const 1) (RExpr.var 3)
  let a3 := RExpr.var 4
  let b0 := RExpr.var 4
  let b1 := RExpr.sub (RExpr.const 1) (RExpr.var 3)
  let b2 := RExpr.add (RExpr.var 3) (RExpr.const 1)
  let b3 := RExpr.neg (RExpr.var 4)
  let qa :=
    RExpr.mul dpl
      (RExpr.sub
        (RExpr.add (RExpr.add (RExpr.mul a0 a0) (RExpr.mul a1 a1))
          (RExpr.add (RExpr.mul b0 b0) (RExpr.mul b1 b1)))
        (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.mul b0 a0) (RExpr.mul b1 a1))))
  let qb :=
    RExpr.mul dml
      (RExpr.sub
        (RExpr.add (RExpr.add (RExpr.mul a2 a2) (RExpr.mul a3 a3))
          (RExpr.add (RExpr.mul b2 b2) (RExpr.mul b3 b3)))
        (RExpr.mul (RExpr.const 2) (RExpr.add (RExpr.mul b2 a2) (RExpr.mul b3 a3))))
  let xbr :=
    RExpr.sub
      (RExpr.add (RExpr.add (RExpr.mul a0 a2) (RExpr.mul a1 a3))
        (RExpr.add (RExpr.mul b0 b2) (RExpr.mul b1 b3)))
      (RExpr.add (RExpr.add (RExpr.mul a0 b2) (RExpr.mul a1 b3))
        (RExpr.add (RExpr.mul a2 b0) (RExpr.mul a3 b1)))
  RExpr.add (RExpr.add qa qb) (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.const 2) xbr))

theorem qb8_janus_universal (rx ry rz C S : RatV3) :
    qEq (janusTrace8 rx ry rz C S)
      (qAdd (qMul (qOfInt 8) (qAdd (qMul C C) (qMul S S)))
        (qMul (qOfInt 16) (qMul rx (qMul C S)))) := by
  unfold janusTrace8
  exact qRing_eq (qenvJanus rx ry rz C S) janusTree8L
    (RExpr.add (RExpr.mul (RExpr.const 8)
        (RExpr.add (RExpr.mul (RExpr.var 3) (RExpr.var 3)) (RExpr.mul (RExpr.var 4) (RExpr.var 4))))
      (RExpr.mul (RExpr.const 16) (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 3) (RExpr.var 4)))))
    rfl

theorem qb8_janus_unit (rx ry rz C S : RatV3)
    (h : qEq (qAdd (qMul C C) (qMul S S)) qOne) :
    qEq (janusTrace8 rx ry rz C S)
      (qAdd (qOfInt 8) (qMul (qOfInt 16) (qMul rx (qMul C S)))) ∧
    qEq (qSub (qOfInt 8) (janusTrace8 rx ry rz C S))
      (qNeg (qMul (qOfInt 16) (qMul rx (qMul C S)))) := by
  have hU := qb8_janus_universal rx ry rz C S
  have h8 : qEq (qMul (qOfInt 8) (qAdd (qMul C C) (qMul S S))) (qOfInt 8) :=
    qEq_trans (qMul_comm (qOfInt 8) (qAdd (qMul C C) (qMul S S)))
      (qEq_trans (qEq_congr_mul h (qEq_refl (qOfInt 8))) (qMul_one (qOfInt 8)))
  have h1 : qEq
      (qAdd (qMul (qOfInt 8) (qAdd (qMul C C) (qMul S S)))
        (qMul (qOfInt 16) (qMul rx (qMul C S))))
      (qAdd (qOfInt 8) (qMul (qOfInt 16) (qMul rx (qMul C S)))) :=
    qEq_congr_add h8 (qEq_refl (qMul (qOfInt 16) (qMul rx (qMul C S))))
  have h2 : qEq (janusTrace8 rx ry rz C S)
      (qAdd (qOfInt 8) (qMul (qOfInt 16) (qMul rx (qMul C S)))) :=
    qEq_trans hU h1
  have j2 : qEq (qSub (qOfInt 8) (janusTrace8 rx ry rz C S))
      (qSub (qOfInt 8)
        (qAdd (qOfInt 8) (qMul (qOfInt 16) (qMul rx (qMul C S))))) :=
    qEq_congr_sub (qEq_refl (qOfInt 8)) h2
  have n1 : qEq
      (qSub (qOfInt 8)
        (qAdd (qOfInt 8) (qMul (qOfInt 16) (qMul rx (qMul C S)))))
      (qNeg (qMul (qOfInt 16) (qMul rx (qMul C S)))) :=
    qRing_eq (qenvJanus rx ry rz C S)
      (RExpr.sub (RExpr.const 8)
        (RExpr.add (RExpr.const 8)
          (RExpr.mul (RExpr.const 16)
            (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 3) (RExpr.var 4))))))
      (RExpr.neg (RExpr.mul (RExpr.const 16)
        (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 3) (RExpr.var 4)))))
      rfl
  exact ⟨h2, qEq_trans j2 n1⟩

/-! ## E2. the Janus matrix witnesses -/

theorem qb8_janus_witness_1 :
    gEq
      (tr4 (mMul PiV
        (mMul (U_J1 qOne qZero)
          (mMul (rung1 qOne qZero qZero) (dagger (U_J1 qOne qZero))))))
      (gOfRat qQuarter) := by
  unfold U_J1 rung1 QB3.Jv P sigma kron ki4 kj4 PiV S_mat I4 mOne tr4 mTr mMul
    mScale dagger mAdd
  decide

theorem qb8_janus_witness_2 :
    gEq
      (tr4 (mMul PiV
        (mMul (U_J1 (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
          (mMul (rung1 qOne qZero qZero)
            (dagger (U_J1 (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)))))))
      (gOfRat (⟨49, 100, by decide⟩ : RatV3)) := by
  unfold U_J1 rung1 QB3.Jv P sigma kron ki4 kj4 PiV S_mat I4 mOne tr4 mTr mMul
    mScale dagger mAdd
  decide

theorem qb8_janus_witness_3 :
    gEq
      (tr4 (mMul PiV
        (mMul (U_J1 (⟨3, 5, by decide⟩ : RatV3) (qNeg (⟨4, 5, by decide⟩ : RatV3)))
          (mMul (rung1 qOne qZero qZero)
            (dagger (U_J1 (⟨3, 5, by decide⟩ : RatV3) (qNeg (⟨4, 5, by decide⟩ : RatV3))))))))
      (gOfRat (⟨1, 100, by decide⟩ : RatV3)) := by
  unfold U_J1 rung1 QB3.Jv P sigma kron ki4 kj4 PiV S_mat I4 mOne tr4 mTr mMul
    mScale dagger mAdd
  decide

/-! ## F. the Werner-family conformal collapse -/

theorem qb8_werner_universal (p C S : RatV3) :
    qEq (wernerSix p C S)
      (qAdd (qMul (qOfInt 6) (qMul p (qAdd (qMul C C) (qMul S S))))
        (qMul (qOfInt 2) (qMul (qSub qOne (qMul (qOfInt 4) p)) (qMul S S)))) := by
  unfold wernerSix
  exact qRing_eq (qenvW p C S)
    (RExpr.sub
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
        (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.var 0))))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))))
    (RExpr.add
      (RExpr.mul (RExpr.const 6)
        (RExpr.mul (RExpr.var 0)
          (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))))
      (RExpr.mul (RExpr.const 2)
        (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
          (RExpr.mul (RExpr.var 2) (RExpr.var 2)))))
    rfl

/-- The unit-circle reduction of the cleared Werner collapse: under
C² + S² = 1 the ×6 send collapses to `wernerUnitRed p S`. -/
theorem qb8_werner_unit_reduction (p C S : RatV3)
    (h : qEq (qAdd (qMul C C) (qMul S S)) qOne) :
    qEq (wernerSix p C S) (wernerUnitRed p S) := by
  unfold wernerUnitRed
  have hU := qb8_werner_universal p C S
  have hpX : qEq (qMul p (qAdd (qMul C C) (qMul S S))) p :=
    qEq_trans (qEq_congr_mul (qEq_refl p) h) (qMul_one p)
  have h6 : qEq
      (qMul (qOfInt 6) (qMul p (qAdd (qMul C C) (qMul S S))))
      (qMul (qOfInt 6) p) :=
    qEq_congr_mul (qEq_refl (qOfInt 6)) hpX
  have hmid : qEq
      (qAdd (qMul (qOfInt 6) p)
        (qMul (qOfInt 2) (qMul (qSub qOne (qMul (qOfInt 4) p)) (qMul S S))))
      (wernerUnitRed p S) := by
    unfold wernerUnitRed
    exact qRing_eq (qenvWU p S)
      (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.var 0))
        (RExpr.mul (RExpr.const 2)
          (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
            (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.var 0))
          (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
        (RExpr.neg (RExpr.mul (RExpr.const 8)
          (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 1))))))
      rfl
  exact qEq_trans hU (qEq_trans (qEq_congr_add h6 (qEq_refl _)) hmid)

/-- The ×6-cleared gap identity on the unit circle: 
3 − 2·(×6 share) = (1 − 4p)(3 − 4S²). -/
theorem qb8_werner_unit_collapse (p C S : RatV3)
    (h : qEq (qAdd (qMul C C) (qMul S S)) qOne) :
    qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerSix p C S)))
      (qMul (qSub qOne (qMul (qOfInt 4) p))
        (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S)))) := by
  have hred := qb8_werner_unit_reduction p C S h
  have t1 : qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerSix p C S)))
      (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerUnitRed p S))) :=
    qEq_congr_sub (qEq_refl (qOfInt 3))
      (qEq_congr_mul (qEq_refl (qOfInt 2)) hred)
  have t2 : qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerUnitRed p S)))
      (qMul (qSub qOne (qMul (qOfInt 4) p))
        (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S)))) :=
    qRing_eq (qenvW p C S)
      (RExpr.sub (RExpr.const 3)
        (RExpr.mul (RExpr.const 2)
          (RExpr.add
            (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.var 0))
              (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 2))))
            (RExpr.neg (RExpr.mul (RExpr.const 8)
              (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 2) (RExpr.var 2))))))))
      (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
        (RExpr.sub (RExpr.const 3) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))))
      rfl
  exact qEq_trans t1 t2

/-- Show `a = c` from `qEq (qSub a c) qZero`. -/
theorem qb8_from_sub_zero {a : RatV3} (c : RatV3) (h : qEq (qSub a c) qZero) :
    qEq a c := by
  have hZ : qEq (qAdd (qSub a c) c) (qAdd qZero c) :=
    qEq_congr_add h (qEq_refl c)
  have hZ2 : qEq (qAdd (qSub a c) c) c := qEq_trans hZ (qZero_add c)
  exact qEq_trans (qEq_symm (qAdd_sub_cancel a c)) hZ2

/-- End-to-end lemma from `qEq (qSub a c) qZero`: used by the corner
collapses to force the circular share. -/
theorem qb8_from_sub_zero8 (p C S : RatV3)
    (h : qEq (qSub (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3)) qZero) :
    qEq (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3) :=
  qb8_from_sub_zero (qOfInt 3) h

/-- The vanishing of the `4S² − 3` factor forces the ×6 share to the
circular value. -/
theorem qb8_werner_corr_i (p C S : RatV3)
    (h : qEq (qAdd (qMul C C) (qMul S S)) qOne)
    (h2 : qEq (qMul (qOfInt 4) (qMul S S)) (qOfInt 3)) :
    qEq (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3) := by
  have hred := qb8_werner_unit_reduction p C S h
  have t1 : qEq (qSub (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3))
      (qSub (qMul (qOfInt 2) (wernerUnitRed p S)) (qOfInt 3)) :=
    qEq_congr_sub (qEq_congr_mul (qEq_refl (qOfInt 2)) hred) (qEq_refl (qOfInt 3))
  have t2 : qEq (qSub (qMul (qOfInt 2) (wernerUnitRed p S)) (qOfInt 3))
      (qMul (qSub (qMul (qOfInt 4) (qMul S S)) (qOfInt 3))
        (qSub qOne (qMul (qOfInt 4) p))) :=
    qRing_eq (qenvW p C S)
      (RExpr.sub
        (RExpr.mul (RExpr.const 2)
          (RExpr.add
            (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.var 0))
              (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 2))))
            (RExpr.neg (RExpr.mul (RExpr.const 8)
              (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))))))
        (RExpr.const 3))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
          (RExpr.const 3))
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      rfl
  have t3 : qEq (qSub (qMul (qOfInt 4) (qMul S S)) (qOfInt 3)) qZero :=
    qEq_trans (qEq_congr_sub h2 (qEq_refl (qOfInt 3))) (qSub_self (qOfInt 3))
  have t4 : qEq (qMul (qSub (qMul (qOfInt 4) (qMul S S)) (qOfInt 3))
        (qSub qOne (qMul (qOfInt 4) p))) qZero :=
    qEq_trans (qEq_congr_mul t3 (qEq_refl (qSub qOne (qMul (qOfInt 4) p))))
      (qEq_trans (qMul_comm qZero (qSub qOne (qMul (qOfInt 4) p)))
        (qMul_zero (qSub qOne (qMul (qOfInt 4) p))))
  have t5 : qEq (qSub (qMul (qOfInt 2) (wernerUnitRed p S)) (qOfInt 3)) qZero :=
    qEq_trans t2 t4
  have t6 : qEq (qSub (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3)) qZero :=
    qEq_trans t1 t5
  exact qb8_from_sub_zero (qOfInt 3) t6

/-- The vanishing of the `4p − 1` factor forces the ×6 share to the
circular value. -/
theorem qb8_werner_corr_ii (p C S : RatV3)
    (h : qEq (qAdd (qMul C C) (qMul S S)) qOne)
    (h2 : qEq (qMul (qOfInt 4) p) qOne) :
    qEq (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3) := by
  have hred := qb8_werner_unit_reduction p C S h
  have t1 : qEq (qSub (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3))
      (qSub (qMul (qOfInt 2) (wernerUnitRed p S)) (qOfInt 3)) :=
    qEq_congr_sub (qEq_congr_mul (qEq_refl (qOfInt 2)) hred) (qEq_refl (qOfInt 3))
  have t2 : qEq (qSub (qMul (qOfInt 2) (wernerUnitRed p S)) (qOfInt 3))
      (qMul (qSub (qMul (qOfInt 4) p) (qOfInt 1))
        (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S)))) :=
    qRing_eq (qenvW p C S)
      (RExpr.sub
        (RExpr.mul (RExpr.const 2)
          (RExpr.add
            (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.var 0))
              (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 2))))
            (RExpr.neg (RExpr.mul (RExpr.const 8)
              (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))))))
        (RExpr.const 3))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 1))
        (RExpr.sub (RExpr.const 3) (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))))
      rfl
  have t3 : qEq (qSub (qMul (qOfInt 4) p) (qOfInt 1)) qZero :=
    qEq_trans (qEq_congr_sub h2 (qEq_refl (qOfInt 1))) (qSub_self (qOfInt 1))
  have t4 : qEq (qMul (qSub (qMul (qOfInt 4) p) (qOfInt 1))
        (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S)))) qZero :=
    qEq_trans (qEq_congr_mul t3 (qEq_refl (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S)))))
      (qEq_trans (qMul_comm qZero (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S))))
        (qMul_zero (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S)))))
  have t5 : qEq (qSub (qMul (qOfInt 2) (wernerUnitRed p S)) (qOfInt 3)) qZero :=
    qEq_trans t2 t4
  have t6 : qEq (qSub (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3)) qZero :=
    qEq_trans t1 t5
  exact qb8_from_sub_zero (qOfInt 3) t6

/-- The matter floor: at p = 0 the ×6 share reduces to 2S². -/
theorem qb8_werner_floor (C S : RatV3) :
    qEq (wernerSix qZero C S) (qMul (qOfInt 2) (qMul S S)) := by
  unfold wernerSix
  exact qRing_eq (qenvW qZero C S)
    (RExpr.sub
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
        (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.const 0))))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.const 0)))))
    (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
    rfl

/-- The antimatter pole: at p = 1 the ×6 share reduces to 6C². -/
theorem qb8_werner_pole (C S : RatV3) :
    qEq (wernerSix (qOfInt 1) C S) (qMul (qOfInt 6) (qMul C C)) := by
  unfold wernerSix
  exact qRing_eq (qenvW (qOfInt 1) C S)
    (RExpr.sub
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
        (RExpr.add (RExpr.const 1) (RExpr.mul (RExpr.const 2) (RExpr.const 1))))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.const 1)))))
    (RExpr.mul (RExpr.const 6) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
    rfl

/-- The full rotation: at S² = 1 the cleared gap negates the family
gap, `3 − 2·(×6) = −(1 − 4p)`. -/
theorem qb8_werner_full (p C S : RatV3)
    (h : qEq (qAdd (qMul C C) (qMul S S)) qOne)
    (hS : qEq (qMul S S) qOne) :
    qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerSix p C S)))
      (qNeg (qSub qOne (qMul (qOfInt 4) p))) := by
  have hred := qb8_werner_unit_reduction p C S h
  have h2S : qEq (qMul (qOfInt 2) (qMul S S)) (qOfInt 2) :=
    qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 2)) hS) (qMul_one (qOfInt 2))
  have hpS : qEq (qMul p (qMul S S)) p :=
    qEq_trans (qEq_congr_mul (qEq_refl p) hS) (qMul_one p)
  have h8p : qEq (qMul (qOfInt 8) (qMul p (qMul S S))) (qMul (qOfInt 8) p) :=
    qEq_congr_mul (qEq_refl (qOfInt 8)) hpS
  have hsat : qEq (wernerUnitRed p S)
      (qAdd (qAdd (qMul (qOfInt 6) p) (qOfInt 2))
        (qNeg (qMul (qOfInt 8) p))) := by
    unfold wernerUnitRed
    exact qEq_trans
      (qEq_congr_add
        (qEq_congr_add (qEq_refl (qMul (qOfInt 6) p)) h2S)
        (qEq_congr_neg h8p))
      (qEq_refl _)
  have t1 : qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerSix p C S)))
      (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerUnitRed p S))) :=
    qEq_congr_sub (qEq_refl (qOfInt 3))
      (qEq_congr_mul (qEq_refl (qOfInt 2)) hred)
  have t2 : qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerUnitRed p S)))
      (qSub (qOfInt 3)
        (qMul (qOfInt 2)
          (qAdd (qAdd (qMul (qOfInt 6) p) (qOfInt 2))
            (qNeg (qMul (qOfInt 8) p))))) :=
    qEq_congr_sub (qEq_refl (qOfInt 3))
      (qEq_congr_mul (qEq_refl (qOfInt 2)) hsat)
  have t3 : qEq
      (qSub (qOfInt 3)
        (qMul (qOfInt 2)
          (qAdd (qAdd (qMul (qOfInt 6) p) (qOfInt 2))
            (qNeg (qMul (qOfInt 8) p)))))
      (qNeg (qSub qOne (qMul (qOfInt 4) p))) :=
    qRing_eq (qenvW p C S)
      (RExpr.sub (RExpr.const 3)
        (RExpr.mul (RExpr.const 2)
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 6) (RExpr.var 0)) (RExpr.const 2))
            (RExpr.neg (RExpr.mul (RExpr.const 8) (RExpr.var 0))))))
      (RExpr.neg (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      rfl
  exact qEq_trans t1 (qEq_trans t2 t3)

/-! ## G. the three theorems -/

theorem QB8_antisym_tripotency_and_rung1_horizon_lift :
    QB8_antisym_tripotency_and_rung1_horizon_lift_stmt := by
  unfold QB8_antisym_tripotency_and_rung1_horizon_lift_stmt
  refine ⟨qb8_gen_J1, qb8_gen_J2, qb8_gen_J3, qb8_gen_K1, qb8_gen_K2, qb8_gen_K3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun rx ry rz => qb8_rung1_tr4 rx ry rz
  · exact fun rx ry rz => qb8_rung1_trV8 rx ry rz
  · exact fun rx ry rz => qb8_rung1_trR8 rx ry rz
  · exact fun rx ry rz => qb8_rung1_sq rx ry rz
  · exact qb8_rung1_circ
  · exact qb8_rung1_pure
  · exact qb8_rung1_pure_sq

theorem QB8_unified_janus_horizon_rotation :
    QB8_unified_janus_horizon_rotation_stmt := by
  unfold QB8_unified_janus_horizon_rotation_stmt
  refine ⟨fun rx ry rz C S => qb8_janus_universal rx ry rz C S,
    fun rx ry rz C S h => qb8_janus_unit rx ry rz C S h,
    qb8_janus_witness_1, qb8_janus_witness_2, qb8_janus_witness_3⟩

theorem QB8_werner_family_conformal_collapse :
    QB8_werner_family_conformal_collapse_stmt := by
  unfold QB8_werner_family_conformal_collapse_stmt
  refine ⟨fun p C S => qb8_werner_universal p C S,
    fun p C S h => qb8_werner_unit_collapse p C S h,
    fun p C S h h2 => qb8_werner_corr_i p C S h h2,
    fun p C S h h2 => qb8_werner_corr_ii p C S h h2,
    fun C S => qb8_werner_floor C S,
    fun C S => qb8_werner_pole C S,
    fun p C S h hS => qb8_werner_full p C S h hS⟩

end QB8

end Qubiticks