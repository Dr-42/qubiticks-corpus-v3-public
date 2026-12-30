import Qubiticks.Era1.Strata2_Bosonic.BO10_LieSheetAndOpenRadar_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.10 — PROOFS.

The Lie-sheet quotient and the 5-mode fate spectrum are closed integer and
rational identities, so each closes by one closed decision over the opened
definitions.  The universal two-leg Kerr radar law is a rational polynomial
consequence of its three hypotheses; it is proved division-free through the
RingKit reflection `qRing_eq` and the `qEq` congruence lemmas, and never
divides by a symbolic share.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO10

open Qubiticks
open Qubiticks.RingKit

/-! ## A. reflection environments -/

/-- A one-variable reflection environment. -/
def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a

/-- A two-variable reflection environment. -/
def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b

/-- A three-variable reflection environment. -/
def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-- A four-variable reflection environment. -/
def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-! ## B. the three closed blocks -/

/-- The 4-class coset quotient and its degree-5 minimal polynomial. -/
theorem BO10_coset_minimal_polynomial : BO10_coset_minimal_polynomial_stmt := by
  unfold BO10_coset_minimal_polynomial_stmt
  unfold qCoset5 qCoset3 qCoset2 mul4q qCoset g0 g1 g2 g3
  unfold BO9.trAC2 BO9.ac2 BO9.sum26 BO9.ACoset
  unfold BO9.lumP BO9.lumM BO9.posCore BO9.negLum BO9.sOct BO9.isEM BO9.isDp BO9.isDm
  unfold BO7.sum26 BO7.all26
  decide

/-- The 5-mode photon spectrum and the Cesàro fate fractions. -/
theorem BO10_photon_5mode_spectrum_and_cesaro_fates :
    BO10_photon_5mode_spectrum_and_cesaro_fates_stmt := by
  unfold BO10_photon_5mode_spectrum_and_cesaro_fates_stmt
  unfold wEM0 wEM1 wEM16 wEM25 wEM26 wDm0 wDm1 wDm26
  unfold pEM pFcore pS pDp pDm pFcG pFcH pFcJp pFcW pFcJm
  decide

/-! ## C. the universal two-leg Kerr radar law -/

/-- The universal two-leg Kerr radar law: under the lapse split and the two
light-cone arrival relations, the sum and difference of the arrival times obey
the two lapse relations and the exact cross relation. -/
theorem bo10_kerr_radar_law (N s Om dtp dtm dL : RatV3)
    (hN : qEq (qMul N N) (qAdd (qMul Om Om) (qMul s s)))
    (hp : qEq (qMul dtp (qSub N s)) dL)
    (hm : qEq (qMul dtm (qAdd N s)) dL) :
    qEq (qMul (qAdd dtp dtm) (qMul Om Om)) (qMul (qMul qTwo N) dL) ∧
    qEq (qMul (qSub dtp dtm) (qMul Om Om)) (qMul (qMul qTwo s) dL) ∧
    qEq (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s) := by
  -- `(Om)^2 = N^2 - s^2`, cleared of any division
  have hNsub : qEq (qSub (qMul N N) (qMul s s))
                     (qSub (qAdd (qMul Om Om) (qMul s s)) (qMul s s)) :=
    qEq_congr_sub hN (qEq_refl (qMul s s))
  have hcancel : qEq (qSub (qAdd (qMul Om Om) (qMul s s)) (qMul s s)) (qMul Om Om) :=
    qRing_eq (qenv2 (qMul Om Om) (qMul s s))
      (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
      (RExpr.var 0) rfl
  have hO : qEq (qMul Om Om) (qSub (qMul N N) (qMul s s)) :=
    qEq_symm (qEq_trans hNsub hcancel)
  refine ⟨?_, ?_, ?_⟩
  · -- (dtp + dtm) Om^2 = 2 N dL
    have g1a : qEq (qMul (qAdd dtp dtm) (qMul Om Om))
                    (qMul (qAdd dtp dtm) (qSub (qMul N N) (qMul s s))) :=
      qEq_congr_mul (qEq_refl (qAdd dtp dtm)) hO
    have g1b : qEq (qMul (qAdd dtp dtm) (qSub (qMul N N) (qMul s s)))
                    (qAdd (qMul (qMul dtp (qSub N s)) (qAdd N s))
                          (qMul (qMul dtm (qAdd N s)) (qSub N s))) :=
      qRing_eq (qenv4 dtp dtm N s)
        (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
          (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 2))
                     (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
        (RExpr.add
          (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
                     (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
                     (RExpr.sub (RExpr.var 2) (RExpr.var 3)))) rfl
    have g1c : qEq (qAdd (qMul (qMul dtp (qSub N s)) (qAdd N s))
                          (qMul (qMul dtm (qAdd N s)) (qSub N s)))
                    (qAdd (qMul dL (qAdd N s)) (qMul dL (qSub N s))) :=
      qEq_congr_add (qEq_congr_mul hp (qEq_refl (qAdd N s)))
                    (qEq_congr_mul hm (qEq_refl (qSub N s)))
    have g1d : qEq (qAdd (qMul dL (qAdd N s)) (qMul dL (qSub N s)))
                    (qMul (qMul qTwo N) dL) :=
      qRing_eq (qenv3 dL N s)
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
                   (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 1) (RExpr.var 2))))
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.var 0)) rfl
    exact qEq_trans (qEq_trans (qEq_trans g1a g1b) g1c) g1d
  · -- (dtp - dtm) Om^2 = 2 s dL
    have g2a : qEq (qMul (qSub dtp dtm) (qMul Om Om))
                    (qMul (qSub dtp dtm) (qSub (qMul N N) (qMul s s))) :=
      qEq_congr_mul (qEq_refl (qSub dtp dtm)) hO
    have g2b : qEq (qMul (qSub dtp dtm) (qSub (qMul N N) (qMul s s)))
                    (qSub (qMul (qMul dtp (qSub N s)) (qAdd N s))
                          (qMul (qMul dtm (qAdd N s)) (qSub N s))) :=
      qRing_eq (qenv4 dtp dtm N s)
        (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1))
          (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 2))
                     (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
        (RExpr.sub
          (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
                     (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
                     (RExpr.sub (RExpr.var 2) (RExpr.var 3)))) rfl
    have g2c : qEq (qSub (qMul (qMul dtp (qSub N s)) (qAdd N s))
                          (qMul (qMul dtm (qAdd N s)) (qSub N s)))
                    (qSub (qMul dL (qAdd N s)) (qMul dL (qSub N s))) :=
      qEq_congr_sub (qEq_congr_mul hp (qEq_refl (qAdd N s)))
                    (qEq_congr_mul hm (qEq_refl (qSub N s)))
    have g2d : qEq (qSub (qMul dL (qAdd N s)) (qMul dL (qSub N s)))
                    (qMul (qMul qTwo s) dL) :=
      qRing_eq (qenv3 dL N s)
        (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
                   (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 1) (RExpr.var 2))))
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 2)) (RExpr.var 0)) rfl
    exact qEq_trans (qEq_trans (qEq_trans g2a g2b) g2c) g2d
  · -- (dtp - dtm) N = (dtp + dtm) s
    have hEq : qEq (qMul dtp (qSub N s)) (qMul dtm (qAdd N s)) :=
      qEq_trans hp (qEq_symm hm)
    have hzero : qEq (qSub (qMul dtp (qSub N s)) (qMul dtm (qAdd N s))) qZero :=
      qEq_trans (qEq_congr_sub hEq (qEq_refl (qMul dtm (qAdd N s))))
        (qRing_eq (qenv1 (qMul dtm (qAdd N s)))
          (RExpr.sub (RExpr.var 0) (RExpr.var 0)) (RExpr.const 0) rfl)
    have hswap : qEq (qSub (qMul dtp (qSub N s)) (qMul dtm (qAdd N s)))
                      (qSub (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s)) :=
      qRing_eq (qenv4 dtp dtm N s)
        (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
                   (RExpr.mul (RExpr.var 1) (RExpr.add (RExpr.var 2) (RExpr.var 3))))
        (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
                   (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 3))) rfl
    have hzero2 : qEq (qSub (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s)) qZero :=
      qEq_trans (qEq_symm hswap) hzero
    have hgeom : qEq (qMul (qSub dtp dtm) N)
        (qAdd (qSub (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s))
              (qMul (qAdd dtp dtm) s)) :=
      qRing_eq (qenv2 (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s))
        (RExpr.var 0)
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1)) rfl
    have hzeroY : qEq
        (qAdd (qSub (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s))
              (qMul (qAdd dtp dtm) s))
        (qAdd qZero (qMul (qAdd dtp dtm) s)) :=
      qEq_congr_add hzero2 (qEq_refl (qMul (qAdd dtp dtm) s))
    have hzeroY2 : qEq (qAdd qZero (qMul (qAdd dtp dtm) s))
                       (qMul (qAdd dtp dtm) s) :=
      qRing_eq (qenv1 (qMul (qAdd dtp dtm) s))
        (RExpr.add (RExpr.const 0) (RExpr.var 0)) (RExpr.var 0) rfl
    exact qEq_trans (qEq_trans hgeom hzeroY) hzeroY2

/-- The open-radar impedance matching and the symbolic two-leg Kerr radar law. -/
theorem BO10_open_radar_impedance_and_kerr_legs :
    BO10_open_radar_impedance_and_kerr_legs_stmt := by
  unfold BO10_open_radar_impedance_and_kerr_legs_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wEM0 wDm0
    decide
  · unfold wEM26 wDm26
    decide
  · unfold wEM16
    decide
  · unfold wEM25
    decide
  · unfold wEM1 wDm1 bwRatio
    decide
  · decide
  · decide
  · unfold wDm1
    decide
  · unfold wDm1
    decide
  · intro N s Om dtp dtm dL
    exact bo10_kerr_radar_law N s Om dtp dtm dL

end BO10

end Qubiticks
