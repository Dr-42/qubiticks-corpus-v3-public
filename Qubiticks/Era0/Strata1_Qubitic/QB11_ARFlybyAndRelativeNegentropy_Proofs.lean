import Qubiticks.Era0.Strata1_Qubitic.QB11_ARFlybyAndRelativeNegentropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_W_Proofs
import Qubiticks.Core.RingKit

/-!
Era 0 • Strata 1 (Qubitic) — QB.11 — PROOFS.

Three theorems: the non-intersecting AR flyby Vieta theorem and the Kerr ZAMO
simultaneity restoration (§1), the inter-observer relative negentropy of the
cleared Werner pair state and the Hilbert–Schmidt polarization law (§2), and
the electroweak floor invariant with the universal dressing law (§3).  Every
symbolic share identity is certified by the RingKit reflection `qRing_eq`;
the four-by-four trace laws ride the QB0 Gaussian-matrix toolkit; the
concrete rational witnesses close by kernel decision.  No choice.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB11

open Qubiticks

open Qubiticks.QB0

def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a
def qenv2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b
def qenv3 (a b c : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else c
def qenv4 (a b c d : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
def qenv5 (a b c d e : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
def qenv6 (a b c d e f : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else f
def qenv7 (a b c d e f g : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else g
def qenv8 (a b c d e f g h : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else if i = 6 then g else h

/-! ## Section 1: the AR flyby Vieta identities -/



theorem g1_fly_a (Om0sq s0 v : RatV3) :
    qEq (qSub (qAdd Om0sq (qMul s0 s0)) (qMul (qSub v s0) (qSub v s0)))
      (qAdd (qSub Om0sq (qMul v v)) (qMul (qMul (qOfInt 2) v) s0)) := by
  exact Qubiticks.RingKit.qRing_eq (qenv3 Om0sq s0 v) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 1))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 1)))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.var 1))) rfl

theorem g1_fly_b (eps0 v : RatV3) :
    qEq (qSub (qSub qOne (qMul (qOfInt 4) eps0)) (qMul v v))
      (qSub qOne (qAdd (qMul (qOfInt 4) eps0) (qMul v v))) := by
  exact Qubiticks.RingKit.qRing_eq (qenv2 eps0 v) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 0))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 1))) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 1)))) rfl

theorem g1_fly_c (Om2sq u d b tL tR : RatV3) :
    qEq (qSub (flybyL Om2sq u d b tL) (flybyR Om2sq u d b tR))
      (qMul (qAdd tL tR)
        (qSub (qMul Om2sq (qSub tL tR)) (qMul (qMul (qOfInt 2) u) d))) := by
  simp only [flybyL, flybyR]
  exact Qubiticks.RingKit.qRing_eq (qenv6 Om2sq u d b tL tR) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.var 4))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.var 4)) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 3) (Qubiticks.RingKit.RExpr.var 3))))) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 5) (Qubiticks.RingKit.RExpr.var 5))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.var 5))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 3) (Qubiticks.RingKit.RExpr.var 3))))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.var 5)) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.var 5))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.var 2)))) rfl

theorem g1_fly_d (Om2sq u d b tL tR : RatV3) :
    qEq (qSub (flybyL Om2sq u d b tL)
          (qMul tL (qSub (qMul Om2sq (qSub tL tR)) (qMul (qMul (qOfInt 2) u) d))))
      (qSub (qMul Om2sq (qMul tL tR)) (qAdd (qMul d d) (qMul b b))) := by
  simp only [flybyL]
  exact Qubiticks.RingKit.qRing_eq (qenv6 Om2sq u d b tL tR) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.var 4))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.var 4)) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 3) (Qubiticks.RingKit.RExpr.var 3))))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.var 5))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.var 2))))) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 4) (Qubiticks.RingKit.RExpr.var 5))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 3) (Qubiticks.RingKit.RExpr.var 3)))) rfl

theorem g1_fly_e (Om2sq tL tR : RatV3) :
    qEq (qMul (qMul (qAdd tL tR) Om2sq) (qMul (qAdd tL tR) Om2sq))
      (qAdd (qMul (qMul (qSub tL tR) Om2sq) (qMul (qSub tL tR) Om2sq))
        (qMul (qMul (qOfInt 4) Om2sq) (qMul Om2sq (qMul tL tR)))) := by
  exact Qubiticks.RingKit.qRing_eq (qenv3 Om2sq tL tR) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.var 0))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.var 0))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2))))) rfl

theorem g1_fly_f (Om2sq u d b : RatV3) :
    qEq (qAdd (qMul (qMul (qOfInt 2) (qMul u d)) (qMul (qOfInt 2) (qMul u d)))
          (qMul (qMul (qOfInt 4) Om2sq) (qAdd (qMul d d) (qMul b b))))
      (qMul (qOfInt 4)
        (qAdd (qMul (qAdd Om2sq (qMul u u)) (qMul d d)) (qMul Om2sq (qMul b b)))) := by
  exact Qubiticks.RingKit.qRing_eq (qenv4 Om2sq u d b) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 2) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 2)))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 3) (Qubiticks.RingKit.RExpr.var 3))))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.var 1))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 2) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 3) (Qubiticks.RingKit.RExpr.var 3))))) rfl

theorem g2_r1 (pA pB : RatV3) :
    qEq (qSub (qSub qOne pA) (qSub qOne pB)) (qMul (qSub pA pB) (qNeg qOne)) := by
  exact Qubiticks.RingKit.qRing_eq (qenv2 pA pB) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 1))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.neg (Qubiticks.RingKit.RExpr.const 1))) rfl

theorem g2_r2 (pA pB : RatV3) :
    qEq (qSub (qMul (qOfInt 3) pA) (qMul (qOfInt 3) pB))
      (qMul (qSub pA pB) (qOfInt 3)) := by
  exact Qubiticks.RingKit.qRing_eq (qenv2 pA pB) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 3) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 3) (Qubiticks.RingKit.RExpr.var 1))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.const 3)) rfl

theorem g2_lapsegap (pA pB : RatV3) :
    qEq (qMul (qOfInt 4) (qMul (qOfInt 12) (qMul (qSub pA pB) (qSub pA pB))))
      (qMul (qOfInt 3)
        (qMul (qSub (qSub qOne (qMul (qOfInt 4) pA)) (qSub qOne (qMul (qOfInt 4) pB)))
              (qSub (qSub qOne (qMul (qOfInt 4) pA)) (qSub qOne (qMul (qOfInt 4) pB))))) := by
  exact Qubiticks.RingKit.qRing_eq (qenv2 pA pB) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 12) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 1))))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 3) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 0))) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 1)))) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 0))) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 4) (Qubiticks.RingKit.RExpr.var 1)))))) rfl

theorem g2_zerograd (pA : RatV3) :
    qEq (qMul (qOfInt 12) (qMul (qSub pA pA) (qSub pA pA))) qZero := by
  exact Qubiticks.RingKit.qRing_eq (qenv1 pA) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.const 12) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.sub (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 0)))) (Qubiticks.RingKit.RExpr.const 0) rfl

theorem g3_dress_a (g2d s2w del : RatV3) :
    qEq (qMul (qMul g2d s2w) (qAdd qOne del))
      (qMul (qMul g2d (qAdd qOne del)) s2w) := by
  exact Qubiticks.RingKit.qRing_eq (qenv3 g2d s2w del) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 1)) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.var 1)) rfl

theorem g3_dress_b (g2d s2w del : RatV3) :
    qEq (qMul (qMul (qMul g2d g2d) (qMul s2w (qAdd qOne del))) (qAdd qOne del))
      (qMul (qMul (qMul g2d (qAdd qOne del)) (qMul g2d (qAdd qOne del))) s2w) := by
  exact Qubiticks.RingKit.qRing_eq (qenv3 g2d s2w del) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.var 0)) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 1) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 2)))) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 2))) (Qubiticks.RingKit.RExpr.mul (Qubiticks.RingKit.RExpr.var 0) (Qubiticks.RingKit.RExpr.add (Qubiticks.RingKit.RExpr.const 1) (Qubiticks.RingKit.RExpr.var 2)))) (Qubiticks.RingKit.RExpr.var 1)) rfl


/-! ## Section 2: the Gaussian and matrix algebra for the trace laws -/


theorem gg_add (a b : RatV3) : gEq (gAdd (gOfRat a) (gOfRat b)) (gOfRat (qAdd a b)) := by
  refine ⟨?_, ?_⟩
  · rfl
  · exact qZero_add qZero

theorem gg_sub (a b : RatV3) : gEq (gSub (gOfRat a) (gOfRat b)) (gOfRat (qSub a b)) := by
  refine ⟨?_, ?_⟩
  · rfl
  · exact qEq_trans (qZero_add (qNeg qZero)) (by decide : qEq (qNeg qZero) qZero)

theorem gg_neg (a : RatV3) : gEq (gNeg (gOfRat a)) (gOfRat (qNeg a)) := by
  refine ⟨?_, ?_⟩
  · rfl
  · exact (by decide : qEq (qNeg qZero) qZero)

theorem gg_mul_neg_l (a b : GaussianRat) : gEq (gMul (gNeg a) b) (gNeg (gMul a b)) :=
  bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_symm (bt3_gMul_neg_one_l a)) (bt3_gEq_refl b))
    (bt3_gEq_trans (bt3_gMul_assoc_l (gNeg gOne) a b) (bt3_gMul_neg_one_l (gMul a b)))

theorem gg_mul_neg_r (a b : GaussianRat) : gEq (gMul a (gNeg b)) (gNeg (gMul a b)) :=
  bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl a) (bt3_gEq_symm (bt3_gMul_neg_one_l b)))
    (bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l a (gNeg gOne) b))
      (bt3_gEq_trans
        (bt3_gMul_congr (bt3_gMul_comm_l a (gNeg gOne)) (bt3_gEq_refl b))
        (bt3_gEq_trans (bt3_gMul_assoc_l (gNeg gOne) a b) (bt3_gMul_neg_one_l (gMul a b)))))

theorem gg_sub_mul (c d x : GaussianRat) :
    gEq (gSub (gMul c x) (gMul d x)) (gMul (gSub c d) x) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_refl (gMul c x)) (bt3_gEq_symm (gg_mul_neg_l d x)))
    (bt3_gEq_symm (qb0_gMul_distrib_r c (gNeg d) x))

theorem gg_neg_one_sq : gEq (gMul (gNeg gOne) (gNeg gOne)) gOne :=
  bt3_gEq_trans (bt3_gMul_neg_one_l (gNeg gOne)) (bt3_gNeg_neg_l gOne)

theorem gg_abel (a b c d : GaussianRat) :
    gEq (gAdd (gAdd a (gNeg b)) (gAdd (gNeg c) d))
      (gAdd (gAdd (gAdd a d) (gNeg b)) (gNeg c)) :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_comm_l (gNeg c) d))
    (bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_assoc_l (gAdd a (gNeg b)) d (gNeg c)))
      (bt3_gAdd_congr
        (bt3_gEq_trans (bt3_gAdd_assoc_l a (gNeg b) d)
          (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl a) (bt3_gAdd_comm_l (gNeg b) d))
            (bt3_gEq_symm (bt3_gAdd_assoc_l a d (gNeg b)))))
        (bt3_gEq_refl (gNeg c))))

theorem mm_neg_scale (B : Mat4) : mEq (mNeg B) (mScale (gNeg gOne) B) :=
  fun i j => bt3_gEq_symm (bt3_gMul_neg_one_l (B i j))

theorem mm_scale_neg (B : Mat4) : mEq (mScale (gNeg gOne) B) (mNeg B) :=
  fun i j => bt3_gMul_neg_one_l (B i j)

theorem mm_scale_one (A : Mat4) : mEq (mScale gOne A) A :=
  fun i j => bt3_gMul_one_l (A i j)

theorem mm_scale_sub (c d : GaussianRat) (A : Mat4) :
    mEq (mSub (mScale c A) (mScale d A)) (mScale (gSub c d) A) :=
  fun i j => gg_sub_mul c d (A i j)

theorem mm_neg_add (A B : Mat4) : mEq (mNeg (mAdd A B)) (mAdd (mNeg A) (mNeg B)) :=
  fun i j => qb0_gNeg_add (A i j) (B i j)

theorem mm_scale_mAdd (c : GaussianRat) (X Y : Mat4) :
    mEq (mScale c (mAdd X Y)) (mAdd (mScale c X) (mScale c Y)) :=
  fun i j => bt3_gMul_distrib_l c (X i j) (Y i j)

theorem mm_scale_gOfRat (a b : RatV3) (A : Mat4) :
    mEq (mScale (gOfRat a) (mScale (gOfRat b) A)) (mScale (gOfRat (qMul a b)) A) :=
  bt3_mEq_trans (bt3_mEq_symm (qb0_mScale_assoc (gOfRat a) (gOfRat b) A))
    (qb0_mScale_congr (gEq_gOfRat_mul a b) (bt3_mEq_refl A))

theorem mm_mul_neg_r (A B : Mat4) : mEq (mMul A (mNeg B)) (mNeg (mMul A B)) :=
  bt3_mEq_trans (qb0_mMul_congr (bt3_mEq_refl A) (mm_neg_scale B))
    (bt3_mEq_trans (qb0_mMul_scale_m_r (gNeg gOne) A B) (mm_scale_neg (mMul A B)))

theorem mm_mul_neg_l (A B : Mat4) : mEq (mMul (mNeg A) B) (mNeg (mMul A B)) :=
  bt3_mEq_trans (qb0_mMul_congr (mm_neg_scale A) (bt3_mEq_refl B))
    (bt3_mEq_trans (qb0_mMul_scale_m_l (gNeg gOne) A B) (mm_scale_neg (mMul A B)))

theorem mm_mul_neg_neg (A B : Mat4) : mEq (mMul (mNeg A) (mNeg B)) (mMul A B) := by
  refine bt3_mEq_trans (qb0_mMul_congr (mm_neg_scale A) (mm_neg_scale B)) ?_
  refine bt3_mEq_trans (qb0_mMul_scale_m_l (gNeg gOne) A (mScale (gNeg gOne) B)) ?_
  refine bt3_mEq_trans
    (qb0_mScale_congr (bt3_gEq_refl (gNeg gOne)) (qb0_mMul_scale_m_r (gNeg gOne) A B)) ?_
  refine bt3_mEq_trans (bt3_mEq_symm (qb0_mScale_assoc (gNeg gOne) (gNeg gOne) (mMul A B))) ?_
  refine bt3_mEq_trans (qb0_mScale_congr gg_neg_one_sq (bt3_mEq_refl (mMul A B))) ?_
  exact mm_scale_one (mMul A B)

theorem mm_tr_neg (X : Mat4) : gEq (tr4 (mNeg X)) (gNeg (tr4 X)) :=
  bt3_gEq_trans (qb0_mTr_congr (mm_neg_scale X))
    (bt3_gEq_trans (qb0_mTr_scale (gNeg gOne) X) (bt3_gMul_neg_one_l (tr4 X)))

theorem rhoW3_sub (pA pB : RatV3) :
    mEq (mSub (rhoW3 pA) (rhoW3 pB))
      (mScale (gOfRat (qSub pA pB))
        (mAdd (mScale (gOfRat (qNeg qOne)) PiR) (mScale (gOfRat (qOfInt 3)) PiV))) := by
  unfold rhoW3
  have h1 : mEq
      (mSub (mAdd (mScale (gOfRat (qSub qOne pA)) PiR) (mScale (gOfRat (qMul (qOfInt 3) pA)) PiV))
            (mAdd (mScale (gOfRat (qSub qOne pB)) PiR) (mScale (gOfRat (qMul (qOfInt 3) pB)) PiV)))
      (mAdd (mSub (mScale (gOfRat (qSub qOne pA)) PiR) (mScale (gOfRat (qSub qOne pB)) PiR))
            (mSub (mScale (gOfRat (qMul (qOfInt 3) pA)) PiV) (mScale (gOfRat (qMul (qOfInt 3) pB)) PiV))) :=
    qb0_mSub_add _ _ _ _
  refine bt3_mEq_trans h1 ?_
  have h2 : mEq
      (mAdd (mSub (mScale (gOfRat (qSub qOne pA)) PiR) (mScale (gOfRat (qSub qOne pB)) PiR))
            (mSub (mScale (gOfRat (qMul (qOfInt 3) pA)) PiV) (mScale (gOfRat (qMul (qOfInt 3) pB)) PiV)))
      (mAdd (mScale (gSub (gOfRat (qSub qOne pA)) (gOfRat (qSub qOne pB))) PiR)
            (mScale (gSub (gOfRat (qMul (qOfInt 3) pA)) (gOfRat (qMul (qOfInt 3) pB))) PiV)) :=
    qb0_mAdd_congr (mm_scale_sub _ _ PiR) (mm_scale_sub _ _ PiV)
  refine bt3_mEq_trans h2 ?_
  have h3 : mEq
      (mAdd (mScale (gSub (gOfRat (qSub qOne pA)) (gOfRat (qSub qOne pB))) PiR)
            (mScale (gSub (gOfRat (qMul (qOfInt 3) pA)) (gOfRat (qMul (qOfInt 3) pB))) PiV))
      (mAdd (mScale (gOfRat (qSub (qSub qOne pA) (qSub qOne pB))) PiR)
            (mScale (gOfRat (qSub (qMul (qOfInt 3) pA) (qMul (qOfInt 3) pB))) PiV)) :=
    qb0_mAdd_congr (qb0_mScale_congr (gg_sub _ _) (bt3_mEq_refl PiR))
      (qb0_mScale_congr (gg_sub _ _) (bt3_mEq_refl PiV))
  refine bt3_mEq_trans h3 ?_
  have h4 : mEq
      (mAdd (mScale (gOfRat (qSub (qSub qOne pA) (qSub qOne pB))) PiR)
            (mScale (gOfRat (qSub (qMul (qOfInt 3) pA) (qMul (qOfInt 3) pB))) PiV))
      (mAdd (mScale (gOfRat (qMul (qSub pA pB) (qNeg qOne))) PiR)
            (mScale (gOfRat (qMul (qSub pA pB) (qOfInt 3))) PiV)) :=
    qb0_mAdd_congr (qb0_mScale_congr (gOfRat_congr (g2_r1 pA pB)) (bt3_mEq_refl PiR))
      (qb0_mScale_congr (gOfRat_congr (g2_r2 pA pB)) (bt3_mEq_refl PiV))
  refine bt3_mEq_trans h4 ?_
  have h5 : mEq
      (mAdd (mScale (gOfRat (qMul (qSub pA pB) (qNeg qOne))) PiR)
            (mScale (gOfRat (qMul (qSub pA pB) (qOfInt 3))) PiV))
      (mAdd (mScale (gOfRat (qSub pA pB)) (mScale (gOfRat (qNeg qOne)) PiR))
            (mScale (gOfRat (qSub pA pB)) (mScale (gOfRat (qOfInt 3)) PiV))) :=
    qb0_mAdd_congr (bt3_mEq_symm (mm_scale_gOfRat (qSub pA pB) (qNeg qOne) PiR))
      (bt3_mEq_symm (mm_scale_gOfRat (qSub pA pB) (qOfInt 3) PiV))
  refine bt3_mEq_trans h5 ?_
  exact bt3_mEq_symm (mm_scale_mAdd (gOfRat (qSub pA pB))
    (mScale (gOfRat (qNeg qOne)) PiR) (mScale (gOfRat (qOfInt 3)) PiV))

theorem tr_rhoW3_diff (pA pB : RatV3) :
    gEq (tr4 (mMul (mSub (rhoW3 pA) (rhoW3 pB)) (mSub (rhoW3 pA) (rhoW3 pB))))
      (gOfRat (qMul (qOfInt 12) (qMul (qSub pA pB) (qSub pA pB)))) := by
  let M : Mat4 := mAdd (mScale (gOfRat (qNeg qOne)) PiR) (mScale (gOfRat (qOfInt 3)) PiV)
  let c : RatV3 := qMul (qSub pA pB) (qSub pA pB)
  have h1 : mEq (mSub (rhoW3 pA) (rhoW3 pB)) (mScale (gOfRat (qSub pA pB)) M) :=
    rhoW3_sub pA pB
  have h2 : mEq (mMul (mSub (rhoW3 pA) (rhoW3 pB)) (mSub (rhoW3 pA) (rhoW3 pB)))
      (mMul (mScale (gOfRat (qSub pA pB)) M) (mScale (gOfRat (qSub pA pB)) M)) :=
    qb0_mMul_congr h1 h1
  have h3 : mEq (mMul (mScale (gOfRat (qSub pA pB)) M) (mScale (gOfRat (qSub pA pB)) M))
      (mScale (gMul (gOfRat (qSub pA pB)) (gOfRat (qSub pA pB))) (mMul M M)) := by
    refine bt3_mEq_trans
      (qb0_mMul_scale_m_l (gOfRat (qSub pA pB)) M (mScale (gOfRat (qSub pA pB)) M)) ?_
    refine bt3_mEq_trans
      (qb0_mScale_congr (bt3_gEq_refl _) (qb0_mMul_scale_m_r (gOfRat (qSub pA pB)) M M)) ?_
    exact bt3_mEq_symm (qb0_mScale_assoc (gOfRat (qSub pA pB)) (gOfRat (qSub pA pB)) (mMul M M))
  have h4 : mEq (mScale (gMul (gOfRat (qSub pA pB)) (gOfRat (qSub pA pB))) (mMul M M))
      (mScale (gOfRat c) (mMul M M)) :=
    qb0_mScale_congr (gEq_gOfRat_mul (qSub pA pB) (qSub pA pB)) (bt3_mEq_refl (mMul M M))
  have hm : mEq (mMul (mSub (rhoW3 pA) (rhoW3 pB)) (mSub (rhoW3 pA) (rhoW3 pB)))
      (mScale (gOfRat c) (mMul M M)) :=
    bt3_mEq_trans h2 (bt3_mEq_trans h3 h4)
  have htr : gEq (tr4 (mMul (mSub (rhoW3 pA) (rhoW3 pB)) (mSub (rhoW3 pA) (rhoW3 pB))))
      (gMul (gOfRat c) (tr4 (mMul M M))) :=
    bt3_gEq_trans (qb0_mTr_congr hm) (qb0_mTr_scale (gOfRat c) (mMul M M))
  have hMt : gEq (tr4 (mMul M M)) (gOfRat (qOfInt 12)) := by decide
  refine bt3_gEq_trans htr ?_
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat c)) hMt) ?_
  refine bt3_gEq_trans (gEq_gOfRat_mul c (qOfInt 12)) ?_
  exact gOfRat_congr (qMul_comm c (qOfInt 12))

theorem pol_identity (dA dB : GMat 4) :
    gEq (tr4 (mMul (mSub dA dB) (mSub dA dB)))
      (gSub (gSub (gAdd (tr4 (mMul dA dA)) (tr4 (mMul dB dB))) (tr4 (mMul dA dB)))
        (tr4 (mMul dB dA))) := by
  let X : Mat4 := mMul dA dA
  let Y : Mat4 := mMul dA dB
  let Z : Mat4 := mMul dB dA
  let W : Mat4 := mMul dB dB
  have e1 : mEq (mMul (mSub dA dB) (mSub dA dB))
      (mAdd (mMul dA (mAdd dA (mNeg dB))) (mMul (mNeg dB) (mAdd dA (mNeg dB)))) :=
    qb0_mMul_add_l dA (mNeg dB) (mAdd dA (mNeg dB))
  have e2 : mEq (mAdd (mMul dA (mAdd dA (mNeg dB))) (mMul (mNeg dB) (mAdd dA (mNeg dB))))
      (mAdd (mAdd (mMul dA dA) (mMul dA (mNeg dB)))
            (mAdd (mMul (mNeg dB) dA) (mMul (mNeg dB) (mNeg dB)))) :=
    qb0_mAdd_congr (qb0_mMul_add_r dA dA (mNeg dB))
      (qb0_mMul_add_r (mNeg dB) dA (mNeg dB))
  have e3 : mEq
      (mAdd (mAdd (mMul dA dA) (mMul dA (mNeg dB)))
            (mAdd (mMul (mNeg dB) dA) (mMul (mNeg dB) (mNeg dB))))
      (mAdd (mAdd X (mNeg Y)) (mAdd (mNeg Z) W)) :=
    qb0_mAdd_congr (qb0_mAdd_congr (bt3_mEq_refl X) (mm_mul_neg_r dA dB))
      (qb0_mAdd_congr (mm_mul_neg_l dB dA) (mm_mul_neg_neg dB dB))
  have hExp : mEq (mMul (mSub dA dB) (mSub dA dB))
      (mAdd (mAdd X (mNeg Y)) (mAdd (mNeg Z) W)) :=
    bt3_mEq_trans e1 (bt3_mEq_trans e2 e3)
  have t1 : gEq (tr4 (mAdd (mAdd X (mNeg Y)) (mAdd (mNeg Z) W)))
      (gAdd (tr4 (mAdd X (mNeg Y))) (tr4 (mAdd (mNeg Z) W))) := qb0_mTr_add _ _
  have t2 : gEq (tr4 (mAdd X (mNeg Y))) (gAdd (tr4 X) (tr4 (mNeg Y))) := qb0_mTr_add X (mNeg Y)
  have t3 : gEq (tr4 (mAdd (mNeg Z) W)) (gAdd (tr4 (mNeg Z)) (tr4 W)) := qb0_mTr_add (mNeg Z) W
  have t4 : gEq (tr4 (mNeg Y)) (gNeg (tr4 Y)) := mm_tr_neg Y
  have t5 : gEq (tr4 (mNeg Z)) (gNeg (tr4 Z)) := mm_tr_neg Z
  have hT : gEq (tr4 (mMul (mSub dA dB) (mSub dA dB)))
      (gAdd (gAdd (tr4 X) (gNeg (tr4 Y))) (gAdd (gNeg (tr4 Z)) (tr4 W))) := by
    refine bt3_gEq_trans (qb0_mTr_congr hExp) ?_
    refine bt3_gEq_trans t1 ?_
    refine bt3_gEq_trans
      (bt3_gAdd_congr
        (bt3_gEq_trans t2 (bt3_gAdd_congr (bt3_gEq_refl (tr4 X)) t4))
        (bt3_gEq_trans t3 (bt3_gAdd_congr t5 (bt3_gEq_refl (tr4 W))))) ?_
    exact bt3_gEq_refl _
  exact bt3_gEq_trans hT (gg_abel (tr4 X) (tr4 Y) (tr4 Z) (tr4 W))

theorem s3_prod (g2 s2w del g2d s2wd : RatV3)
    (h1 : qEq (qMul g2d (qAdd qOne del)) g2)
    (h2 : qEq s2wd (qMul s2w (qAdd qOne del))) :
    qEq (qMul g2d s2wd) (qMul g2 s2w) :=
  qEq_trans (qEq_congr_mul (qEq_refl g2d) h2)
    (qEq_trans (qEq_symm (qMul_assoc g2d s2w (qAdd qOne del)))
      (qEq_trans (g3_dress_a g2d s2w del) (qEq_congr_mul h1 (qEq_refl s2w))))

theorem s3_dress (g2 s2w del g2d s2wd : RatV3)
    (h1 : qEq (qMul g2d (qAdd qOne del)) g2)
    (h2 : qEq s2wd (qMul s2w (qAdd qOne del))) :
    qEq (qMul (qMul (qMul g2d g2d) s2wd) (qAdd qOne del)) (qMul (qMul g2 g2) s2w) :=
  qEq_trans (qEq_congr_mul (qEq_congr_mul (qEq_refl (qMul g2d g2d)) h2) (qEq_refl (qAdd qOne del)))
    (qEq_trans (g3_dress_b g2d s2w del)
      (qEq_congr_mul (qEq_congr_mul h1 h1) (qEq_refl s2w)))

/-! ## Section 3: the three theorem statements -/

theorem QB11_nonintersecting_ar_flyby_vieta :
    QB11_nonintersecting_ar_flyby_vieta_stmt := by
  unfold QB11_nonintersecting_ar_flyby_vieta_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Om0sq s0 v; exact g1_fly_a Om0sq s0 v
  · intro eps0 v; exact g1_fly_b eps0 v
  · intro Om2sq u d b tL tR; exact g1_fly_c Om2sq u d b tL tR
  · intro Om2sq u d b tL tR; exact g1_fly_d Om2sq u d b tL tR
  · intro Om2sq tL tR; exact g1_fly_e Om2sq tL tR
  · intro Om2sq u d b; exact g1_fly_f Om2sq u d b
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem QB11_interobserver_relative_negentropy :
    QB11_interobserver_relative_negentropy_stmt := by
  unfold QB11_interobserver_relative_negentropy_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pA pB; exact tr_rhoW3_diff pA pB
  · intro pA pB; exact g2_lapsegap pA pB
  · intro dA dB; exact pol_identity dA dB
  · intro pA; exact g2_zerograd pA
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem QB11_ew_floor_invariant_and_dressing :
    QB11_ew_floor_invariant_and_dressing_stmt := by
  unfold QB11_ew_floor_invariant_and_dressing_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g2 s2w del g2d s2wd h1 h2; exact s3_prod g2 s2w del g2d s2wd h1 h2
  · intro g2 s2w del g2d s2wd h1 h2; exact s3_dress g2 s2w del g2d s2wd h1 h2
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end QB11

end Qubiticks
