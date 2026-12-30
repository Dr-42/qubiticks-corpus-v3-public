import Qubiticks.Era2.Strata6_Isotopic.IT11_SuperheavyIslandAndHorizonCollision_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 6 (Isotopic) - IT.11 - the superheavy island and the horizon
collision:
PROOFS.

The closed fissility and beta-valley certificates are kernel decisions.  The
four-step Lyapunov laws and the two-slit interference identities are closed
over symbolic RatV3 shares by the RingKit reflection qRing_eq.  No choice, no
division, no floats.
-/

set_option maxHeartbeats 32000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT11

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments -/

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def qenv7 (a b c d e f g : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else if i = 4 then e else if i = 5 then f else g

private def qenv10 (a b c d e f g h i j : RatV3) : Nat → RatV3 :=
  fun k =>
    if k = 0 then a else if k = 1 then b else if k = 2 then c else
      if k = 3 then d else if k = 4 then e else if k = 5 then f else
      if k = 6 then g else if k = 7 then h else if k = 8 then i else j

private def rV (i : Nat) : RExpr := RExpr.var i

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-! ## Section 1: the corpus-derived liquid-drop functional: fissility -/

/-- **`T.IT.11.1`** the QB.7 magic closures and the sub-critical and
super-critical fissility landscape at the QB.14 inverse-alpha bracket.  Every
conjunct is closed, so the kernel decides it. -/
theorem IT11_zero_fit_fissility_landscape :
    IT11_zero_fit_fissility_landscape_stmt := by
  unfold IT11_zero_fit_fissility_landscape_stmt isSubCrit isSupCrit
  decide

/-! ## Section 2: the beta valley and the horizon collision -/

/-- **`T.IT.11.2`** the outward four-digit ln 2 bracket, the four cleared
beta-valley windows at N = 184 and N = 258, the N = 258 collision with the
AT.6 Z = 138 horizon, and the two exact liquid-drop polynomial bridges
(valley-reduction and radius-to-Coulomb certificates). -/
theorem IT11_beta_valley_and_horizon_collision :
    IT11_beta_valley_and_horizon_collision_stmt := by
  unfold IT11_beta_valley_and_horizon_collision_stmt valleyWindow cubeBracket valleyGt valleyLt isSupCrit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro av aa aS ac ln2 invA r cA Z A
    unfold valleyRedL valleyRedR
    exact qRing_eq (qenv10 av aa aS ac ln2 invA r cA Z A)
      (RExpr.sub
        (RExpr.mul (RExpr.mul (RExpr.const 26) (rV 5))
          (RExpr.sub
            (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 4) (rV 1)) (rV 7)) (rV 8))
            (RExpr.mul (RExpr.mul (RExpr.const 2) (rV 1)) (rV 9))))
        (RExpr.mul (RExpr.mul (RExpr.const 2) (rV 1))
          (RExpr.sub
            (RExpr.mul
              (RExpr.add
                (RExpr.mul (RExpr.const 52) (rV 5))
                (RExpr.mul (RExpr.mul (RExpr.const 81) (rV 4)) (rV 6)))
              (rV 8))
            (RExpr.mul (RExpr.mul (RExpr.const 26) (rV 5)) (rV 9)))))
      (RExpr.add
        (RExpr.add
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 26) (rV 5)) (rV 8))
            (RExpr.sub (rV 7) (RExpr.mul (rV 3) (rV 6))))
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 26) (rV 6)) (rV 8))
            (RExpr.sub (RExpr.mul (rV 3) (rV 5)) (RExpr.mul (RExpr.const 6) (rV 2)))))
        (RExpr.add
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 6) (rV 6)) (rV 8))
            (RExpr.sub (RExpr.mul (RExpr.const 26) (rV 2)) (RExpr.mul (RExpr.const 27) (rV 0))))
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 162) (rV 6)) (rV 8))
            (RExpr.sub (rV 0) (RExpr.mul (rV 1) (rV 4))))))
      rfl
  · intro h0 ac invA aS av ln2 rho
    unfold radiusCertL radiusCertR
    exact qRing_eq (qenv7 h0 ac invA aS av ln2 rho)
      (RExpr.mul (RExpr.mul (RExpr.const 130) (rV 0))
        (RExpr.sub (RExpr.mul (rV 1) (rV 2)) (RExpr.mul (RExpr.const 6) (rV 3))))
      (RExpr.add
        (RExpr.add
          (RExpr.neg
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 5) (rV 1)) (rV 2))
              (RExpr.sub
                (RExpr.mul (RExpr.mul (RExpr.const 45) (rV 5)) (rV 6))
                (RExpr.mul (RExpr.const 26) (rV 0)))))
          (RExpr.mul (RExpr.mul (RExpr.const 45) (rV 5))
            (RExpr.sub
              (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 5) (rV 6)) (rV 2)) (rV 1))
              (RExpr.const 3))))
        (RExpr.neg
          (RExpr.add
            (RExpr.mul (RExpr.const 135)
              (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.const 6) (rV 0)) (rV 4)) (rV 5)))
            (RExpr.mul (RExpr.mul (RExpr.const 30) (rV 0))
              (RExpr.sub (RExpr.mul (RExpr.const 26) (rV 3)) (RExpr.mul (RExpr.const 27) (rV 4)))))))
      rfl

/-! ## Section 3: capacity, Lyapunov telescoping and two-slit interference -/

/-- **`T.IT.11.3`** the capacity lock, four-step multiplicative and additive
Lyapunov telescoping, and the exact two-slit graph-ket interference law with
its persistence, vacuum and choice specialisations. -/
theorem IT11_lyapunov_telescoping_and_graph_ket_interference :
    IT11_lyapunov_telescoping_and_graph_ket_interference_stmt := by
  unfold IT11_lyapunov_telescoping_and_graph_ket_interference_stmt
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r x0 x1 x2 x3 x4 h1 h2 h3 h4
    have h12 : qEq x2 (qMul r (qMul r x0)) :=
      qEq_trans h2 (qEq_congr_mul (qEq_refl r) h1)
    have h123 : qEq x3 (qMul r (qMul r (qMul r x0))) :=
      qEq_trans h3 (qEq_congr_mul (qEq_refl r) h12)
    have h1234 : qEq x4 (qMul r (qMul r (qMul r (qMul r x0)))) :=
      qEq_trans h4 (qEq_congr_mul (qEq_refl r) h123)
    have hring : qEq (qMul r (qMul r (qMul r (qMul r x0))))
        (qMul (lyapR4 r) x0) := by
      unfold lyapR4
      exact qRing_eq (qenv2 r x0)
        (RExpr.mul (rV 0)
          (RExpr.mul (rV 0) (RExpr.mul (rV 0) (RExpr.mul (rV 0) (rV 1)))))
        (RExpr.mul (RExpr.mul (rSq (rV 0)) (rSq (rV 0))) (rV 1))
        rfl
    exact qEq_trans h1234 hring
  · intro l0 l1 l2 l3 l4 d h1 h2 h3 h4
    have h12 : qEq l2 (qAdd (qAdd l0 d) d) :=
      qEq_trans h2 (qEq_congr_add h1 (qEq_refl d))
    have h123 : qEq l3 (qAdd (qAdd (qAdd l0 d) d) d) :=
      qEq_trans h3 (qEq_congr_add h12 (qEq_refl d))
    have h1234 : qEq l4 (qAdd (qAdd (qAdd (qAdd l0 d) d) d) d) :=
      qEq_trans h4 (qEq_congr_add h123 (qEq_refl d))
    have hsub : qEq (qSub l4 l0)
        (qSub (qAdd (qAdd (qAdd (qAdd l0 d) d) d) d) l0) :=
      qEq_congr_sub h1234 (qEq_refl l0)
    have hring : qEq
        (qSub (qAdd (qAdd (qAdd (qAdd l0 d) d) d) d) l0)
        (qMul (qOfInt 4) d) := by
      exact qRing_eq (qenv2 l0 d)
        (RExpr.sub
          (RExpr.add
            (RExpr.add
              (RExpr.add (RExpr.add (rV 0) (rV 1)) (rV 1))
              (rV 1))
            (rV 1))
          (rV 0))
        (RExpr.mul (RExpr.const 4) (rV 1))
        rfl
    exact qEq_trans hsub hring
  · intro c1 s1 c2 s2
    unfold prob4
    exact qRing_eq (qenv4 c1 s1 c2 s2)
      (RExpr.add
        (RExpr.mul (RExpr.add (rV 0) (rV 2)) (RExpr.add (rV 0) (rV 2)))
        (RExpr.mul (RExpr.add (rV 1) (rV 3)) (RExpr.add (rV 1) (rV 3))))
      (RExpr.add
        (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
        (RExpr.add
          (RExpr.add (RExpr.mul (rV 2) (rV 2))
            (RExpr.mul (rV 3) (rV 3)))
          (RExpr.mul (RExpr.const 2)
            (RExpr.add (RExpr.mul (rV 0) (rV 2))
              (RExpr.mul (rV 1) (rV 3))))))
      rfl
  · intro c1 s1
    unfold prob4
    exact qRing_eq (qenv2 c1 s1)
      (RExpr.add
        (RExpr.mul (RExpr.add (rV 0) (rV 0)) (RExpr.add (rV 0) (rV 0)))
        (RExpr.mul (RExpr.add (rV 1) (rV 1)) (RExpr.add (rV 1) (rV 1))))
      (RExpr.mul (RExpr.const 4)
        (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
      rfl
  · intro c1 s1
    unfold prob4
    exact qRing_eq (qenv2 c1 s1)
      (RExpr.add
        (RExpr.mul
          (RExpr.add (rV 0) (RExpr.neg (rV 0)))
          (RExpr.add (rV 0) (RExpr.neg (rV 0))))
        (RExpr.mul
          (RExpr.add (rV 1) (RExpr.neg (rV 1)))
          (RExpr.add (rV 1) (RExpr.neg (rV 1)))))
      (RExpr.const 0)
      rfl
  · intro c1 s1
    unfold prob4
    exact qRing_eq (qenv2 c1 s1)
      (RExpr.add
        (RExpr.mul
          (RExpr.add (rV 0) (RExpr.neg (rV 1)))
          (RExpr.add (rV 0) (RExpr.neg (rV 1))))
        (RExpr.mul
          (RExpr.add (rV 1) (rV 0))
          (RExpr.add (rV 1) (rV 0))))
      (RExpr.mul (RExpr.const 2)
        (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
      rfl

end IT11

end Qubiticks
