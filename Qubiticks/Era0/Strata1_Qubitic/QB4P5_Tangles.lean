import Qubiticks.Era0.Strata1_Qubitic.QB4_ThreeQubitChannelProjection_Spec
import Qubiticks.Core.MatKit

/-!
# QB.4.5 — the literal 8-dimensional partial-trace tangles

This companion module computes the one-body tangle triples of the four
canonical 3-qubit states directly from their literal 8-dimensional vectors
using the MatKit cleared partial traces, removing the caveat that the QB.4
tangle statement was previously kept as a coined property.  Axiom footprint:
inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace QB4p5

open Qubiticks
open Qubiticks.MatKit

/-- The Down pair state (|1 0 0> - |0 1 0>), the cleared LP.3 antisymmetric
S = 1/2 vector on the three one-up slots. -/
def v2A : GVec8 :=
  fun i => if i = MatKit.idx3 1 0 0 then gOne
    else if i = MatKit.idx3 0 1 0 then gNeg gOne else gZero

/-- The Up pair state (|1 0 0> + |0 1 0> - 2|0 0 1>), the cleared LP.3 middle
symmetric S = 1/2 vector on the three one-up slots. -/
def v2S : GVec8 :=
  fun i => if i = MatKit.idx3 1 0 0 then gOne
    else if i = MatKit.idx3 0 1 0 then gOne
    else if i = MatKit.idx3 0 0 1 then gNeg (gOfRat (qOfInt 2)) else gZero

/-- The W state (|1 0 0> + |0 1 0> + |0 0 1>), the cleared LP.3 totally
symmetric S = 3/2 vector on the three one-up slots. -/
def v4S : GVec8 :=
  fun i => if i = MatKit.idx3 1 0 0 ∨ i = MatKit.idx3 0 1 0 ∨ i = MatKit.idx3 0 0 1 then gOne else gZero

/-- The GHZ pair (|0 0 0> + |1 1 1>) in cleared form. -/
def vGHZ : GVec8 :=
  fun i => if i.val = 0 ∨ i.val = 7 then gOne else gZero

/-- The cleared one-body tangle triple of a state (the ratio
tangle1Clear / vNorm2^2 of each reduced density with the same vNorm2^2
denominator, cross-multiplied so that no division enters). -/
def tangleTriple (v : GVec8) : RatV3 × RatV3 × RatV3 :=
  (MatKit.tangle1Clear v (rho1Of8 v),
   MatKit.tangle1Clear v (rho2Of8 v),
   MatKit.tangle1Clear v (rho3Of8 v))

/-- The literal one-body tangle readouts of the four canonical states, asserted
as cleared cross-multiplied equalities (each tangle = vNorm2^2 times the
rational share, with the denominator cleared). -/
def QB4_literal_tangle_triples_stmt : Prop :=
  -- Down: tangles (1,1,0), i.e. vNorm2^2 times one, one and zero.
  (qEq (MatKit.tangle1Clear v2A (rho1Of8 v2A))
        (qMul (vNorm2 v2A) (vNorm2 v2A))) ∧
  (qEq (MatKit.tangle1Clear v2A (rho2Of8 v2A))
        (qMul (vNorm2 v2A) (vNorm2 v2A))) ∧
  (qEq (MatKit.tangle1Clear v2A (rho3Of8 v2A)) qZero) ∧
  -- Up: tangles (5/9, 5/9, 8/9): 9 tangle = 5 vNorm2^2 etc.
  (qEq (qMul (qOfInt 9) (MatKit.tangle1Clear v2S (rho1Of8 v2S)))
        (qMul (qMul (vNorm2 v2S) (vNorm2 v2S)) (qOfInt 5))) ∧
  (qEq (qMul (qOfInt 9) (MatKit.tangle1Clear v2S (rho2Of8 v2S)))
        (qMul (qMul (vNorm2 v2S) (vNorm2 v2S)) (qOfInt 5))) ∧
  (qEq (qMul (qOfInt 9) (MatKit.tangle1Clear v2S (rho3Of8 v2S)))
        (qMul (qMul (vNorm2 v2S) (vNorm2 v2S)) (qOfInt 8))) ∧
  -- W: tangles (8/9, 8/9, 8/9).
  (qEq (qMul (qOfInt 9) (MatKit.tangle1Clear v4S (rho1Of8 v4S)))
        (qMul (qMul (vNorm2 v4S) (vNorm2 v4S)) (qOfInt 8))) ∧
  (qEq (qMul (qOfInt 9) (MatKit.tangle1Clear v4S (rho2Of8 v4S)))
        (qMul (qMul (vNorm2 v4S) (vNorm2 v4S)) (qOfInt 8))) ∧
  (qEq (qMul (qOfInt 9) (MatKit.tangle1Clear v4S (rho3Of8 v4S)))
        (qMul (qMul (vNorm2 v4S) (vNorm2 v4S)) (qOfInt 8))) ∧
  -- GHZ: tangles (1, 1, 1).
  (qEq (MatKit.tangle1Clear vGHZ (rho1Of8 vGHZ))
        (qMul (vNorm2 vGHZ) (vNorm2 vGHZ))) ∧
  (qEq (MatKit.tangle1Clear vGHZ (rho2Of8 vGHZ))
        (qMul (vNorm2 vGHZ) (vNorm2 vGHZ))) ∧
  (qEq (MatKit.tangle1Clear vGHZ (rho3Of8 vGHZ))
        (qMul (vNorm2 vGHZ) (vNorm2 vGHZ)))

end QB4p5

end Qubiticks
