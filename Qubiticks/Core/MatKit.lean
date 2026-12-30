import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec
import Qubiticks.Core.RingKit

/-!
# MatKit — reusable GMat n laws and the exact 3-qubit partial-trace library

Reusable Stratum-0 support module (mapped to Stratum 0 in the percolation DAG,
matching Core/RingKit).  It consolidates the Gaussian zero laws, defines the
exact 3-qubit state vectors and the cleared partial-trace tangle, and certifies
the two canonical instances (separable and GHZ).  Every theorem is a theorem;
nothing imports Mathlib and the axiom footprint stays inside
{propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace MatKit

open Qubiticks

/-! ## A. the Gaussian zero laws (consolidation of BT.3b) -/

theorem gMul_zero_l (z : GaussianRat) : gEq (gMul gZero z) gZero :=
  bt3_gMul_zero_l z

theorem gMul_zero_r (z : GaussianRat) : gEq (gMul z gZero) gZero :=
  bt3_gMul_zero_r z

theorem gAdd_zero_l (z : GaussianRat) : gEq (gAdd gZero z) z :=
  bt3_gAdd_zero_l z

theorem gAdd_zero_r (z : GaussianRat) : gEq (gAdd z gZero) z :=
  bt3_gAdd_zero_r z

/-! ## B. the exact 3-qubit state vector -/

/-- A 3-qubit state vector: exactly 8 Gaussian amplitudes. -/
def GVec8 := Fin 8 → GaussianRat

/-- The flat index of the computational basis |i j k>. -/
def idx3 (i j k : Fin 2) : Fin 8 := ⟨i.val * 4 + j.val * 2 + k.val, by omega⟩

/-- The squared norm of a 3-qubit state, the sum of the eight squared moduli. -/
def vNorm2 (v : GVec8) : RatV3 :=
  (List.finRange 8).foldr
    (fun k acc => qAdd (gRe (gMul (gConj (v k)) (v k))) acc) qZero

/-- The 2 x 2 partial trace over qubits 2 and 3 (first body):
rho1_ab = sum_{j k} v(a j k) conj(v(b j k)). -/
def rho1Of8 (v : GVec8) (a b : Fin 2) : GaussianRat :=
  (List.finRange 2).foldr (fun j acc0 =>
    (List.finRange 2).foldr (fun k acc =>
      gAdd (gMul (v (idx3 a j k)) (gConj (v (idx3 b j k)))) acc) acc0) gZero

/-- The 2 x 2 partial trace over qubits 1 and 3 (second body):
rho2_ab = sum_{i k} v(i a k) conj(v(i b k)). -/
def rho2Of8 (v : GVec8) (a b : Fin 2) : GaussianRat :=
  (List.finRange 2).foldr (fun i acc0 =>
    (List.finRange 2).foldr (fun k acc =>
      gAdd (gMul (v (idx3 i a k)) (gConj (v (idx3 i b k)))) acc) acc0) gZero

/-- The 2 x 2 partial trace over qubits 1 and 2 (third body):
rho3_ab = sum_{i j} v(i j a) conj(v(i j b)). -/
def rho3Of8 (v : GVec8) (a b : Fin 2) : GaussianRat :=
  (List.finRange 2).foldr (fun i acc0 =>
    (List.finRange 2).foldr (fun j acc =>
      gAdd (gMul (v (idx3 i j a)) (gConj (v (idx3 i j b)))) acc) acc0) gZero

/-- The trace of the square of a 2 x 2 matrix. -/
def tr2 (A : GMat 2) : RatV3 :=
  qAdd (gRe (gMul (A 0 0) (A 0 0)))
    (qAdd (gRe (gMul (A 0 1) (A 1 0)))
      (qAdd (gRe (gMul (A 1 0) (A 0 1)))
        (gRe (gMul (A 1 1) (A 1 1)))))

/-- The cleared 1-body tangle of a reduced matrix tangle1Clear = 2 (vNorm2^2 -
tr_2(rho^2)), the division-free form of tangle1 = tangle1Clear / vNorm2^2. -/
def tangle1Clear (v : GVec8) (rho : GMat 2) : RatV3 :=
  qMul (qOfInt 2) (qSub (qMul (vNorm2 v) (vNorm2 v)) (tr2 rho))

/-- The separable basis state |0 0 0>. -/
def ket000 : GVec8 := fun i => if i = idx3 0 0 0 then gOne else gZero

/-- The cleared GHZ pair (|0 0 0> + |1 1 1>) with amplitude one on each leg. -/
def ketGHZ : GVec8 :=
  fun i => if i.val = 0 ∨ i.val = 7 then gOne else gZero

/-! ## C. the canonical instances -/

/-- The separable state |0 0 0> has unit norm and zero 1-body tangle. -/
theorem ket000_tangle1Clear : qEq (tangle1Clear ket000 (rho1Of8 ket000)) qZero := by
  unfold tangle1Clear vNorm2 tr2 rho1Of8 ket000
  simp [idx3, List.finRange, List.foldr]
  unfold gRe gMul gConj gOne gZero
  simp [qAdd, qMul, qSub, qNeg, qZero, qOfInt]
  decide

/-- The cleared GHZ pair has squared norm two. -/
theorem ketGHZ_vNorm2 : qEq (vNorm2 ketGHZ) (qOfInt 2) := by
  unfold vNorm2 ketGHZ
  simp [List.finRange, List.foldr]
  unfold gRe gMul gConj gOne gZero
  simp [qAdd, qMul, qSub, qNeg, qZero, qOfInt]
  decide

/-- The cleared 1-body tangle of the GHZ pair is four (the division-free
tangle1Clear with vNorm2 squared equal to four on the amplitude-one pair). -/
theorem ketGHZ_tangle1Clear : qEq (tangle1Clear ketGHZ (rho1Of8 ketGHZ)) (qOfInt 4) := by
  unfold tangle1Clear vNorm2 tr2 rho1Of8 ketGHZ
  simp [idx3, List.finRange, List.foldr]
  unfold gRe gMul gConj gOne gZero gAdd
  simp [qAdd, qMul, qSub, qNeg, qZero, qOfInt]
  decide

end MatKit

end Qubiticks
