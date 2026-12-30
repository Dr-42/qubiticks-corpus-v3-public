import Qubiticks.Era2.Strata7_Molecular.MO3_MolecularOrbitalAndCoordination_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 7 (Molecular) - MO.3 - molecular orbital and coordination:
PROOFS.

The bond-order steps, the octahedral crystal-field identities and the Coulson
bending law are certified by the RingKit reflection `qRing_eq`; the ten-row
diatomic ladder, the crystal-field landmarks and the sp3 Hadamard geometry are
kernel-decided.  No choice, no division, no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace MO3

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

/-! ## Section 1: the diatomic doubled bond order -/

/-- The bonding-pair step `twoBO(nb + 2, na) = twoBO(nb, na) + 2`. -/
private theorem twoBO_bond_step (nb na : RatV3) :
    qEq (twoBO (qAdd nb (qOfInt 2)) na)
      (qAdd (twoBO nb na) (qOfInt 2)) := by
  unfold twoBO
  exact qRing_eq (qenv2 nb na)
    (RExpr.sub (RExpr.add (rV 0) (rC 2)) (rV 1))
    (RExpr.add (RExpr.sub (rV 0) (rV 1)) (rC 2))
    rfl

/-- The antibonding-pair step `twoBO(nb, na + 2) = twoBO(nb, na) - 2`. -/
private theorem twoBO_antibond_step (nb na : RatV3) :
    qEq (twoBO nb (qAdd na (qOfInt 2)))
      (qSub (twoBO nb na) (qOfInt 2)) := by
  unfold twoBO
  exact qRing_eq (qenv2 nb na)
    (RExpr.sub (rV 0) (RExpr.add (rV 1) (rC 2)))
    (RExpr.sub (RExpr.sub (rV 0) (rV 1)) (rC 2))
    rfl

/-- The closed-shell invariance `twoBO(nb + 2, na + 2) = twoBO(nb, na)`. -/
private theorem twoBO_closed_shell (nb na : RatV3) :
    qEq (twoBO (qAdd nb (qOfInt 2)) (qAdd na (qOfInt 2))) (twoBO nb na) := by
  unfold twoBO
  exact qRing_eq (qenv2 nb na)
    (RExpr.sub (RExpr.add (rV 0) (rC 2)) (RExpr.add (rV 1) (rC 2)))
    (RExpr.sub (rV 0) (rV 1))
    rfl

/-- Electron conservation `twoBO(nb, na) + 2 na = nb + na`. -/
private theorem twoBO_electron (nb na : RatV3) :
    qEq (qAdd (twoBO nb na) (qMul (qOfInt 2) na)) (qAdd nb na) := by
  unfold twoBO
  exact qRing_eq (qenv2 nb na)
    (RExpr.add (RExpr.sub (rV 0) (rV 1)) (RExpr.mul (rC 2) (rV 1)))
    (RExpr.add (rV 0) (rV 1))
    rfl

/-- **`T.MO.3.1`** the diatomic doubled bond order and the triplet
paramagnetism ladder. -/
theorem MO3_diatomic_bond_order_and_paramagnetism :
    MO3_diatomic_bond_order_and_paramagnetism_stmt := by
  unfold MO3_diatomic_bond_order_and_paramagnetism_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro nb na
    exact twoBO_bond_step nb na
  · intro nb na
    exact twoBO_antibond_step nb na
  · intro nb na
    exact twoBO_closed_shell nb na
  · intro nb na
    exact twoBO_electron nb na
  · unfold diatomicCheck
    decide

/-! ## Section 2: the octahedral and tetrahedral crystal field -/

/-- Octahedral particle-hole antisymmetry
`cfseOh5(6 - a, 4 - b) + cfseOh5(a, b) = 0`. -/
private theorem cfse_particle_hole (a b : RatV3) :
    qEq (qAdd (cfseOh5 (qSub (qOfInt 6) a) (qSub (qOfInt 4) b))
        (cfseOh5 a b)) qZero := by
  unfold cfseOh5
  exact qRing_eq (qenv2 a b)
    (RExpr.add
      (RExpr.sub
        (RExpr.mul (rC 3) (RExpr.sub (rC 4) (rV 1)))
        (RExpr.mul (rC 2) (RExpr.sub (rC 6) (rV 0))))
      (RExpr.sub
        (RExpr.mul (rC 3) (rV 1))
        (RExpr.mul (rC 2) (rV 0))))
    (rC 0)
    rfl

/-- Octahedral half-shell periodicity `cfseOh5(a + 3, b + 2) = cfseOh5(a, b)`. -/
private theorem cfse_half_shell (a b : RatV3) :
    qEq (cfseOh5 (qAdd a (qOfInt 3)) (qAdd b (qOfInt 2))) (cfseOh5 a b) := by
  unfold cfseOh5
  exact qRing_eq (qenv2 a b)
    (RExpr.sub
      (RExpr.mul (rC 3) (RExpr.add (rV 1) (rC 2)))
      (RExpr.mul (rC 2) (RExpr.add (rV 0) (rC 3))))
    (RExpr.sub (RExpr.mul (rC 3) (rV 1)) (RExpr.mul (rC 2) (rV 0)))
    rfl

/-- **`T.MO.3.2`** the universal crystal-field identities and the concrete
octahedral/tetrahedral landmarks. -/
theorem MO3_crystal_field_octahedral_tetrahedral_cfse :
    MO3_crystal_field_octahedral_tetrahedral_cfse_stmt := by
  unfold MO3_crystal_field_octahedral_tetrahedral_cfse_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    exact cfse_particle_hole a b
  · intro a b
    exact cfse_half_shell a b
  · decide

/-! ## Section 3: the tetrahedral sp3 geometry and the Coulson law -/

/-- The universal Coulson/Bent bending identity: from
`(1 - f_i) c_i = -f_i` infer `(1 - f1)(1 - f2)(c2 - c1) = f1 - f2`. -/
private theorem bent_rule (f1 f2 c1 c2 : RatV3)
    (h1 : coulsonEq f1 c1) (h2 : coulsonEq f2 c2) :
    qEq
      (qMul (qMul (qSub qOne f1) (qSub qOne f2)) (qSub c2 c1))
      (qSub f1 f2) := by
  unfold coulsonEq at h1 h2
  have hsplit : qEq
      (qMul (qMul (qSub qOne f1) (qSub qOne f2)) (qSub c2 c1))
      (qSub
        (qMul (qSub qOne f1) (qMul (qSub qOne f2) c2))
        (qMul (qSub qOne f2) (qMul (qSub qOne f1) c1))) := by
    exact qRing_eq (qenv4 f1 f2 c1 c2)
      (RExpr.mul
        (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (RExpr.sub (rC 1) (rV 1)))
        (RExpr.sub (rV 3) (rV 2)))
      (RExpr.sub
        (RExpr.mul (RExpr.sub (rC 1) (rV 0))
          (RExpr.mul (RExpr.sub (rC 1) (rV 1)) (rV 3)))
        (RExpr.mul (RExpr.sub (rC 1) (rV 1))
          (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (rV 2))))
      rfl
  have h2b : qEq
      (qMul (qSub qOne f1) (qMul (qSub qOne f2) c2))
      (qMul (qSub qOne f1) (qNeg f2)) :=
    qEq_congr_mul (qEq_refl (qSub qOne f1)) h2
  have h1b : qEq
      (qMul (qSub qOne f2) (qMul (qSub qOne f1) c1))
      (qMul (qSub qOne f2) (qNeg f1)) :=
    qEq_congr_mul (qEq_refl (qSub qOne f2)) h1
  have hsub : qEq
      (qSub
        (qMul (qSub qOne f1) (qMul (qSub qOne f2) c2))
        (qMul (qSub qOne f2) (qMul (qSub qOne f1) c1)))
      (qSub
        (qMul (qSub qOne f1) (qNeg f2))
        (qMul (qSub qOne f2) (qNeg f1))) :=
    qEq_congr_sub h2b h1b
  have hring : qEq
      (qSub
        (qMul (qSub qOne f1) (qNeg f2))
        (qMul (qSub qOne f2) (qNeg f1)))
      (qSub f1 f2) := by
    exact qRing_eq (qenv4 f1 f2 c1 c2)
      (RExpr.sub
        (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (RExpr.neg (rV 1)))
        (RExpr.mul (RExpr.sub (rC 1) (rV 1)) (RExpr.neg (rV 0))))
      (RExpr.sub (rV 0) (rV 1))
      rfl
  exact qEq_trans hsplit (qEq_trans hsub hring)

/-- **`T.MO.3.3`** the sp3 Hadamard geometry, the Bent bending law and the
cosine landmarks. -/
theorem MO3_tetrahedral_sp3_hybridization_and_3d_geometry :
    MO3_tetrahedral_sp3_hybridization_and_3d_geometry_stmt := by
  unfold MO3_tetrahedral_sp3_hybridization_and_3d_geometry_stmt
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro f1 f2 c1 c2 h1 h2
    exact bent_rule f1 f2 c1 c2 h1 h2
  · unfold coulsonEq
    decide

end MO3

end Qubiticks
