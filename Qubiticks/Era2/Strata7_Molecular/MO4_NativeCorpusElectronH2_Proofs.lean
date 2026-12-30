import Qubiticks.Era2.Strata7_Molecular.MO4_NativeCorpusElectronH2_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Proofs

/-!
Era 2 - Strata 7 (Molecular) - MO.4 - the native corpus-electron H2:
PROOFS.

The alternating-series brackets, the virial chains, the curvature enclosure and
every four-corner H2 enclosure are closed by the kernel's decide. The three
Weinbaum overlap limits are reflective polynomial identities through qRing_eq;
the universal three-point curvature positivity is assembled from the BT.2 order
and product lemmas.
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks
namespace MO4
open Qubiticks
open Qubiticks.RingKit

/-! ## reflective helpers -/

private def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def rS11 : RExpr := RExpr.add (rC 1) (RExpr.mul (rV 0) (rV 0))

private def rS12 : RExpr := RExpr.mul (rC 2) (rV 0)

private def rSc (c : RExpr) : RExpr :=
  RExpr.add
    (RExpr.mul rS11 (RExpr.add (rC 1) (RExpr.mul c c)))
    (RExpr.mul (RExpr.mul (rC 2) c) rS12)

private def rOnes : RExpr := RExpr.add (rC 1) (rV 0)

private def rOneMinus : RExpr := RExpr.sub (rC 1) (rV 0)

private def rRhs1 : RExpr :=
  RExpr.mul (rC 2) (RExpr.mul rOnes rOnes)

private def rRhsM : RExpr :=
  RExpr.mul (rC 2) (RExpr.mul rOneMinus rOneMinus)

private theorem sc_zero (S : RatV3) : qEq (Sc S qZero) (S11 S) := by
  unfold Sc S11 S12
  exact qRing_eq (qenv1 S) (rSc (rC 0)) rS11 rfl

private theorem sc_one (S : RatV3) :
    qEq (Sc S qOne) (qMul (qOfInt 2) (qMul (qAdd qOne S) (qAdd qOne S))) := by
  unfold Sc S11 S12
  exact qRing_eq (qenv1 S) (rSc (rC 1)) rRhs1 rfl

private theorem sc_neg_one (S : RatV3) :
    qEq (Sc S (qNeg qOne)) (qMul (qOfInt 2) (qMul (qSub qOne S) (qSub qOne S))) := by
  unfold Sc S11 S12
  exact qRing_eq (qenv1 S) (rSc (rC (-1))) rRhsM rfl

/-! ## A. the H2+ native virial bond well -/

theorem MO4_h2plus_native_virial_bond_well :
    MO4_h2plus_native_virial_bond_well_stmt := by
  unfold MO4_h2plus_native_virial_bond_well_stmt
  decide

/-! ## B. the Weinbaum CI virial and dissociation law -/

theorem MO4_weinbaum_ci_virial_and_dissociation_law :
    MO4_weinbaum_ci_virial_and_dissociation_law_stmt := by
  unfold MO4_weinbaum_ci_virial_and_dissociation_law_stmt
  constructor
  · intro S
    refine ⟨?_, ?_, ?_⟩
    · exact sc_zero S
    · exact sc_one S
    · exact sc_neg_one S
  · unfold scD0 tcD0 vcD0 scD1 tcD1 vcD1
    decide

/-! ## C. convexity, curvature and the native H2 well -/

theorem MO4_convexity_curvature_and_native_h2_well :
    MO4_convexity_curvature_and_native_h2_well_stmt := by
  unfold MO4_convexity_curvature_and_native_h2_well_stmt
  constructor
  · intro R0 R1 R2 E0 E1 E2 h01 h12 hE0 hE2
    constructor
    · unfold curvNum
      have hA : qLt qZero (qMul (qSub E2 E1) (qSub R1 R0)) :=
        bt2n_qMul_pos (qSub E2 E1) (qSub R1 R0)
          (bt2_qSub_pos hE2) (bt2_qSub_pos h01)
      have hB : qLt qZero (qMul (qSub E0 E1) (qSub R2 R1)) :=
        bt2n_qMul_pos (qSub E0 E1) (qSub R2 R1)
          (bt2_qSub_pos hE0) (bt2_qSub_pos h12)
      exact bt2m_add_pos (bt2m_qLe_of_lt hA) hB
    · unfold curvDen
      have h20 : qLt qZero (qSub R2 R0) :=
        bt2_qSub_pos (bt2_qLt_trans h01 h12)
      have h21 : qLt qZero (qSub R2 R1) := bt2_qSub_pos h12
      have h10 : qLt qZero (qSub R1 R0) := bt2_qSub_pos h01
      exact bt2n_qMul_pos (qMul (qSub R2 R0) (qSub R2 R1)) (qSub R1 R0)
        (bt2n_qMul_pos (qSub R2 R0) (qSub R2 R1) h20 h21) h10
  · unfold eClearAbove eClearBelow rClearAbove rClearBelow
    decide

end MO4
end Qubiticks
