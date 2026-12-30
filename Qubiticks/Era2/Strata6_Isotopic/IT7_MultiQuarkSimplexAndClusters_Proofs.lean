import Qubiticks.Era2.Strata6_Isotopic.IT7_MultiQuarkSimplexAndClusters_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 6 (Isotopic) - IT.7 - multi-quark simplex and clusters:
PROOFS.

The universal Wigner pair identities and the AR-Dirac lapse identity are
certified by the RingKit reflection `qRing_eq`; every concrete landmark, the
stride-pairing values, the chooseNat binomials and all rational simplex shares
close by kernel decision.  No choice, no division, no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT7

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-- The share equality `a = b` is the zero equality of the difference. -/
private theorem qEq_iff_qSub_zero (a b : RatV3) :
    qEq a b ↔ qEq (qSub a b) qZero := by
  constructor
  · intro h
    exact qEq_trans (qEq_congr_sub h (qEq_refl b)) (qSub_self b)
  · intro h
    have h1 : qEq (qAdd (qSub a b) b) (qAdd qZero b) :=
      qEq_congr_add h (qEq_refl b)
    have h2 : qEq (qAdd (qSub a b) b) a := qAdd_sub_cancel a b
    have h3 : qEq (qAdd qZero b) b := qZero_add b
    exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)

/-- Equal shares have equivalent zero equalities. -/
private theorem qEq_zero_iff_of_qEq {X Y : RatV3} (h : qEq X Y) :
    qEq X qZero ↔ qEq Y qZero :=
  ⟨fun hX => qEq_trans (qEq_symm h) hX, fun hY => qEq_trans h hY⟩

/-! ## Section 1: the SU(6) colour-magnetic landmarks -/

/-- **`T.IT.7.1`** the seven s-shell colour-magnetic landmarks, the `9:7`
hard-core ratio, and the gap shares against `C_q` and `cumInfo 4`.  Every
conjunct is a closed integer or rational comparison, so the kernel decides
it. -/
theorem IT7_su6_color_magnetic_casimir :
    IT7_su6_color_magnetic_casimir_stmt := by
  unfold IT7_su6_color_magnetic_casimir_stmt
  decide

/-! ## Section 2: the universal Wigner pair split -/

/-- The universal sum law of the eight-cleared Wigner pair counts. -/
private theorem wigner_sum (A S : RatV3) :
    qEq (qAdd (n31x8 A S) (n13x8 A S))
      (qMul (qOfInt 4) (qMul A (qSub A qOne))) := by
  unfold n31x8 n13x8
  exact qRing_eq (qenv2 A S)
    (RExpr.add
      (RExpr.add
        (RExpr.mul (RExpr.mul (rC 3) (rV 0)) (RExpr.sub (rV 0) (rC 2)))
        (RExpr.mul (rC 4)
          (RExpr.mul (rV 1) (RExpr.add (rV 1) (rC 1)))))
      (RExpr.sub
        (RExpr.mul (rV 0) (RExpr.add (rV 0) (rC 2)))
        (RExpr.mul (rC 4)
          (RExpr.mul (rV 1) (RExpr.add (rV 1) (rC 1))))))
    (RExpr.mul (rC 4) (RExpr.mul (rV 0) (RExpr.sub (rV 0) (rC 1))))
    rfl

/-- The universal spin-weighted difference law of the Wigner pair counts. -/
private theorem wigner_diff (A S : RatV3) :
    qEq (qSub (n31x8 A S) (qMul (qOfInt 3) (n13x8 A S)))
      (qSub (qMul (qOfInt 16) (qMul S (qAdd S qOne)))
        (qMul (qOfInt 12) A)) := by
  unfold n31x8 n13x8
  exact qRing_eq (qenv2 A S)
    (RExpr.sub
      (RExpr.add
        (RExpr.mul (RExpr.mul (rC 3) (rV 0)) (RExpr.sub (rV 0) (rC 2)))
        (RExpr.mul (rC 4)
          (RExpr.mul (rV 1) (RExpr.add (rV 1) (rC 1)))))
      (RExpr.mul (rC 3)
        (RExpr.sub
          (RExpr.mul (rV 0) (RExpr.add (rV 0) (rC 2)))
          (RExpr.mul (rC 4)
            (RExpr.mul (rV 1) (RExpr.add (rV 1) (rC 1)))))))
    (RExpr.sub
      (RExpr.mul (rC 16)
        (RExpr.mul (rV 1) (RExpr.add (rV 1) (rC 1))))
      (RExpr.mul (rC 12) (rV 0)))
    rfl

/-- **`T.IT.7.2`** the universal Wigner pair split, the four light-nucleus
pairs, the Harvey parentage partition, and the twelve-dimensional
particle-hole duality through `BO1.chooseNat`. -/
theorem IT7_wigner_pair_split_and_parentage :
    IT7_wigner_pair_split_and_parentage_stmt := by
  unfold IT7_wigner_pair_split_and_parentage_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro A S
    exact wigner_sum A S
  · intro A S
    exact wigner_diff A S
  · decide

/-! ## Section 3: the stride pairing, the simplex shares and the lapse law -/

/-- The universal AR-Dirac nonlinear lapse identity. -/
private theorem lapse_identity (M Bar eps : RatV3) :
    qEq (lapseL M Bar eps) (lapseR M Bar eps) := by
  unfold lapseL lapseR
  exact qRing_eq (qenv3 M Bar eps)
    (RExpr.sub
      (rSq (RExpr.sub (rV 0) (rV 1)))
      (RExpr.mul (RExpr.mul (rV 0) (rV 0))
        (RExpr.sub (rC 1) (RExpr.mul (rC 4) (rV 2)))))
    (RExpr.sub
      (RExpr.mul (RExpr.mul (rC 4) (rV 2))
        (RExpr.mul (rV 0) (rV 0)))
      (RExpr.mul (rV 1)
        (RExpr.sub (RExpr.mul (rC 2) (rV 0)) (rV 1))))
    rfl

/-- The negated form of the lapse identity: the binding difference equals the
core difference.  This is what turns the identity into the equivalence. -/
private theorem lapse_neg_identity (M Bar eps : RatV3) :
    qEq (qSub (bindR M Bar eps) (bindL M Bar eps))
      (qSub (coreL M Bar eps) (coreR M Bar eps)) := by
  unfold bindR bindL coreL coreR
  exact qRing_eq (qenv3 M Bar eps)
    (RExpr.sub
      (RExpr.mul (RExpr.mul (rV 0) (rV 0))
        (RExpr.sub (rC 1) (RExpr.mul (rC 4) (rV 2))))
      (rSq (RExpr.sub (rV 0) (rV 1))))
    (RExpr.sub
      (RExpr.mul (rV 1)
        (RExpr.sub (RExpr.mul (rC 2) (rV 0)) (rV 1)))
      (RExpr.mul (RExpr.mul (rC 4) (rV 2))
        (RExpr.mul (rV 0) (rV 0))))
    rfl

/-- **`T.IT.7.3`** the stride-pairing values, the delta shares against the
all-baryon counts, the strong-Kerr and weak-isospin simplex shares of the
five light nuclei, and the universal AR-Dirac nonlinear lapse binding law
with its equivalent core condition. -/
theorem IT7_open_floodgates_simplex_binding :
    IT7_open_floodgates_simplex_binding_stmt := by
  unfold IT7_open_floodgates_simplex_binding_stmt
  refine ⟨?_, ?_, ?_⟩
  · unfold cIso
    decide
  · intro M Bar eps
    exact lapse_identity M Bar eps
  · intro M Bar eps
    constructor
    · intro hAB
      have hBA0 : qEq (qSub (bindR M Bar eps) (bindL M Bar eps)) qZero :=
        (qEq_iff_qSub_zero (bindR M Bar eps) (bindL M Bar eps)).mp
          (qEq_symm hAB)
      have hCD0 : qEq (qSub (coreL M Bar eps) (coreR M Bar eps)) qZero :=
        (qEq_zero_iff_of_qEq (lapse_neg_identity M Bar eps)).mp hBA0
      exact (qEq_iff_qSub_zero (coreL M Bar eps) (coreR M Bar eps)).mpr hCD0
    · intro hCD
      have hCD0 : qEq (qSub (coreL M Bar eps) (coreR M Bar eps)) qZero :=
        (qEq_iff_qSub_zero (coreL M Bar eps) (coreR M Bar eps)).mp hCD
      have hBA0 : qEq (qSub (bindR M Bar eps) (bindL M Bar eps)) qZero :=
        (qEq_zero_iff_of_qEq (lapse_neg_identity M Bar eps)).mpr hCD0
      exact qEq_symm
        ((qEq_iff_qSub_zero (bindR M Bar eps) (bindL M Bar eps)).mpr hBA0)
