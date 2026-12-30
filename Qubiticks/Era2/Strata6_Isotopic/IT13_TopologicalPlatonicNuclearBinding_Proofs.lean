import Qubiticks.Era2.Strata6_Isotopic.IT13_TopologicalPlatonicNuclearBinding_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Core.OrderKit

/-!
# IT.13 proofs - the topological Platonic nuclear binding and the zero-fit Iron peak
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 16000000
set_option synthInstance.maxSize 40000

namespace Qubiticks

namespace IT13

open Qubiticks
open Qubiticks.RingKit
open Qubiticks.OrderKit

private def v0 : RExpr := RExpr.var 0
private def v1 : RExpr := RExpr.var 1
private def v2 : RExpr := RExpr.var 2
private def v3 : RExpr := RExpr.var 3
private def v4 : RExpr := RExpr.var 4
private def v5 : RExpr := RExpr.var 5
private def c (k : Int) : RExpr := RExpr.const k

/-- Negation-to-zero: -x = 0 implies x = 0 (cross-multiplied Int, denominators positive). -/
private theorem zero_of_neg_zero {x : RatV3} (h : qEq (qNeg x) qZero) : qEq x qZero := by
  unfold qNeg qEq qZero at h
  unfold qEq qZero
  simp only [Int.mul_one, Int.mul_zero, Int.zero_mul] at h ⊢
  omega

/-- Zero-to-negation: x = 0 implies -x = 0. -/
private theorem neg_zero_of_zero {x : RatV3} (h : qEq x qZero) : qEq (qNeg x) qZero := by
  unfold qEq qZero at h
  unfold qNeg qEq qZero
  simp only [Int.mul_one, Int.mul_zero, Int.zero_mul] at h ⊢
  omega

/-! ## T.IT.13.1 - the trivalent survival -/

theorem IT13_platonic_trivalent_survival_and_floodgates :
    IT13_platonic_trivalent_survival_and_floodgates_stmt := by
  unfold IT13_platonic_trivalent_survival_and_floodgates_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold platV platE platF platD platDv platVecs
    decide
  · unfold platV platE platF platD platDv platVecs
    decide
  · unfold platV platE platF platD platDv platVecs
    decide
  · unfold platV platE platF platD platDv platVecs
    decide
  · unfold platV platE platF platD platDv platVecs
    decide
  · unfold platV platE platF platVecs
    decide +revert
  · unfold platV platE platD platVecs
    decide +revert
  · unfold platV platDv platVecs
    decide +revert
  · unfold countAdmissiblePlatonic platVecs
    decide
  · decide
  · delta qMul qOfInt
    decide
  · unfold rEps1 rEps2 rEps3 rEps4 rEps5
    decide
  · unfold rEps2 rEps3 rEps4 rEps5
    decide
  · unfold rEps5 q1_19
    decide

/-! ## T.IT.13.2 - the baryon horizon diameter lock -/

theorem IT13_baryon_horizon_diameter_lock :
    IT13_baryon_horizon_diameter_lock_stmt := by
  unfold IT13_baryon_horizon_diameter_lock_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0 ds av aa ln2 hds
    constructor
    · constructor
      · intro hL
        have hl : qEq (qMul ds av) (qMul (qMul (qOfInt 6) h0) av) := qEq_congr_mul hds (qEq_refl av)
        exact qEq_trans (qEq_symm hl) hL
      · intro hR
        have hl : qEq (qMul ds av) (qMul (qMul (qOfInt 6) h0) av) := qEq_congr_mul hds (qEq_refl av)
        exact qEq_trans hl hR
    · constructor
      · intro hL
        have hl : qEq (qMul ds aa) (qMul (qMul (qOfInt 6) h0) aa) := qEq_congr_mul hds (qEq_refl aa)
        exact qEq_trans (qEq_symm hl) hL
      · intro hR
        have hl : qEq (qMul ds aa) (qMul (qMul (qOfInt 6) h0) aa) := qEq_congr_mul hds (qEq_refl aa)
        exact qEq_trans hl hR
  · intro h0 mHid av ln2 hpos h1 h2
    have hcert :
      qEq (qMul h0 (qSub mHid (qMul (qOfInt 36) av)))
        (qSub (qSub (qMul h0 mHid) (qMul (qOfInt 6) ln2))
          (qMul (qOfInt 6) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2))) := by
      exact qRing_eq (fun i => if i=0 then h0 else if i=1 then mHid else if i=2 then av else ln2)
        (RExpr.mul v0 (RExpr.sub v1 (RExpr.mul (c 36) v2)))
        (RExpr.sub (RExpr.sub (RExpr.mul v0 v1) (RExpr.mul (c 6) v3))
          (RExpr.mul (c 6) (RExpr.sub (RExpr.mul (RExpr.mul (c 6) v0) v2) v3)))
        (by decide)
    have ht1 : qEq (qSub (qMul h0 mHid) (qMul (qOfInt 6) ln2)) qZero := qSub_zero_of_eq h1
    have ht2 : qEq (qSub (qMul (qMul (qOfInt 6) h0) av) ln2) qZero := qSub_zero_of_eq h2
    have ht2s : qEq (qMul (qOfInt 6) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)) qZero :=
      qEq_trans (qEq_congr_mul (qEq_refl _) ht2) (qMul_zero _)
    have hbrac :
        qEq (qSub (qSub (qMul h0 mHid) (qMul (qOfInt 6) ln2))
          (qMul (qOfInt 6) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2))) qZero :=
      qEq_trans (qEq_congr_sub ht1 ht2s) (by decide : qEq (qSub qZero qZero) qZero)
    have hprod : qEq (qMul h0 (qSub mHid (qMul (qOfInt 36) av))) qZero := qEq_trans hcert hbrac
    have hcq : qEq (qMul h0 (qSub mHid (qMul (qOfInt 36) av))) (qMul h0 qZero) :=
      qEq_trans hprod (qEq_symm (qMul_zero h0))
    have hdiff : qEq (qSub mHid (qMul (qOfInt 36) av)) qZero := qEq_cancel_mul_left hpos hcq
    exact qEq_of_sub_zero hdiff
  · intro h0 mHid av ln2
    exact qRing_eq (fun i => if i=0 then h0 else if i=1 then mHid else if i=2 then av else ln2)
      (RExpr.mul v0 (RExpr.sub v1 (RExpr.mul (c 36) v2)))
      (RExpr.sub (RExpr.sub (RExpr.mul v0 v1) (RExpr.mul (c 6) v3))
        (RExpr.mul (c 6) (RExpr.sub (RExpr.mul (RExpr.mul (c 6) v0) v2) v3)))
      (by decide)
  · intro ln2 rho h0 ds
    exact qRing_eq (fun i => if i=0 then ln2 else if i=1 then rho else if i=2 then h0 else ds)
      (RExpr.sub (RExpr.mul (RExpr.mul (c 135) v0) v1) (RExpr.mul (c 13) v3))
      (RExpr.sub (RExpr.mul (c 3) (RExpr.sub (RExpr.mul (RExpr.mul (c 45) v0) v1) (RExpr.mul (c 26) v2)))
        (RExpr.mul (c 13) (RExpr.sub v3 (RExpr.mul (c 6) v2))))
      (by decide)
  · intro aS rho h
    have h30 : qEq (qMul (qMul (qOfInt 30) aS) rho) (qOfInt 3) := by
      have hre :
        qEq (qMul (qMul (qMul (qOfInt 5) rho) (qMul aS (qOfInt 6))) qOne)
            (qMul (qMul (qOfInt 30) aS) rho) := by
        exact qRing_eq (fun i => if i=0 then aS else rho)
          (RExpr.mul (RExpr.mul (RExpr.mul (c 5) v1) (RExpr.mul v0 (c 6))) (c 1))
          (RExpr.mul (RExpr.mul (c 30) v0) v1)
          (by decide)
      exact qEq_trans (qEq_symm hre) h
    have hL : qEq (qMul (qOfInt 3) (qMul (qMul (qOfInt 10) aS) rho)) (qMul (qMul (qOfInt 30) aS) rho) := by
      exact qRing_eq (fun i => if i=0 then aS else rho)
        (RExpr.mul (c 3) (RExpr.mul (RExpr.mul (c 10) v0) v1))
        (RExpr.mul (RExpr.mul (c 30) v0) v1)
        (by decide)
    have hR : qEq (qMul (qOfInt 3) qOne) (qOfInt 3) := by decide
    have hqmult : qEq (qMul (qOfInt 3) (qMul (qMul (qOfInt 10) aS) rho)) (qMul (qOfInt 3) qOne) :=
      qEq_trans (qEq_trans hL h30) (qEq_symm hR)
    have h03 : qLt qZero (qOfInt 3) := by decide
    exact qEq_cancel_mul_left h03 hqmult
  · intro aS rho h10
    have hqmult : qEq (qMul (qOfInt 3) (qMul (qMul (qOfInt 10) aS) rho)) (qMul (qOfInt 3) qOne) :=
      qEq_congr_mul (qEq_refl _) h10
    have hL : qEq (qMul (qMul (qOfInt 30) aS) rho) (qMul (qOfInt 3) (qMul (qMul (qOfInt 10) aS) rho)) := by
      exact qRing_eq (fun i => if i=0 then aS else rho)
        (RExpr.mul (RExpr.mul (c 30) v0) v1)
        (RExpr.mul (c 3) (RExpr.mul (RExpr.mul (c 10) v0) v1))
        (by decide)
    have hOne : qEq (qMul (qOfInt 3) qOne) (qOfInt 3) := by decide
    exact qEq_trans (qEq_trans hL hqmult) hOne
  · intro ln2 rho h0 h45
    unfold qukDs
    have hcert :
      qEq (qMul (qOfInt 3) (qSub (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0)))
        (qSub (qMul (qMul (qOfInt 135) ln2) rho) (qMul (qOfInt 13) (qMul (qOfInt 6) h0))) := by
      exact qRing_eq (fun i => if i=0 then ln2 else if i=1 then rho else h0)
        (RExpr.mul (c 3) (RExpr.sub (RExpr.mul (RExpr.mul (c 45) v0) v1) (RExpr.mul (c 26) v2)))
        (RExpr.sub (RExpr.mul (RExpr.mul (c 135) v0) v1)
          (RExpr.mul (c 13) (RExpr.mul (c 6) v2)))
        (by decide)
    have hsub : qEq (qSub (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0)) qZero := qSub_zero_of_eq h45
    have hzero : qEq (qMul (qOfInt 3) (qSub (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0))) qZero :=
      qEq_trans (qEq_congr_mul (qEq_refl _) hsub) (qMul_zero _)
    have htarget : qEq (qSub (qMul (qMul (qOfInt 135) ln2) rho) (qMul (qOfInt 13) (qMul (qOfInt 6) h0))) qZero :=
      qEq_trans (qEq_symm hcert) hzero
    exact qEq_of_sub_zero htarget

/-! ## T.IT.13.3 - the cubic topological binding and the Iron-56 peak -/

private def M2 : RExpr := RExpr.mul v0 v0
private def M3 : RExpr := RExpr.mul (RExpr.mul v0 v0) v0
private def M6 : RExpr := RExpr.mul M3 M3
private def zpX : RExpr := RExpr.mul v1 (RExpr.sub v1 (c 1))

/-- **T.IT.13.3** the cubic topological binding and the zero-fit Iron peak. -/
theorem IT13_cubic_topological_binding_and_iron_peak :
    IT13_cubic_topological_binding_and_iron_peak_stmt := by
  unfold IT13_cubic_topological_binding_and_iron_peak_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- symmetric collapse
    intro L Z av aS aa ac
    simp only [bClear, sL2, sL3, sL6]
    let dd : RExpr := RExpr.sub M3 (RExpr.mul (c 2) v1)
    let CC : RExpr := RExpr.mul v4 (RExpr.mul dd dd)
    exact qRing_eq (fun i => if i=0 then L else if i=1 then Z else if i=2 then av else if i=3 then aS else if i=4 then aa else ac)
      (RExpr.add (RExpr.add (RExpr.sub (RExpr.mul v2 M6) (RExpr.mul v3 (RExpr.mul M3 M2)))
            (RExpr.sub (RExpr.neg CC) (RExpr.mul (RExpr.mul v5 zpX) M2)))
        CC)
      (RExpr.mul M2 (RExpr.sub (RExpr.sub (RExpr.mul v2 (RExpr.mul M2 M2)) (RExpr.mul v3 (RExpr.mul M2 v0))) (RExpr.mul v5 zpX)))
      (by decide)
  · -- AR-Dirac nonlinear lapse
    intro M B eps
    have hfac :
      qEq (qSub (qMul (qSub M B) (qSub M B)) (qMul (qMul M M) (qSub qOne (qMul (qOfInt 4) eps))))
        (qNeg (qSub (qMul B (qSub (qMul (qOfInt 2) M) B)) (qMul (qMul (qOfInt 4) eps) (qMul M M)))) := by
      exact qRing_eq (fun i => if i=0 then M else if i=1 then B else eps)
        (RExpr.sub (RExpr.mul (RExpr.sub v0 v1) (RExpr.sub v0 v1))
          (RExpr.mul (RExpr.mul v0 v0) (RExpr.sub (c 1) (RExpr.mul (c 4) v2))))
        (RExpr.neg (RExpr.sub (RExpr.mul v1 (RExpr.sub (RExpr.mul (c 2) v0) v1))
          (RExpr.mul (RExpr.mul (c 4) v2) (RExpr.mul v0 v0))))
        (by decide)
    constructor
    · intro hL
      have hz : qEq (qSub (qMul (qSub M B) (qSub M B)) (qMul (qMul M M) (qSub qOne (qMul (qOfInt 4) eps)))) qZero := qSub_zero_of_eq hL
      have hnegzero : qEq (qNeg (qSub (qMul B (qSub (qMul (qOfInt 2) M) B)) (qMul (qMul (qOfInt 4) eps) (qMul M M)))) qZero :=
        qEq_trans (qEq_symm hfac) hz
      have hR : qEq (qSub (qMul B (qSub (qMul (qOfInt 2) M) B)) (qMul (qMul (qOfInt 4) eps) (qMul M M))) qZero :=
        zero_of_neg_zero hnegzero
      exact qEq_of_sub_zero hR
    · intro hR
      have hz : qEq (qSub (qMul B (qSub (qMul (qOfInt 2) M) B)) (qMul (qMul (qOfInt 4) eps) (qMul M M))) qZero := qSub_zero_of_eq hR
      have hnegzero : qEq (qNeg (qSub (qMul B (qSub (qMul (qOfInt 2) M) B)) (qMul (qMul (qOfInt 4) eps) (qMul M M)))) qZero :=
        neg_zero_of_zero hz
      have hL : qEq (qSub (qMul (qSub M B) (qSub M B)) (qMul (qMul M M) (qSub qOne (qMul (qOfInt 4) eps)))) qZero :=
        qEq_trans hfac hnegzero
      exact qEq_of_sub_zero hL
  · -- cubic bond count : L^2 (av L^4 - aS L^3) = L^3 (av L^3 - aS L^2)
    intro av aS L
    unfold sL2 sL3
    exact qRing_eq (fun i => if i=0 then L else if i=1 then av else aS)
      (RExpr.mul M2 (RExpr.sub (RExpr.mul v1 (RExpr.mul M2 M2)) (RExpr.mul v2 (RExpr.mul M2 v0))))
      (RExpr.mul M3 (RExpr.sub (RExpr.mul v1 (RExpr.mul M2 v0)) (RExpr.mul v2 M2)))
      (by decide)
  · unfold bFrac recQ ln2HiB invAHiB
    decide
  · unfold bFrac recQ ln2LoB invALoB
    decide
  · unfold bFrac recQ ln2HiB invAHiB
    decide
  · unfold bFrac recQ ln2HiB ln2LoB invAHiB invALoB
    decide
  · unfold bFrac recQ ln2HiB ln2LoB invAHiB invALoB
    decide
  · unfold qMul qOfInt
    decide
  · unfold qMul qOfInt
    decide
  · unfold qMul qOfInt
    decide
  · unfold bFrac recQ ln2LoB invALoB
    decide
  · unfold bFrac recQ ln2LoB invALoB
    decide
  · unfold bFrac recQ ln2LoB invALoB
    decide
  · unfold bFrac recQ ln2HiB ln2LoB invAHiB invALoB
    decide
  · unfold bFrac recQ ln2HiB ln2LoB invAHiB invALoB
    decide

/-! ## T.IT.13.3 - the bFrac box monotonicity (IT13_bFrac_monotone) -/

/-- From qLe a b the difference b - a is nonnegative. -/
private theorem qLe_qZero_qSub_of_qLe {a b : RatV3} (h : qLe a b) : qLe qZero (qSub b a) := by
  unfold qLe at h
  have hdn : (qSub b a).num = b.num * (a.den : Int) - a.num * (b.den : Int) := by
    simp [qSub, qAdd, qNeg, Int.neg_mul, Int.sub_eq_add_neg]
  rw [qLe_qZero_iff, hdn]
  exact Int.sub_nonneg.mpr h

/-- Nonnegative scaling of a qLe on the left by a strictly positive scalar. -/
private theorem qle_mul_pos_left {a b c : RatV3} (h : qLe a b) (hc : qLt qZero c) :
    qLe (qMul c a) (qMul c b) := by
  have hbma : qLe qZero (qSub b a) := qLe_qZero_qSub_of_qLe h
  have hcb : qLe qZero (qMul c (qSub b a)) :=
    qMul_nonneg c (qSub b a) (qLe_of_qLt qZero c hc) hbma
  have hbridge : qEq (qSub (qMul c b) (qMul c a)) (qMul c (qSub b a)) := by
    exact qRing_eq (fun i => if i=0 then a else if i=1 then b else c)
      (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
      (RExpr.mul (RExpr.var 2) (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
      (by decide)
  exact qLe_of_qLe_qZero_qSub (qLe_congr_left (qEq_symm hbridge) hcb)

/-- Nonnegative scaling of a qLe on the right by a nonnegative scalar. -/
private theorem qle_mul_right_nonneg {a b c : RatV3} (h : qLe a b) (hc : qLe qZero c) :
    qLe (qMul a c) (qMul b c) := by
  have hbma : qLe qZero (qSub b a) := qLe_qZero_qSub_of_qLe h
  have hcb : qLe qZero (qMul (qSub b a) c) := qMul_nonneg (qSub b a) c hbma hc
  have hbridge : qEq (qSub (qMul b c) (qMul a c)) (qMul (qSub b a) c) := by
    exact qRing_eq (fun i => if i=0 then a else if i=1 then b else c)
      (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 2)) (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
      (RExpr.mul (RExpr.sub (RExpr.var 1) (RExpr.var 0)) (RExpr.var 2))
      (by decide)
  exact qLe_of_qLe_qZero_qSub (qLe_congr_left (qEq_symm hbridge) hcb)

/-- **T.IT.13.3** the bFrac box monotonicity certificate: over the certified
ln2 / invA / cube-root-box brackets the cleared cross-multiplied evaluation is
monotone, so every admissible O16 / U238 evaluation sits strictly below every
admissible Fe56 evaluation. -/
theorem IT13_bFrac_monotone : IT13_bFrac_monotone_stmt := by
  unfold IT13_bFrac_monotone_stmt
  intro A Z invA1 invA2 r1 r2 ln2L ln2H
  intro hA hZ hI1 hIle hR1 hRle hL1 hLle hN1n
  have hI2p : qLt qZero invA2 := qLt_of_qLt_of_qLe qZero invA1 invA2 hI1 hIle
  have hR2p : qLt qZero r2 := qLt_of_qLt_of_qLe qZero r1 r2 hR1 hRle
  have h260 : qLt qZero (qOfInt 26) := by decide
  have h270 : qLt qZero (qOfInt 27) := by decide
  have h1620 : qLt qZero (qOfInt 162) := by decide
  have h26A : qLt qZero (qMul (qOfInt 26) A) := qMul_pos h260 hA
  have h27A : qLt qZero (qMul (qOfInt 27) A) := qMul_pos h270 hA
  have hDr : qLe qZero (qSub r2 r1) := qLe_qZero_qSub_of_qLe hRle
  have hDi : qLe qZero (qSub invA2 invA1) := qLe_qZero_qSub_of_qLe hIle
  let X : RatV3 := qMul (qMul (qMul (qMul (qOfInt 27) A) invA1) invA2) (qSub r2 r1)
  let Y : RatV3 := qMul (qMul (qOfInt 162) (qMul Z (qSub Z qOne)))
      (qAdd (qMul invA2 (qSub r2 r1)) (qMul r1 (qSub invA2 invA1)))
  let R : RatV3 := qMul (qMul (qOfInt 26) A) (qAdd X Y)
  let N1 : RatV3 := brNum A Z invA1 r1
  let N2 : RatV3 := brNum A Z invA2 r2
  let D1 : RatV3 := brDen A invA1 r1
  let D2 : RatV3 := brDen A invA2 r2
  have h162n : qLe qZero (qOfInt 162) := qLe_of_qLt qZero (qOfInt 162) h1620
  -- X = 27 A invA1 invA2 (r2 - r1) >= 0
  have hX2p : qLt qZero (qMul (qMul (qMul (qOfInt 27) A) invA1) invA2) :=
    qMul_pos (qMul_pos h27A hI1) hI2p
  have hXnn : qLe qZero X := by
    dsimp [X]
    exact qMul_nonneg (qMul (qMul (qMul (qOfInt 27) A) invA1) invA2) (qSub r2 r1)
      (qLe_of_qLt _ _ hX2p) hDr
  -- inner = invA2 (r2 - r1) + r1 (invA2 - invA1) >= 0
  have hinn1 : qLe qZero (qMul invA2 (qSub r2 r1)) :=
    qMul_nonneg invA2 (qSub r2 r1) (qLe_of_qLt qZero invA2 hI2p) hDr
  have hinn2 : qLe qZero (qMul r1 (qSub invA2 invA1)) :=
    qMul_nonneg r1 (qSub invA2 invA1) (qLe_of_qLt qZero r1 hR1) hDi
  have hinn : qLe qZero (qAdd (qMul invA2 (qSub r2 r1)) (qMul r1 (qSub invA2 invA1))) :=
    qAdd_nonneg hinn1 hinn2
  -- Y = 162 Z (Z - 1) inner >= 0
  have hZn : qLe qZero (qMul (qOfInt 162) (qMul Z (qSub Z qOne))) :=
    qMul_nonneg (qOfInt 162) (qMul Z (qSub Z qOne)) h162n hZ
  have hYnn : qLe qZero Y := by
    dsimp [Y]
    exact qMul_nonneg (qMul (qOfInt 162) (qMul Z (qSub Z qOne)))
      (qAdd (qMul invA2 (qSub r2 r1)) (qMul r1 (qSub invA2 invA1))) hZn hinn
  -- T = X + Y >= 0 and R = 26 A T >= 0
  have hTnn : qLe qZero (qAdd X Y) := qAdd_nonneg hXnn hYnn
  have hRnn : qLe qZero R := by
    dsimp [R]
    exact qMul_nonneg (qMul (qOfInt 26) A) (qAdd X Y) (qLe_of_qLt _ _ h26A) hTnn
  -- box part: N1 D2 <= N2 D1, from the cleared identity N2 D1 = N1 D2 + R
  have hN1n : qLe qZero N1 := by dsimp [N1]; exact hN1n
  have hD2nn : qLe qZero D2 := by
    dsimp [D2]
    exact qMul_nonneg (qMul (qMul (qOfInt 26) A) invA2) r2
      (qMul_nonneg (qMul (qOfInt 26) A) invA2 (qLe_of_qLt _ _ h26A) (qLe_of_qLt qZero invA2 hI2p))
      (qLe_of_qLt qZero r2 hR2p)
  have hN1D2nn : qLe qZero (qMul N1 D2) := qMul_nonneg N1 D2 hN1n hD2nn
  have hYDRnn : qLe qZero (qAdd (qMul N1 D2) R) := qAdd_nonneg hN1D2nn hRnn
  have hsplit : qEq (qMul N2 D1) (qAdd (qMul N1 D2) R) := by
    dsimp [N1, N2, D1, D2, R, X, Y, brNum, brDen]
    exact qRing_eq (fun i => if i=0 then A else if i=1 then Z else if i=2 then invA1 else if i=3 then invA2 else if i=4 then r1 else r2)
      (RExpr.mul (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.mul (c 26) v0) v3) v5) (RExpr.mul (RExpr.mul (c 27) v0) v3)) (RExpr.mul (RExpr.mul (c 162) v1) (RExpr.sub v1 (c 1))))
        (RExpr.mul (RExpr.mul (RExpr.mul (c 26) v0) v2) v4))
      (RExpr.add (RExpr.mul (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.mul (c 26) v0) v2) v4) (RExpr.mul (RExpr.mul (c 27) v0) v2)) (RExpr.mul (RExpr.mul (c 162) v1) (RExpr.sub v1 (c 1))))
          (RExpr.mul (RExpr.mul (RExpr.mul (c 26) v0) v3) v5))
        (RExpr.mul (RExpr.mul (c 26) v0)
          (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.mul (c 27) v0) v2) v3) (RExpr.sub v5 v4))
            (RExpr.mul (RExpr.mul (c 162) (RExpr.mul v1 (RExpr.sub v1 (c 1))))
              (RExpr.add (RExpr.mul v3 (RExpr.sub v5 v4)) (RExpr.mul v4 (RExpr.sub v3 v2)))))))
      (by decide)
  have hYleYR : qLe (qMul N1 D2) (qAdd (qMul N1 D2) R) := by
    apply qLe_of_qLe_qZero_qSub
    have hbridge : qEq (qSub (qAdd (qMul N1 D2) R) (qMul N1 D2)) R := by
      exact qRing_eq (fun i => if i=0 then qMul N1 D2 else R)
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 0))
        (RExpr.var 1)
        (by decide)
    exact qLe_congr_left (qEq_symm hbridge) hRnn
  have hN1D2leN2D1 : qLe (qMul N1 D2) (qMul N2 D1) :=
    qLe_congr_left (qEq_symm hsplit) hYleYR
  have hN2D1nn : qLe qZero (qMul N2 D1) :=
    qLe_congr_left (qEq_symm hsplit) hYDRnn
  -- scale the box by 0 < ln2L, then bound by ln2L <= ln2H on the nonnegative side
  have hbase1 : qLe (qMul ln2L (qMul N1 D2)) (qMul ln2L (qMul N2 D1)) := qle_mul_pos_left hN1D2leN2D1 hL1
  have hb1 : qEq (qMul (qMul ln2L N1) D2) (qMul ln2L (qMul N1 D2)) := qMul_assoc ln2L N1 D2
  have hb2 : qEq (qMul (qMul ln2L N2) D1) (qMul ln2L (qMul N2 D1)) := qMul_assoc ln2L N2 D1
  have hstep1 : qLe (qMul (qMul ln2L N1) D2) (qMul (qMul ln2L N2) D1) :=
    qLe_congr_left (qEq_symm hb2) (qLe_congr_right (qEq_symm hb1) hbase1)
  have hbase2 : qLe (qMul ln2L (qMul N2 D1)) (qMul ln2H (qMul N2 D1)) := qle_mul_right_nonneg hLle hN2D1nn
  have hc1 : qEq (qMul (qMul ln2L N2) D1) (qMul ln2L (qMul N2 D1)) := qMul_assoc ln2L N2 D1
  have hc2 : qEq (qMul (qMul ln2H N2) D1) (qMul ln2H (qMul N2 D1)) := qMul_assoc ln2H N2 D1
  have hstep2 : qLe (qMul (qMul ln2L N2) D1) (qMul (qMul ln2H N2) D1) :=
    qLe_congr_left (qEq_symm hc2) (qLe_congr_right (qEq_symm hc1) hbase2)
  exact qLe_trans (qMul (qMul ln2L N1) D2) (qMul (qMul ln2L N2) D1) (qMul (qMul ln2H N2) D1) hstep1 hstep2

end IT13

end Qubiticks
