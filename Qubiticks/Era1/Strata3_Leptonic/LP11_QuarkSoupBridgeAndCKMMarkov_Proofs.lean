import Qubiticks.Era1.Strata3_Leptonic.LP11_QuarkSoupBridgeAndCKMMarkov_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era1.Strata3_Leptonic.LP6_FlavorSeesawAndOrientationA_Proofs

/-!
# LP.11 proofs — the quark-soup bridge decomposition and the CKM Markov recursion

Every statement of LP.11 is proved by kernel decide on closed natural or rational
claims (the imaginary-part vanishing over the sixty-four triples, the exact
Pauli-sector square sums and the Parseval totals), by qRing_eq reflection on the
universal clear-pole rational identities (the compression ratios, the Markov
product law and the tripod-norm scale lock), and by the committed LP6 / QB2
share equalities.  No lemma, no Mathlib, no qInv and no decimal literal enters;
the axiom footprint stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 16000000
set_option synthInstance.maxSize 40000

namespace Qubiticks

namespace LP11

open Qubiticks
open Qubiticks.RingKit

private def v0 : RExpr := RExpr.var 0
private def v1 : RExpr := RExpr.var 1
private def v2 : RExpr := RExpr.var 2
private def c (k : Int) : RExpr := RExpr.const k

/-! ## T.LP.11.1 - the Pauli-sector decomposition -/

/-- **T.LP.11.1** the exact Pauli-sector decomposition of the three states. -/
theorem LP11_pauli_sector_bridge_decomposition :
    LP11_pauli_sector_bridge_decomposition_stmt := by
  unfold LP11_pauli_sector_bridge_decomposition_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold expPauliIm tensorEntryG gpMul pauliRe pauliIm bitAt v2Ai
    decide +revert
  · unfold expPauliIm tensorEntryG gpMul pauliRe pauliIm bitAt v2Si
    decide +revert
  · unfold expPauliIm tensorEntryG gpMul pauliRe pauliIm bitAt v4Si
    decide +revert
  · unfold parsevalOf v2Ai v2Si v4Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt
    decide
  · unfold sectorHS v2Ai intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Ai intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Ai intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Ai intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v2Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v4Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v4Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v4Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · unfold sectorHS v4Si intSq expPauliRe tensorEntryG gpMul pauliRe pauliIm bitAt LP8.bodyWeight
    decide
  · decide
  · decide

/-! ## T.LP.11.2 - the Markov CKM recursion -/

/-- **T.LP.11.2** the Markov CKM recursion. -/
theorem LP11_markov_ckm_recursion_from_tr3 :
    LP11_markov_ckm_recursion_from_tr3_stmt := by
  unfold LP11_markov_ckm_recursion_from_tr3_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nVis nBr nD3 LP8.countTr3Img LP8.countTr3Ker
    decide
  · unfold nHid nSoup nVis nBr nD3 LP8.countTr3Img LP8.countTr3Ker
    decide
  · unfold pVis pHid
    decide
  · unfold pBrHid
    decide
  · unfold pBrAll pHid pBrHid
    decide
  · unfold pBrAll
    decide
  · decide
  · decide
  · decide
  · unfold pVis pHid
    decide
  · intro d pH pB
    -- universal Markov product law: c = (pH pB) d^3 and c = pB a b
    have h1 : qEq (qMul (qMul d (qMul d pH)) (qMul d pB))
        (qMul (qMul pH pB) (qMul (qMul d d) d)) :=
      qRing_eq (fun i => if i = 0 then d else if i = 1 then pH else pB)
        (RExpr.mul (RExpr.mul v0 (RExpr.mul v0 v1)) (RExpr.mul v0 v2))
        (RExpr.mul (RExpr.mul v1 v2) (RExpr.mul (RExpr.mul v0 v0) v0))
        (by decide)
    have h2 : qEq (qMul (qMul d (qMul d pH)) (qMul d pB))
        (qMul (qMul pB d) (qMul d (qMul d pH))) :=
      qRing_eq (fun i => if i = 0 then d else if i = 1 then pH else pB)
        (RExpr.mul (RExpr.mul v0 (RExpr.mul v0 v1)) (RExpr.mul v0 v2))
        (RExpr.mul (RExpr.mul v2 v0) (RExpr.mul v0 (RExpr.mul v0 v1)))
        (by decide)
    constructor
    · exact h1
    · exact h2

/-! ## T.LP.11.3 - the tripod-norm scale lock -/

/-- **T.LP.11.3** the Up/Down leg-3 contrast and the tripod-norm scale lock. -/
theorem LP11_up_down_soup_scale_and_tripod_lock :
    LP11_up_down_soup_scale_and_tripod_lock_stmt := by
  unfold LP11_up_down_soup_scale_and_tripod_lock_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ku kd
    unfold tripNorm
    exact qRing_eq (fun i => if i = 0 then (⟨3, 4, by decide⟩ : RatV3)
      else if i = 1 then qAdd (qOfInt 4) kd else qAdd (qOfInt 4) ku)
      (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
      (RExpr.mul (RExpr.var 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
      (by decide)
  · intro ku kd Mu Md hM
    -- Step 1: replace Mu by 54 dot.c Md via hM inside the left product.
    have hMu : qEq Mu (qMul (qOfInt 54) Md) := Qubiticks.qEq_symm hM
    have hrepA : qEq (qMul (qAdd (qOfInt 4) kd) Mu)
        (qMul (qAdd (qOfInt 4) kd) (qMul (qOfInt 54) Md)) :=
      Qubiticks.qEq_congr_mul (Qubiticks.qEq_refl _) hMu
    have hrepL : qEq (qMul (qMul (qAdd (qOfInt 4) kd) Mu) (tripNorm ku))
        (qMul (qMul (qAdd (qOfInt 4) kd) (qMul (qOfInt 54) Md)) (tripNorm ku)) :=
      Qubiticks.qEq_congr_mul hrepA (Qubiticks.qEq_refl _)
    -- Step 2: the hypothesis-free product equality
    --   (4+kd)(54 Md)(3/4)(4+ku) = 54(4+ku) Md (3/4)(4+kd)
    have hprod : qEq (qMul (qMul (qAdd (qOfInt 4) kd) (qMul (qOfInt 54) Md)) (tripNorm ku))
        (qMul (qMul (qOfInt 54) (qAdd (qOfInt 4) ku)) (qMul Md (tripNorm kd))) := by
      unfold tripNorm
      exact qRing_eq (fun i => if i = 0 then (⟨3, 4, by decide⟩ : RatV3)
          else if i = 1 then qAdd (qOfInt 4) kd else if i = 2 then qAdd (qOfInt 4) ku else Md)
        (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.mul (c 54) (RExpr.var 3)))
          (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
        (RExpr.mul (RExpr.mul (c 54) (RExpr.var 2))
          (RExpr.mul (RExpr.var 3) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))
        (by decide)
    -- compose: LHS = hrepL.2 = hprod.1 ~ hprod.2 (the goal RHS)
    exact Qubiticks.qEq_trans hrepL hprod
  · unfold tripNorm
    decide
  · unfold tripNorm
    decide
  · decide
  · unfold QB2.deltaQ
    decide
  · unfold QB2.deltaL
    decide

end LP11

end Qubiticks
