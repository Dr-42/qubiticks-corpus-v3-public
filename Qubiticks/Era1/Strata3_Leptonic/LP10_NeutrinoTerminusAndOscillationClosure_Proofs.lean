import Qubiticks.Era1.Strata3_Leptonic.LP10_NeutrinoTerminusAndOscillationClosure_Spec
import Qubiticks.Core.RingKit

/-!
# LP.10 proofs — the neutrino terminus and the oscillation closure

Universal statements are proved by qRing_eq reflection; closed rational claims
are kernel-decided.  No lemma, no Mathlib, no qInv and no decimal literal
enters; the axiom footprint stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace LP10

open Qubiticks
open Qubiticks.RingKit

private def rV (i : Nat) : RExpr := RExpr.var i
private def rC (k : Int) : RExpr := RExpr.const k

private def env2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def env6 (c s c1 s1 c2 s2 : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then c else if i = 1 then s else if i = 2 then c1 else
      if i = 3 then s1 else if i = 4 then c2 else s2

private def Xe : RExpr := RExpr.mul (RExpr.mul (rV 0) (rV 1)) (RExpr.sub (rV 2) (rV 4))
private def Ye : RExpr := RExpr.mul (RExpr.mul (rV 0) (rV 1)) (RExpr.sub (rV 3) (rV 5))
private def eP : RExpr := RExpr.add (RExpr.mul (RExpr.neg Xe) (RExpr.neg Xe)) (RExpr.mul (RExpr.neg Ye) (RExpr.neg Ye))
private def eTrim : RExpr := RExpr.mul (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 0)))
  (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.sub (rC 1) (RExpr.add (RExpr.mul (rV 2) (rV 4)) (RExpr.mul (rV 3) (rV 5)))))
private def eRhs1 : RExpr := RExpr.mul (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
  (RExpr.add (RExpr.sub (RExpr.add (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 3) (rV 3))) (rC 1))
    (RExpr.sub (RExpr.add (RExpr.mul (rV 4) (rV 4)) (RExpr.mul (rV 5) (rV 5))) (rC 1)))
private def eReMe : RExpr := RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 2)) (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (rV 4))
private def eImMe : RExpr := RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 3)) (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (rV 5))
private def eRhs2 : RExpr := RExpr.mul (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
  (RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (RExpr.add (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 3) (rV 3))))
    (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (RExpr.add (RExpr.mul (rV 4) (rV 4)) (RExpr.mul (rV 5) (rV 5)))))

theorem T_LP_10_1_seal : T_LP_10_1_seal_stmt := by
  unfold T_LP_10_1_seal_stmt
  constructor
  · intro q
    unfold flipGap
    refine ⟨?_, ?_, ?_⟩
    · exact qRing_eq (fun _ => q) (RExpr.mul (rC 2) (rC 0)) (rC 0) (by decide)
    · exact qRing_eq (fun _ => q) (RExpr.mul (rC 2) (rC 1)) (rC 2) (by decide)
    · exact qRing_eq (fun _ => q) (RExpr.mul (rC 2) (RExpr.neg (rC 1))) (RExpr.neg (rC 2)) (by decide)
  · unfold capPair sNuLo sNuHi epsNuLo epsNuHi qIEighth
    decide

theorem T_LP_10_2_oscillation : T_LP_10_2_oscillation_stmt := by
  unfold T_LP_10_2_oscillation_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c s c1 s1 c2 s2
    unfold pTran m10Re m10Im
    exact qRing_eq (env6 c s c1 s1 c2 s2) (RExpr.sub eP eTrim) eRhs1 (by decide)
  · intro c s c1 s1 c2 s2
    unfold pSurv pTran m00Re m00Im m10Re m10Im
    exact qRing_eq (env6 c s c1 s1 c2 s2)
      (RExpr.add (RExpr.add (RExpr.mul eReMe eReMe) (RExpr.mul eImMe eImMe)) eP) eRhs2 (by decide)
  · intro c s
    exact qRing_eq (env2 c s)
      (RExpr.add (rC 2) (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
      (RExpr.add (rC 3) (RExpr.sub (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))) (rC 1)))
      (by decide)
  · intro m1 m2 m3
    exact qRing_eq (fun i => if i = 0 then m1 else if i = 1 then m2 else m3)
      (RExpr.add (RExpr.sub (RExpr.mul (rV 1) (rV 1)) (RExpr.mul (rV 0) (rV 0)))
        (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 1) (rV 1))))
      (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 0) (rV 0))) (by decide)
  · unfold LP7.t2Lo LP7.t1Hi
    decide
  · unfold LP7.t3Lo LP7.t2Hi
    decide
  · unfold LP7.t3Lo LP7.t1Hi
    decide

theorem T_LP_10_3_charges : T_LP_10_3_charges_stmt := by
  unfold T_LP_10_3_charges_stmt
  unfold qU qD qE qNu qPiM qNeut qProt
  decide

theorem T_LP_10_4_terminus : T_LP_10_4_terminus_stmt := by
  unfold T_LP_10_4_terminus_stmt
  unfold qU qD qE qNu qNeut qProt capPair
  unfold BO16.cayRe BO16.cayIm BO16.qBNegQuarter
  unfold BO16.pDmLumEach BO16.pDpDm
  decide

end LP10

end Qubiticks
