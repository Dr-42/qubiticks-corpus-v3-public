import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Hadd_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Bounds_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: the unconditional bound kit.

Every lemma here was previously proved CONDITIONAL on the cut-level addition identity; with
btl6_expRat_add now in the library they are discharged by applying it. Contents:

  btl7_circle          the unit circle at a rational point, in the cSub form
  btl7_normSq_one      normSq (expRat a) = 1
  btl7_cos_sq_le_one   cos^2 <= 1,   btl7_cos_le_one   cos <= 1
  btl7_cosSum_odd_le_one  the truncation form of cos <= 1
  btl7_sin_sq_le_one   sin^2 <= 1,   btl7_sin_le_one   sin <= 1,  btl7_sin_ge_neg_one  sin >= -1
  btl7_cos_ge_neg_one  cos >= -1
-/

namespace Qubiticks

theorem btl7_circle (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) :
    cEq (cSub (cMul (cosRatCut x) (cosRatCut x))
      (cMul (sinRatCut x) (cNeg (sinRatCut x)))) (ofRat qOne) :=
  btl2_circle btl6_expRat_add x h16

theorem btl7_normSq_one (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cEq (normSq (expRat a)) (ofRat qOne) :=
  btl2_normSq_one btl6_expRat_add a h16

theorem btl7_cos_sq_le_one (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) :
    cLe (cMul (cosRatCut x) (cosRatCut x)) (ofRat qOne) :=
  btl2_cos_sq_le_one btl6_expRat_add x h16

theorem btl7_cos_le_one (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) :
    cLe (cosRatCut x) (ofRat qOne) :=
  btl2_cos_le_one btl6_expRat_add x h16

theorem btl7_cosSum_odd_le_one (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) (n : Nat) :
    qLe (cosSum (2 * n + 1) x) qOne :=
  btl2_cosSum_odd_le_one btl6_expRat_add x h16 n

theorem btl7_sin_sq_le_one (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (cMul (sinRatCut a) (sinRatCut a)) (ofRat qOne) :=
  btl4_sin_sq_le_one btl6_expRat_add a h16

theorem btl7_sin_le_one (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (sinRatCut a) (ofRat qOne) :=
  btl4_sin_le_one btl6_expRat_add a h16

theorem btl7_sin_ge_neg_one (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (ofRat (qNeg qOne)) (sinRatCut a) :=
  btl4_sin_ge_neg_one btl6_expRat_add a h16

theorem btl7_cos_ge_neg_one (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (ofRat (qNeg qOne)) (cosRatCut a) :=
  btl4_cos_ge_neg_one btl6_expRat_add a h16

end Qubiticks
