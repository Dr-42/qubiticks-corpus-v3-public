import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lip_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: the exact cosine Lipschitz, discharged.

btl6_cos_lip takes the cut-level addition identity as a hypothesis; btl6_expRat_add is now a
theorem of the library, so the exact constant-one Lipschitz bound for the rational cosine is
unconditional, and the lift's cosine upper inclusion follows in one line.
-/

namespace Qubiticks

/-- The exact 1-Lipschitz bound for the rational cosine, unconditionally. -/
theorem btl8_lip_cos : btl_lip_cos := btl6_cos_lip btl6_expRat_add

/-- The upper inclusion of the lift for the cosine, unconditionally. -/
theorem btl8_cosCut_le (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b) (m : Nat) :
    cLe (cosCut theta) (ofRat (qAdd (cosSum (2 * m + 2) a) (qSub b a))) :=
  btl_cosCut_le theta a b ha hb hwa hwb hab btl8_lip_cos m

/-- The near form of cosCut at a cut argument, unconditionally. -/
theorem btl8_cosCut_near (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ z, cLe (ofRat (qSub z eps)) (cosCut theta) ∧ cLe (cosCut theta) (ofRat (qAdd z eps)) :=
  btl_cosCut_near theta hwin btl8_lip_cos eps heps

end Qubiticks
