import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_SinLip_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Located_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: the sine Lipschitz, discharged.

btl7_sin_lip / btl7_sin_lip_up are now theorems, so every sine-side consumer that was stated with
them as a hypothesis is unconditional: the lift's two sine upper inclusions, the near form of
sinCut, and Located / IsReal for sinCut.
-/

namespace Qubiticks

/-- The exact 1-Lipschitz bound for the rational sine, unconditionally. -/
theorem btl8_lip_sin : btl_lip_sin := btl7_sin_lip

/-- The symmetric half of the sine Lipschitz, unconditionally. -/
theorem btl8_sin_lip_up : btl_sin_lip_up := btl7_sin_lip_up

/-- The upper inclusion of the lift for the sine, positive branch, unconditionally. -/
theorem btl8_sinCut_le_pos (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b)
    (hbr : qLe qZero a) (m : Nat) :
    cLe (sinCut theta) (ofRat (qAdd (sinSum (2 * m + 2) a) (qSub b a))) :=
  btl_sinCut_le_pos theta a b ha hb hwa hwb hab hbr btl8_lip_sin btl8_sin_lip_up m

/-- The upper inclusion of the lift for the sine, negative branch, unconditionally. -/
theorem btl8_sinCut_le_neg (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b)
    (hbr : ¬ qLe qZero a) (m : Nat) :
    cLe (sinCut theta) (ofRat (qAdd (sinSum (2 * m + 1) a) (qSub b a))) :=
  btl_sinCut_le_neg theta a b ha hb hwa hwb hab hbr btl8_lip_sin btl8_sin_lip_up m

/-- The sine cut is located on the window, unconditionally. -/
theorem btl9_sinCut_located_u (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    Located (sinCut theta) :=
  btl9_sinCut_located theta hwin btl8_lip_sin btl8_sin_lip_up

/-- The sine cut is a located real on the window, unconditionally. -/
theorem btl9_sinCut_isReal_u (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    IsReal (sinCut theta) :=
  btl9_sinCut_isReal theta hwin btl8_lip_sin btl8_sin_lip_up

/-- The near form of the sine cut at a cut argument, unconditionally. -/
theorem btl9_sinCut_near_u (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ z, cLe (ofRat (qSub z eps)) (sinCut theta) ∧ cLe (sinCut theta) (ofRat (qAdd z eps)) :=
  btl9_sinCut_near theta hwin btl8_lip_sin btl8_sin_lip_up eps heps

end Qubiticks
