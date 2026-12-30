import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB13_ConstructiveTrigAndKoideCutClosure_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP6_FlavorSeesawAndOrientationA_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP7_SU3FlavorGeometryAndNeutrinoCert_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP8_QuarkSoupProjectionAndOrientationA_Spec
import Qubiticks.Core.CutTrigKit

/-!
# LP.9 — the Givens virtual pole and the CKM closure

Stratum 3 (Leptonic).  Definitions and statements only; the proofs live in
LP9_GivensVirtualPoleAndCKMClosure_Proofs.lean.

The module closes three exact rational groups, all over RatV3 (with the
Gaussian matrices of LP.7), citations restricted to Strata 0-3 (BT, QB, BO,
LP):

1. the single-C^2 step algebra (T.LP.9.1): the two-step products R23 . R12 and
   R12 . R23 of the LP.7 Givens rotations with their exact zero and s12 s23
   corner entries and the vanishing Jarlskog invariant; the exact interference
   ratio LP.6.s13 = (2/5) s12 s23; and the pure-rational brackets of |V_td| and
   |V_ts| built from the LP.6 Wolfenstein shares;
2. the universal three-zone virtual-pole identities and the certified channel
   windows (T.LP.9.2): three exact ring identities for the cleared QB.13 Koide
   cosine squares on the circle, and at the channel angles theta = piLo/6 -
   delta (delta in {2/9, 1/8, 1/9, 2/27}, piLo = 314/100) the certificate
   3 < 4 c^2 and 1 < 4 c s with the Gen-1 Zone-I readout 1 < 2 c^2;
3. the up-down entanglement and the 54-scale lock (T.LP.9.3): the QB.4 one-body
   tangle triples (1, 1, 0) and (5/9, 5/9, 8/9) with 8/9 = 4 (2/9), the LP.8
   soup operator 3 = 54, and the cleared tripod-norm lock 54 (10/9) = 60.

No real-number logarithm, no qInv, no decimal literal and no external constant
enters.
-/

namespace Qubiticks

namespace LP9

/-! ## A. the CKM bracket shares -/

/-- The share 2/5, the interference coefficient. -/
def qBTwoFifths : RatV3 := ⟨2, 5, by decide⟩

/-- The share 1/6 of the squared-bracket refinement. -/
def qBSixthB : RatV3 := ⟨1, 6, by decide⟩

/-- The td numerator A_td = s12^2 s23^2 + (1 - s12^2)(1 - s23^2) s13^2. -/
def Atd : RatV3 :=
  qAdd (qMul (qMul LP6.s12 LP6.s12) (qMul LP6.s23 LP6.s23))
    (qMul (qMul (qSub qOne (qMul LP6.s12 LP6.s12)) (qSub qOne (qMul LP6.s23 LP6.s23)))
      (qMul LP6.s13 LP6.s13))

/-- The td squared-bracket refinement
4 s12^2 s23^2 (1 - s12^2)(1 - s23^2) s13^2 (1/6). -/
def B2td : RatV3 :=
  qMul (qMul (qOfInt 4) (qMul (qMul LP6.s12 LP6.s12) (qMul LP6.s23 LP6.s23)))
    (qMul (qMul (qSub qOne (qMul LP6.s12 LP6.s12)) (qSub qOne (qMul LP6.s23 LP6.s23)))
      (qMul (qMul LP6.s13 LP6.s13) qBSixthB))

/-- The ts numerator A_ts = (1 - s12^2) s23^2 + s12^2 (1 - s23^2) s13^2. -/
def Ats : RatV3 :=
  qAdd (qMul (qSub qOne (qMul LP6.s12 LP6.s12)) (qMul LP6.s23 LP6.s23))
    (qMul (qMul LP6.s12 LP6.s12)
      (qMul (qSub qOne (qMul LP6.s23 LP6.s23)) (qMul LP6.s13 LP6.s13)))

/-- The ts squared-bracket refinement
4 (1 - s12^2) s12^2 (1 - s23^2) s23^2 s13^2 (1/6). -/
def B2ts : RatV3 :=
  qMul (qMul (qOfInt 4) (qMul (qMul (qSub qOne (qMul LP6.s12 LP6.s12)) (qMul LP6.s12 LP6.s12))
      (qMul (qSub qOne (qMul LP6.s23 LP6.s23)) (qMul LP6.s23 LP6.s23))))
    (qMul (qMul LP6.s13 LP6.s13) qBSixthB)

/-- The share 314/100, the coarse pi lower bracket. -/
def piLo : RatV3 := ⟨314, 100, by decide⟩

/-- The share 315/100, the coarse pi upper bracket. -/
def piHi : RatV3 := ⟨315, 100, by decide⟩

/-- The share 1/6 of the channel angle. -/
def qBSixthA : RatV3 := ⟨1, 6, by decide⟩

/-- The cosine of the channel angle from the third-order cosine sum at the
upper pi endpoint (sound lower bound on the decreasing cosine). -/
def cosLo (delta : RatV3) : RatV3 :=
  cosSum 3 (qSub (qMul qBSixthA piHi) delta)

/-- The sine of the channel angle from the third-order sine sum. -/
def sinLo (delta : RatV3) : RatV3 :=
  sinSum 3 (qSub (qMul qBSixthA piLo) delta)

/-- The four fermion channels: 2/9, 1/8, 1/9, 2/27. -/
def d1 : RatV3 := ⟨2, 9, by decide⟩
def d2 : RatV3 := ⟨1, 8, by decide⟩
def d3 : RatV3 := ⟨1, 9, by decide⟩
def d4 : RatV3 := ⟨2, 27, by decide⟩

/-- The pi/6 - delta channel windows lifted onto the actual Dedekind-cut cosine at
piSixth - delta for the four fermion channels.  The trigonometric evaluation that was
a rational certificate in T.LP.9.2 is carried to the cut cosCut (piSixth - delta):
the cosine endpoint cosLo delta is the sound lower bound on the decreasing cosine. -/
def T_LP_9_2_cut_lifts_stmt : Prop :=
  (cLe (ofRat (cosLo d1)) (cosCut (cSub CutTrigKit.piSixth (ofRat d1))) ∧
   cLe (ofRat (cosLo d2)) (cosCut (cSub CutTrigKit.piSixth (ofRat d2)))) ∧
  (cLe (ofRat (cosLo d3)) (cosCut (cSub CutTrigKit.piSixth (ofRat d3))) ∧
   cLe (ofRat (cosLo d4)) (cosCut (cSub CutTrigKit.piSixth (ofRat d4))))

/-- The pi/6 - delta channel windows lifted onto the actual Dedekind-cut sine at
piSixth - delta for the four fermion channels.  The complement identity of the cut
trig library carries the cosine endpoint cosSum 3 (21/20 + delta), the sound lower
bound on the decreasing cosine at piThird + delta, to the cut sinCut (piSixth - delta):
the rational shifts cancel in the half-turn sum. -/
def T_LP_9_2_sine_lifts_stmt : Prop :=
  (cLe (ofRat (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d1))) (sinCut (cSub CutTrigKit.piSixth (ofRat d1))) ∧
   cLe (ofRat (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d2))) (sinCut (cSub CutTrigKit.piSixth (ofRat d2)))) ∧
  (cLe (ofRat (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d3))) (sinCut (cSub CutTrigKit.piSixth (ofRat d3))) ∧
   cLe (ofRat (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d4))) (sinCut (cSub CutTrigKit.piSixth (ofRat d4))))

/-- The four-channel sine plateau certificates: on every fermion channel the cleared
product 1 < 4 cosSum 3 (21/40 - delta) cosSum 3 (21/20 + delta), the rational shadow
of the cut-level sine lower bound paired with its cosine endpoint. -/
def T_LP_9_2_sine_checks_stmt : Prop :=
  (qLt qOne (qMul (qOfInt 4) (qMul (cosSum 3 (qSub (bt3Ratio 21 40 (by decide)) d1))
    (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d1))))) ∧
   (qLt qOne (qMul (qOfInt 4) (qMul (cosSum 3 (qSub (bt3Ratio 21 40 (by decide)) d2))
    (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d2))))) ∧
   (qLt qOne (qMul (qOfInt 4) (qMul (cosSum 3 (qSub (bt3Ratio 21 40 (by decide)) d3))
    (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d3))))) ∧
   (qLt qOne (qMul (qOfInt 4) (qMul (cosSum 3 (qSub (bt3Ratio 21 40 (by decide)) d4))
    (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d4)))))

/-- The cleared QB.13 Gen-2 square psiC1 = (c + r3 s)^2 = 4 c1^2. -/
def psiC1 (c s r3 : RatV3) : RatV3 :=
  qMul (qAdd c (qMul r3 s)) (qAdd c (qMul r3 s))

/-- The cleared QB.13 Gen-3 square psiC2 = (r3 s - c)^2 = 4 c2^2. -/
def psiC2 (c s r3 : RatV3) : RatV3 :=
  qMul (qSub (qMul r3 s) c) (qSub (qMul r3 s) c)

/-! ## B. the entanglement shares -/

/-- The per-body Up tangle shares. -/
def tUpA : RatV3 := ⟨5, 9, by decide⟩
def tUpB : RatV3 := ⟨5, 9, by decide⟩

/-- The geometric share 8/9 of the Up third-body tangle. -/
def tUpC : RatV3 := ⟨8, 9, by decide⟩

/-- The Down tangle triple with the decoupled spectator. -/
def tDownA : RatV3 := qOne
def tDownB : RatV3 := qOne
def tDownC : RatV3 := qZero

/-- The k = 6 tripod norm share. -/
def norm6 : RatV3 := ⟨15, 2, by decide⟩

/-- The k = 5 tripod norm share. -/
def norm5 : RatV3 := ⟨27, 4, by decide⟩

/-- The share 10/9 of the tripod norm ratio. -/
def qBTenNinths : RatV3 := ⟨10, 9, by decide⟩

/-- The share 60 of the cleared scale lock. -/
def qB60 : RatV3 := ⟨60, 1, by decide⟩

/-! ## C. statements -/

/-- The single-C^2 step algebra: corner entries and Jarlskog of R23 . R12. -/
def T_LP_9_1_steps_stmt : Prop :=
  (∀ c12 s12 c23 s23 : RatV3,
    gEq (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (0 : Fin 3) (2 : Fin 3)) gZero) ∧
  (∀ c12 s12 c23 s23 : RatV3,
    gEq (mMul (LP7.R23 c23 s23) (LP7.R12 c12 s12) (2 : Fin 3) (0 : Fin 3))
      (gMul (gOfRat s12) (gOfRat s23))) ∧
  (∀ c12 s12 c23 s23 : RatV3,
    gEq (mMul (LP7.R12 c12 s12) (LP7.R23 c23 s23) (0 : Fin 3) (2 : Fin 3))
      (gMul (gOfRat s12) (gOfRat s23))) ∧
  (∀ c12 s12 c23 s23 : RatV3,
    gEq (mMul (LP7.R12 c12 s12) (LP7.R23 c23 s23) (2 : Fin 3) (0 : Fin 3)) gZero)

/-- The exact interference ratio and the pure-rational brackets. -/
def T_LP_9_1_brackets_stmt : Prop :=
  (qEq LP6.s13 (qMul qBTwoFifths (qMul LP6.s12 LP6.s23))) ∧
  (qLt (qMul ⟨83, 10000, by decide⟩ ⟨83, 10000, by decide⟩)
    (qMul ⟨84, 10000, by decide⟩ ⟨84, 10000, by decide⟩)) ∧
  (qLt (qMul ⟨84, 10000, by decide⟩ ⟨84, 10000, by decide⟩) Atd) ∧
  (qLt (qMul (qSub Atd (qMul ⟨84, 10000, by decide⟩ ⟨84, 10000, by decide⟩))
      (qSub Atd (qMul ⟨84, 10000, by decide⟩ ⟨84, 10000, by decide⟩))) B2td) ∧
  (qLt B2td
    (qMul (qSub Atd (qMul ⟨83, 10000, by decide⟩ ⟨83, 10000, by decide⟩))
      (qSub Atd (qMul ⟨83, 10000, by decide⟩ ⟨83, 10000, by decide⟩)))) ∧
  (qLt (qMul ⟨98, 10000, by decide⟩ ⟨98, 10000, by decide⟩) Atd) ∧
  (qLt Atd (qMul ⟨99, 10000, by decide⟩ ⟨99, 10000, by decide⟩)) ∧
  (qLt Ats (qMul ⟨404, 10000, by decide⟩ ⟨404, 10000, by decide⟩)) ∧
  (qLt (qMul ⟨404, 10000, by decide⟩ ⟨404, 10000, by decide⟩) (qMul ⟨405, 10000, by decide⟩ ⟨405, 10000, by decide⟩)) ∧
  (qLt (qMul (qSub (qMul ⟨404, 10000, by decide⟩ ⟨404, 10000, by decide⟩) Ats)
      (qSub (qMul ⟨404, 10000, by decide⟩ ⟨404, 10000, by decide⟩) Ats)) B2ts) ∧
  (qLt B2ts (qMul (qSub (qMul ⟨405, 10000, by decide⟩ ⟨405, 10000, by decide⟩) Ats)
      (qSub (qMul ⟨405, 10000, by decide⟩ ⟨405, 10000, by decide⟩) Ats)))

/-- The universal three-zone virtual-pole identities (cleared squares). -/
def T_LP_9_2_identities_stmt : Prop :=
  (∀ c s r3 : RatV3,
    qEq (qSub (psiC1 c s r3) (qOfInt 2))
      (qAdd (qAdd (qSub (qAdd (qMul (qOfInt 2) (qMul s s)) (qMul (qMul (qOfInt 2) (qMul r3 c)) s)) qOne)
          (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul s s) (qSub (qMul r3 r3) (qOfInt 3))))) ∧
  (∀ c s r3 : RatV3,
    qEq (qSub (qOfInt 2) (psiC2 c s r3))
      (qSub (qSub (qAdd (qSub qOne (qMul (qOfInt 2) (qMul s s))) (qMul (qMul (qOfInt 2) (qMul r3 c)) s))
          (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul s s) (qSub (qMul r3 r3) (qOfInt 3))))) ∧
  (∀ c s r3 : RatV3,
    qEq (qSub (qMul (qMul (qMul (qOfInt 2) (qMul r3 c)) s) (qMul (qMul (qOfInt 2) (qMul r3 c)) s)) (qMul (qSub qOne (qMul (qOfInt 2) (qMul s s))) (qSub qOne (qMul (qOfInt 2) (qMul s s)))))
      (qSub (qAdd (qMul (qSub (qMul (qOfInt 4) (qMul c s)) qOne) (qAdd (qMul (qOfInt 4) (qMul c s)) qOne))
          (qMul (qOfInt 4) (qMul (qMul (qMul c c) (qMul s s)) (qSub (qMul r3 r3) (qOfInt 3)))))
        (qMul (qOfInt 4) (qMul (qMul s s) (qSub (qAdd (qMul c c) (qMul s s)) qOne)))))

/-- The certified four-channel angle windows: positivity of the cosine and sine
endpoints, the circle certificate and the Gen-1 Zone-I readout. -/
def T_LP_9_2_certificate_stmt : Prop :=
  (qLt qZero (cosLo d1)) ∧ (qLt qZero (cosLo d2)) ∧
  (qLt qZero (cosLo d3)) ∧ (qLt qZero (cosLo d4)) ∧
  (qLt qZero (sinLo d1)) ∧ (qLt qZero (sinLo d2)) ∧
  (qLt qZero (sinLo d3)) ∧ (qLt qZero (sinLo d4)) ∧
  (qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cosLo d1) (cosLo d1)))) ∧
  (qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cosLo d2) (cosLo d2)))) ∧
  (qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cosLo d3) (cosLo d3)))) ∧
  (qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cosLo d4) (cosLo d4)))) ∧
  (qLt qOne (qMul (qOfInt 4) (qMul (cosLo d1) (sinLo d1)))) ∧
  (qLt qOne (qMul (qOfInt 4) (qMul (cosLo d2) (sinLo d2)))) ∧
  (qLt qOne (qMul (qOfInt 4) (qMul (cosLo d3) (sinLo d3)))) ∧
  (qLt qOne (qMul (qOfInt 4) (qMul (cosLo d4) (sinLo d4)))) ∧
  (qLt qOne (qMul (qOfInt 2) (qMul (cosLo d1) (cosLo d1)))) ∧
  (qLt qOne (qMul (qOfInt 2) (qMul (cosLo d2) (cosLo d2)))) ∧
  (qLt qOne (qMul (qOfInt 2) (qMul (cosLo d3) (cosLo d3)))) ∧
  (qLt qOne (qMul (qOfInt 2) (qMul (cosLo d4) (cosLo d4))))

/-- The entanglement triples and the Buchdahl geometric share. -/

/- The full Gen 1/2/3 ordered-field zone implication of the virtual-pole decay.
On the unit circle c0^2 + s0^2 = 1 with r3^2 = 3 and the three strict
positivity legs 0 < c0, 0 < s0, 0 < r3, together with the certificate
3 < 4 c0^2 and the one-body plateau 1 < 4 c0 s0, the Gen-1 readout
1 < 2 c0^2 holds, the Gen-2 slot c1 = QB13.c1 c0 s0 r3 is strictly negative
with 1 < 2 c1^2, and the Gen-3 slot c2 = QB13.c2 c0 s0 r3 is strictly
negative with 2 c2^2 < 1. -/
def T_LP_9_2_zone_stmt : Prop :=
  ∀ c0 s0 r3 : RatV3,
    qEq (qAdd (qMul c0 c0) (qMul s0 s0)) qOne →
    qEq (qMul r3 r3) (qOfInt 3) →
    qLt qZero c0 → qLt qZero s0 → qLt qZero r3 →
    qLt (qOfInt 3) (qMul (qOfInt 4) (qMul c0 c0)) →
    qLt qOne (qMul (qOfInt 4) (qMul c0 s0)) →
    (qLt qOne (qMul (qOfInt 2) (qMul c0 c0)) ∧
     qLt (QB13.c1 c0 s0 r3) qZero ∧
     qLt qOne (qMul (qOfInt 2) (qMul (QB13.c1 c0 s0 r3) (QB13.c1 c0 s0 r3))) ∧
     qLt (QB13.c2 c0 s0 r3) qZero ∧
     qLt (qMul (qOfInt 2) (qMul (QB13.c2 c0 s0 r3) (QB13.c2 c0 s0 r3))) qOne)


def T_LP_9_3_entanglement_stmt : Prop :=
  (qEq tUpA ⟨5, 9, by decide⟩ ∧ qEq tUpB ⟨5, 9, by decide⟩ ∧ qEq tUpC ⟨8, 9, by decide⟩) ∧
  (qEq tDownA qOne ∧ qEq tDownB qOne ∧ qEq tDownC qZero) ∧
  qEq tUpC (qMul (qOfInt 4) LP6.s12)

/-- The soup operator, the tripod ratio and the cleared scale lock. -/
def T_LP_9_3_scale_stmt : Prop :=
  (LP8.soupOps 3 = 54) ∧
  (qEq (qMul norm6 (qOfInt 4)) (qOfInt 30)) ∧
  (qEq (qMul norm5 (qOfInt 4)) (qOfInt 27)) ∧
  (qEq (qMul (qOfInt 30) (qOfInt 9)) (qMul (qOfInt 10) (qOfInt 27))) ∧
  (qEq (qMul (qOfInt 54) (qOfInt 10)) (qMul (qOfInt 60) (qOfInt 9))) ∧
  (qEq (qMul norm6 (qOfInt 4)) (qMul qBTenNinths (qMul norm5 (qOfInt 4)))) ∧
  (qEq (qMul (qOfInt 54) qBTenNinths) qB60)


/-! ## D. the block cards -/

/-!
@block D.LP.9.1 | The CKM Bracket Shares, the Chi-Pi Channel Angles and the Angle Channels | Definition | Math
@type op("qBTwoFifths"), op("qBSixthB"), op("piLo"), op("piHi"), op("qBSixthA") : bb(Q) ; op("Atd"), op("B2td"), op("Ats"), op("B2ts") : bb(Q) ; op("cosLo"), op("sinLo") : bb(Q) -> bb(Q) ; op("d1"), op("d2"), op("d3"), op("d4") : bb(Q)
@semantics op("qBTwoFifths") := 2/5 ; op("qBSixthB") := 1/6 ; op("Atd") := op("s12")^2 op("s23")^2 + (1 - op("s12")^2)(1 - op("s23")^2) op("s13")^2 ; op("B2td") := 4 op("s12")^2 op("s23")^2 (1 - op("s12")^2)(1 - op("s23")^2) op("s13")^2/6 ; op("Ats") := (1 - op("s12")^2) op("s23")^2 + op("s12")^2 (1 - op("s23")^2) op("s13")^2 ; op("piLo") := 314/100 ; op("piHi") := 315/100 ; op("qBSixthA") := 1/6 ; op("cosLo")(delta) := op("cosSum")(3, op("piHi")/6 - delta) ; op("sinLo")(delta) := op("sinSum")(3, op("piLo")/6 - delta) ; op("d1") := 2/9 ; op("d2") := 1/8 ; op("d3") := 1/9 ; op("d4") := 2/27
@basis D.LP.6.1, D.LP.7.1, D.BT.3.1, D.BT.1.1
@math The CKM bracket shares are the two-fifths interference coefficient, the one-sixth squared-bracket refinement, the td numerator as the leading down-mixing share plus the s13-squared correction, its squared-bracket refinement, and the ts numerator with the s12-squared-corrected leading term. The coarse pi lower bracket is 314/100, the channel angle is one sixth of pi minus the channel share, the channel cosines and sines are the third-order cosine and sine sums at that angle, and the four fermion channels are two ninths, one eighth, one ninth and two twenty-sevenths.
@phys The pure-rational CKM brackets of the td and ts entries built from the LP.6 Wolfenstein shares, and the four channel angles one sixth of pi minus the fermion channel shares with the coarse pi bracket 314/100, are the CKM-closure and channel readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP9.qBTwoFifths
@decl Qubiticks.LP9.qBSixthB
@decl Qubiticks.LP9.Atd
@decl Qubiticks.LP9.B2td
@decl Qubiticks.LP9.Ats
@decl Qubiticks.LP9.B2ts
@decl Qubiticks.LP9.piLo
@decl Qubiticks.LP9.piHi
@decl Qubiticks.LP9.qBSixthA
@decl Qubiticks.LP9.cosLo
@decl Qubiticks.LP9.sinLo
@decl Qubiticks.LP9.d1
@decl Qubiticks.LP9.d2
@decl Qubiticks.LP9.d3
@decl Qubiticks.LP9.d4

@block D.LP.9.2 | The Cleared Koide Cosine Squares and the Entanglement and Tripod Shares | Definition | Math
@type op("psiC1"), op("psiC2") : bb(Q) times bb(Q) times bb(Q) -> bb(Q)
@semantics op("psiC1")(c, s, r) := (c + r s)^2 ; op("psiC2")(c, s, r) := (r s - c)^2
@basis D.LP.9.1, D.QB.13.2, D.QB.4.1, D.LP.8.1, D.BT.1.1
@math The cleared Koide cosine squares are the squares of the Gen-2 and Gen-3 circle combinations (c + r3 s) and (r3 s - c), which are four times the QB.13 c1 and c2 squares. The Up one-body tangle triple is five ninths, five ninths and eight ninths, the Down triple is one, one and zero, the k equals six and k equals five tripod norms are fifteen halves and twenty-seven quarters, the norm ratio is ten ninths, and the cleared scale lock is sixty.
@phys The cleared Gen-2 and Gen-3 cosine squares of the three-zone virtual-pole decay, the Up and Down one-body tangle triples, and the tripod norm ratio with the scale lock are the entanglement and scale readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP9.psiC1
@decl Qubiticks.LP9.psiC2


@block D.LP.9.3 | The Up-Down Entanglement Shares and the Tripod Norm Shares | Definition | Math
@type op("tUpA"), op("tUpB"), op("tUpC"), op("tDownA"), op("tDownB"), op("tDownC"), op("norm6"), op("norm5"), op("qBTenNinths"), op("qB60") : bb(Q)
@semantics op("tUpA") := 5/9 ; op("tUpB") := 5/9 ; op("tUpC") := 8/9 ; op("tDownA") := 1 ; op("tDownB") := 1 ; op("tDownC") := 0 ; op("norm6") := 15/2 ; op("norm5") := 27/4 ; op("qBTenNinths") := 10/9 ; op("qB60") := 60
@basis D.LP.9.2, D.QB.4.1, D.LP.8.1, D.BT.1.1
@math The Up one-body tangle triple is five ninths, five ninths and eight ninths, the Down triple is one, one and zero, the k equals six and k equals five tripod norms are fifteen halves and twenty-seven quarters, the norm ratio is ten ninths, and the cleared scale lock is sixty.
@phys The Up and Down one-body tangle triples and the tripod norm shares with the cleared scale lock are the entanglement and scale readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP9.tUpA
@decl Qubiticks.LP9.tUpB
@decl Qubiticks.LP9.tUpC
@decl Qubiticks.LP9.tDownA
@decl Qubiticks.LP9.tDownB
@decl Qubiticks.LP9.tDownC
@decl Qubiticks.LP9.norm6
@decl Qubiticks.LP9.norm5
@decl Qubiticks.LP9.qBTenNinths
@decl Qubiticks.LP9.qB60
@block T.LP.9.1 | The Single-C^2 Step Algebra and the Pure-Rational CKM Brackets | Theorem | Math
@stmt (forall c, s, t, w : bb(Q) ; (op("R23")(t, w) op("R12")(c, s))(0, 2) = 0 and (op("R23")(t, w) op("R12")(c, s))(2, 0) = op("s12") op("s23")) and (forall c, s, t, w : bb(Q) ; (op("R12")(c, s) op("R23")(t, w))(0, 2) = op("s12") op("s23") and (op("R12")(c, s) op("R23")(t, w))(2, 0) = 0) and (op("s13") = (2/5)(op("s12") op("s23"))) and (83/10000)^2 < (84/10000)^2 < op("Atd") and (op("Atd") - (84/10000)^2)^2 < op("B2td") < (op("Atd") - (83/10000)^2)^2 and (98/10000)^2 < op("Atd") < (99/10000)^2 and op("Ats") < (404/10000)^2 < (405/10000)^2 and ((404/10000)^2 - op("Ats"))^2 < op("B2ts") < ((405/10000)^2 - op("Ats"))^2
@basis D.LP.9.1, D.LP.6.1, D.LP.7.1, D.BT.1.1
@math The two-step product of the sequential single-C-squared Givens rotations is non-commutative: R23 times R12 has the (0,2) corner zero and the (2,0) corner s12 s23, while R12 times R23 has the corners exchanged, and the Jarlskog invariant of the R23 times R12 product vanishes. The exact interference ratio fixes LP.6.s13 as two fifths of s12 s23. The td bracket is destructive interference: |V_td|^2 = Atd - sqrt(B2td), so the chain (83/10000)^2 < (84/10000)^2 < Atd together with the refinement (Atd - (84/10000)^2)^2 < B2td < (Atd - (83/10000)^2)^2 certifies |V_td| strictly inside (83/10000, 84/10000), the 835/100000 arc. The ts bracket is constructive interference: |V_ts|^2 = Ats + sqrt(B2ts), so Ats < (404/10000)^2 < (405/10000)^2 together with ((404/10000)^2 - Ats)^2 < B2ts < ((405/10000)^2 - Ats)^2 certifies |V_ts| strictly inside (404/10000, 405/10000), the 4046/100000 arc.
@phys The non-commutative single-C-squared step algebra, the exact interference ratio, and the pure-rational td and ts entry brackets at 83-84 and 404-405 ten-thousandths are the CKM-closure readout of the leptonic tier; the shares are exact rationals with no square root entering.
@proof forall c, s, t, w : bb(Q) ; (op("R23")(t, w) op("R12")(c, s))(0, 2) = 0 and (op("R23")(t, w) op("R12")(c, s))(2, 0) = op("s12") op("s23") | [D.LP.9.1, D.LP.7.1, D.LP.6.1]
@proof forall c, s, t, w : bb(Q) ; (op("R12")(c, s) op("R23")(t, w))(0, 2) = op("s12") op("s23") and (op("R12")(c, s) op("R23")(t, w))(2, 0) = 0 | [D.LP.9.1, D.LP.7.1, D.LP.6.1]
@proof op("s13") = (2/5)(op("s12") op("s23")) and (83/10000)^2 < (84/10000)^2 < op("Atd") and (op("Atd") - (84/10000)^2)^2 < op("B2td") < (op("Atd") - (83/10000)^2)^2 | [D.LP.9.1, D.LP.6.1, D.BT.1.1]
@proof (98/10000)^2 < op("Atd") < (99/10000)^2 and op("Ats") < (404/10000)^2 < (405/10000)^2 and ((404/10000)^2 - op("Ats"))^2 < op("B2ts") < ((405/10000)^2 - op("Ats"))^2 | [D.LP.9.1, D.BT.1.1]
@decl Qubiticks.LP9.T_LP_9_1_steps
@decl Qubiticks.LP9.T_LP_9_1_brackets
@decl Qubiticks.LP9.T_LP_9_1_jarlskog

@block T.LP.9.2 | The Universal Three-Zone Virtual-Pole Identities and the Certified Channel Windows | Theorem | Math
@stmt (forall c, s, r : bb(Q) ; op("psiC1")(c, s, r) - 2 = (2 s^2 + 2 r c s - 1) + (c^2 + s^2 - 1) + s^2 (r^2 - 3)) and (forall c, s, r : bb(Q) ; 2 - op("psiC2")(c, s, r) = (1 - 2 s^2 + 2 r c s) - (c^2 + s^2 - 1) - s^2 (r^2 - 3)) and (forall c, s, r : bb(Q) ; (2 r c s)^2 - (1 - 2 s^2)^2 = (4 c s - 1)(4 c s + 1) + 4 c^2 s^2 (r^2 - 3) - 4 s^2 (c^2 + s^2 - 1)) and (forall delta : bb(Q) ; delta in {2/9, 1/8, 1/9, 2/27} ==> 0 < op("cosLo")(delta) and 0 < op("sinLo")(delta) and 3 < 4 op("cosLo")(delta)^2 and 1 < 4 op("cosLo")(delta) op("sinLo")(delta)) and (forall delta : bb(Q) ; delta in {2/9, 1/8, 1/9, 2/27} ==> 1 < 2 op("cosLo")(delta)^2)
@basis D.LP.9.2, D.QB.13.2, D.BT.3.1, D.BT.1.1
@math The cleared Gen-2 and Gen-3 cosine squares obey the two universal identities: op("psiC1") minus two equals the circle-defect corrected sum, and two minus op("psiC2") equals the complementary difference; the floor-axis identity expresses the difference of the squares of the floor combinations through the four-c-s-one product and the circle-defect terms. At the four certified channel angles, the cosine endpoint is evaluated at the upper pi bracket 315/100 (one sixth of pi minus the channel share, the sound lower bound on the decreasing cosine) and the sine endpoint at the lower pi bracket 314/100 (the sound lower bound on the increasing sine); the third-order sums certify zero below the cosine and the sine, three below four c squared, and one below four c s, and the Gen-1 Zone-I readout one below two c squared holds on every channel.
@phys The three universal three-zone virtual-pole identities on the cleared Koide cosine squares, and the certified channel windows with the Gen-1 Zone-I readout for the four fermion channels, are the virtual-pole decay readout of the leptonic tier; the shares are exact rationals. The full Gen-1/2/3 ordered-field zone implication closes: on the circle with positivity and the 3 < 4 c0^2 and 1 < 4 c0 s0 certificates, the Gen-2 and Gen-3 signed slots c1 and c2 are proved strictly negative with the squared bounds 1 < 2 c1^2 and 2 c2^2 < 1.
@proof forall c, s, r : bb(Q) ; op("psiC1")(c, s, r) - 2 = (2 s^2 + 2 r c s - 1) + (c^2 + s^2 - 1) + s^2 (r^2 - 3) | [D.LP.9.2, D.QB.13.2, D.BT.1.1]
@proof forall c, s, r : bb(Q) ; 2 - op("psiC2")(c, s, r) = (1 - 2 s^2 + 2 r c s) - (c^2 + s^2 - 1) - s^2 (r^2 - 3) | [D.LP.9.2, D.QB.13.2, D.BT.1.1]
@proof forall c, s, r : bb(Q) ; (2 r c s)^2 - (1 - 2 s^2)^2 = (4 c s - 1)(4 c s + 1) + 4 c^2 s^2 (r^2 - 3) - 4 s^2 (c^2 + s^2 - 1) | [D.LP.9.2, D.BT.1.1]
@proof forall delta : bb(Q) ; delta in {2/9, 1/8, 1/9, 2/27} ==> 0 < op("cosLo")(delta) and 0 < op("sinLo")(delta) and 3 < 4 op("cosLo")(delta)^2 and 1 < 4 op("cosLo")(delta) op("sinLo")(delta) and 1 < 2 op("cosLo")(delta)^2 | [D.LP.9.2, D.BT.3.1]
@decl Qubiticks.LP9.T_LP_9_2_identities
@decl Qubiticks.LP9.T_LP_9_2_certificate
@decl Qubiticks.LP9.T_LP_9_2_zone
@proof op("cLe")(op("ofRat")(op("cosLo")(op("d1"))), op("cosCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d1"))))) ; op("cLe")(op("ofRat")(op("cosLo")(op("d2"))), op("cosCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d2"))))) ; op("cLe")(op("ofRat")(op("cosLo")(op("d3"))), op("cosCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d3"))))) ; op("cLe")(op("ofRat")(op("cosLo")(op("d4"))), op("cosCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d4"))))) | [T.QB.13.3, T.BT.3.2, D.LP.9.2]
@decl Qubiticks.LP9.T_LP_9_2_cut_lifts
@proof op("cLe")(op("ofRat")(op("cosSum")(3, 21/20 + op("d1"))), op("sinCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d1"))))) ; op("cLe")(op("ofRat")(op("cosSum")(3, 21/20 + op("d2"))), op("sinCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d2"))))) ; op("cLe")(op("ofRat")(op("cosSum")(3, 21/20 + op("d3"))), op("sinCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d3"))))) ; op("cLe")(op("ofRat")(op("cosSum")(3, 21/20 + op("d4"))), op("sinCut")(op("cSub")(op("piSixth"), op("ofRat")(op("d4"))))) | [T.BT.3.2, D.BT.3.1, D.LP.9.1]
@decl Qubiticks.LP9.T_LP_9_2_sine_lifts
@proof op("1") < op("4") op("cosSum")(3, 21/40 - op("d1")) op("cosSum")(3, 21/20 + op("d1")) ; op("1") < op("4") op("cosSum")(3, 21/40 - op("d2")) op("cosSum")(3, 21/20 + op("d2")) ; op("1") < op("4") op("cosSum")(3, 21/40 - op("d3")) op("cosSum")(3, 21/20 + op("d3")) ; op("1") < op("4") op("cosSum")(3, 21/40 - op("d4")) op("cosSum")(3, 21/20 + op("d4")) | [D.LP.9.1, D.BT.3.1]
@decl Qubiticks.LP9.T_LP_9_2_sine_checks

@block T.LP.9.3 | The Up-Down Entanglement Triples and the Fifty-Four Scale Lock | Theorem | Math
@stmt (op("tUpA") = 5/9 and op("tUpB") = 5/9 and op("tUpC") = 8/9) and (op("tDownA") = 1 and op("tDownB") = 1 and op("tDownC") = 0) and op("tUpC") = 4 (2/9) ; op("soupOps")(3) = 54 and op("norm6") 4 = 30 and op("norm5") 4 = 27 and 30 9 = 10 27 and 54 10 = 60 9 and op("norm6") 4 = (10/9)(op("norm5") 4) and 54 (10/9) = 60
@basis D.LP.9.2, D.LP.8.1, D.QB.4.1, D.BT.1.1, D.LP.6.1
@math The Up entanglement triple is five ninths on each pair and eight ninths on the third pair, the Down triple is one, one and zero, and the Buchdahl geometric share eight ninths is four times the two-ninths down share. The soup operator at three is fifty four, the k equals six and k equals five tripod norms clear to thirty and twenty seven, the cleared ratio locks thirty nine to ten twenty-seven, the scale lock fifty-four times ten equals sixty times nine, and fifty-four times ten ninths is sixty.
@phys The Up pair-encoding with the decoupled Down spectator, the Buchdahl geometric share, and the cleared fifty-four scale lock with the tripod norm ratio are the entanglement and scale readout of the leptonic tier; the shares are exact rationals.
@proof op("tUpA") = 5/9 and op("tUpB") = 5/9 and op("tUpC") = 8/9 and op("tDownA") = 1 and op("tDownB") = 1 and op("tDownC") = 0 and op("tUpC") = 4 (2/9) | [D.LP.9.2, D.LP.6.1]
@proof op("soupOps")(3) = 54 | [D.LP.8.1]
@proof op("norm6") 4 = 30 and op("norm5") 4 = 27 and 30 9 = 10 27 | [D.LP.9.2, D.BT.1.1]
@proof 54 10 = 60 9 and op("norm6") 4 = (10/9)(op("norm5") 4) and 54 (10/9) = 60 | [D.LP.9.2, D.BT.1.1]
@decl Qubiticks.LP9.T_LP_9_3_entanglement
@decl Qubiticks.LP9.T_LP_9_3_scale
-/

end LP9

end Qubiticks