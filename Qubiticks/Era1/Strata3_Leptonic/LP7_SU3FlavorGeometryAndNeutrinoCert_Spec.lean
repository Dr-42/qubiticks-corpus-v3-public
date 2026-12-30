import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP3_ProjectionTripod_Spec

/-!
Era 1 - Stratum 3 (Leptonic) - LP.7 - SU(3) flavor geometry and neutrino
certificates: SPEC.

The 3x3 SU(3) factorization V = R23 (U13 R12) over symbolic RatV3, the
off-circle factor unitarity, the on-circle unitarity and the unconditional
Jarlskog identity; the tridiagonal rephasing theorem with the exact LP3/QB2/QB7
share links; and the kernel-certified k = 3, delta_nu = 1/8 neutrino tripod
cuts at pi/3 - 1/8 and pi/3 + 1/8 and at 1/8, with the -1/16 Pauli-twirled mass-squared
window.  Every share is an exact rational; no square root, no reciprocal and no
measured float enters.
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks

namespace LP7

open Qubiticks

/-! ## A. Gaussian phases and the SU(3) rotation factors -/

/-- The exact phase c - i s as the Gaussian pair (c, -s). -/
def gPhase (c s : RatV3) : GaussianRat := (c, qNeg s)

/-- The conjugate phase c + i s as the Gaussian pair (c, s). -/
def gPhaseConj (c s : RatV3) : GaussianRat := (c, s)

/-- The Gaussian square gOfRat(a)^2. -/
def gSq (a : RatV3) : GaussianRat := gMul (gOfRat a) (gOfRat a)

/-- The Gaussian sum gOfRat(a)^2 + gOfRat(b)^2. -/
def gSqSum (a b : RatV3) : GaussianRat := gAdd (gSq a) (gSq b)

/-- The Gaussian U13 diagonal gOfRat(c13)^2 + gOfRat(s13)^2 (gOfRat(cd)^2 + gOfRat(sd)^2). -/
def gU13Diag (c13 s13 cd sd : RatV3) : GaussianRat :=
  gAdd (gSq c13) (gMul (gSq s13) (gSqSum cd sd))

/-- The diagonal matrix diag(a, b, c) over the Gaussian rationals. -/
def diagG3 (a b c : GaussianRat) : GMat 3 :=
  fun i j =>
    if i = j then
      (if i.val = 0 then a
       else if i.val = 1 then b
       else c)
    else gZero

/-- The squared rational share a^2. -/
def qSq (a : RatV3) : RatV3 := qMul a a

/-- The sum of two squared rational shares a^2 + b^2. -/
def qSqSum (a b : RatV3) : RatV3 := qAdd (qSq a) (qSq b)

/-- The U13 diagonal share c13^2 + s13^2 (cd^2 + sd^2). -/
def qU13Diag (c13 s13 cd sd : RatV3) : RatV3 :=
  qAdd (qSq c13) (qMul (qSq s13) (qSqSum cd sd))

/-- The R12 rotation: [[c12, s12, 0], [-s12, c12, 0], [0, 0, 1]]. -/
def R12 (c12 s12 : RatV3) : GMat 3 :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then gOfRat c12
       else if j.val = 1 then gOfRat s12 else gZero)
    else if i.val = 1 then
      (if j.val = 0 then gOfRat (qNeg s12)
       else if j.val = 1 then gOfRat c12 else gZero)
    else
      (if j.val = 2 then gOne else gZero)

/-- The U13 phase rotation:
[[c13, 0, s13(cd - i sd)], [0, 1, 0], [-s13(cd + i sd), 0, c13]]. -/
def U13 (c13 s13 cd sd : RatV3) : GMat 3 :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then gOfRat c13
       else if j.val = 2 then gMul (gOfRat s13) (gPhase cd sd)
       else gZero)
    else if i.val = 1 then
      (if j.val = 1 then gOne else gZero)
    else
      (if j.val = 0 then gNeg (gMul (gOfRat s13) (gPhaseConj cd sd))
       else if j.val = 2 then gOfRat c13 else gZero)

/-- The R23 rotation: [[1, 0, 0], [0, c23, s23], [0, -s23, c23]]. -/
def R23 (c23 s23 : RatV3) : GMat 3 :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then gOne else gZero)
    else if i.val = 1 then
      (if j.val = 1 then gOfRat c23
       else if j.val = 2 then gOfRat s23 else gZero)
    else
      (if j.val = 1 then gOfRat (qNeg s23)
       else if j.val = 2 then gOfRat c23 else gZero)

/-- The literal CKM matrix VSU3 = R23 (U13 R12). -/
def VSU3 (c12 s12 c23 s23 c13 s13 cd sd : RatV3) : GMat 3 :=
  mMul (R23 c23 s23) (mMul (U13 c13 s13 cd sd) (R12 c12 s12))

/-- The four circle conditions of the symbolic CKM factorization. -/
def circleCKM (c12 s12 c23 s23 c13 s13 cd sd : RatV3) : Prop :=
  qEq (qSqSum c12 s12) qOne ∧
  qEq (qSqSum c23 s23) qOne ∧
  qEq (qSqSum c13 s13) qOne ∧
  qEq (qSqSum cd sd) qOne

/-- The Jarlskog imaginary product of a 3x3 matrix. -/
def jarlskog (V : GMat 3) : RatV3 :=
  gIm (gMul (gMul (gMul (V 0 1) (V 1 2)) (gConj (V 0 2))) (gConj (V 1 1)))

/-- The unconditional Jarlskog right-hand side. -/
def qJarlskogRHS (c12 s12 c23 s23 c13 s13 sd : RatV3) : RatV3 :=
  qMul (qMul (qMul (qMul (qMul (qMul c12 s12) c23) s23) (qSq c13)) s13) sd

/-- The on-circle squared Jarlskog right-hand side. -/
def qJarlskogSqRHS (s12 s23 s13 sd : RatV3) : RatV3 :=
  qMul
    (qMul
      (qMul
        (qMul
          (qMul (qSq s12) (qSub qOne (qSq s12)))
          (qSq s23))
        (qSub qOne (qSq s23)))
      (qSq s13))
    (qMul (qMul (qSub qOne (qSq s13)) (qSub qOne (qSq s13))) (qSq sd))

/-- Column-1/column-3 orthogonality V00 conj(V02) + V10 conj(V12) + V20 conj(V22) = 0. -/
def columnOrth (V : GMat 3) : Prop :=
  gEq
    (gAdd
      (gMul (V 0 0) (gConj (V 0 2)))
      (gAdd
        (gMul (V 1 0) (gConj (V 1 2)))
        (gMul (V 2 0) (gConj (V 2 2)))))
    gZero

/-- **T.LP.7.1**: the SU(3) factorization, the off-circle factor unitarity, the
on-circle unitarity and the Jarlskog identity. -/
def LP7_su3_unitarity_and_jarlskog_stmt : Prop :=
  ∀ c12 s12 c23 s23 c13 s13 cd sd : RatV3,
    mEq (mMul (dagger (R12 c12 s12)) (R12 c12 s12))
        (diagG3 (gSqSum c12 s12) (gSqSum c12 s12) gOne) ∧
    mEq (mMul (dagger (R23 c23 s23)) (R23 c23 s23))
        (diagG3 gOne (gSqSum c23 s23) (gSqSum c23 s23)) ∧
    mEq (mMul (dagger (U13 c13 s13 cd sd)) (U13 c13 s13 cd sd))
        (diagG3 (gU13Diag c13 s13 cd sd) gOne (gU13Diag c13 s13 cd sd)) ∧
    (circleCKM c12 s12 c23 s23 c13 s13 cd sd →
      (mEq (mMul (dagger (R12 c12 s12)) (R12 c12 s12)) (mOne 3) ∧
       mEq (mMul (dagger (R23 c23 s23)) (R23 c23 s23)) (mOne 3) ∧
       mEq (mMul (dagger (U13 c13 s13 cd sd)) (U13 c13 s13 cd sd)) (mOne 3) ∧
       mEq (mMul (dagger (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
                 (VSU3 c12 s12 c23 s23 c13 s13 cd sd)) (mOne 3) ∧
       columnOrth (VSU3 c12 s12 c23 s23 c13 s13 cd sd) ∧
       qEq (qMul (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
                 (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd)))
           (qJarlskogSqRHS s12 s23 s13 sd))) ∧
    qEq (jarlskog (VSU3 c12 s12 c23 s23 c13 s13 cd sd))
        (qJarlskogRHS c12 s12 c23 s23 c13 s13 sd)

/-! ## B. tridiagonal rephasing and the down-cone share links -/

/-- The tridiagonal Hermitian matrix with phases c1 - i s1 and c2 - i s2. -/
def Htri (d1 d2 d3 h12 h23 c1 s1 c2 s2 : RatV3) : GMat 3 :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then gOfRat d1
       else if j.val = 1 then gMul (gOfRat h12) (gPhase c1 s1)
       else gZero)
    else if i.val = 1 then
      (if j.val = 0 then gMul (gOfRat h12) (gPhaseConj c1 s1)
       else if j.val = 1 then gOfRat d2
       else if j.val = 2 then gMul (gOfRat h23) (gPhase c2 s2)
       else gZero)
    else
      (if j.val = 1 then gMul (gOfRat h23) (gPhaseConj c2 s2)
       else if j.val = 2 then gOfRat d3
       else gZero)

/-- The diagonal rephasing Dph = diag(c1 + i s1, 1, c2 - i s2). -/
def Dph (c1 s1 c2 s2 : RatV3) : GMat 3 :=
  fun i j =>
    if i = j then
      (if i.val = 0 then gPhaseConj c1 s1
       else if i.val = 1 then gOne
       else gPhase c2 s2)
    else gZero

/-- The real symmetric tridiagonal matrix Hreal. -/
def Hreal (d1 d2 d3 h12 h23 : RatV3) : GMat 3 :=
  fun i j =>
    if i.val = 0 then
      (if j.val = 0 then gOfRat d1
       else if j.val = 1 then gOfRat h12
       else gZero)
    else if i.val = 1 then
      (if j.val = 0 then gOfRat h12
       else if j.val = 1 then gOfRat d2
       else if j.val = 2 then gOfRat h23
       else gZero)
    else
      (if j.val = 1 then gOfRat h23
       else if j.val = 2 then gOfRat d3
       else gZero)

/-- **T.LP.7.2**: the tridiagonal rephasing theorem, the no-CP-without-1-3-loop
Jarlskog vanishing, and the exact LP3/QB2/QB7 down-cone share links. -/
def LP7_tridiagonal_rephasing_and_down_cone_lock_stmt : Prop :=
  (∀ d1 d2 d3 h12 h23 c1 s1 c2 s2 : RatV3,
    mEq (mMul (Dph c1 s1 c2 s2) (dagger (Dph c1 s1 c2 s2)))
        (diagG3 (gSqSum c1 s1) gOne (gSqSum c2 s2)) ∧
    (qEq (qSqSum c1 s1) qOne ∧ qEq (qSqSum c2 s2) qOne →
      mEq (mMul (mMul (Dph c1 s1 c2 s2) (Htri d1 d2 d3 h12 h23 c1 s1 c2 s2))
                (dagger (Dph c1 s1 c2 s2)))
          (Hreal d1 d2 d3 h12 h23)) ∧
    qEq (jarlskog (Hreal d1 d2 d3 h12 h23)) qZero) ∧
  (qEq (qMul (qOfInt 5) (LP3.weinSin 5)) QB7.sin2Delta ∧
   qEq (LP3.weinSin 5) (qSub qOne QB7.sin2Delta) ∧
   qEq (qMul (qOfInt 5) (qSub qOne QB7.sin2Delta)) QB7.sin2Delta ∧
   qEq (qMul QB7.sin2Delta (qSub qOne QB7.cosThetaB)) qThird ∧
   qEq (qMul QB7.sin2Delta (qSq QB2.deltaL)) (⟨10, 243, by decide⟩ : RatV3) ∧
   qEq (qMul qThird (qMul (qSq QB2.deltaL) QB2.deltaL)) (⟨8, 2187, by decide⟩ : RatV3))

/-! ## C. the neutrino tripod cut certificates -/

/-- The exact 1/sqrt 6 lower rational bracket 408248290 / 10^9. -/
def invS6Lo : RatV3 := ⟨408248290, 1000000000, by decide⟩

/-- The exact 1/sqrt 6 upper rational bracket 408248291 / 10^9. -/
def invS6Hi : RatV3 := ⟨408248291, 1000000000, by decide⟩

/-- The exact 1/8 neutrino step (the QB2 link). -/
def a3 : RatV3 := QB2.qEighth

/-- a1Lo = pi10Lo/3 - 1/8. -/
def a1Lo : RatV3 := ⟨5533185307, 6000000000, by decide⟩

/-- a1Hi = pi10Hi/3 - 1/8. -/
def a1Hi : RatV3 := ⟨1152746939, 1250000000, by decide⟩

/-- a2Lo = pi10Lo/3 + 1/8. -/
def a2Lo : RatV3 := ⟨7033185307, 6000000000, by decide⟩

/-- a2Hi = pi10Hi/3 + 1/8. -/
def a2Hi : RatV3 := ⟨1465246939, 1250000000, by decide⟩

/-- cosSum 5 at a1Hi (lower cosine). -/
def c5a1Hi : RatV3 := ⟨20415059981143016607289960051001778335213069640966616845154715144139335163942538677864254885387399, 33795833587646484375000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- cosSum 6 at a1Lo (upper cosine). -/
def c6a1Lo : RatV3 := ⟨629853383340773801572749968992644267628986081755495332012633725523694006795874289373640854286631776777318466357148527898082001, 1042682221795737600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- cosSum 5 at a2Hi (lower cosine). -/
def c5a2Hi : RatV3 := ⟨13117086768559938957606148995862003408434005226940063482801454825671397141387458560430320510387399, 33795833587646484375000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- cosSum 6 at a2Lo (upper cosine). -/
def c6a2Lo : RatV3 := ⟨404693484953888430375414414808126925945565245427774980080207732993937447313420813553303530740131680660593377369390501898082001, 1042682221795737600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- cosSum 5 at a3 = 1/8 (lower cosine). -/
def c5a3 : RatV3 := ⟨3865993365755519, 3896394330931200, by decide⟩

/-- cosSum 6 at a3 = 1/8 (upper cosine). -/
def c6a3 : RatV3 := ⟨32659911953902624513, 32916739307706777600, by decide⟩

/-- Tripod root z1 lower box. -/
def z1Lo : RatV3 := ⟨221493084782247407404658031007355732371013918244504667987366274476305993204125710626359145713368223222681533642851472101917999, 2085364443591475200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z1 upper box. -/
def z1Hi : RatV3 := ⟨7179122629011135309213946198998221664786930359033383154845284855860664836057461322135745114612601, 67591667175292968750000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z2 lower box. -/
def z2Lo : RatV3 := ⟨446652983169132778601993585191873074054434754572225019919792267006062552686579186446696469259868319339406622630609498101917999, 2085364443591475200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z2 upper box. -/
def z2Hi : RatV3 := ⟨14477095841594212958897757254137996591565994773059936517198545174328602858612541439569679489612601, 67591667175292968750000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z3 lower box. -/
def z3Lo : RatV3 := ⟨110115406426441125239, 121762322841600000000, by decide⟩

/-- Tripod root z3 upper box. -/
def z3Hi : RatV3 := ⟨4651274772596113647002669, 5143240516829184000000000, by decide⟩

/-- The outer box 1062/10000. -/
def q1062 : RatV3 := ⟨1062, 10000, by decide⟩

/-- The outer box 1063/10000. -/
def q1063 : RatV3 := ⟨1063, 10000, by decide⟩

/-- The outer box 2141/10000. -/
def q2141 : RatV3 := ⟨2141, 10000, by decide⟩

/-- The outer box 2142/10000. -/
def q2142 : RatV3 := ⟨2142, 10000, by decide⟩

/-- The outer box 9043/10000. -/
def q9043 : RatV3 := ⟨9043, 10000, by decide⟩

/-- The outer box 9044/10000. -/
def q9044 : RatV3 := ⟨9044, 10000, by decide⟩

/-- The -1/16 Pauli-twirled outer box t1Lo. -/
def t1Lo : RatV3 := qSub q1062 qSixteenth

/-- The -1/16 Pauli-twirled outer box t1Hi. -/
def t1Hi : RatV3 := qSub q1063 qSixteenth

/-- The -1/16 Pauli-twirled outer box t2Lo. -/
def t2Lo : RatV3 := qSub q2141 qSixteenth

/-- The -1/16 Pauli-twirled outer box t2Hi. -/
def t2Hi : RatV3 := qSub q2142 qSixteenth

/-- The -1/16 Pauli-twirled outer box t3Lo. -/
def t3Lo : RatV3 := qSub q9043 qSixteenth

/-- The -1/16 Pauli-twirled outer box t3Hi. -/
def t3Hi : RatV3 := qSub q9044 qSixteenth

/-- **T.LP.7.3**: the neutrino tripod cut certificates, the 1/sqrt 6 bracket,
the cosSum 5/6 partial sums and the -1/16 Pauli-twirled window. -/
def LP7_neutrino_tripod_cut_certificates_stmt : Prop :=
  qLt (qMul (qOfInt 6) (qMul invS6Lo invS6Lo)) qOne ∧
  qLt qOne (qMul (qOfInt 6) (qMul invS6Hi invS6Hi)) ∧
  qEq a1Lo (qSub (qMul QB14.pi10Lo qThird) QB2.deltaNu) ∧
  qEq a1Hi (qSub (qMul QB14.pi10Hi qThird) QB2.deltaNu) ∧
  qEq a2Lo (qAdd (qMul QB14.pi10Lo qThird) QB2.deltaNu) ∧
  qEq a2Hi (qAdd (qMul QB14.pi10Hi qThird) QB2.deltaNu) ∧
  qEq a3 QB2.deltaNu ∧
  qEq (cosSum 5 a1Hi) c5a1Hi ∧
  qEq (cosSum 6 a1Lo) c6a1Lo ∧
  qEq (cosSum 5 a2Hi) c5a2Hi ∧
  qEq (cosSum 6 a2Lo) c6a2Lo ∧
  qEq (cosSum 5 a3) c5a3 ∧
  qEq (cosSum 6 a3) c6a3 ∧
  qEq z1Lo (qSub invS6Lo (qMul qHalf c6a1Lo)) ∧
  qEq z1Hi (qSub invS6Hi (qMul qHalf c5a1Hi)) ∧
  qEq z2Lo (qSub invS6Lo (qMul qHalf c6a2Lo)) ∧
  qEq z2Hi (qSub invS6Hi (qMul qHalf c5a2Hi)) ∧
  qEq z3Lo (qAdd invS6Lo (qMul qHalf c5a3)) ∧
  qEq z3Hi (qAdd invS6Hi (qMul qHalf c6a3)) ∧
  qLt q1062 z1Lo ∧ qLt z1Lo z1Hi ∧ qLt z1Hi q1063 ∧
  qLt q2141 z2Lo ∧ qLt z2Lo z2Hi ∧ qLt z2Hi q2142 ∧
  qLt q9043 z3Lo ∧ qLt z3Lo z3Hi ∧ qLt z3Hi q9044 ∧
  cLe (ofRat (cosSum 5 a1Hi)) (cosRatCut a1Hi) ∧
  cLe (cosRatCut a1Lo) (ofRat (cosSum 6 a1Lo)) ∧
  cLe (ofRat (cosSum 5 a2Hi)) (cosRatCut a2Hi) ∧
  cLe (cosRatCut a2Lo) (ofRat (cosSum 6 a2Lo)) ∧
  cLe (ofRat (cosSum 5 a3)) (cosRatCut a3) ∧
  cLe (cosRatCut a3) (ofRat (cosSum 6 a3)) ∧
  qEq t1Lo (⟨437, 10000, by decide⟩ : RatV3) ∧
  qEq t1Hi (⟨438, 10000, by decide⟩ : RatV3) ∧
  qEq t2Lo (⟨1516, 10000, by decide⟩ : RatV3) ∧
  qEq t2Hi (⟨1517, 10000, by decide⟩ : RatV3) ∧
  qEq t3Lo (⟨8418, 10000, by decide⟩ : RatV3) ∧
  qEq t3Hi (⟨8419, 10000, by decide⟩ : RatV3) ∧
  qLt (qMul (qOfInt 29) (qSub (qSq t3Hi) (qSq t1Lo)))
      (qMul (qOfInt 1000) (qSub (qSq t2Lo) (qSq t1Hi))) ∧
  qLt (qMul (qOfInt 1000) (qSub (qSq t2Hi) (qSq t1Lo)))
      (qMul (qOfInt 30) (qSub (qSq t3Lo) (qSq t1Hi)))
/-!
## E. the block cards

@block D.LP.7.1 | SU(3) Flavour Geometry and the Jarlskog Identity | Definition | Math
@type op("gPhase"), op("gPhaseConj"), op("gSq"), op("gSqSum") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("gU13Diag") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("diagG3") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(3) ; op("qSq") : bb(Q)[i] -> bb(Q)[i] ; op("qSqSum") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("qU13Diag") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("R12"), op("R23") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(3) ; op("U13") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(3) ; op("VSU3") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(3) ; op("circleCKM") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Prop") ; op("jarlskog") : op("Mat")(3) -> bb(Q) ; op("qJarlskogRHS") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q) ; op("qJarlskogSqRHS") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q) ; op("columnOrth") : op("Mat")(3) -> op("Prop")
@semantics op("gPhase")(c, s) := c - i s ; op("gPhaseConj")(c, s) := c + i s ; op("gSq")(a) := a a ; op("gSqSum")(a, b) := op("gSq")(a) + op("gSq")(b) ; op("gU13Diag")(c_13, s_13, c_d, s_d) := op("gSq")(c_13) + op("gSq")(s_13) op("gSqSum")(c_d, s_d) ; op("qSq")(a) := a^2 ; op("qSqSum")(a, b) := a^2 + b^2 ; op("qU13Diag")(c_13, s_13, c_d, s_d) := c_13^2 + s_13^2 (c_d^2 + s_d^2) ; op("diagG3")(a, b, c)(0, 0) := a ; op("diagG3")(a, b, c)(1, 1) := b ; op("diagG3")(a, b, c)(2, 2) := c ; op("diagG3")(a, b, c)(i, j) := 0 (i != j) ; op("R12")(c_12, s_12)(0, 0) := c_12 ; op("R12")(c_12, s_12)(0, 1) := s_12 ; op("R12")(c_12, s_12)(0, 2) := 0 ; op("R12")(c_12, s_12)(1, 0) := -s_12 ; op("R12")(c_12, s_12)(1, 1) := c_12 ; op("R12")(c_12, s_12)(1, 2) := 0 ; op("R12")(c_12, s_12)(2, 0) := 0 ; op("R12")(c_12, s_12)(2, 1) := 0 ; op("R12")(c_12, s_12)(2, 2) := 1 ; op("R23")(c_23, s_23)(0, 0) := 1 ; op("R23")(c_23, s_23)(0, 1) := 0 ; op("R23")(c_23, s_23)(0, 2) := 0 ; op("R23")(c_23, s_23)(1, 0) := 0 ; op("R23")(c_23, s_23)(1, 1) := c_23 ; op("R23")(c_23, s_23)(1, 2) := s_23 ; op("R23")(c_23, s_23)(2, 0) := 0 ; op("R23")(c_23, s_23)(2, 1) := -s_23 ; op("R23")(c_23, s_23)(2, 2) := c_23 ; op("U13")(c_13, s_13, c_d, s_d)(0, 0) := c_13 ; op("U13")(c_13, s_13, c_d, s_d)(0, 1) := 0 ; op("U13")(c_13, s_13, c_d, s_d)(0, 2) := s_13 (c_d - i s_d) ; op("U13")(c_13, s_13, c_d, s_d)(1, 0) := 0 ; op("U13")(c_13, s_13, c_d, s_d)(1, 1) := 1 ; op("U13")(c_13, s_13, c_d, s_d)(1, 2) := 0 ; op("U13")(c_13, s_13, c_d, s_d)(2, 0) := -s_13 (c_d + i s_d) ; op("U13")(c_13, s_13, c_d, s_d)(2, 1) := 0 ; op("U13")(c_13, s_13, c_d, s_d)(2, 2) := c_13 ; op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d) := op("R23")(c_23, s_23) op("U13")(c_13, s_13, c_d, s_d) op("R12")(c_12, s_12) ; op("circleCKM")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d) <=> (op("qSqSum")(c_12, s_12) = 1 and op("qSqSum")(c_23, s_23) = 1 and op("qSqSum")(c_13, s_13) = 1 and op("qSqSum")(c_d, s_d) = 1) ; op("jarlskog")(V) := Im (V(0, 1) V(1, 2) op("conj")(V(0, 2)) op("conj")(V(1, 1))) ; op("qJarlskogRHS")(c_12, s_12, c_23, s_23, c_13, s_13, s_d) := c_12 s_12 c_23 s_23 c_13^2 s_13 s_d ; op("qJarlskogSqRHS")(s_12, s_23, s_13, s_d) := s_12^2 (1 - s_12^2) s_23^2 (1 - s_23^2) s_13^2 (1 - s_13^2)^2 s_d^2 ; op("columnOrth")(V) <=> V(0, 0) op("conj")(V(0, 2)) + V(1, 0) op("conj")(V(1, 2)) + V(2, 0) op("conj")(V(2, 2)) = 0
@basis D.BT.3.3, D.BT.1.1, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.LP.3.1
@math The exact phase pair is gPhase(c, s) = c - i s and gPhaseConj(c, s) = c + i s. The real squared shares are gSq(a) = a^2 and gSqSum(a, b) = a^2 + b^2, while gU13Diag(c_13, s_13, c_d, s_d) = c_13^2 + s_13^2 (c_d^2 + s_d^2). R12, U13 and R23 are the three exact rotation factors and VSU3 = R23 U13 R12. circleCKM is the four-circle conjunction c_12^2 + s_12^2 = c_23^2 + s_23^2 = c_13^2 + s_13^2 = c_d^2 + s_d^2 = 1. jarlskog(V) = Im(V_(0 1) V_(1 2) conj(V_(0 2)) conj(V_(1 1))), qJarlskogRHS = c_12 s_12 c_23 s_23 c_13^2 s_13 s_d, and qJarlskogSqRHS = s_12^2 (1 - s_12^2) s_23^2 (1 - s_23^2) s_13^2 (1 - s_13^2)^2 s_d^2. columnOrth(V) is V_(0 0) conj(V_(0 2)) + V_(1 0) conj(V_(1 2)) + V_(2 0) conj(V_(2 2)) = 0.
@phys The geometry is the exact rational SU(3) flavour carrier. Off the circle the factor products remain diagonal with the squared shares; on the circle every factor is unitary, VSU3 is unitary, columnOrth(VSU3) holds, and the squared Jarlskog share is qJarlskogSqRHS. The Jarlskog identity jarlskog(VSU3) = qJarlskogRHS holds without any circle assumption.
@decl Qubiticks.LP7.gPhase
@decl Qubiticks.LP7.gPhaseConj
@decl Qubiticks.LP7.gSq
@decl Qubiticks.LP7.gSqSum
@decl Qubiticks.LP7.gU13Diag
@decl Qubiticks.LP7.diagG3
@decl Qubiticks.LP7.qSq
@decl Qubiticks.LP7.qSqSum
@decl Qubiticks.LP7.qU13Diag
@decl Qubiticks.LP7.R12
@decl Qubiticks.LP7.U13
@decl Qubiticks.LP7.R23
@decl Qubiticks.LP7.VSU3
@decl Qubiticks.LP7.circleCKM
@decl Qubiticks.LP7.jarlskog
@decl Qubiticks.LP7.qJarlskogRHS
@decl Qubiticks.LP7.qJarlskogSqRHS
@decl Qubiticks.LP7.columnOrth

@block D.LP.7.2 | Tridiagonal Rephasing and Down-Cone Lock | Definition | Math
@type op("Htri") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(3) ; op("Dph") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(3) ; op("Hreal") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(3)
@semantics op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(0, 0) := d_1 ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(0, 1) := h_12 op("gPhase")(c_1, s_1) ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(0, 2) := 0 ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(1, 0) := h_12 op("gPhaseConj")(c_1, s_1) ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(1, 1) := d_2 ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(1, 2) := h_23 op("gPhase")(c_2, s_2) ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(2, 0) := 0 ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(2, 1) := h_23 op("gPhaseConj")(c_2, s_2) ; op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2)(2, 2) := d_3 ; op("Dph")(c_1, s_1, c_2, s_2) := op("diagG3")(op("gPhaseConj")(c_1, s_1), 1, op("gPhase")(c_2, s_2)) ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(0, 0) := d_1 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(0, 1) := h_12 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(0, 2) := 0 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(1, 0) := h_12 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(1, 1) := d_2 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(1, 2) := h_23 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(2, 0) := 0 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(2, 1) := h_23 ; op("Hreal")(d_1, d_2, d_3, h_12, h_23)(2, 2) := d_3
@basis D.BT.3.3, D.BT.1.1, D.LP.7.1
@math Htri is the tridiagonal matrix with diagonal d_1, d_2, d_3, phases h_12 (c_1 - i s_1), h_12 (c_1 + i s_1), h_23 (c_2 - i s_2), h_23 (c_2 + i s_2) and zero (0, 2), (2, 0) entries. Dph = diag(c_1 + i s_1, 1, c_2 - i s_2) and Hreal is the real symmetric tridiagonal matrix with diagonal d_1, d_2, d_3 and off-diagonal shares h_12, h_23. Dph Dph^dagger = diag(gSqSum(c_1, s_1), 1, gSqSum(c_2, s_2)). On the circle Dph Htri Dph^dagger = Hreal, and jarlskog(Hreal) = 0. The six down-cone share links are 5 weinSin(5) = sin2Delta, weinSin(5) = 1 - sin2Delta, 5 (1 - sin2Delta) = sin2Delta, sin2Delta (1 - cosThetaB) = qThird, sin2Delta deltaL^2 = 10/243, and qThird deltaL^3 = 8/2187.
@phys The rephasing carrier is the diagonal phase matrix of the two charged currents. Off the circle it carries the two squared shares on the diagonal; on the circle it is unitary and removes both phases from Htri, leaving the real symmetric Hreal. The vanishing of jarlskog(Hreal) is the real-symmetric no-CP statement.
@decl Qubiticks.LP7.Htri
@decl Qubiticks.LP7.Dph
@decl Qubiticks.LP7.Hreal

@block D.LP.7.3 | Neutrino Tripod Cut Certificates | Definition | Math
@type op("invS6Lo"), op("invS6Hi"), op("a3"), op("a1Lo"), op("a1Hi"), op("a2Lo"), op("a2Hi"), op("c5a1Hi"), op("c6a1Lo"), op("c5a2Hi"), op("c6a2Lo"), op("c5a3"), op("c6a3"), op("z1Lo"), op("z1Hi"), op("z2Lo"), op("z2Hi"), op("z3Lo"), op("z3Hi"), op("q1062"), op("q1063"), op("q2141"), op("q2142"), op("q9043"), op("q9044"), op("t1Lo"), op("t1Hi"), op("t2Lo"), op("t2Hi"), op("t3Lo"), op("t3Hi") : bb(Q)
@semantics op("invS6Lo") := 408248290/1000000000 ; op("invS6Hi") := 408248291/1000000000 ; op("a3") := 1/8 ; op("a1Lo") := op("pi10Lo")/3 - 1/8 ; op("a1Hi") := op("pi10Hi")/3 - 1/8 ; op("a2Lo") := op("pi10Lo")/3 + 1/8 ; op("a2Hi") := op("pi10Hi")/3 + 1/8 ; op("c5a1Hi") := op("cosSum")(5, op("a1Hi")) ; op("c6a1Lo") := op("cosSum")(6, op("a1Lo")) ; op("c5a2Hi") := op("cosSum")(5, op("a2Hi")) ; op("c6a2Lo") := op("cosSum")(6, op("a2Lo")) ; op("c5a3") := op("cosSum")(5, op("a3")) ; op("c6a3") := op("cosSum")(6, op("a3")) ; op("z1Lo") := op("invS6Lo") - (1/2) op("c6a1Lo") ; op("z1Hi") := op("invS6Hi") - (1/2) op("c5a1Hi") ; op("z2Lo") := op("invS6Lo") - (1/2) op("c6a2Lo") ; op("z2Hi") := op("invS6Hi") - (1/2) op("c5a2Hi") ; op("z3Lo") := op("invS6Lo") + (1/2) op("c5a3") ; op("z3Hi") := op("invS6Hi") + (1/2) op("c6a3") ; op("q1062") := 1062/10000 ; op("q1063") := 1063/10000 ; op("q2141") := 2141/10000 ; op("q2142") := 2142/10000 ; op("q9043") := 9043/10000 ; op("q9044") := 9044/10000 ; op("t1Lo") := op("q1062") - 1/16 ; op("t1Hi") := op("q1063") - 1/16 ; op("t2Lo") := op("q2141") - 1/16 ; op("t2Hi") := op("q2142") - 1/16 ; op("t3Lo") := op("q9043") - 1/16 ; op("t3Hi") := op("q9044") - 1/16
@basis D.BT.3.2, D.BT.3.3, D.QB.14.1, D.QB.14.3, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.BT.1.1
@math The exact 1/sqrt(6) bracket is invS6Lo = 408248290/1000000000 < 1/sqrt(6) < 408248291/1000000000 = invS6Hi, giving 6 invS6Lo^2 < 1 < 6 invS6Hi^2. The angles are a_1 = pi/3 - 1/8 and a_2 = pi/3 + 1/8, bracketed by pi10Lo/3 - 1/8, pi10Hi/3 - 1/8, pi10Lo/3 + 1/8 and pi10Hi/3 + 1/8, with a_3 = 1/8 = deltaNu. The six cosSum witnesses are c5a1Hi = cosSum 5 a1Hi, c6a1Lo = cosSum 6 a1Lo, c5a2Hi = cosSum 5 a2Hi, c6a2Lo = cosSum 6 a2Lo, c5a3 = cosSum 5 a3 and c6a3 = cosSum 6 a3. The six z definitions locate the three tripod roots in (1062/10000, 1063/10000), (2141/10000, 2142/10000) and (9043/10000, 9044/10000). The six cut-level order clauses lift the rational cosine truncations to the Dedekind cut cosine. The six t-box equalities give t1Lo = 437/10000, t1Hi = 438/10000, t2Lo = 1516/10000, t2Hi = 1517/10000, t3Lo = 8418/10000, t3Hi = 8419/10000, and the two cleared inequalities are 29 (t3Hi^2 - t1Lo^2) < 1000 (t2Lo^2 - t1Hi^2) and 1000 (t2Hi^2 - t1Lo^2) < 30 (t3Lo^2 - t1Hi^2).
@phys The tripod cut certificates are the exact rational witnesses for the neutrino cosines at pi/3 - 1/8, pi/3 + 1/8 and 1/8. The odd and even cosine truncations at 5 and 6 are the low and high cuts, and the six cut-level order clauses lift them to the exact Dedekind cut cosine. The nine z boxes locate the three roots without square roots, and the six t-box equalities and two inequalities are the 1/16 Pauli-twirled outer detection boxes. The LP5 coordinates (1062, 2142, 9043) are the nearest-integer roundings of the certified tripod roots at the 1/10000 scale.
@decl Qubiticks.LP7.invS6Lo
@decl Qubiticks.LP7.invS6Hi
@decl Qubiticks.LP7.a3
@decl Qubiticks.LP7.a1Lo
@decl Qubiticks.LP7.a1Hi
@decl Qubiticks.LP7.a2Lo
@decl Qubiticks.LP7.a2Hi
@decl Qubiticks.LP7.c5a1Hi
@decl Qubiticks.LP7.c6a1Lo
@decl Qubiticks.LP7.c5a2Hi
@decl Qubiticks.LP7.c6a2Lo
@decl Qubiticks.LP7.c5a3
@decl Qubiticks.LP7.c6a3
@decl Qubiticks.LP7.z1Lo
@decl Qubiticks.LP7.z1Hi
@decl Qubiticks.LP7.z2Lo
@decl Qubiticks.LP7.z2Hi
@decl Qubiticks.LP7.z3Lo
@decl Qubiticks.LP7.z3Hi
@decl Qubiticks.LP7.q1062
@decl Qubiticks.LP7.q1063
@decl Qubiticks.LP7.q2141
@decl Qubiticks.LP7.q2142
@decl Qubiticks.LP7.q9043
@decl Qubiticks.LP7.q9044
@decl Qubiticks.LP7.t1Lo
@decl Qubiticks.LP7.t1Hi
@decl Qubiticks.LP7.t2Lo
@decl Qubiticks.LP7.t2Hi
@decl Qubiticks.LP7.t3Lo
@decl Qubiticks.LP7.t3Hi

@block T.LP.7.1 | SU(3) Unitarity and the Jarlskog Identity | Theorem | Math
@stmt forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("dagger")(op("R12")(c_12, s_12)) op("R12")(c_12, s_12) = op("diagG3")(op("gSqSum")(c_12, s_12), op("gSqSum")(c_12, s_12), op("gOne")) ; forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("dagger")(op("R23")(c_23, s_23)) op("R23")(c_23, s_23) = op("diagG3")(op("gOne"), op("gSqSum")(c_23, s_23), op("gSqSum")(c_23, s_23)) ; forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("dagger")(op("U13")(c_13, s_13, c_d, s_d)) op("U13")(c_13, s_13, c_d, s_d) = op("diagG3")(op("gU13Diag")(c_13, s_13, c_d, s_d), op("gOne"), op("gU13Diag")(c_13, s_13, c_d, s_d)) ; forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("circleCKM")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d) ==> (op("dagger")(op("R12")(c_12, s_12)) op("R12")(c_12, s_12) = op("mOne")(3) and op("dagger")(op("R23")(c_23, s_23)) op("R23")(c_23, s_23) = op("mOne")(3) and op("dagger")(op("U13")(c_13, s_13, c_d, s_d)) op("U13")(c_13, s_13, c_d, s_d) = op("mOne")(3) and op("dagger")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d) = op("mOne")(3) and op("columnOrth")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) and op("jarlskog")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) op("jarlskog")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) = op("qJarlskogSqRHS")(s_12, s_23, s_13, s_d)) ; forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("jarlskog")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) = op("qJarlskogRHS")(c_12, s_12, c_23, s_23, c_13, s_13, s_d)
@basis D.LP.7.1, D.LP.7.2, D.LP.7.3, T.BT.3.2, D.BT.3.3, D.BT.1.1, D.LP.3.1, T.LP.3.2
@math The theorem has five clauses. Off the circle R12^dagger R12 and R23^dagger R23 are diagonal with squared shares and U13^dagger U13 is diagonal with gU13Diag on the two outer entries. On the circle all three factors are unitary, VSU3 is unitary, the third column is orthogonal to the first, and the squared Jarlskog share equals qJarlskogSqRHS. Unconditionally jarlskog(VSU3) = qJarlskogRHS.
@phys The three rotation factors are the exact rational unitary pieces of the CKM carrier. On the circle the full carrier VSU3 is unitary; the down-cone orthogonality columnOrth(VSU3) is the third-column orthogonality, and the Jarlskog invariant is the exact product of the three squared sines and the squared phase sine.
@proof forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("dagger")(op("R12")(c_12, s_12)) op("R12")(c_12, s_12) = op("diagG3")(op("gSqSum")(c_12, s_12), op("gSqSum")(c_12, s_12), op("gOne")) | [D.LP.7.1, D.LP.7.2, D.LP.7.3, D.BT.3.3, T.BT.3.2]
@proof forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("dagger")(op("R23")(c_23, s_23)) op("R23")(c_23, s_23) = op("diagG3")(op("gOne"), op("gSqSum")(c_23, s_23), op("gSqSum")(c_23, s_23)) | [D.LP.7.1, D.LP.7.2, D.LP.7.3, D.BT.3.3, T.BT.3.2]
@proof forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("dagger")(op("U13")(c_13, s_13, c_d, s_d)) op("U13")(c_13, s_13, c_d, s_d) = op("diagG3")(op("gU13Diag")(c_13, s_13, c_d, s_d), op("gOne"), op("gU13Diag")(c_13, s_13, c_d, s_d)) | [D.LP.7.1, D.LP.7.2, D.LP.7.3, D.BT.3.3, T.BT.3.2]
@proof forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("circleCKM")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d) ==> (op("dagger")(op("R12")(c_12, s_12)) op("R12")(c_12, s_12) = op("mOne")(3) and op("dagger")(op("R23")(c_23, s_23)) op("R23")(c_23, s_23) = op("mOne")(3) and op("dagger")(op("U13")(c_13, s_13, c_d, s_d)) op("U13")(c_13, s_13, c_d, s_d) = op("mOne")(3) and op("dagger")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d) = op("mOne")(3) and op("columnOrth")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) and op("jarlskog")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) op("jarlskog")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) = op("qJarlskogSqRHS")(s_12, s_23, s_13, s_d)) | [D.LP.7.1, D.LP.7.2, D.LP.7.3, T.BT.3.2, D.BT.1.1, D.LP.3.1, T.LP.3.2]
@proof forall c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d : bb(Q)[i] ; op("jarlskog")(op("VSU3")(c_12, s_12, c_23, s_23, c_13, s_13, c_d, s_d)) = op("qJarlskogRHS")(c_12, s_12, c_23, s_23, c_13, s_13, s_d) | [D.LP.7.1, D.LP.7.3, D.LP.3.1, T.LP.3.2, D.BT.3.3]
@decl Qubiticks.LP7.LP7_su3_unitarity_and_jarlskog

@block T.LP.7.2 | Tridiagonal Rephasing and Down-Cone Lock | Theorem | Math
@stmt forall d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2 : bb(Q)[i] ; op("Dph")(c_1, s_1, c_2, s_2) op("dagger")(op("Dph")(c_1, s_1, c_2, s_2)) = op("diagG3")(op("gSqSum")(c_1, s_1), op("gOne"), op("gSqSum")(c_2, s_2)) ; forall d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2 : bb(Q)[i] ; (op("qSqSum")(c_1, s_1) = 1 and op("qSqSum")(c_2, s_2) = 1) ==> op("Dph")(c_1, s_1, c_2, s_2) op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2) op("dagger")(op("Dph")(c_1, s_1, c_2, s_2)) = op("Hreal")(d_1, d_2, d_3, h_12, h_23) ; forall d_1, d_2, d_3, h_12, h_23 : bb(Q)[i] ; op("jarlskog")(op("Hreal")(d_1, d_2, d_3, h_12, h_23)) = 0 ; 5 op("weinSin")(5) = op("sin2Delta") ; op("weinSin")(5) = 1 - op("sin2Delta") ; 5 (1 - op("sin2Delta")) = op("sin2Delta") ; op("sin2Delta") (1 - op("cosThetaB")) = op("qThird") ; op("sin2Delta") op("qSq")(op("deltaL")) = 10/243 ; op("qThird") op("qSq")(op("deltaL")) op("deltaL") = 8/2187
@basis D.LP.7.2, D.LP.7.1, D.LP.3.1, T.LP.3.2, D.QB.2.4, D.QB.7.1, D.QB.7.2
@math For every complex tridiagonal Htri and diagonal phase carrier Dph, Dph Dph^dagger = diag(gSqSum(c_1, s_1), 1, gSqSum(c_2, s_2)). On the circle c_1^2 + s_1^2 = c_2^2 + s_2^2 = 1, the conjugated product Dph Htri Dph^dagger is exactly the real symmetric Hreal. The Jarlskog invariant of Hreal vanishes. The six down-cone share links are 5 weinSin(5) = sin2Delta, weinSin(5) = 1 - sin2Delta, 5 (1 - sin2Delta) = sin2Delta, sin2Delta (1 - cosThetaB) = qThird, sin2Delta deltaL^2 = 10/243, and qThird deltaL^3 = 8/2187.
@phys The rephasing carrier is the diagonal phase matrix whose entries are the two charged-current phases. Off the circle it carries the two squared shares on the diagonal; on the circle it is unitary and removes both phases from Htri, leaving the real symmetric Hreal. The vanishing of jarlskog(Hreal) is the real-symmetric no-CP statement.
@proof forall d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2 : bb(Q)[i] ; op("Dph")(c_1, s_1, c_2, s_2) op("dagger")(op("Dph")(c_1, s_1, c_2, s_2)) = op("diagG3")(op("gSqSum")(c_1, s_1), op("gOne"), op("gSqSum")(c_2, s_2)) | [D.LP.7.2, D.BT.3.3, D.BT.1.1]
@proof forall d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2 : bb(Q)[i] ; (op("qSqSum")(c_1, s_1) = op("qOne") and op("qSqSum")(c_2, s_2) = op("qOne")) ==> op("Dph")(c_1, s_1, c_2, s_2) op("Htri")(d_1, d_2, d_3, h_12, h_23, c_1, s_1, c_2, s_2) op("dagger")(op("Dph")(c_1, s_1, c_2, s_2)) = op("Hreal")(d_1, d_2, d_3, h_12, h_23) | [D.LP.7.2, D.BT.3.3, D.BT.1.1]
@proof forall d_1, d_2, d_3, h_12, h_23 : bb(Q)[i] ; op("jarlskog")(op("Hreal")(d_1, d_2, d_3, h_12, h_23)) = op("qZero") | [D.LP.7.2, D.BT.3.3, D.BT.1.1]
@proof 5 op("weinSin")(5) = op("sin2Delta") ; op("weinSin")(5) = op("qOne") - op("sin2Delta") ; 5 op("qOne") - op("sin2Delta") = op("sin2Delta") ; op("sin2Delta") op("qOne") - op("cosThetaB") = op("qThird") ; op("sin2Delta") op("qSq")(op("deltaL")) = 10/243 ; op("qThird") op("qSq")(op("deltaL")) op("deltaL") = 8/2187 | [D.LP.7.2, D.LP.3.1, T.LP.3.2, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.BT.1.1]
@decl Qubiticks.LP7.LP7_tridiagonal_rephasing_and_down_cone_lock

@block T.LP.7.3 | Neutrino Tripod Cut Certificates | Theorem | Math
@stmt 6 op("invS6Lo") op("invS6Lo") < 1 ; 1 < 6 op("invS6Hi") op("invS6Hi") ; op("a1Lo") = op("pi10Lo") op("qThird") - op("deltaNu") ; op("a1Hi") = op("pi10Hi") op("qThird") - op("deltaNu") ; op("a2Lo") = op("pi10Lo") op("qThird") + op("deltaNu") ; op("a2Hi") = op("pi10Hi") op("qThird") + op("deltaNu") ; op("a3") = op("deltaNu") ; op("cosSum")(5, op("a1Hi")) = op("c5a1Hi") ; op("cosSum")(6, op("a1Lo")) = op("c6a1Lo") ; op("cosSum")(5, op("a2Hi")) = op("c5a2Hi") ; op("cosSum")(6, op("a2Lo")) = op("c6a2Lo") ; op("cosSum")(5, op("a3")) = op("c5a3") ; op("cosSum")(6, op("a3")) = op("c6a3") ; op("z1Lo") = op("invS6Lo") - (1/2) op("c6a1Lo") ; op("z1Hi") = op("invS6Hi") - (1/2) op("c5a1Hi") ; op("z2Lo") = op("invS6Lo") - (1/2) op("c6a2Lo") ; op("z2Hi") = op("invS6Hi") - (1/2) op("c5a2Hi") ; op("z3Lo") = op("invS6Lo") + (1/2) op("c5a3") ; op("z3Hi") = op("invS6Hi") + (1/2) op("c6a3") ; op("q1062") < op("z1Lo") ; op("z1Lo") < op("z1Hi") ; op("z1Hi") < op("q1063") ; op("q2141") < op("z2Lo") ; op("z2Lo") < op("z2Hi") ; op("z2Hi") < op("q2142") ; op("q9043") < op("z3Lo") ; op("z3Lo") < op("z3Hi") ; op("z3Hi") < op("q9044") ; op("cosSum")(5, op("a1Hi")) <= op("cos")(op("a1Hi")) ; op("cos")(op("a1Lo")) <= op("cosSum")(6, op("a1Lo")) ; op("cosSum")(5, op("a2Hi")) <= op("cos")(op("a2Hi")) ; op("cos")(op("a2Lo")) <= op("cosSum")(6, op("a2Lo")) ; op("cosSum")(5, op("a3")) <= op("cos")(op("a3")) ; op("cos")(op("a3")) <= op("cosSum")(6, op("a3")) ; op("t1Lo") = 437/10000 ; op("t1Hi") = 438/10000 ; op("t2Lo") = 1516/10000 ; op("t2Hi") = 1517/10000 ; op("t3Lo") = 8418/10000 ; op("t3Hi") = 8419/10000 ; 29 op("qSq")(op("t3Hi")) - op("qSq")(op("t1Lo")) < 1000 op("qSq")(op("t2Lo")) - op("qSq")(op("t1Hi")) ; 1000 op("qSq")(op("t2Hi")) - op("qSq")(op("t1Lo")) < 30 op("qSq")(op("t3Lo")) - op("qSq")(op("t1Hi"))
@basis D.LP.7.3, T.BT.3.2, D.QB.14.1, D.QB.14.3, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.BT.3.3, D.BT.1.1
@math The 1/sqrt(6) bracket gives 6 invS6Lo^2 < 1 < 6 invS6Hi^2. The angles are bracketed by pi10Lo/3 - 1/8, pi10Hi/3 - 1/8, pi10Lo/3 + 1/8 and pi10Hi/3 + 1/8, with a_3 = 1/8 = deltaNu. The six cosSum witnesses are the gcd-reduced partial sums. The six z definitions and the nine box inequalities locate the three tripod roots in (1062/10000, 1063/10000), (2141/10000, 2142/10000) and (9043/10000, 9044/10000). The six cut-level order clauses lift the rational cosine truncations to the Dedekind cut cosine. The six t-box equalities give t1Lo = 437/10000, t1Hi = 438/10000, t2Lo = 1516/10000, t2Hi = 1517/10000, t3Lo = 8418/10000, t3Hi = 8419/10000, and the two cleared inequalities are 29 (t3Hi^2 - t1Lo^2) < 1000 (t2Lo^2 - t1Hi^2) and 1000 (t2Hi^2 - t1Lo^2) < 30 (t3Lo^2 - t1Hi^2).
@phys The tripod cut certificates are the exact rational witnesses for the neutrino cosines at pi/3 - 1/8, pi/3 + 1/8 and 1/8. The odd and even cosine truncations at 5 and 6 are the low and high cuts, and the six cut-level order clauses lift them to the exact Dedekind cut cosine. The nine z boxes locate the three roots without square roots, and the six t-box equalities and two inequalities are the 1/16 Pauli-twirled outer detection boxes. The LP5 coordinates (1062, 2142, 9043) are the nearest-integer roundings of the certified tripod roots at the 1/10000 scale.
@proof 6 op("invS6Lo") op("invS6Lo") < op("qOne") ; op("qOne") < 6 op("invS6Hi") op("invS6Hi") ; op("a1Lo") = op("pi10Lo") op("qThird") - op("deltaNu") ; op("a1Hi") = op("pi10Hi") op("qThird") - op("deltaNu") ; op("a2Lo") = op("pi10Lo") op("qThird") + op("deltaNu") ; op("a2Hi") = op("pi10Hi") op("qThird") + op("deltaNu") ; op("a3") = op("deltaNu") ; op("cosSum")(5, op("a1Hi")) = op("c5a1Hi") ; op("cosSum")(6, op("a1Lo")) = op("c6a1Lo") ; op("cosSum")(5, op("a2Hi")) = op("c5a2Hi") ; op("cosSum")(6, op("a2Lo")) = op("c6a2Lo") ; op("cosSum")(5, op("a3")) = op("c5a3") ; op("cosSum")(6, op("a3")) = op("c6a3") ; op("z1Lo") = op("invS6Lo") - op("qHalf") op("c6a1Lo") ; op("z1Hi") = op("invS6Hi") - op("qHalf") op("c5a1Hi") ; op("z2Lo") = op("invS6Lo") - op("qHalf") op("c6a2Lo") ; op("z2Hi") = op("invS6Hi") - op("qHalf") op("c5a2Hi") ; op("z3Lo") = op("invS6Lo") + op("qHalf") op("c5a3") ; op("z3Hi") = op("invS6Hi") + op("qHalf") op("c6a3") | [D.LP.7.3, D.QB.14.1, D.QB.14.3, D.QB.2.4, D.BT.3.3, D.BT.1.1]
@proof op("q1062") < op("z1Lo") ; op("z1Lo") < op("z1Hi") ; op("z1Hi") < op("q1063") ; op("q2141") < op("z2Lo") ; op("z2Lo") < op("z2Hi") ; op("z2Hi") < op("q2142") ; op("q9043") < op("z3Lo") ; op("z3Lo") < op("z3Hi") ; op("z3Hi") < op("q9044") | [D.LP.7.3, D.BT.3.3, D.BT.1.1]
@proof op("cLe")(op("ofRat")(op("cosSum")(5, op("a1Hi"))), op("cosRatCut")(op("a1Hi"))) ; op("cLe")(op("cosRatCut")(op("a1Lo")), op("ofRat")(op("cosSum")(6, op("a1Lo")))) ; op("cLe")(op("ofRat")(op("cosSum")(5, op("a2Hi"))), op("cosRatCut")(op("a2Hi"))) ; op("cLe")(op("cosRatCut")(op("a2Lo")), op("ofRat")(op("cosSum")(6, op("a2Lo")))) ; op("cLe")(op("ofRat")(op("cosSum")(5, op("a3"))), op("cosRatCut")(op("a3"))) ; op("cLe")(op("cosRatCut")(op("a3")), op("ofRat")(op("cosSum")(6, op("a3")))) | [D.LP.7.3, T.BT.3.2, D.BT.1.1]
@proof op("t1Lo") = 437/10000 ; op("t1Hi") = 438/10000 ; op("t2Lo") = 1516/10000 ; op("t2Hi") = 1517/10000 ; op("t3Lo") = 8418/10000 ; op("t3Hi") = 8419/10000 | [D.LP.7.3, D.BT.3.3, D.BT.1.1]
@proof 29 op("qSq")(op("t3Hi")) - op("qSq")(op("t1Lo")) < 1000 op("qSq")(op("t2Lo")) - op("qSq")(op("t1Hi")) ; 1000 op("qSq")(op("t2Hi")) - op("qSq")(op("t1Lo")) < 30 op("qSq")(op("t3Lo")) - op("qSq")(op("t1Hi")) | [D.LP.7.3, D.BT.1.1]
@decl Qubiticks.LP7.LP7_neutrino_tripod_cut_certificates

-/

end LP7

end Qubiticks
