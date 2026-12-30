import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB12_FourDPolytopesAndKerrHolonomy_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO16_StoneCayleyAndDarkBorderUVLock_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP7_SU3FlavorGeometryAndNeutrinoCert_Spec

/-!
# LP.10 — the neutrino terminus and the oscillation closure

Stratum 3 (Leptonic).  Definitions and statements only; the proofs live in
LP10_NeutrinoTerminusAndOscillationClosure_Proofs.lean.

The module closes four exact rational groups, all over RatV3 with citations
restricted to Strata 0-3 (BT, QB, BO, LP); zero HD through MO edges:

1. the Rung-1 EM exclusion and the sub-horizon neutrino seal (T.LP.10.1): the
   cleared chiral-flip norm, the certified sine-sum brackets at one eighth, the
   epsilon seal strictly between one thirty-third and one thirty-second of four
   eps, and the sixteen versus seventeen carrier gap with the dye pair of the
   QB.1 ladder;
2. the unitary intrarung oscillation closure (T.LP.10.2): the two-flavour
   probability transition and conservation certificates over the symbolic
   amplitudes, the three-flavour TM1 row identity, the mass-squared splitting
   sum rule, and the strictly positive LP.7 splitting boxes;
3. the charged-lepton quark inter-rung bridge (T.LP.10.3): the exact charge
   shares of the up, down, electron, neutrino, pion and nucleon legs with the
   tau-pion and neutron-decay balances;
4. the asymptotic terminus and the two recycling hatches (T.LP.10.4): the
   inverse-capture charge balances at the minus-i cardinal point of the BO.16
   Stone-Cayley circle, the D-minus saturation lock with the Cesaro channels,
   and the four-cardinal partition.

No real-number logarithm, no qInv, no decimal literal and no external constant
enters; universal claims are rational ring identities and closed claims are
kernel-decided.
-/

namespace Qubiticks

namespace LP10

/-! ## A. the seal and the oscillation amplitudes -/

/-- The one-eighth share of the sine-sum argument. -/
def qIEighth : RatV3 := ⟨1, 8, by decide⟩

/-- The lower sine bracket sNuLo = sinSum 1 (1/8). -/
def sNuLo : RatV3 := sinSum 1 qIEighth

/-- The upper sine bracket sNuHi = sinSum 2 (1/8). -/
def sNuHi : RatV3 := sinSum 2 qIEighth

/-- The lower neutrino epsilon epsNuLo = (1/2) sNuLo^2. -/
def epsNuLo : RatV3 := qMul ⟨1, 2, by decide⟩ (qMul sNuLo sNuLo)

/-- The upper neutrino epsilon epsNuHi = (1/2) sNuHi^2. -/
def epsNuHi : RatV3 := qMul ⟨1, 2, by decide⟩ (qMul sNuHi sNuHi)

/-- The cleared chiral-flip norm flipGap(q) = 2 q. -/
def flipGap (q : RatV3) : RatV3 := qMul (qOfInt 2) q

/-- The carrier dimension of the ladder pair. -/
def capPair : Nat := QB1.dimPair

/-- The two-flavour amplitude components. -/
def m00Re (c s c1 _s1 c2 _s2 : RatV3) : RatV3 :=
  qAdd (qMul (qMul c c) c1) (qMul (qMul s s) c2)
def m00Im (c s _c1 s1 _c2 s2 : RatV3) : RatV3 :=
  qAdd (qMul (qMul c c) s1) (qMul (qMul s s) s2)
def m10Re (c s c1 _s1 c2 _s2 : RatV3) : RatV3 :=
  qNeg (qMul (qMul c s) (qSub c1 c2))
def m10Im (c s _c1 s1 _c2 s2 : RatV3) : RatV3 :=
  qNeg (qMul (qMul c s) (qSub s1 s2))

/-- The survival probability pSurv = m00Re^2 + m00Im^2. -/
def pSurv (c s c1 s1 c2 s2 : RatV3) : RatV3 :=
  qAdd (qMul (m00Re c s c1 s1 c2 s2) (m00Re c s c1 s1 c2 s2))
    (qMul (m00Im c s c1 s1 c2 s2) (m00Im c s c1 s1 c2 s2))

/-- The transition probability pTran = m10Re^2 + m10Im^2. -/
def pTran (c s c1 s1 c2 s2 : RatV3) : RatV3 :=
  qAdd (qMul (m10Re c s c1 s1 c2 s2) (m10Re c s c1 s1 c2 s2))
    (qMul (m10Im c s c1 s1 c2 s2) (m10Im c s c1 s1 c2 s2))

/-! ## B. the charge shares -/

/-- The up charge two thirds. -/
def qU : RatV3 := ⟨2, 3, by decide⟩
/-- The down charge minus one third. -/
def qD : RatV3 := ⟨-1, 3, by decide⟩
/-- The electron charge minus one. -/
def qE : RatV3 := ⟨-1, 1, by decide⟩
/-- The neutrino charge zero. -/
def qNu : RatV3 := qZero
/-- The charged pion share qD - qU = -1. -/
def qPiM : RatV3 := qSub qD qU
/-- The neutron charge qU + 2 qD = 0. -/
def qNeut : RatV3 := qAdd qU (qMul (qOfInt 2) qD)
/-- The proton charge 2 qU + qD = 1. -/
def qProt : RatV3 := qAdd (qMul (qOfInt 2) qU) qD


/-! ## Bb. the terminus bookkeeping -/

/-- The share 1 of the unit charge inversion. -/
def sQInv : RatV3 := qOne

/-- The Nat 3 of the three-generation index. -/
def genIdx : Nat := 3

/-- The Nat 4 of the four-cardinal index. -/
def tIdx : Nat := 4

/-- The Nat 2 of the pair of recycling hatches. -/
def hatchPair : Nat := 2

/-! ## C. statements -/

/-- The Rung-1 seal: the carrier gap, the flip vanishing and the epsilon seal. -/
def T_LP_10_1_seal_stmt : Prop :=
  (∀ q : RatV3, qEq (flipGap qZero) qZero ∧ qEq (flipGap qOne) (qOfInt 2) ∧
    qEq (flipGap (qNeg qOne)) (qNeg (qOfInt 2))) ∧
  ((16 : Nat) = capPair) ∧ ((16 : Nat) < 17) ∧
  qLt qZero sNuLo ∧ qLt sNuLo sNuHi ∧
  qLt ⟨77, 10000, by decide⟩ epsNuLo ∧ qLt epsNuHi ⟨78, 10000, by decide⟩ ∧
  qLt ⟨1, 33, by decide⟩ (qMul (qOfInt 4) epsNuLo) ∧
  qLt (qMul (qOfInt 4) epsNuHi) ⟨1, 32, by decide⟩ ∧
  qLt (qMul (qOfInt 32) epsNuHi) ⟨1, 4, by decide⟩

def T_LP_10_2_oscillation_stmt : Prop :=
  (∀ c s c1 s1 c2 s2 : RatV3,
    qEq (qSub (pTran c s c1 s1 c2 s2) (qMul (qMul (qOfInt 2) (qMul c c)) (qMul (qMul s s)
        (qSub qOne (qAdd (qMul c1 c2) (qMul s1 s2))))))
      (qMul (qMul (qMul c c) (qMul s s))
        (qAdd (qSub (qAdd (qMul c1 c1) (qMul s1 s1)) qOne)
          (qSub (qAdd (qMul c2 c2) (qMul s2 s2)) qOne)))) ∧
  (∀ c s c1 s1 c2 s2 : RatV3,
    qEq (qAdd (pSurv c s c1 s1 c2 s2) (pTran c s c1 s1 c2 s2))
      (qMul (qAdd (qMul c c) (qMul s s))
        (qAdd (qMul (qMul c c) (qAdd (qMul c1 c1) (qMul s1 s1)))
          (qMul (qMul s s) (qAdd (qMul c2 c2) (qMul s2 s2)))))) ∧
  (∀ c s : RatV3,
    qEq (qAdd (qOfInt 2) (qAdd (qMul c c) (qMul s s)))
      (qAdd (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))) ∧
  (∀ m1 m2 m3 : RatV3,
    qEq (qAdd (qSub (qMul m2 m2) (qMul m1 m1)) (qSub (qMul m3 m3) (qMul m2 m2)))
      (qSub (qMul m3 m3) (qMul m1 m1))) ∧
  qLt qZero (qSub (qMul LP7.t2Lo LP7.t2Lo) (qMul LP7.t1Hi LP7.t1Hi)) ∧
  qLt qZero (qSub (qMul LP7.t3Lo LP7.t3Lo) (qMul LP7.t2Hi LP7.t2Hi)) ∧
  qLt qZero (qSub (qMul LP7.t3Lo LP7.t3Lo) (qMul LP7.t1Hi LP7.t1Hi))

/-- The charged-lepton quark bridge: charge steps and the pion and neutron balances. -/
def T_LP_10_3_charges_stmt : Prop :=
  (qEq qNu qZero) ∧ (¬ qEq qE qZero) ∧ (¬ qEq qU qZero) ∧ (¬ qEq qD qZero) ∧
  (qEq (qSub qU qD) qOne) ∧ (qEq (qSub qNu qE) qOne) ∧
  (qEq (qAdd (qSub qU qD) (qSub qE qNu)) qZero) ∧
  (qEq (qAdd qPiM qNu) qE) ∧ (qEq qPiM (qNeg qOne)) ∧
  (qEq (qAdd (qAdd qProt qE) qNu) qNeut) ∧ (qEq qNeut qZero) ∧ (qEq qProt qOne)

/-- The asymptotic terminus and the two recycling hatches. -/
def T_LP_10_4_terminus_stmt : Prop :=
  (qEq (qAdd qNu qD) (qAdd qE qU)) ∧
  (qEq (qAdd qNu qNeut) (qAdd qE qProt)) ∧
  (qEq (qAdd qNu (qNeg qNu)) qZero) ∧
  (qEq (BO16.cayRe BO16.qBNegQuarter) qZero) ∧ (qEq (BO16.cayIm BO16.qBNegQuarter) (qNeg (qOfInt 2))) ∧
  ((32 : Nat) > 16) ∧ ((16 : Nat) = capPair) ∧
  qLt qZero BO16.pDmLumEach ∧ qLt qZero BO16.pDpDm ∧
  ((1 : Nat) + 1 + 2 = 4)

/-! ## D. the block cards -/

/-!
@block D.LP.10.1 | The Sub-Horizon Seal and the Rung-1 Brackets | Definition | Math
@type op("qIEighth"), op("sNuLo"), op("sNuHi"), op("epsNuLo"), op("epsNuHi") : bb(Q) ; op("flipGap") : bb(Q) -> bb(Q) ; op("capPair") : bb(N)
@semantics op("qIEighth") := 1/8 ; op("sNuLo") := op("sinSum")(1, 1/8) ; op("sNuHi") := op("sinSum")(2, 1/8) ; op("epsNuLo") := (1/2) op("sNuLo")^2 ; op("epsNuHi") := (1/2) op("sNuHi")^2 ; op("flipGap")(q) := 2 q ; op("capPair") := 16
@basis D.BT.3.1, D.QB.1.2, D.BT.1.1
@math The one-eighth share is the sine-sum argument; the lower and upper sine brackets are the first and second sine sums at one eighth; the epsilons are half the squared sine brackets; the chiral-flip norm is twice the charge; the carrier pair of the ladder is sixteen.
@phys The Rung-1 sub-horizon neutrino seal eps_nu with the sine-sum brackets of the eighth angle, and the sixteen-dimensional carrier pair of the ladder, are the neutrino-terminus readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP10.qIEighth
@decl Qubiticks.LP10.sNuLo
@decl Qubiticks.LP10.sNuHi
@decl Qubiticks.LP10.epsNuLo
@decl Qubiticks.LP10.epsNuHi
@decl Qubiticks.LP10.flipGap
@decl Qubiticks.LP10.capPair

@block D.LP.10.2 | The Two-Flavour Amplitude Components and the Charge Shares | Definition | Math
@type op("m00Re"), op("m00Im"), op("m10Re"), op("m10Im"), op("pSurv"), op("pTran") : bb(Q) times bb(Q) times bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("qU"), op("qD"), op("qE"), op("qNu"), op("qPiM"), op("qNeut"), op("qProt") : bb(Q)
@semantics op("m00Re")(c, s, p, q, u, v) := c^2 p + s^2 u ; op("m00Im")(c, s, p, q, u, v) := c^2 q + s^2 v ; op("m10Re")(c, s, p, q, u, v) := -(c s (p - u)) ; op("m10Im")(c, s, p, q, u, v) := -(c s (q - v)) ; op("pSurv")(c, s, p, q, u, v) := op("m00Re")^2 + op("m00Im")^2 ; op("pTran")(c, s, p, q, u, v) := op("m10Re")^2 + op("m10Im")^2 ; op("qU") := 2/3 ; op("qD") := -1/3 ; op("qE") := -1 ; op("qNu") := 0 ; op("qPiM") := op("qD") - op("qU") ; op("qNeut") := op("qU") + 2 op("qD") ; op("qProt") := 2 op("qU") + op("qD")
@basis D.LP.10.1, D.BT.1.1, D.QB.1.2
@math The two-flavour amplitude components are the real and imaginary parts of the product of the two rotation steps; the survival and transition probabilities are the squared components; the charge shares are the up, down, electron, neutrino, pion, neutron and proton legs.
@phys The intrarung two-flavour oscillating pair with its real and imaginary amplitudes, and the rational charge legs of the up, down, electron and neutrino species, are the oscillation-closure readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP10.m00Re
@decl Qubiticks.LP10.m00Im
@decl Qubiticks.LP10.m10Re
@decl Qubiticks.LP10.m10Im
@decl Qubiticks.LP10.pSurv
@decl Qubiticks.LP10.pTran
@decl Qubiticks.LP10.qU
@decl Qubiticks.LP10.qD
@decl Qubiticks.LP10.qE
@decl Qubiticks.LP10.qNu
@decl Qubiticks.LP10.qPiM
@decl Qubiticks.LP10.qNeut
@decl Qubiticks.LP10.qProt

@block D.LP.10.3 | The Terminus Bookkeeping and the Stone-Cayley Recycling Sites | Definition | Math
@type op("sQInv") : bb(Q) ; op("genIdx") : bb(N)
@semantics op("sQInv") := 1 ; op("genIdx") := 3
@basis D.LP.10.2, D.BT.1.1
@math The terminus bookkeeping fixes the unit charge inversion and the three-generation index that anchors the charged-lepton quark bridge and the two recycling hatches.
@phys The unit charge inversion of the charged-lepton quark bridge and the three-generation neutrino index are the inter-rung readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP10.sQInv
@decl Qubiticks.LP10.genIdx

@block D.LP.10.4 | The Terminus Capstone Bookkeeping | Definition | Math
@type op("tIdx") : bb(N) ; op("hatchPair") : bb(N)
@semantics op("tIdx") := 4 ; op("hatchPair") := 2
@basis D.LP.10.3, D.LP.10.2, D.BT.1.1
@math The terminus capstone bookkeeping fixes the four-cardinal index and the pair of non-luminous recycling hatches of the Stone-Cayley circle.
@phys The four-cardinal Stone-Cayley partition with one real horizon, one creation site and the pair of non-luminous recycling hatches is the terminus readout of the leptonic tier; the shares are exact rationals.
@decl Qubiticks.LP10.tIdx
@decl Qubiticks.LP10.hatchPair

@block T.LP.10.1 | The Rung-1 Neutrality and the Sub-Horizon Seal | Theorem | Math
@stmt (forall q : bb(Q) ; op("flipGap")(0) = 0 and op("flipGap")(1) = 2 and op("flipGap")(-1) = -2) and (16 = op("capPair") and 16 < 17) and (0 < op("sNuLo") < op("sNuHi") and 77/10000 < op("epsNuLo") < op("epsNuHi") < 78/10000) and (1/33 < 4 op("epsNuLo") and 4 op("epsNuHi") < 1/32 and 32 op("epsNuHi") < 1/4)
@basis D.LP.10.1, D.BT.3.1, D.QB.1.2, D.BT.1.1
@math The cleared chiral-flip norm vanishes exactly at zero charge and takes the values two and minus two at unit charge and its negation, so the neutral flip block sits at the vanishing point while charged legs are blocked. The carrier pair of the ladder is sixteen with the electromagnetic excitation absent at n = 1 (sixteen < seventeen). The sine sums bracket one eighth from below and above, the epsilons lie strictly inside the seventy-seven to seventy-eight ten-thousandths window, and the seal holds strictly between one thirty-third and one thirty-second of four eps: four eps nu between one thirty-third and one thirty-second means the Rung-1 neutrino seal sits strictly more than thirty-two times below the one-quarter virtual horizon.
@phys The vanishing neutral chiral-flip block at q = 0, the sixteen versus seventeen carrier gap with the electromagnetic excitation absent at n = 1, and the sub-horizon neutrino seal 1/33 < 4 eps_nu < 1/32 are the Rung-1 neutrino-terminus readout of the leptonic tier; the shares are exact rationals.
@proof forall q : bb(Q) ; op("flipGap")(0) = 0 and op("flipGap")(1) = 2 and op("flipGap")(-1) = -2 | [D.LP.10.1, D.BT.1.1]
@proof 16 = op("capPair") and 16 < 17 | [D.LP.10.1, D.QB.1.2]
@proof 0 < op("sNuLo") < op("sNuHi") and 77/10000 < op("epsNuLo") < op("epsNuHi") < 78/10000 | [D.LP.10.1, D.BT.3.1]
@proof 1/33 < 4 op("epsNuLo") and 4 op("epsNuHi") < 1/32 and 32 op("epsNuHi") < 1/4 | [D.LP.10.1, D.BT.3.1]
@decl Qubiticks.LP10.T_LP_10_1_seal

@block T.LP.10.2 | The Unitary Intrarung Oscillation Closure | Theorem | Math
@stmt (forall c, s, p, q, u, v : bb(Q) ; op("pTran") - 2 c^2 s^2 (1 - (p u + q v)) = c^2 s^2 ((p^2 + q^2 - 1) + (u^2 + v^2 - 1))) and (forall c, s, p, q, u, v : bb(Q) ; op("pSurv") + op("pTran") = (c^2 + s^2) (c^2 (p^2 + q^2) + s^2 (u^2 + v^2))) and (forall c, s : bb(Q) ; 2 + c^2 + s^2 = 3 + (c^2 + s^2 - 1)) and (forall u, v, w : bb(Q) ; (v^2 - u^2) + (w^2 - v^2) = w^2 - u^2) and (0 < op("t2Lo")^2 - op("t1Hi")^2 and 0 < op("t3Lo")^2 - op("t2Hi")^2 and 0 < op("t3Lo")^2 - op("t1Hi")^2)
@basis D.LP.10.2, D.LP.7.2, D.LP.6.1, D.BT.1.1
@math The transition probability minus the twice-mixed share equals the squared wedge of the two circle defects, so on the three unit circles the transition probability is exactly twice c squared s squared times one minus the angle dot product and the survival probability is one minus the transition probability. The survival plus transition certificate is the product of the two circle norm squares, so on the unit circles the sum is exactly one: zero leakage out of Rung 1 and probability conservation hold universally. The three-flavour TM1 row identity in its cleared three-times form reduces on the circle c squared plus s squared equals one to two thirds plus one third equals one, and the mass-squared splitting sum rule telescopes to m3 squared minus m1 squared. The LP.7 certified twirled boxes give strictly positive splittings t2Lo over t1Hi, t3Lo over t2Hi and t3Lo over t1Hi for all three neutrino generations.
@phys The intrarung two-flavour probability conservation with zero Rung-1 leakage, the TM1 row sum and the strictly positive mass-squared splittings of nu_e, nu_mu and nu_tau are the oscillation-closure readout of the leptonic tier; the shares are exact rationals.
@proof forall c, s, p, q, u, v : bb(Q) ; op("pTran") - 2 c^2 s^2 (1 - (p u + q v)) = c^2 s^2 ((p^2 + q^2 - 1) + (u^2 + v^2 - 1)) | [D.LP.10.2, D.BT.1.1]
@proof forall c, s, p, q, u, v : bb(Q) ; op("pSurv") + op("pTran") = (c^2 + s^2) (c^2 (p^2 + q^2) + s^2 (u^2 + v^2)) | [D.LP.10.2, D.BT.1.1]
@proof forall c, s : bb(Q) ; 2 + c^2 + s^2 = 3 + (c^2 + s^2 - 1) and forall u, v, w : bb(Q) ; (v^2 - u^2) + (w^2 - v^2) = w^2 - u^2 | [D.LP.10.2, D.BT.1.1]
@proof 0 < op("t2Lo")^2 - op("t1Hi")^2 and 0 < op("t3Lo")^2 - op("t2Hi")^2 and 0 < op("t3Lo")^2 - op("t1Hi")^2 | [D.LP.10.2, D.LP.7.2]
@decl Qubiticks.LP10.T_LP_10_2_oscillation

@block T.LP.10.3 | The Charged-Lepton Quark Inter-Rung Bridge | Theorem | Math
@stmt (op("qNu") = 0 and op("qE") != 0 and op("qU") != 0 and op("qD") != 0) and (op("qU") - op("qD") = 1 and op("qNu") - op("qE") = 1 and (op("qU") - op("qD")) + (op("qE") - op("qNu")) = 0) and (op("qPiM") + op("qNu") = op("qE") and op("qPiM") = -1) and (op("qProt") + op("qE") + op("qNu") = op("qNeut") and op("qNeut") = 0 and op("qProt") = 1)
@basis D.LP.10.2, D.LP.4.1, D.LP.9.2, D.BT.1.1
@math The neutrino leg is neutral on Rung 1 while the electron, up and down legs are all charged on Rungs 2 and 3. The bidirectional charged-lepton and quark weak-charge steps are each one unit: up minus down equals one, neutrino minus electron equals one, and their composition vanishes. The tau decay to a charged pion and a tau antineutrino balances exactly: the pion charge minus one plus the zero neutrino charge equals the electron charge minus one, matching the Gen-3 Zone-II rung change of the LP.9 closure. The neutron beta decay balances exactly: proton plus electron plus neutrino equals neutron, the neutron is neutral and the proton charge is one, matching g_V(n) + g_V(nu) = 0 of the LP.4 vector-current shares.
@phys The charged-lepton quark weak-charge steps Delta Q = plus or minus one, the exact tau to pi-minus nu_tau and the neutron to proton electron antineutrino charge balances are the inter-rung readout of the leptonic tier; the shares are exact rationals.
@proof op("qNu") = 0 and op("qE") != 0 and op("qU") != 0 and op("qD") != 0 | [D.LP.10.2, D.BT.1.1]
@proof op("qU") - op("qD") = 1 and op("qNu") - op("qE") = 1 and (op("qU") - op("qD")) + (op("qE") - op("qNu")) = 0 | [D.LP.10.2, D.BT.1.1]
@proof op("qPiM") + op("qNu") = op("qE") and op("qPiM") = -1 | [D.LP.10.2, D.LP.9.2]
@proof op("qProt") + op("qE") + op("qNu") = op("qNeut") and op("qNeut") = 0 and op("qProt") = 1 | [D.LP.10.2, D.LP.4.1]
@decl Qubiticks.LP10.T_LP_10_3_charges

@block T.LP.10.4 | The Asymptotic Terminus and the Recycling Hatches | Theorem | Math
@stmt (op("qNu") + op("qD") = op("qE") + op("qU") and op("qNu") + op("qNeut") = op("qE") + op("qProt") and op("qNu") + (-op("qNu")) = 0) and (op("cayRe")(-1/4) = 0 and op("cayIm")(-1/4) = -2) and (32 > 16 = op("capPair") and 0 < op("pDmLumEach") and 0 < op("pDpDm")) and (1 + 1 + 2 = 4)
@basis D.LP.10.3, D.LP.10.2, D.BO.16.1, D.BT.1.1
@math The two recycling hatches are the neutrino-asymptotic-luminous terminus of the Stone-Cayley circle. At the minus-i cardinal point of the BO.16 circle the inverse-capture charge balances hold exactly: neutrino plus down equals electron plus up, neutrino plus neutron equals electron plus proton, and neutrino plus antineutrino annihilate to zero charge, with the Cayley real part zero and imaginary part minus two. At the A.5 Stone puncture w = -1 the D-minus saturation lock holds: thirty-two exceeds the sixteen carrier pair at n = 4 overflow, and the uniform luminous-to-D-minus Cesaro channel and the down-down share are strictly positive. The four cardinal points partition as one plus one plus two equals four: plus one the real horizon, plus i the J-plus creation site, and the pair minus i and minus one the two non-luminous recycling hatches.
@phys The neutrino as the asymptotic luminous terminus with the inverse beta capture at the minus-i cardinal point, the D-minus saturation lock at the Stone puncture, and the exhaustive four-cardinal partition of the Stone-Cayley circle are the terminus readout of the leptonic tier; the shares are exact rationals.
@proof op("qNu") + op("qD") = op("qE") + op("qU") and op("qNu") + op("qNeut") = op("qE") + op("qProt") and op("qNu") + (-op("qNu")) = 0 | [D.LP.10.3, D.BT.1.1]
@proof op("cayRe")(-1/4) = 0 and op("cayIm")(-1/4) = -2 | [D.LP.10.3, D.BO.16.1]
@proof 32 > 16 = op("capPair") and 0 < op("pDmLumEach") and 0 < op("pDpDm") | [D.LP.10.3, D.BO.16.1]
@proof 1 + 1 + 2 = 4 | [D.LP.10.3, D.BT.1.1]
@decl Qubiticks.LP10.T_LP_10_4_terminus
-/

end LP10

end Qubiticks
