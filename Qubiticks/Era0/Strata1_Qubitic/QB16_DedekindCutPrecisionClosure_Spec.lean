import Qubiticks.Era0.Strata0_Bitic.BT3a_Constants_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec

/-!
Era 0 - Stratum 1 (Qubitic) - QB.16 - Dedekind-cut precision closure: SPEC.

Closes the precision gap between Stratum 0's 2-digit Dedekind-cut brackets
(BT3a) and Stratum 1's 15-digit rational certificates (QB14) by proving true
Dedekind-cut enclosures directly on BT3a.eCut, BT3a.ln2Cut, BT3a.ln3Cut,
BT3a.piCut (15 digits each) and BT3a.log2Cut 3 (6 digits via continued
fractions), plus the cut-level propagation to h_Q = 2 ln 3, cleared bare
1/alpha_0 = 48 pi / ln 3, and the nuclear 4-digit ln 2 box.

Zero edits to Stratum 0 or any existing locked spec.  Stratum 0-1 imports only.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB16

open Qubiticks

/-! ## Endpoint rationals (D.QB.16.1) -/

/-- Fifteen-digit e lower endpoint 2718281828459045 / 10^15. -/
def eLo15 : RatV3 := ⟨2718281828459045, 1000000000000000, by decide⟩

/-- Fifteen-digit e upper endpoint 2718281828459046 / 10^15. -/
def eHi15 : RatV3 := ⟨2718281828459046, 1000000000000000, by decide⟩

/-- Continued-fraction convergent lower endpoint for log_2 3: 1054 / 665. -/
def log2_3Lo : RatV3 := ⟨1054, 665, by decide⟩

/-- Continued-fraction semiconvergent upper endpoint for log_2 3: 1539 / 971. -/
def log2_3Hi : RatV3 := ⟨1539, 971, by decide⟩

/-- Theorem statement: 15-digit Dedekind-cut brackets for e, ln 2, ln 3, and
6-digit continued-fraction bracket for log_2 3. -/
def T_QB_16_1_cut_brackets_e_ln2_ln3_log2_stmt : Prop :=
  (cLt (ofRat eLo15) eCut ∧ cLt eCut (ofRat eHi15)) ∧
  (cLt (ofRat QB14.ln2LoT) ln2Cut ∧ cLt ln2Cut (ofRat QB14.ln2HiT)) ∧
  (cLt (ofRat QB14.ln3LoT) ln3Cut ∧ cLt ln3Cut (ofRat QB14.ln3HiT)) ∧
  (cLt (ofRat log2_3Lo) (log2Cut 3) ∧ cLt (log2Cut 3) (ofRat log2_3Hi))

/-! ## Continued-fraction convergents of pi/2 (D.QB.16.2) -/

/-- Lower continued-fraction convergent for pi/2 (k = 14): 122925461 / 78256779. -/
def xPiLo : RatV3 := ⟨122925461, 78256779, by decide⟩

/-- Upper continued-fraction convergent for pi/2 (k = 15): 411557987 / 262005952. -/
def xPiHi : RatV3 := ⟨411557987, 262005952, by decide⟩

/-- Theorem statement: 15-digit and outward 10-digit Dedekind-cut brackets for
BT3a.piCut via continued-fraction convergents of pi/2. -/
def T_QB_16_2_piCut_15digit_bracket_stmt : Prop :=
  (cLt (ofRat QB14.piLoT) piCut ∧ cLt piCut (ofRat QB14.piHiT)) ∧
  (cLt (ofRat QB14.pi10Lo) piCut ∧ cLt piCut (ofRat QB14.pi10Hi))

/-! ## Cut-level propagation to physical constants (D.QB.16.3) -/

/-- Four-digit nuclear ln 2 lower endpoint 6931 / 10000. -/
def ln2Lo4 : RatV3 := ⟨6931, 10000, by decide⟩

/-- Four-digit nuclear ln 2 upper endpoint 6932 / 10000. -/
def ln2Hi4 : RatV3 := ⟨6932, 10000, by decide⟩

/-- Theorem statement: true Dedekind-cut enclosures for h_Q = 2 ln 3 (15 digits),
cleared bare 1/alpha_0 = 48 pi / ln 3 (12 digits), and the nuclear 4-digit ln 2 box. -/
def T_QB_16_3_cut_level_physical_constants_stmt : Prop :=
  (cLt (ofRat (qAdd QB14.ln3LoT QB14.ln3LoT)) QB1.hActionCut ∧
   cLt QB1.hActionCut (ofRat (qAdd QB14.ln3HiT QB14.ln3HiT))) ∧
  (cLt (cMul (ofRat QB14.a0Lo) ln3Cut) (cMul (ofRat (qOfInt 48)) piCut) ∧
   cLt (cMul (ofRat (qOfInt 48)) piCut) (cMul (ofRat QB14.a0Hi) ln3Cut)) ∧
  (cLt (ofRat ln2Lo4) ln2Cut ∧ cLt ln2Cut (ofRat ln2Hi4))

/-!
## Block cards

@block D.QB.16.1 | High-Precision Dedekind-Cut Endpoints for e, ln 2, ln 3 and log_2 3 | Definition | Math
@type op("eLo15"), op("eHi15"), op("log2_3Lo"), op("log2_3Hi") : bb(Q)
@semantics op("eLo15") := 2718281828459045/10^15 ; op("eHi15") := 2718281828459046/10^15 ; op("log2_3Lo") := 1054/665 ; op("log2_3Hi") := 1539/971
@basis D.BT.3.1, D.QB.14.1, D.BT.1.1
@math The fifteen-digit rational endpoints for Euler's constant are eLo15 = 2718281828459045/10^15 and eHi15 = 2718281828459046/10^15, paired with QB14's fifteen-digit endpoints for ln 2 and ln 3. The continued-fraction convergent log2_3Lo = 1054/665 and semiconvergent log2_3Hi = 1539/971 enclose log_2 3 to roughly six digits.
@phys Exact integer-fraction endpoints used to enclose the transcendental Dedekind cuts of Stratum 0 without modifying any locked Stratum-0 file.
@decl Qubiticks.QB16.eLo15
@decl Qubiticks.QB16.eHi15
@decl Qubiticks.QB16.log2_3Lo
@decl Qubiticks.QB16.log2_3Hi

@block T.QB.16.1 | Fifteen-Digit Dedekind-Cut Brackets for e, ln 2, ln 3 and Six-Digit log_2 3 | Theorem | Math
@stmt op("eLo15") < e < op("eHi15") ; op("ln2LoT") < ln 2 < op("ln2HiT") ; op("ln3LoT") < ln 3 < op("ln3HiT") ; op("log2_3Lo") < log_2 3 < op("log2_3Hi")
@basis D.QB.16.1, D.QB.14.1, D.BT.3.1, T.BT.3.1, D.BT.2.2
@math Using gcd-reduced telescoping partial-sum certificates (n = 18 for e, n = 25 for ln 3, n = 52 for ln 2) plugged into Stratum 0's monotone-series bracket lemmas, the actual Dedekind cuts eCut, ln2Cut and ln3Cut are strictly enclosed to fifteen digits. Direct integer exponent comparison 2^1054 < 3^665 and not (2^1539 < 3^971) encloses log2Cut 3 to six digits.
@phys Upgrades Stratum 0's two-digit cut brackets for e, ln 2, ln 3 and log_2 3 to fifteen digits (six digits for log_2 3) directly on the Dedekind-cut carrier.
@proof op("eLo15") < sum_(k=0)^18 1/k ! and sum_(k=0)^18 1/k ! + 2/19 ! < op("eHi15") ==> op("eLo15") < e < op("eHi15") | [D.QB.16.1, D.BT.3.1, T.BT.3.1]
@proof op("ln2LoT") < sum_(k=1)^52 1/(k dot.c 2^k) and sum_(k=1)^52 1/(k dot.c 2^k) + 2/(53 dot.c 2^53) < op("ln2HiT") ==> op("ln2LoT") < ln 2 < op("ln2HiT") | [D.QB.16.1, D.QB.14.1, D.BT.3.1]
@proof op("ln3LoT") < sum_(k=0)^25 1/((2k+1) dot.c 4^k) and sum_(k=0)^25 1/((2k+1) dot.c 4^k) + 2/(53 dot.c 4^26) < op("ln3HiT") ==> op("ln3LoT") < ln 3 < op("ln3HiT") | [D.QB.16.1, D.QB.14.1, D.BT.3.1]
@proof 2^1054 < 3^665 and not (2^1539 < 3^971) ==> op("log2_3Lo") < log_2 3 < op("log2_3Hi") | [D.QB.16.1, D.BT.3.1]
@decl Qubiticks.QB16.T_QB_16_1_cut_brackets_e_ln2_ln3_log2

@block D.QB.16.2 | Continued-Fraction Convergents of pi/2 | Definition | Math
@type op("xPiLo"), op("xPiHi") : bb(Q)
@semantics op("xPiLo") := 122925461/78256779 ; op("xPiHi") := 411557987/262005952
@basis D.BT.3.2, D.QB.14.1
@math The compact continued-fraction convergents xPiLo = 122925461/78256779 (k = 14) and xPiHi = 411557987/262005952 (k = 15) bracket pi/2 closely enough that 2 xPiLo > piLoT and 2 xPiHi < piHiT while keeping all rational cosine partial-sum denominators under 760 bits.
@phys Compact rational witnesses placing pi/2 inside the fifteen-digit target window with small denominators for kernel-checked cosine sign tests.
@decl Qubiticks.QB16.xPiLo
@decl Qubiticks.QB16.xPiHi

@block T.QB.16.2 | Fifteen-Digit Dedekind-Cut Bracket for pi | Theorem | Math
@stmt op("piLoT") < pi < op("piHiT") ; op("pi10Lo") < pi < op("pi10Hi")
@basis D.QB.16.2, D.QB.14.1, D.BT.3.2, T.BT.3.2
@math Telescoping gcd-reduced cosine partial sums establish cosSum 11 xPiLo > 0, implying xPiLo is in piHalfCut, and cosSum 12 xPiHi < 0, implying xPiHi is an upper bound of piHalfCut. Doubling both bounds and comparing with QB14's fifteen-digit and ten-digit endpoints encloses BT3a.piCut strictly inside both windows.
@phys Upgrades Stratum 0's two-digit cut bracket 314/100 < pi < 315/100 to fifteen digits directly on BT3a.piCut.
@proof op("cosSum")(11, op("xPiLo")) > 0 ==> op("xPiLo") in pi_(op("half")) ; op("piLoT") < 2 op("xPiLo") ==> op("piLoT") < pi | [D.QB.16.2, D.QB.14.1, T.BT.3.2]
@proof op("cosSum")(12, op("xPiHi")) < 0 ==> op("upper")(pi_(op("half")), op("xPiHi")) ; 2 op("xPiHi") < op("piHiT") ==> pi < op("piHiT") | [D.QB.16.2, D.QB.14.1, T.BT.3.2]
@proof op("pi10Lo") < op("piLoT") < pi < op("piHiT") < op("pi10Hi") ==> op("pi10Lo") < pi < op("pi10Hi") | [D.QB.14.1, D.BT.2.2]
@decl Qubiticks.QB16.T_QB_16_2_piCut_15digit_bracket

@block D.QB.16.3 | Nuclear Four-Digit ln 2 Box Endpoints | Definition | Math
@type op("ln2Lo4"), op("ln2Hi4") : bb(Q)
@semantics op("ln2Lo4") := 6931/10000 ; op("ln2Hi4") := 6932/10000
@basis D.BT.3.1, D.QB.14.1
@math The compact four-digit endpoints ln2Lo4 = 6931/10000 and ln2Hi4 = 6932/10000 define the outward nuclear ln 2 enclosure propagated into downstream isotopic tiers.
@phys Outward four-digit rational bounds for ln 2 certified against the true Dedekind cut ln2Cut.
@decl Qubiticks.QB16.ln2Lo4
@decl Qubiticks.QB16.ln2Hi4

@block T.QB.16.3 | Cut-Level Propagation to h_Q, Bare Inverse-Alpha and the Nuclear ln 2 Box | Theorem | Math
@stmt 2 op("ln3LoT") < h_(op("act")) < 2 op("ln3HiT") ; op("a0Lo") dot.c ln 3 < 48 pi < op("a0Hi") dot.c ln 3 ; op("ln2Lo4") < ln 2 < op("ln2Hi4")
@basis D.QB.16.3, D.QB.16.1, D.QB.16.2, D.QB.1.1, D.QB.14.1, D.BT.2.2
@math Lifting the fifteen-digit cut brackets of T.QB.16.1 and T.QB.16.2 through cut-addition and positive cut-multiplication monotonicity encloses h_Q = 2 ln 3 to fifteen digits, certifies the cleared twelve-digit bare inverse-alpha inequality a0Lo ln 3 < 48 pi < a0Hi ln 3 directly on the Dedekind cuts, and encloses ln2Cut strictly inside the four-digit nuclear box (6931/10000, 6932/10000).
@phys Action & Persistence Calibration: promotes the action quantum h_Q = 2 ln 3 from two digits to fifteen digits, bare 1/alpha_0 = 48 pi / ln 3 from rational cross-products to true Dedekind cuts, and the nuclear ln 2 box to a cut-level theorem.
@proof op("ln3LoT") < ln 3 < op("ln3HiT") ==> 2 op("ln3LoT") < ln 3 + ln 3 < 2 op("ln3HiT") | [D.QB.16.1, D.QB.1.1, D.BT.2.2]
@proof op("a0Lo") dot.c ln 3 < op("a0Lo") dot.c op("ln3HiT") < 48 op("piLoT") < 48 pi < 48 op("piHiT") < op("a0Hi") dot.c op("ln3LoT") < op("a0Hi") dot.c ln 3 | [D.QB.16.1, D.QB.16.2, D.QB.14.1]
@proof op("ln2Lo4") < op("ln2LoT") < ln 2 < op("ln2HiT") < op("ln2Hi4") | [D.QB.16.3, D.QB.16.1, D.BT.2.2]
@decl Qubiticks.QB16.T_QB_16_3_cut_level_physical_constants

-/

end QB16

end Qubiticks
