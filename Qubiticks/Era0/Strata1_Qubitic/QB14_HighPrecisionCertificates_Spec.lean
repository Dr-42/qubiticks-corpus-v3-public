import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec

/-!
Era 0 - Stratum 1 (Qubitic) - QB.14 - high-precision certificates: SPEC.

Init-only rational certification of fifteen-digit and ten-digit enclosures:
Machin's pi, the artanh logs ln 2 / ln 3, the cleared inverse-alpha
1/alpha_0 = 48 pi / ln 3, the electron cosSum epsilon eps_e, the cleared
rational dressing of 1/alpha_AR, plus sqrt 3 and the LP6 tripod-root shares
z_u(1) / z_u(2).

Every bound is an integer fraction.  Julia is a pure oracle that emits the
gcd-reduced RatV3 numerators and denominators; the kernel decides each
cross-multiplication.  Stratum 0-1 imports and citations only (BT, QB).
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB14

open Qubiticks

/-! ## Small rational helpers -/

/-- The literal 1/6. -/
def qSixth : RatV3 := ⟨1, 6, by decide⟩

/-- The literal 1/3. -/
def qThird : RatV3 := ⟨1, 3, by decide⟩

/-- The literal 1/4. -/
def qQuarter : RatV3 := ⟨1, 4, by decide⟩

/-- The geometric tail literal for artanh(1/3) at N = 16. -/
def tail1_16 : RatV3 := ⟨1, 1556536958635546440, by decide⟩

/-- The geometric tail literal for artanh(1/5) at N = 11. -/
def tail5_11 : RatV3 := ⟨1, 7152557373046875000, by decide⟩

/-! ## T.QB.14.1 - Machin pi, artanh logs and cleared inverse-alpha -/

/-- Ten-digit pi lower endpt 31415926535 / 10^10. -/
def pi10Lo : RatV3 := ⟨31415926535, 10000000000, by decide⟩

/-- Ten-digit pi upper endpt 31415926536 / 10^10. -/
def pi10Hi : RatV3 := ⟨31415926536, 10000000000, by decide⟩

/-- Fifteen-digit pi lower 3141592653589793 / 10^15. -/
def piLoT : RatV3 := ⟨3141592653589793, 1000000000000000, by decide⟩

/-- Fifteen-digit pi upper 3141592653589794 / 10^15. -/
def piHiT : RatV3 := ⟨3141592653589794, 1000000000000000, by decide⟩

/-- Machin lower composite 16 atan(1/5,11) - 4 atan(1/239,4). -/
def piLo15 : RatV3 :=
  ⟨708607128199708048393316197825100944557230988,
    225556654326271834214309451711177825927734375, by decide⟩

/-- Machin upper composite 16 atan(1/5,12) - 4 atan(1/239,3). -/
def piHi15 : RatV3 :=
  ⟨69780205110613570752214743907258029213018304,
    22211729146640973852969847619533538818359375, by decide⟩

/-- Chain step atan(1/5,11). -/
def a5lo11 : RatV3 :=
  ⟨157490522761940959144868, 797842276096343994140625, by decide⟩

/-- Chain step atan(1/5,12). -/
def a5hi12 : RatV3 :=
  ⟨98431576726213099532470361, 498651422560214996337890625, by decide⟩

/-- Chain step atan(1/239,3). -/
def a239lo3 : RatV3 :=
  ⟨19569249503065996, 4677077924340368295, by decide⟩

/-- Chain step atan(1/239,4). -/
def a239hi4 : RatV3 :=
  ⟨3353445302593898272583, 801478104348738532136085, by decide⟩

/-- Fifteen-digit ln 2 lower 693147180559945 / 10^15. -/
def ln2LoT : RatV3 := ⟨693147180559945, 1000000000000000, by decide⟩

/-- Fifteen-digit ln 2 upper 693147180559946 / 10^15. -/
def ln2HiT : RatV3 := ⟨693147180559946, 1000000000000000, by decide⟩

/-- Artanh composite 2 artanh(1/3,16) for ln 2 (lower). -/
def ln2Lo15 : RatV3 :=
  ⟨276003263805231227806859158, 398188539960975420978031425, by decide⟩

/-- Upper ln 2 composite 2 (artanh(1/3,16) + tail). -/
def ln2Hi15 : RatV3 :=
  ⟨7728091386546474392917805719, 11149279118907311787384879900, by decide⟩

/-- Chain step artanh(1/3,16). -/
def art21_16 : RatV3 :=
  ⟨138001631902615613903429579, 398188539960975420978031425, by decide⟩

/-- Fifteen-digit ln 3 lower 1098612288668109 / 10^15. -/
def ln3LoT : RatV3 := ⟨1098612288668109, 1000000000000000, by decide⟩

/-- Fifteen-digit ln 3 upper 1098612288668110 / 10^15. -/
def ln3HiT : RatV3 := ⟨1098612288668110, 1000000000000000, by decide⟩

/-- Artanh composite ln 2 + 2 artanh(1/5,11) for ln 3 (lower). -/
def ln3Lo15 : RatV3 :=
  ⟨1460163003185072812645759418765746912936226,
    1329097642768300984786138522624969482421875, by decide⟩

/-- Upper ln 3 composite with the geometric tail. -/
def ln3Hi15 : RatV3 :=
  ⟨36504075079626820368129111295055316618394352,
    33227441069207524619653463065624237060546875, by decide⟩

/-- Chain step artanh(1/5,11). -/
def art51_11 : RatV3 :=
  ⟨161748602365334026238432, 797842276096343994140625, by decide⟩

/-- Cleared lower inverse-alpha 48 piLoT / ln3HiT. -/
def a0Lo15 : RatV3 := ⟨75398223686155032, 549306144334055, by decide⟩

/-- Cleared upper inverse-alpha 48 piHiT / ln3LoT. -/
def a0Hi15 : RatV3 := ⟨50265482457436704, 366204096222703, by decide⟩

/-- Twelve-digit 1/alpha_0 lower target 137260841634 / 10^9. -/
def a0Lo : RatV3 := ⟨137260841634, 1000000000, by decide⟩

/-- Twelve-digit 1/alpha_0 upper target 137260841635 / 10^9. -/
def a0Hi : RatV3 := ⟨137260841635, 1000000000, by decide⟩

/-- The Machin / artanh statement. -/
def QB14_machin_pi_and_artanh_logs_stmt : Prop :=
  qLt piLoT piLo15 ∧ qLt piLo15 piHi15 ∧ qLt piHi15 piHiT ∧  qLt pi10Lo piLo15 ∧ qLt piHi15 pi10Hi ∧  qLt ln2LoT ln2Lo15 ∧ qLt ln2Lo15 ln2Hi15 ∧ qLt ln2Hi15 ln2HiT ∧  qLt ln3LoT ln3Lo15 ∧ qLt ln3Lo15 ln3Hi15 ∧ qLt ln3Hi15 ln3HiT ∧  qLt (qMul a0Lo ln3HiT) (qMul (qOfInt 48) piLoT) ∧  qLt (qMul (qOfInt 48) piHiT) (qMul a0Hi ln3LoT) ∧  qEq (qSub (qMul (qOfInt 16) a5lo11) (qMul (qOfInt 4) a239hi4)) piLo15 ∧  qEq (qSub (qMul (qOfInt 16) a5hi12) (qMul (qOfInt 4) a239lo3)) piHi15 ∧  qEq (qMul (qOfInt 2) art21_16) ln2Lo15 ∧  qEq (qMul (qOfInt 2) (qAdd art21_16 tail1_16)) ln2Hi15 ∧  qEq (qAdd ln2Lo15 (qMul (qOfInt 2) art51_11)) ln3Lo15 ∧  qEq (qAdd ln2Hi15 (qMul (qOfInt 2) (qAdd art51_11 tail5_11))) ln3Hi15

/-! ## T.QB.14.2 - electron epsilon and dressed inverse-alpha -/

/-- The channel read delta_l = 2/9. -/
def deltaL : RatV3 := QB2.deltaL

/-- Theta_e lower endpt pi10Lo/6 - deltaL. -/
def theaLo : RatV3 := ⟨10849555921, 36000000000, by decide⟩

/-- Theta_e upper endpt pi10Hi/6 - deltaL. -/
def theaHi : RatV3 := ⟨6780972451, 22500000000, by decide⟩

/-- CosSum 6 at theaLo (even upper). -/
def c6theaLo : RatV3 :=
  ⟨2167394454939436884735726383949395383386187414093664126021073581721291827588794926724137794413806800651520137361939033668103335596693441,
    2269692242466195807771033600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- CosSum 5 at theaHi (odd lower). -/
def c5theaHi : RatV3 :=
  ⟨115228311670479482618052200927269349449195944096828614510817390190815570177316487764277657655804063345987662999,
    120666916221130371093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Epsilon electron lower (1 - c6theaLo)/4. -/
def epsLo : RatV3 :=
  ⟨102297787526758923035307216050604616613812585906335873978926418278708172411205073275862205586193199348479862638060966331896664403306559,
    9078768969864783231084134400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Epsilon electron upper (1 - c5theaHi)/4. -/
def epsHi : RatV3 :=
  ⟨5438604550650888475697799072730650550804055903171385489182609809184429822683512235722342344195936654012337001,
    482667664884521484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Ten-digit epsilon lower target 1126780380 / 10^11. -/
def eps10Lo : RatV3 := ⟨1126780380, 100000000000, by decide⟩

/-- Ten-digit epsilon upper target 1126780381 / 10^11. -/
def eps10Hi : RatV3 := ⟨1126780381, 100000000000, by decide⟩

/-- The dressing numerator numG(e) = 701 - e. -/
def numG (e : RatV3) : RatV3 := qSub (qOfInt 701) e

/-- The dressing denominator denG(e) = (e+1)(e+625)(e+676). -/
def denG (e : RatV3) : RatV3 :=
  qMul (qMul (qAdd e qOne) (qAdd e (qOfInt 625))) (qAdd e (qOfInt 676))

/-- The cleared factor (denG + numG)(e). -/
def oneG (e : RatV3) : RatV3 := qAdd (denG e) (numG e)

/-- Ten-digit AR lower target 1370360201 / 10^7. -/
def ar1 : RatV3 := ⟨1370360201, 10000000, by decide⟩

/-- Ten-digit AR upper target 1370360202 / 10^7. -/
def ar2 : RatV3 := ⟨1370360202, 10000000, by decide⟩

/-- The epsilon / AR statement. -/
def QB14_eps_e_and_dressed_inv_alpha_stmt : Prop :=
  qEq theaLo (qSub (qMul pi10Lo qSixth) deltaL) ∧  qEq theaHi (qSub (qMul pi10Hi qSixth) deltaL) ∧  qEq (cosSum 6 theaLo) c6theaLo ∧  qEq (cosSum 5 theaHi) c5theaHi ∧  qEq (qMul qQuarter (qSub qOne c6theaLo)) epsLo ∧  qEq (qMul qQuarter (qSub qOne c5theaHi)) epsHi ∧  qLt eps10Lo epsLo ∧ qLt epsLo epsHi ∧ qLt epsHi eps10Hi ∧  qLt (qMul (qMul ar1 ln3HiT) (oneG eps10Lo))
      (qMul (qOfInt 48) (qMul piLoT (denG eps10Lo))) ∧  qLt (qMul (qOfInt 48) (qMul piHiT (denG eps10Hi)))
      (qMul (qMul ar2 ln3LoT) (oneG eps10Hi)) ∧  cLe (ofRat (cosSum 5 theaHi)) (cosRatCut theaHi) ∧  cLe (cosRatCut theaLo) (ofRat (cosSum 6 theaLo))

/-! ## T.QB.14.3 - sqrt three and LP6 tripod roots -/

/-- The channel read delta_q = 2/27. -/
def deltaQ : RatV3 := ⟨2, 27, by decide⟩

/-- Sqrt 3 lower 1732050807 / 10^9. -/
def r3Lo : RatV3 := ⟨1732050807, 1000000000, by decide⟩

/-- Sqrt 3 upper 1732050808 / 10^9. -/
def r3Hi : RatV3 := ⟨1732050808, 1000000000, by decide⟩

/-- Minus-branch lower endpt pi10Lo/3 - deltaQ (up). -/
def au1Lo : RatV3 := ⟨52548667763, 54000000000, by decide⟩

/-- Minus-branch upper endpt pi10Hi/3 - deltaQ (up). -/
def au1Hi : RatV3 := ⟨32842917353, 33750000000, by decide⟩

/-- Plus-branch lower endpt pi10Lo/3 + deltaQ (charm). -/
def au2Lo : RatV3 := ⟨60548667763, 54000000000, by decide⟩

/-- Plus-branch upper endpt pi10Hi/3 + deltaQ (charm). -/
def au2Hi : RatV3 := ⟨37842917353, 33750000000, by decide⟩

/-- CosSum 6 at au1Lo (up lower cosine). -/
def c6au1Lo : RatV3 :=
  ⟨23673179893658980998918842961307914045427028134280267474494201852728208849686696513692076561318835214576484126442333090311783103194139783,
    42069179514107057975643340800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- CosSum 5 at au1Hi (up upper cosine). -/
def c5au1Hi : RatV3 :=
  ⟨3915555280199187875478900475818873480260323277691597347060170102988606983559390305126290825335875288100512427951,
    6958262437442897737026214599609375000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- CosSum 6 at au2Lo (charm lower cosine). -/
def c6au2Lo : RatV3 :=
  ⟨18280636259051548192915107941601048054957877623994327492637997793411045713783211792571389904785564623391761264525636644464795039194139783,
    42069179514107057975643340800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- CosSum 5 at au2Hi (charm upper cosine). -/
def c5au2Hi : RatV3 :=
  ⟨3023625933776855187628290343566990313529999149629952379819800268118418369659932956473112285521820796450512427951,
    6958262437442897737026214599609375000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z_u(1) lower 1 - r3Hi cosSum6 au1Lo - 1/252. -/
def z1Lo : RatV3 :=
  ⟨786701967465419231759386157136325398220621313108488944552923503458632750318980912032748762673618680852203879621834954830296716167862456991167169,
    36810532074843675728687923200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z_u(1) upper 1 - r3Lo cosSum5 au1Hi - 1/252. -/
def z1Hi : RatV3 :=
  ⟨49569867330415982692702254215651650894736165597794572635124431853770054106707429859343913020100387064716650684647031181,
    2319420812480965912342071533203125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z_u(2) lower 1 - r3Hi cosSum6 au2Lo - 1/252. -/
def z2Lo : RatV3 :=
  ⟨8959341582025347391898303087549851914917957198471066769089774136617658545902244868111396253016479761403323676080860649085300146708223704991167169,
    36810532074843675728687923200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- Tripod root z_u(2) upper 1 - r3Lo cosSum5 au2Hi - 1/252. -/
def z2Hi : RatV3 :=
  ⟨564525515416343947630745045885401972963060651391375743053848143675559030422296269058283330686771957799502404534647031181,
    2319420812480965912342071533203125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

/-- The share 1/252. -/
def oneOver252 : RatV3 := ⟨1, 252, by decide⟩

/-- Benchmark lower up share 2136 / 10^5. -/
def q2136 : RatV3 := ⟨2136, 100000, by decide⟩

/-- Benchmark upper up share 2138 / 10^5. -/
def q2138 : RatV3 := ⟨2138, 100000, by decide⟩

/-- Benchmark lower charm share 24338 / 10^5. -/
def q24338 : RatV3 := ⟨24338, 100000, by decide⟩

/-- Benchmark upper charm share 24340 / 10^5. -/
def q24340 : RatV3 := ⟨24340, 100000, by decide⟩

/-- The sqrt-3 / tripod statement. -/
def QB14_sqrt3_and_tripod_root_certificates_stmt : Prop :=
  qLt (qMul r3Lo r3Lo) (qOfInt 3) ∧  qLt (qOfInt 3) (qMul r3Hi r3Hi) ∧  qEq au1Lo (qSub (qMul pi10Lo qThird) deltaQ) ∧  qEq au1Hi (qSub (qMul pi10Hi qThird) deltaQ) ∧  qEq au2Lo (qAdd (qMul pi10Lo qThird) deltaQ) ∧  qEq au2Hi (qAdd (qMul pi10Hi qThird) deltaQ) ∧  qEq (cosSum 6 au1Lo) c6au1Lo ∧ qEq (cosSum 5 au1Hi) c5au1Hi ∧  qEq (cosSum 6 au2Lo) c6au2Lo ∧ qEq (cosSum 5 au2Hi) c5au2Hi ∧  qEq (qSub (qSub qOne (qMul r3Hi c6au1Lo)) oneOver252) z1Lo ∧  qEq (qSub (qSub qOne (qMul r3Lo c5au1Hi)) oneOver252) z1Hi ∧  qEq (qSub (qSub qOne (qMul r3Hi c6au2Lo)) oneOver252) z2Lo ∧  qEq (qSub (qSub qOne (qMul r3Lo c5au2Hi)) oneOver252) z2Hi ∧  qLt q2136 z1Lo ∧ qLt z1Lo z1Hi ∧ qLt z1Hi q2138 ∧  qLt q24338 z2Lo ∧ qLt z2Lo z2Hi ∧ qLt z2Hi q24340 ∧  cLe (ofRat (cosSum 5 au1Hi)) (cosRatCut au1Hi) ∧  cLe (cosRatCut au1Lo) (ofRat (cosSum 6 au1Lo)) ∧  cLe (ofRat (cosSum 5 au2Hi)) (cosRatCut au2Hi) ∧  cLe (cosRatCut au2Lo) (ofRat (cosSum 6 au2Lo))


/-!
## E. the block cards

@block D.QB.14.1 | Machin Pi, Artanh Logs and the Cleared Inverse-Alpha | Definition | Math
@type op("pi10Lo"), op("pi10Hi"), op("piLoT"), op("piHiT"), op("piLo15"), op("piHi15"), op("ln2LoT"), op("ln2HiT"), op("ln2Lo15"), op("ln2Hi15"), op("ln3LoT"), op("ln3HiT"), op("ln3Lo15"), op("ln3Hi15"), op("a0Lo"), op("a0Hi"), op("a5lo11"), op("a5hi12"), op("a239lo3"), op("a239hi4"), op("art21_16"), op("art51_11"), op("tail1_16"), op("tail5_11") : bb(Q)[i]
@semantics op("pi10Lo") := 31415926535/10^10 ; op("pi10Hi") := 31415926536/10^10 ; op("piLoT") := 3141592653589793/10^15 ; op("piHiT") := 3141592653589794/10^15 ; op("piLo15") := 16 op("atan")(1/5, 11) - 4 op("atan")(1/239, 4) ; op("piHi15") := 16 op("atan")(1/5, 12) - 4 op("atan")(1/239, 3) ; op("ln2Lo15") := 2 op("artanh")(1/3, 16) ; op("ln2Hi15") := 2 (op("artanh")(1/3, 16) + 1/1556536958635546440) ; op("ln3Lo15") := op("ln2Lo15") + 2 op("artanh")(1/5, 11) ; op("ln3Hi15") := op("ln2Hi15") + 2 (op("artanh")(1/5, 11) + 1/7152557373046875000)
@basis D.BT.3.1, D.BT.1.1
@math The compact ten-digit pi bracket is pi10Lo = 31415926535/10^10 < pi < pi10Hi = 31415926536/10^10 and the fifteen-digit bracket is piLoT = 3141592653589793/10^15 < pi < piHiT = 3141592653589794/10^15. The Machin composites piLo15 = 16 atan(1/5,11) - 4 atan(1/239,4) and piHi15 = 16 atan(1/5,12) - 4 atan(1/239,3) sit strictly inside both brackets. The artanh composites ln2Lo15 = 2 artanh(1/3,16), ln2Hi15, ln3Lo15 and ln3Hi15 sit strictly inside their fifteen-digit targets. The cleared inverse-alpha 1/alpha_0 = 48 pi / ln 3 is trapped in the twelve-digit window (137260841634/10^9, 137260841635/10^9) through a0Lo ln3HiT < 48 piLoT and 48 piHiT < a0Hi ln3LoT.
@phys Machin's 16 atan(1/5) - 4 atan(1/239) and the artanh expansions ln 2 = 2 artanh(1/3), ln 3 = ln 2 + 2 artanh(1/5) are the analytic routes; partial sums at N = 11/12 (atan 1/5), N = 3/4 (atan 1/239), N = 16 (artanh 1/3) and N = 11 + geometric tail (artanh 1/5). All multiples are cleared so no qInv appears; the kernel decides each cross-multiplication on the gcd-reduced emitted literals.
@decl Qubiticks.QB14.pi10Lo
@decl Qubiticks.QB14.pi10Hi
@decl Qubiticks.QB14.piLoT
@decl Qubiticks.QB14.piHiT
@decl Qubiticks.QB14.piLo15
@decl Qubiticks.QB14.piHi15
@decl Qubiticks.QB14.ln2LoT
@decl Qubiticks.QB14.ln2HiT
@decl Qubiticks.QB14.ln2Lo15
@decl Qubiticks.QB14.ln2Hi15
@decl Qubiticks.QB14.ln3LoT
@decl Qubiticks.QB14.ln3HiT
@decl Qubiticks.QB14.ln3Lo15
@decl Qubiticks.QB14.ln3Hi15
@decl Qubiticks.QB14.a0Lo
@decl Qubiticks.QB14.a0Hi
@decl Qubiticks.QB14.a5lo11
@decl Qubiticks.QB14.a5hi12
@decl Qubiticks.QB14.a239lo3
@decl Qubiticks.QB14.a239hi4
@decl Qubiticks.QB14.art21_16
@decl Qubiticks.QB14.art51_11
@decl Qubiticks.QB14.tail1_16
@decl Qubiticks.QB14.tail5_11

@block T.QB.14.1 | Machin Pi and Artanh Logs | Theorem | Math
@stmt op("piLoT") < op("piLo15") and op("piLo15") < op("piHi15") and op("piHi15") < op("piHiT") ; op("pi10Lo") < op("piLo15") and op("piHi15") < op("pi10Hi") ; op("ln2LoT") < op("ln2Lo15") and op("ln2Lo15") < op("ln2Hi15") and op("ln2Hi15") < op("ln2HiT") ; op("ln3LoT") < op("ln3Lo15") and op("ln3Lo15") < op("ln3Hi15") and op("ln3Hi15") < op("ln3HiT") ; op("a0Lo") op("ln3HiT") < 48 op("piLoT") and 48 op("piHiT") < op("a0Hi") op("ln3LoT") ; 16 op("a5lo11") - 4 op("a239hi4") approx op("piLo15") ; 16 op("a5hi12") - 4 op("a239lo3") approx op("piHi15") ; 2 op("art21_16") approx op("ln2Lo15") ; 2 (op("art21_16") + op("tail1_16")) approx op("ln2Hi15") ; op("ln2Lo15") + 2 op("art51_11") approx op("ln3Lo15") ; op("ln2Hi15") + 2 (op("art51_11") + op("tail5_11")) approx op("ln3Hi15")
@basis T.BT.3.1, D.BT.3.1, D.QB.14.1, D.BT.1.1
@math The fifteen-digit enclosures for pi, ln 2 and ln 3 are certified: piLoT < piLo15 < piHi15 < piHiT, ln2LoT < ln2Lo15 < ln2Hi15 < ln2HiT and ln3LoT < ln3Lo15 < ln3Hi15 < ln3HiT. The outward ten-digit pi bracket pi10Lo < piLo15 and piHi15 < pi10Hi holds. The cleared inverse-alpha cross-products a0Lo ln3HiT < 48 piLoT and 48 piHiT < a0Hi ln3LoT certify 1/alpha_0 inside (137260841634/10^9, 137260841635/10^9). The chain step identities tie each composite to its partial-sum constituents.
@phys All constants are exact gcd-reduced integer fractions emitted by the untrusted Julia oracle; Lean's kernel re-decides every strict-order and rational-equality cross-multiplication, so no decimal rounding or reciprocal is ever trusted.
@proof op("piLoT") < op("piLo15") ; op("piLo15") < op("piHi15") ; op("piHi15") < op("piHiT") ; op("pi10Lo") < op("piLo15") ; op("piHi15") < op("pi10Hi") | [D.QB.14.1, D.BT.1.1]
@proof op("ln2LoT") < op("ln2Lo15") ; op("ln2Lo15") < op("ln2Hi15") ; op("ln2Hi15") < op("ln2HiT") ; op("ln3LoT") < op("ln3Lo15") ; op("ln3Lo15") < op("ln3Hi15") ; op("ln3Hi15") < op("ln3HiT") | [D.QB.14.1, D.BT.1.1]
@proof op("a0Lo") op("ln3HiT") < 48 op("piLoT") ; 48 op("piHiT") < op("a0Hi") op("ln3LoT") | [D.QB.14.1, D.BT.1.1]
@proof 16 op("a5lo11") - 4 op("a239hi4") approx op("piLo15") ; 16 op("a5hi12") - 4 op("a239lo3") approx op("piHi15") ; 2 op("art21_16") approx op("ln2Lo15") ; 2 (op("art21_16") + op("tail1_16")) approx op("ln2Hi15") ; op("ln2Lo15") + 2 op("art51_11") approx op("ln3Lo15") ; op("ln2Hi15") + 2 (op("art51_11") + op("tail5_11")) approx op("ln3Hi15") | [D.QB.14.1, D.BT.3.1, D.BT.1.1]
@decl Qubiticks.QB14.QB14_machin_pi_and_artanh_logs

@block D.QB.14.2 | Epsilon and the Cleared Dressing | Definition | Math
@type op("deltaL"), op("theaLo"), op("theaHi"), op("c6theaLo"), op("c5theaHi"), op("epsLo"), op("epsHi"), op("eps10Lo"), op("eps10Hi"), op("numG"), op("denG"), op("oneG"), op("ar1"), op("ar2") : bb(Q)[i]
@semantics op("deltaL") := 2/9 ; op("theaLo") := op("pi10Lo")/6 - op("deltaL") ; op("theaHi") := op("pi10Hi")/6 - op("deltaL") ; op("c6theaLo") := op("cosSum")(6, op("theaLo")) ; op("c5theaHi") := op("cosSum")(5, op("theaHi")) ; op("epsLo") := (1 - op("c6theaLo"))/4 ; op("epsHi") := (1 - op("c5theaHi"))/4 ; op("numG")(e) := 701 - e ; op("denG")(e) := (e+1)(e+625)(e+676) ; op("oneG")(e) := op("denG")(e) + op("numG")(e) ; op("ar1") := 1370360201/10^7 ; op("ar2") := 1370360202/10^7
@basis D.BT.3.2, D.QB.2.4, D.BT.1.1
@math The electron angle is theta_e in [pi10Lo/6 - 2/9, pi10Hi/6 - 2/9]. The even partial c6theaLo = cosSum 6 theaLo is an upper cosine bound and the odd partial c5theaHi = cosSum 5 theaHi is a lower cosine bound on that interval. The epsilon shares are epsLo = (1 - c6theaLo)/4 and epsHi = (1 - c5theaHi)/4, and the ten-digit bracket eps10Lo = 1126780380/10^11 < eps_e < eps10Hi = 1126780381/10^11 is certified. The AR dressing is numG(e) = 701 - e over denG(e) = (e+1)(e+625)(e+676), cleared to the division-free factor oneG(e) = denG + numG.
@phys (701 - e)/((e+1)(e+625)(e+676)) is the Stratum-1 algebraic evaluation of the Stratum-2 BO13 carrier formula; stated only as a cleared rational function, with the AR enclosure proved by pure cross-multiplication and zero CODATA input. Zero qInv, zero floats. The numG(e)/denG(e) cleared rational function is the Stratum-1 evaluation of the BO13 carrier, algebraically linked in T.BO.14.2 and derived from the literal chiral AR-Dirac carrier operator of T.BO.17.1; the angle parameter pi/6 - 2/9 matches the Stratum-3 LP2 schedule, and deltaL is wired internally to QB2.deltaL (D.QB.2.4).
@decl Qubiticks.QB14.deltaL
@decl Qubiticks.QB14.theaLo
@decl Qubiticks.QB14.theaHi
@decl Qubiticks.QB14.c6theaLo
@decl Qubiticks.QB14.c5theaHi
@decl Qubiticks.QB14.epsLo
@decl Qubiticks.QB14.epsHi
@decl Qubiticks.QB14.eps10Lo
@decl Qubiticks.QB14.eps10Hi
@decl Qubiticks.QB14.numG
@decl Qubiticks.QB14.denG
@decl Qubiticks.QB14.oneG
@decl Qubiticks.QB14.ar1
@decl Qubiticks.QB14.ar2

@block T.QB.14.2 | Epsilon-E and Dressed Inverse-Alpha | Theorem | Math
@stmt op("theaLo") approx op("pi10Lo")/6 - 2/9 and op("theaHi") approx op("pi10Hi")/6 - 2/9 ; op("cosSum")(6, op("theaLo")) approx op("c6theaLo") and op("cosSum")(5, op("theaHi")) approx op("c5theaHi") ; op("epsLo") approx (1 - op("c6theaLo"))/4 and op("epsHi") approx (1 - op("c5theaHi"))/4 ; op("eps10Lo") < op("epsLo") and op("epsLo") < op("epsHi") and op("epsHi") < op("eps10Hi") ; op("ar1") op("ln3HiT") op("oneG")(op("eps10Lo")) < 48 op("piLoT") op("denG")(op("eps10Lo")) ; 48 op("piHiT") op("denG")(op("eps10Hi")) < op("ar2") op("ln3LoT") op("oneG")(op("eps10Hi")) ; op("cosSum")(5, op("theaHi")) <= op("cos")(op("theaHi")) and op("cos")(op("theaLo")) <= op("cosSum")(6, op("theaLo"))
@basis D.QB.14.2, D.QB.14.1, D.BT.3.2, T.BT.3.2, D.QB.2.4, D.BT.1.1
@math The electron epsilon sits strictly inside (1126780380/10^11, 1126780381/10^11): eps10Lo < epsLo < epsHi < eps10Hi, where epsLo and epsHi are built from the even upper and odd lower cosSum partials of cos on the theta_e interval. The dressed inverse-alpha 1/alpha_AR is certified division-free: ar1 ln3HiT (denG + numG)(eps10Lo) < 48 piLoT denG(eps10Lo) and 48 piHiT denG(eps10Hi) < ar2 ln3LoT (denG + numG)(eps10Hi), placing 1/alpha_AR strictly inside (1370360201/10^7, 1370360202/10^7).
@phys The cosSum 5 (odd, lower) and cosSum 6 (even, upper) chains lift onto the cosine cut through the committed BT3a brackets btsr_cos_low and btsr_cos_high: cosSum 5 theaHi <= cos(theaHi) and cos(theaLo) <= cosSum 6 theaLo. The AR result needs zero CODATA input; the dressing is only the cleared rational function. The numG(e)/denG(e) cleared rational function is the Stratum-1 evaluation of the BO13 carrier, algebraically linked in T.BO.14.2 and derived from the literal chiral AR-Dirac carrier operator of T.BO.17.1; the angle parameter pi/6 - 2/9 matches the Stratum-3 LP2 schedule, and zero CODATA input enters.
@proof op("theaLo") approx op("pi10Lo")/6 - 2/9 ; op("theaHi") approx op("pi10Hi")/6 - 2/9 ; op("cosSum")(6, op("theaLo")) approx op("c6theaLo") ; op("cosSum")(5, op("theaHi")) approx op("c5theaHi") | [D.QB.14.2, D.QB.14.1, D.BT.1.1]
@proof op("epsLo") approx (1 - op("c6theaLo"))/4 ; op("epsHi") approx (1 - op("c5theaHi"))/4 ; op("eps10Lo") < op("epsLo") ; op("epsLo") < op("epsHi") ; op("epsHi") < op("eps10Hi") | [D.QB.14.2, D.BT.1.1]
@proof op("ar1") op("ln3HiT") op("oneG")(op("eps10Lo")) < 48 op("piLoT") op("denG")(op("eps10Lo")) ; 48 op("piHiT") op("denG")(op("eps10Hi")) < op("ar2") op("ln3LoT") op("oneG")(op("eps10Hi")) | [D.QB.14.2, D.QB.14.1, D.BT.1.1]
@proof op("cLe")(op("ofRat")(op("c5theaHi")), op("cosRatCut")(op("theaHi"))) ; op("cLe")(op("cosRatCut")(op("theaLo")), op("ofRat")(op("c6theaLo"))) | [D.QB.14.2, D.BT.3.2, D.BT.2.2]
@decl Qubiticks.QB14.QB14_eps_e_and_dressed_inv_alpha

@block D.QB.14.3 | Sqrt-Three and Tripod Roots | Definition | Math
@type op("deltaQ"), op("r3Lo"), op("r3Hi"), op("au1Lo"), op("au1Hi"), op("au2Lo"), op("au2Hi"), op("c6au1Lo"), op("c5au1Hi"), op("c6au2Lo"), op("c5au2Hi"), op("z1Lo"), op("z1Hi"), op("z2Lo"), op("z2Hi"), op("oneOver252"), op("q2136"), op("q2138"), op("q24338"), op("q24340") : bb(Q)[i]
@semantics op("deltaQ") := 2/27 ; op("r3Lo") := 1732050807/10^9 ; op("r3Hi") := 1732050808/10^9 ; op("au1Lo") := op("pi10Lo")/3 - op("deltaQ") ; op("au1Hi") := op("pi10Hi")/3 - op("deltaQ") ; op("au2Lo") := op("pi10Lo")/3 + op("deltaQ") ; op("au2Hi") := op("pi10Hi")/3 + op("deltaQ") ; op("c6au1Lo") := op("cosSum")(6, op("au1Lo")) ; op("c5au1Hi") := op("cosSum")(5, op("au1Hi")) ; op("c6au2Lo") := op("cosSum")(6, op("au2Lo")) ; op("c5au2Hi") := op("cosSum")(5, op("au2Hi")) ; op("z1Lo") := 1 - op("r3Hi") op("c6au1Lo") - 1/252 ; op("z1Hi") := 1 - op("r3Lo") op("c5au1Hi") - 1/252 ; op("z2Lo") := 1 - op("r3Hi") op("c6au2Lo") - 1/252 ; op("z2Hi") := 1 - op("r3Lo") op("c5au2Hi") - 1/252
@basis D.BT.3.2, D.QB.2.4, D.BT.1.1
@math The sqrt 3 bounds r3Lo = 1732050807/10^9 and r3Hi = 1732050808/10^9 satisfy r3Lo^2 < 3 < r3Hi^2. The tripod arguments are pi/3 minus deltaQ = 2/27 (up: au1Lo, au1Hi) and pi/3 plus deltaQ (charm: au2Lo, au2Hi). The root shares are z_u = 1 - r3 cos(pi/3 plus or minus deltaQ) - 1/252, evaluated at both endpoints with the even (lower cosine) and odd (upper cosine) partials.
@phys This provides the Stratum-1 kernel-certified provenance for the benchmark shares 2137/100000 (up) and 24339/100000 (charm) evaluated in LP6. Empirical Comparison: the exact rational shares evaluated at Stratum 1 are delta_q = 2/27 (QB2.deltaQ), the tripod angles pi/3 plus or minus delta_q (the T.QB.13.3 Koide tripod angles), and 1/252 = (1/6)/(2 dot.c 3 dot.c 7), the exact rational share matched to the Stratum-4 T.HD.4.1 up-quark neutral-current shift -g_V(u)/(2 N_c (k+1)); the shift is pre-bracketed at Stratum 1 so the higher strata consume its kernel certificate without upward imports.
@decl Qubiticks.QB14.deltaQ
@decl Qubiticks.QB14.r3Lo
@decl Qubiticks.QB14.r3Hi
@decl Qubiticks.QB14.au1Lo
@decl Qubiticks.QB14.au1Hi
@decl Qubiticks.QB14.au2Lo
@decl Qubiticks.QB14.au2Hi
@decl Qubiticks.QB14.c6au1Lo
@decl Qubiticks.QB14.c5au1Hi
@decl Qubiticks.QB14.c6au2Lo
@decl Qubiticks.QB14.c5au2Hi
@decl Qubiticks.QB14.z1Lo
@decl Qubiticks.QB14.z1Hi
@decl Qubiticks.QB14.z2Lo
@decl Qubiticks.QB14.z2Hi
@decl Qubiticks.QB14.oneOver252
@decl Qubiticks.QB14.q2136
@decl Qubiticks.QB14.q2138
@decl Qubiticks.QB14.q24338
@decl Qubiticks.QB14.q24340

@block T.QB.14.3 | Sqrt-Three and Tripod Root Certificates | Theorem | Math
@stmt op("r3Lo") op("r3Lo") < 3 and 3 < op("r3Hi") op("r3Hi") ; op("au1Lo") approx op("pi10Lo")/3 - 2/27 and op("au1Hi") approx op("pi10Hi")/3 - 2/27 ; op("au2Lo") approx op("pi10Lo")/3 + 2/27 and op("au2Hi") approx op("pi10Hi")/3 + 2/27 ; op("cosSum")(6, op("au1Lo")) approx op("c6au1Lo") and op("cosSum")(5, op("au1Hi")) approx op("c5au1Hi") and op("cosSum")(6, op("au2Lo")) approx op("c6au2Lo") and op("cosSum")(5, op("au2Hi")) approx op("c5au2Hi") ; op("z1Lo") approx 1 - op("r3Hi") op("c6au1Lo") - 1/252 and op("z1Hi") approx 1 - op("r3Lo") op("c5au1Hi") - 1/252 and op("z2Lo") approx 1 - op("r3Hi") op("c6au2Lo") - 1/252 and op("z2Hi") approx 1 - op("r3Lo") op("c5au2Hi") - 1/252 ; 2136/10^5 < op("z1Lo") and op("z1Lo") < op("z1Hi") and op("z1Hi") < 2138/10^5 ; 24338/10^5 < op("z2Lo") and op("z2Lo") < op("z2Hi") and op("z2Hi") < 24340/10^5 ; op("cosSum")(5, op("au1Hi")) <= op("cos")(op("au1Hi")) and op("cos")(op("au1Lo")) <= op("cosSum")(6, op("au1Lo")) and op("cosSum")(5, op("au2Hi")) <= op("cos")(op("au2Hi")) and op("cos")(op("au2Lo")) <= op("cosSum")(6, op("au2Lo"))
@basis D.QB.14.3, D.QB.14.1, D.BT.3.2, T.BT.3.2, D.QB.2.4, D.BT.1.1
@math The sqrt 3 bounds r3Lo = 1732050807/10^9 and r3Hi = 1732050808/10^9 certify r3Lo^2 < 3 < r3Hi^2. The tripod arguments are pi/3 - 2/27 (up: au1Lo = pi10Lo/3 - 2/27 to au1Hi = pi10Hi/3 - 2/27) and pi/3 + 2/27 (charm: au2Lo, au2Hi). The root shares are z_u = 1 - r3 cos(pi/3 plus or minus deltaQ) - 1/252, evaluated at both endpoints with the even lower and odd upper cosSum partials. The benchmark enclosures 2136/10^5 < z_u at 1 < 2138/10^5 and 24338/10^5 < z_u at 2 < 24340/10^5 are certified kernel-side, providing the provenance for the LP6 shares 2137/100000 and 24339/100000.
@phys This is the LP6 provenance closure: the shares match the benchmark 2137/100000 and 24339/100000 used upstream, now backed by a kernel-certified cosRatCut sandwich on the actual pi/3 - delta_q intervals. The four cut lifts use the committed BT3a brackets btsr_cos_low / btsr_cos_high. Empirical Comparison: the exact rational shares evaluated at Stratum 1 are delta_q = 2/27 (QB2.deltaQ), the tripod angles pi/3 plus or minus delta_q (the T.QB.13.3 Koide tripod angles), and 1/252 = (1/6)/(2 dot.c 3 dot.c 7), the exact rational share matched to the Stratum-4 T.HD.4.1 up-quark neutral-current shift -g_V(u)/(2 N_c (k+1)); the shift is pre-bracketed at Stratum 1 so the higher strata consume its kernel certificate without upward imports.
@proof op("r3Lo") op("r3Lo") < 3 and 3 < op("r3Hi") op("r3Hi") | [D.QB.14.3, D.BT.1.1]
@proof op("au1Lo") approx op("pi10Lo")/3 - 2/27 ; op("au1Hi") approx op("pi10Hi")/3 - 2/27 ; op("au2Lo") approx op("pi10Lo")/3 + 2/27 ; op("au2Hi") approx op("pi10Hi")/3 + 2/27 | [D.QB.14.3, D.QB.14.1, D.BT.1.1]
@proof op("cosSum")(6, op("au1Lo")) approx op("c6au1Lo") ; op("cosSum")(5, op("au1Hi")) approx op("c5au1Hi") ; op("cosSum")(6, op("au2Lo")) approx op("c6au2Lo") ; op("cosSum")(5, op("au2Hi")) approx op("c5au2Hi") | [D.QB.14.3, D.BT.3.2, D.BT.1.1]
@proof op("z1Lo") approx 1 - op("r3Hi") op("c6au1Lo") - 1/252 ; op("z1Hi") approx 1 - op("r3Lo") op("c5au1Hi") - 1/252 ; op("z2Lo") approx 1 - op("r3Hi") op("c6au2Lo") - 1/252 ; op("z2Hi") approx 1 - op("r3Lo") op("c5au2Hi") - 1/252 ; 2136/10^5 < op("z1Lo") ; op("z1Lo") < op("z1Hi") ; op("z1Hi") < 2138/10^5 ; 24338/10^5 < op("z2Lo") ; op("z2Lo") < op("z2Hi") ; op("z2Hi") < 24340/10^5 | [D.QB.14.3, D.QB.14.1, D.BT.1.1]
@proof op("cLe")(op("ofRat")(op("cosSum")(5, op("au1Hi"))), op("cosRatCut")(op("au1Hi"))) ; op("cLe")(op("cosRatCut")(op("au1Lo")), op("ofRat")(op("cosSum")(6, op("au1Lo")))) ; op("cLe")(op("ofRat")(op("cosSum")(5, op("au2Hi"))), op("cosRatCut")(op("au2Hi"))) ; op("cLe")(op("cosRatCut")(op("au2Lo")), op("ofRat")(op("cosSum")(6, op("au2Lo")))) | [D.QB.14.3, D.BT.3.2, D.BT.2.2]
@decl Qubiticks.QB14.QB14_sqrt3_and_tripod_root_certificates

-/

end QB14

end Qubiticks
