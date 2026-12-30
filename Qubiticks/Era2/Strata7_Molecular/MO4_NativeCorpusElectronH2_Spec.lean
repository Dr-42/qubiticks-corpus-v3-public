import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era2.Strata5_Atomic.AT5_HeliumScreeningAndCusp_Spec
import Qubiticks.Era2.Strata7_Molecular.MO2_ParaH2TwoCenterSinglet_Spec

/-!
Era 2 - Strata 7 (Molecular) - MO.4 - the native corpus-electron H2:
SPEC (definitions and statements).

Pure RatV3, Int and Nat algebra for the native one-corpus-electron H2+ virial
bond well and the native two-corpus-electron Weinbaum CI H2 well. The alternating
e^{-1/2} and e^{-1/10} partial sums are exact rationals built from rational
terms; the virial and CI forms are strictly cleared, division-free polynomials;
the exchange brackets are the certified Sugiura witnesses checked by
compute/src/GenMO4Certificates.jl. Zero floats, zero division, zero square roots.

  MO4_h2plus_native_virial_bond_well_stmt
        the alternating-series bracket for e^{-1/2}, the coefficient signs of
        the Finkelstein-Horowitz virial forms at rho = 2, 5/2, 3, V_lo < V_hi < 0,
        the strict covalent binding chains and the bond-length brackets.
  MO4_weinbaum_ci_virial_and_dissociation_law_stmt
        the exact Weinbaum overlap limits Sc(0), Sc(1), Sc(-1), the dissociation
        specialization with E* = -1, the RHF fixed-exponent value -11/16 and the
        optimized -729/1024, and the strict ordering -1 < -729/1024 < -11/16.
  MO4_convexity_curvature_and_native_h2_well_stmt
        the universal three-point positive curvature of an interior bond well,
        the alternating-series bracket for e^{-1/10}, the four-corner native
        H2 (c = 1/4) Weinbaum enclosures at rho = 3/2, 17/10, 2, and the cleared
        three-point vibrational curvature enclosure.

Every def ending in _stmt below is proved by the theorem of the same name
without the _stmt suffix in MO4_NativeCorpusElectronH2_Proofs.lean.
-/

namespace Qubiticks

namespace MO4

open Qubiticks

/-! ## A. alternating series, power and the H2+ virial forms -/

/-- The signed k-th term of the e^{-1/2} alternating series, -1/(2^k k!). -/
def halfTerm : Nat → RatV3
  | 0 => qOne
  | 1 => (⟨-1, 2, by decide⟩ : RatV3)
  | 2 => (⟨1, 8, by decide⟩ : RatV3)
  | 3 => (⟨-1, 48, by decide⟩ : RatV3)
  | 4 => (⟨1, 384, by decide⟩ : RatV3)
  | 5 => (⟨-1, 3840, by decide⟩ : RatV3)
  | 6 => (⟨1, 46080, by decide⟩ : RatV3)
  | 7 => (⟨-1, 645120, by decide⟩ : RatV3)
  | 8 => (⟨1, 10321920, by decide⟩ : RatV3)
  | 9 => (⟨-1, 185794560, by decide⟩ : RatV3)
  | 10 => (⟨1, 3715891200, by decide⟩ : RatV3)
  | 11 => (⟨-1, 81749606400, by decide⟩ : RatV3)
  | 12 => (⟨1, 1961990553600, by decide⟩ : RatV3)
  | _ => qZero

/-- The n-th partial sum sum_{k=0}^{n} (-1)^k/(2^k k!). -/
def expNegHalf : Nat → RatV3
  | 0 => halfTerm 0
  | n + 1 => qAdd (expNegHalf n) (halfTerm (n + 1))

/-- The signed k-th term of the e^{-1/10} alternating series, -1/(10^k k!). -/
def tenthTerm : Nat → RatV3
  | 0 => qOne
  | 1 => (⟨-1, 10, by decide⟩ : RatV3)
  | 2 => (⟨1, 200, by decide⟩ : RatV3)
  | 3 => (⟨-1, 6000, by decide⟩ : RatV3)
  | 4 => (⟨1, 240000, by decide⟩ : RatV3)
  | 5 => (⟨-1, 12000000, by decide⟩ : RatV3)
  | 6 => (⟨1, 720000000, by decide⟩ : RatV3)
  | 7 => (⟨-1, 50400000000, by decide⟩ : RatV3)
  | 8 => (⟨1, 4032000000000, by decide⟩ : RatV3)
  | 9 => (⟨-1, 362880000000000, by decide⟩ : RatV3)
  | _ => qZero

/-- The n-th partial sum sum_{k=0}^{n} (-1)^k/(10^k k!). -/
def expNegTenth : Nat → RatV3
  | 0 => tenthTerm 0
  | n + 1 => qAdd (expNegTenth n) (tenthTerm (n + 1))

/-- Rational power share a^n. -/
def qPow (a : RatV3) : Nat → RatV3
  | 0 => qOne
  | n + 1 => qMul (qPow a n) a

/-- The lower eight-digit bracket 60653065/10^8 for e^{-1/2}. -/
def uLo : RatV3 := ⟨60653065, 100000000, by decide⟩

/-- The upper eight-digit bracket 60653066/10^8 for e^{-1/2}. -/
def uHi : RatV3 := ⟨60653066, 100000000, by decide⟩

/-- The lower eight-digit bracket 90483741/10^8 for e^{-1/10}. -/
def e10Lo : RatV3 := ⟨90483741, 100000000, by decide⟩

/-- The upper eight-digit bracket 90483742/10^8 for e^{-1/10}. -/
def e10Hi : RatV3 := ⟨90483742, 100000000, by decide⟩

/-- e1 at rho = 2 from the lower bracket uLo^4. -/
def e2Lo : RatV3 := qPow uLo 4

/-- e1 at rho = 2 from the upper bracket uHi^4. -/
def e2Hi : RatV3 := qPow uHi 4

/-- e1 at rho = 5/2 from the lower bracket uLo^5. -/
def e25Lo : RatV3 := qPow uLo 5

/-- e1 at rho = 5/2 from the upper bracket uHi^5. -/
def e25Hi : RatV3 := qPow uHi 5

/-- e1 at rho = 3 from the lower bracket uLo^6. -/
def e3Lo : RatV3 := qPow uLo 6

/-- e1 at rho = 3 from the upper bracket uHi^6. -/
def e3Hi : RatV3 := qPow uHi 6

/-- The overlap form S at rho = 2, 13/3 e1. -/
def sR2 (e1 : RatV3) : RatV3 := qMul (⟨13, 3, by decide⟩ : RatV3) e1

/-- The kinetic form T at rho = 2, (1/2)(1 + 5/3 e1). -/
def tR2 (e1 : RatV3) : RatV3 := qMul qHalf (qAdd qOne (qMul (⟨5, 3, by decide⟩ : RatV3) e1))

/-- The potential form V at rho = 2, -1 + 3/2 e1^2 - 23/6 e1. -/
def vR2 (e1 : RatV3) : RatV3 :=
  qAdd (qAdd (qNeg qOne) (qMul (⟨3, 2, by decide⟩ : RatV3) (qMul e1 e1)))
       (qMul (⟨-23, 6, by decide⟩ : RatV3) e1)

/-- The overlap form S at rho = 5/2, 67/12 e1. -/
def sR25 (e1 : RatV3) : RatV3 := qMul (⟨67, 12, by decide⟩ : RatV3) e1

/-- The kinetic form T at rho = 5/2, (1/2)(1 + 17/12 e1). -/
def tR25 (e1 : RatV3) : RatV3 := qMul qHalf (qAdd qOne (qMul (⟨17, 12, by decide⟩ : RatV3) e1))

/-- The potential form V at rho = 5/2, -1 + 7/5 e1^2 - 143/30 e1. -/
def vR25 (e1 : RatV3) : RatV3 :=
  qAdd (qAdd (qNeg qOne) (qMul (⟨7, 5, by decide⟩ : RatV3) (qMul e1 e1)))
       (qMul (⟨-143, 30, by decide⟩ : RatV3) e1)

/-- The overlap form S at rho = 3, 7 e1. -/
def sR3 (e1 : RatV3) : RatV3 := qMul (⟨7, 1, by decide⟩ : RatV3) e1

/-- The kinetic form T at rho = 3, (1/2)(1 + e1). -/
def tR3 (e1 : RatV3) : RatV3 := qMul qHalf (qAdd qOne e1)

/-- The potential form V at rho = 3, -1 + 4/3 e1^2 - 17/3 e1. -/
def vR3 (e1 : RatV3) : RatV3 :=
  qAdd (qAdd (qNeg qOne) (qMul (⟨4, 3, by decide⟩ : RatV3) (qMul e1 e1)))
       (qMul (⟨-17, 3, by decide⟩ : RatV3) e1)

def s2Lo : RatV3 := sR2 e2Lo
def s2Hi : RatV3 := sR2 e2Hi
def t2Lo : RatV3 := tR2 e2Lo
def t2Hi : RatV3 := tR2 e2Hi
def v2Lo : RatV3 := vR2 e2Hi
def v2Hi : RatV3 := vR2 e2Lo

def s25Lo : RatV3 := sR25 e25Lo
def s25Hi : RatV3 := sR25 e25Hi
def t25Lo : RatV3 := tR25 e25Lo
def t25Hi : RatV3 := tR25 e25Hi
def v25Lo : RatV3 := vR25 e25Hi
def v25Hi : RatV3 := vR25 e25Lo

def s3Lo : RatV3 := sR3 e3Lo
def s3Hi : RatV3 := sR3 e3Hi
def t3Lo : RatV3 := tR3 e3Lo
def t3Hi : RatV3 := tR3 e3Hi
def v3Lo : RatV3 := vR3 e3Hi
def v3Hi : RatV3 := vR3 e3Lo

/-- The H2+ native virial bond-well statement: the alternating bracket, the
monotonicity signs, and the strict energy and bond-length enclosures. -/
def MO4_h2plus_native_virial_bond_well_stmt : Prop :=
qLt uLo (expNegHalf 11) ∧
  qLt (expNegHalf 11) (expNegHalf 12) ∧
  qLt (expNegHalf 12) uHi ∧
  qLt qZero (⟨5, 3, by decide⟩ : RatV3) ∧ qLt qZero (⟨17, 12, by decide⟩ : RatV3) ∧
  qLt qZero qOne ∧
  qLt qZero (⟨3, 2, by decide⟩ : RatV3) ∧ qLt qZero (⟨7, 5, by decide⟩ : RatV3) ∧
  qLt qZero (⟨4, 3, by decide⟩ : RatV3) ∧
  qLt (⟨-23, 6, by decide⟩ : RatV3) qZero ∧ qLt (⟨-143, 30, by decide⟩ : RatV3) qZero ∧
  qLt (⟨-17, 3, by decide⟩ : RatV3) qZero ∧
  qLt v2Lo v2Hi ∧ qLt v2Hi qZero ∧
  qLt v25Lo v25Hi ∧ qLt v25Hi qZero ∧
  qLt v3Lo v3Hi ∧ qLt v3Hi qZero ∧
  qLt (qNeg (qMul v25Hi v25Hi)) (qMul (⟨-586, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t25Hi (qAdd qOne s25Hi)))) ∧
  qLt (⟨-586, 1000, by decide⟩ : RatV3) (⟨-578, 1000, by decide⟩ : RatV3) ∧
  qLt (qMul (⟨-578, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t3Lo (qAdd qOne s3Lo)))) (qNeg (qMul v3Lo v3Lo)) ∧
  qLt (qNeg (qMul v3Hi v3Hi)) (qMul (⟨-577, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t3Hi (qAdd qOne s3Hi)))) ∧
  qLt (⟨-577, 1000, by decide⟩ : RatV3) (⟨-572, 1000, by decide⟩ : RatV3) ∧
  qLt (qMul (⟨-572, 1000, by decide⟩ : RatV3) (qMul (qOfInt 4) (qMul t2Lo (qAdd qOne s2Lo)))) (qNeg (qMul v2Lo v2Lo)) ∧
  qLt (qMul (qOfInt 4) t2Hi) (qMul (⟨165, 100, by decide⟩ : RatV3) (qNeg v2Lo)) ∧
  qLt (⟨165, 100, by decide⟩ : RatV3) (⟨201, 100, by decide⟩ : RatV3) ∧
  qLt (qMul (⟨201, 100, by decide⟩ : RatV3) (qNeg v25Hi)) (qMul (qOfInt 5) t25Lo) ∧
  qLt (qMul (qOfInt 5) t25Hi) (qMul (⟨203, 100, by decide⟩ : RatV3) (qNeg v25Lo)) ∧
  qLt (⟨203, 100, by decide⟩ : RatV3) (⟨246, 100, by decide⟩ : RatV3) ∧
  qLt (qMul (⟨246, 100, by decide⟩ : RatV3) (qNeg v3Hi)) (qMul (qOfInt 6) t3Lo)

/-! ## B. the Weinbaum CI forms and the dissociation law -/

/-- The Weinbaum diagonal overlap 1 + S^2. -/
def S11 (S : RatV3) : RatV3 := qAdd qOne (qMul S S)

/-- The Weinbaum off-diagonal overlap 2 S. -/
def S12 (S : RatV3) : RatV3 := qMul (qOfInt 2) S

/-- The c-committed symmetric overlap S11 (1 + c^2) + 2 c S12. -/
def Sc (S c : RatV3) : RatV3 :=
  qAdd (qMul (S11 S) (qAdd qOne (qMul c c))) (qMul (qMul (qOfInt 2) c) (S12 S))

/-- The diagonal kinetic numerator 2 (Taa + S Tab). -/
def T11 (S Taa Tab : RatV3) : RatV3 := qMul (qOfInt 2) (qAdd Taa (qMul S Tab))

/-- The off-diagonal kinetic numerator 2 (S Taa + Tab). -/
def T12 (S Taa Tab : RatV3) : RatV3 := qMul (qOfInt 2) (qAdd (qMul S Taa) Tab)

/-- The c-committed kinetic numerator T11 (1 + c^2) + 2 c T12. -/
def TcNum (S Taa Tab c : RatV3) : RatV3 :=
  qAdd (qMul (T11 S Taa Tab) (qAdd qOne (qMul c c)))
       (qMul (qMul (qOfInt 2) c) (T12 S Taa Tab))

/-- The diagonal potential numerator with the exchange J_ab. -/
def V11 (S Vaa Vab Jab Kab rInv : RatV3) : RatV3 :=
  qAdd (qAdd (qMul (qOfInt 2) (qAdd Vaa (qMul S Vab))) (qAdd Jab Kab))
       (qMul (S11 S) rInv)

/-- The second diagonal potential numerator with J_aa. -/
def V22 (S Vaa Vab Jaa Kab rInv : RatV3) : RatV3 :=
  qAdd (qAdd (qMul (qOfInt 2) (qAdd Vaa (qMul S Vab))) (qAdd Jaa Kab))
       (qMul (S11 S) rInv)

/-- The off-diagonal potential numerator 2 (S Vaa + Vab) + 2 Lab + S12 rInv. -/
def V12 (S Vaa Vab Lab rInv : RatV3) : RatV3 :=
  qAdd (qAdd (qMul (qOfInt 2) (qAdd (qMul S Vaa) Vab)) (qMul (qOfInt 2) Lab))
       (qMul (S12 S) rInv)

/-- The c-committed potential numerator V11 + c^2 V22 + 2 c V12. -/
def VcNum (S Vaa Vab Jaa Jab Lab Kab rInv c : RatV3) : RatV3 :=
  qAdd (qAdd (V11 S Vaa Vab Jab Kab rInv)
             (qMul (qMul c c) (V22 S Vaa Vab Jaa Kab rInv)))
       (qMul (qMul (qOfInt 2) c) (V12 S Vaa Vab Lab rInv))

/-- The dissociation specialization: covalent overlap zero. -/
def scD0 : RatV3 := Sc qZero qZero

/-- The dissociation specialization: covalent kinetic numerator. -/
def tcD0 : RatV3 := TcNum qZero qHalf qZero qZero

/-- The dissociation specialization: covalent potential numerator. -/
def vcD0 : RatV3 := VcNum qZero (qNeg qOne) qZero AT5.q5_8 qZero qZero qZero qZero qZero

/-- The dissociation specialization: RHF overlap. -/
def scD1 : RatV3 := Sc qZero qOne

/-- The dissociation specialization: RHF kinetic numerator. -/
def tcD1 : RatV3 := TcNum qZero qHalf qZero qOne

/-- The dissociation specialization: RHF potential numerator. -/
def vcD1 : RatV3 := VcNum qZero (qNeg qOne) qZero AT5.q5_8 qZero qZero qZero qZero qOne

/-- The Weinbaum CI virial and dissociation-law statement. -/
def MO4_weinbaum_ci_virial_and_dissociation_law_stmt : Prop :=
  (∀ S : RatV3,
    qEq (Sc S qZero) (S11 S) ∧
    qEq (Sc S qOne) (qMul (qOfInt 2) (qMul (qAdd qOne S) (qAdd qOne S))) ∧
    qEq (Sc S (qNeg qOne)) (qMul (qOfInt 2) (qMul (qSub qOne S) (qSub qOne S)))) ∧
  qEq scD0 qOne ∧
  qEq tcD0 qOne ∧
  qEq vcD0 (qNeg (qOfInt 2)) ∧
  qEq (qNeg (qMul vcD0 vcD0)) (qMul (qOfInt 4) (qMul tcD0 (qMul scD0 (qNeg qOne)))) ∧
  qEq scD1 (qOfInt 2) ∧
  qEq tcD1 (qOfInt 2) ∧
  qEq vcD1 (⟨-27, 8, by decide⟩ : RatV3) ∧
  qEq (qMul (qOfInt 2) (⟨-11, 16, by decide⟩ : RatV3)) (qSub (qOfInt 2) (⟨27, 8, by decide⟩ : RatV3)) ∧
  qEq (qNeg (qMul vcD1 vcD1)) (qMul (qOfInt 4) (qMul tcD1 (qMul scD1 (⟨-729, 1024, by decide⟩ : RatV3)))) ∧
  qLt (qNeg qOne) (⟨-729, 1024, by decide⟩ : RatV3) ∧
  qLt (⟨-729, 1024, by decide⟩ : RatV3) (⟨-11, 16, by decide⟩ : RatV3)

/-! ## C. three-point curvature and the native H2 well -/

/-- The three-point curvature numerator (E2 - E1)(R1 - R0) + (E0 - E1)(R2 - R1). -/
def curvNum (R0 R1 R2 E0 E1 E2 : RatV3) : RatV3 :=
  qAdd (qMul (qSub E2 E1) (qSub R1 R0)) (qMul (qSub E0 E1) (qSub R2 R1))

/-- The three-point curvature denominator (R2 - R0)(R2 - R1)(R1 - R0). -/
def curvDen (R0 R1 R2 : RatV3) : RatV3 :=
  qMul (qMul (qSub R2 R0) (qSub R2 R1)) (qSub R1 R0)

/-- The native H2 exchange brackets, lower/upper for rho = 3/2, 17/10, 2. -/
def kab15Lo : RatV3 := ⟨59367, 200000, by decide⟩
def kab15Hi : RatV3 := ⟨74209, 250000, by decide⟩
def kab17Lo : RatV3 := ⟨49517, 200000, by decide⟩
def kab17Hi : RatV3 := ⟨123793, 500000, by decide⟩
def kab20Lo : RatV3 := ⟨46039, 250000, by decide⟩
def kab20Hi : RatV3 := ⟨184157, 1000000, by decide⟩

/-- e^{-R} brackets at rho = 3/2 from e10^15, at 17/10 from e10^17, at 2 from e10^20. -/
def e15Lo : RatV3 := qPow e10Lo 15
def e15Hi : RatV3 := qPow e10Hi 15
def e17Lo : RatV3 := qPow e10Lo 17
def e17Hi : RatV3 := qPow e10Hi 17
def e20Lo : RatV3 := qPow e10Lo 20
def e20Hi : RatV3 := qPow e10Hi 20

/-- The two-center overlap S(R, e1) = (1 + R + R^2/3) e1. -/
def hS (R e1 : RatV3) : RatV3 :=
  qMul (qAdd qOne (qAdd R (qMul (qMul R R) qThird))) e1

/-- The two-center kinetic resonance Tab = (1/2) e1 (1 + R - R^2/3). -/
def hTab (R e1 : RatV3) : RatV3 :=
  qMul qHalf (qMul e1 (qSub (qAdd qOne R) (qMul (qMul R R) qThird)))

/-- The nuclear attraction Vaa = -1 + (1 + 1/R) e1^2 - 1/R. -/
def hVaa (_R Rinv e1 : RatV3) : RatV3 :=
  qAdd (qAdd (qNeg qOne) (qMul (qAdd qOne Rinv) (qMul e1 e1))) (qNeg Rinv)

/-- The resonance attraction Vab = -2 e1 (1 + R). -/
def hVab (R e1 : RatV3) : RatV3 :=
  qMul (qNeg (qOfInt 2)) (qMul e1 (qAdd qOne R))

/-- The two-center Coulomb J_ab = 1/R - e1^2 (1/R + 11/8 + 3R/4 + R^2/6). -/
def hJab (R Rinv e1 : RatV3) : RatV3 :=
  qSub Rinv
    (qMul (qMul e1 e1)
      (qAdd (qAdd (qAdd Rinv (⟨11, 8, by decide⟩ : RatV3))
                  (qMul (⟨3, 4, by decide⟩ : RatV3) R))
            (qMul (qMul R R) (⟨1, 6, by decide⟩ : RatV3))))

/-- The hybrid L_ab = e1 (R + 1/8 + 5/(16R)) + e1^3 (-1/8 - 5/(16R)). -/
def hLab (R Rinv e1 : RatV3) : RatV3 :=
  qAdd (qMul e1 (qAdd (qAdd R (⟨1, 8, by decide⟩ : RatV3))
                          (qMul (⟨5, 16, by decide⟩ : RatV3) Rinv)))
       (qMul (qMul e1 (qMul e1 e1))
             (qNeg (qAdd (⟨1, 8, by decide⟩ : RatV3)
                          (qMul (⟨5, 16, by decide⟩ : RatV3) Rinv))))

/-- The c = 1/4 committed overlap Sc. -/
def hSc (R e1 : RatV3) : RatV3 := Sc (hS R e1) qQuarter

/-- The c = 1/4 committed kinetic numerator TcNum. -/
def hTc (R e1 : RatV3) : RatV3 := TcNum (hS R e1) qHalf (hTab R e1) qQuarter

/-- The c = 1/4 committed potential numerator VcNum. -/
def hVc (R Rinv e1 Kab : RatV3) : RatV3 :=
  VcNum (hS R e1) (hVaa R Rinv e1) (hVab R e1) AT5.q5_8 (hJab R Rinv e1)
        (hLab R Rinv e1) Kab Rinv qQuarter

/-- The three native internuclear distance literals 3/2, 17/10 and 2. -/
def rho15 : RatV3 := ⟨3, 2, by decide⟩
def rinv15 : RatV3 := ⟨2, 3, by decide⟩
def rho17 : RatV3 := ⟨17, 10, by decide⟩
def rinv17 : RatV3 := ⟨10, 17, by decide⟩
def rho20 : RatV3 := ⟨2, 1, by decide⟩
def rinv20 : RatV3 := ⟨1, 2, by decide⟩

/-- The corner-free per-point evaluations at rho = 3/2, 17/10 and 2. -/
def sc15 (e1 : RatV3) : RatV3 := hSc rho15 e1
def tc15 (e1 : RatV3) : RatV3 := hTc rho15 e1
def vc15 (e1 Kab : RatV3) : RatV3 := hVc rho15 rinv15 e1 Kab
def sc17 (e1 : RatV3) : RatV3 := hSc rho17 e1
def tc17 (e1 : RatV3) : RatV3 := hTc rho17 e1
def vc17 (e1 Kab : RatV3) : RatV3 := hVc rho17 rinv17 e1 Kab
def sc20 (e1 : RatV3) : RatV3 := hSc rho20 e1
def tc20 (e1 : RatV3) : RatV3 := hTc rho20 e1
def vc20 (e1 Kab : RatV3) : RatV3 := hVc rho20 rinv20 e1 Kab

/-- Cleared energy-above predicate: E* = -V^2/(4 T S) > a. -/
def eClearAbove (V T S a : RatV3) : Prop :=
  qLt (qMul a (qMul (qOfInt 4) (qMul T S))) (qNeg (qMul V V))

/-- Cleared energy-below predicate: E* = -V^2/(4 T S) < b. -/
def eClearBelow (V T S b : RatV3) : Prop :=
  qLt (qNeg (qMul V V)) (qMul b (qMul (qOfInt 4) (qMul T S)))

/-- Cleared bond-length-above predicate: R* = 2 rho T/(-V) > a. -/
def rClearAbove (rho T V a : RatV3) : Prop :=
  qLt (qMul a (qNeg V)) (qMul (qOfInt 2) (qMul rho T))

/-- Cleared bond-length-below predicate: R* = 2 rho T/(-V) < b. -/
def rClearBelow (rho T V b : RatV3) : Prop :=
  qLt (qMul (qOfInt 2) (qMul rho T)) (qMul b (qNeg V))

/-- The decimal energy and distance boxes at rho = 3/2, 17/10, 2. -/
def p15ELo : RatV3 := ⟨-5701, 5000, by decide⟩
def p15EHi : RatV3 := ⟨-11401, 10000, by decide⟩
def p15RLo : RatV3 := ⟨1271, 1000, by decide⟩
def p15RHi : RatV3 := ⟨159, 125, by decide⟩
def p17ELo : RatV3 := ⟨-287, 250, by decide⟩
def p17EHi : RatV3 := ⟨-11479, 10000, by decide⟩
def p17RLo : RatV3 := ⟨57, 40, by decide⟩
def p17RHi : RatV3 := ⟨713, 500, by decide⟩
def p20ELo : RatV3 := ⟨-5689, 5000, by decide⟩
def p20EHi : RatV3 := ⟨-11377, 10000, by decide⟩
def p20RLo : RatV3 := ⟨67, 40, by decide⟩
def p20RHi : RatV3 := ⟨419, 250, by decide⟩

/-- The worst-case curvature numerator lower bound. -/
def cNumLo : RatV3 :=
  qAdd (qMul (qSub p20ELo p17EHi) (qSub p17RLo p15RHi))
       (qMul (qSub p15ELo p17EHi) (qSub p20RLo p17RHi))

/-- The worst-case curvature numerator upper bound. -/
def cNumHi : RatV3 :=
  qAdd (qMul (qSub p20EHi p17ELo) (qSub p17RHi p15RLo))
       (qMul (qSub p15EHi p17ELo) (qSub p20RHi p17RLo))

/-- The worst-case curvature denominator lower bound. -/
def cDenLo : RatV3 :=
  qMul (qMul (qSub p20RLo p15RHi) (qSub p20RLo p17RHi)) (qSub p17RLo p15RHi)

/-- The worst-case curvature denominator upper bound. -/
def cDenHi : RatV3 :=
  qMul (qMul (qSub p20RHi p15RLo) (qSub p20RHi p17RLo)) (qSub p17RHi p15RLo)

/-- The three-point curvature and native H2 well statement. -/
def MO4_convexity_curvature_and_native_h2_well_stmt : Prop :=
  (∀ R0 R1 R2 E0 E1 E2 : RatV3,
    qLt R0 R1 → qLt R1 R2 → qLt E1 E0 → qLt E1 E2 →
      qLt qZero (curvNum R0 R1 R2 E0 E1 E2) ∧
      qLt qZero (curvDen R0 R1 R2)) ∧
qLt e10Lo (expNegTenth 9) ∧
  qLt (expNegTenth 9) (expNegTenth 8) ∧
  qLt (expNegTenth 8) e10Hi ∧
eClearAbove (vc15 e15Lo kab15Lo) (tc15 e15Lo) (sc15 e15Lo) (⟨-5701, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc15 e15Lo kab15Lo) (tc15 e15Lo) (sc15 e15Lo) (⟨-11401, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho15 (tc15 e15Lo) (vc15 e15Lo kab15Lo) (⟨1271, 1000, by decide⟩ : RatV3) ∧
  rClearBelow rho15 (tc15 e15Lo) (vc15 e15Lo kab15Lo) (⟨159, 125, by decide⟩ : RatV3) ∧
eClearAbove (vc15 e15Lo kab15Hi) (tc15 e15Lo) (sc15 e15Lo) (⟨-5701, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc15 e15Lo kab15Hi) (tc15 e15Lo) (sc15 e15Lo) (⟨-11401, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho15 (tc15 e15Lo) (vc15 e15Lo kab15Hi) (⟨1271, 1000, by decide⟩ : RatV3) ∧
  rClearBelow rho15 (tc15 e15Lo) (vc15 e15Lo kab15Hi) (⟨159, 125, by decide⟩ : RatV3) ∧
eClearAbove (vc15 e15Hi kab15Lo) (tc15 e15Hi) (sc15 e15Hi) (⟨-5701, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc15 e15Hi kab15Lo) (tc15 e15Hi) (sc15 e15Hi) (⟨-11401, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho15 (tc15 e15Hi) (vc15 e15Hi kab15Lo) (⟨1271, 1000, by decide⟩ : RatV3) ∧
  rClearBelow rho15 (tc15 e15Hi) (vc15 e15Hi kab15Lo) (⟨159, 125, by decide⟩ : RatV3) ∧
eClearAbove (vc15 e15Hi kab15Hi) (tc15 e15Hi) (sc15 e15Hi) (⟨-5701, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc15 e15Hi kab15Hi) (tc15 e15Hi) (sc15 e15Hi) (⟨-11401, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho15 (tc15 e15Hi) (vc15 e15Hi kab15Hi) (⟨1271, 1000, by decide⟩ : RatV3) ∧
  rClearBelow rho15 (tc15 e15Hi) (vc15 e15Hi kab15Hi) (⟨159, 125, by decide⟩ : RatV3) ∧
eClearAbove (vc17 e17Lo kab17Lo) (tc17 e17Lo) (sc17 e17Lo) (⟨-287, 250, by decide⟩ : RatV3) ∧
  eClearBelow (vc17 e17Lo kab17Lo) (tc17 e17Lo) (sc17 e17Lo) (⟨-11479, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho17 (tc17 e17Lo) (vc17 e17Lo kab17Lo) (⟨57, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho17 (tc17 e17Lo) (vc17 e17Lo kab17Lo) (⟨713, 500, by decide⟩ : RatV3) ∧
eClearAbove (vc17 e17Lo kab17Hi) (tc17 e17Lo) (sc17 e17Lo) (⟨-287, 250, by decide⟩ : RatV3) ∧
  eClearBelow (vc17 e17Lo kab17Hi) (tc17 e17Lo) (sc17 e17Lo) (⟨-11479, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho17 (tc17 e17Lo) (vc17 e17Lo kab17Hi) (⟨57, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho17 (tc17 e17Lo) (vc17 e17Lo kab17Hi) (⟨713, 500, by decide⟩ : RatV3) ∧
eClearAbove (vc17 e17Hi kab17Lo) (tc17 e17Hi) (sc17 e17Hi) (⟨-287, 250, by decide⟩ : RatV3) ∧
  eClearBelow (vc17 e17Hi kab17Lo) (tc17 e17Hi) (sc17 e17Hi) (⟨-11479, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho17 (tc17 e17Hi) (vc17 e17Hi kab17Lo) (⟨57, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho17 (tc17 e17Hi) (vc17 e17Hi kab17Lo) (⟨713, 500, by decide⟩ : RatV3) ∧
eClearAbove (vc17 e17Hi kab17Hi) (tc17 e17Hi) (sc17 e17Hi) (⟨-287, 250, by decide⟩ : RatV3) ∧
  eClearBelow (vc17 e17Hi kab17Hi) (tc17 e17Hi) (sc17 e17Hi) (⟨-11479, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho17 (tc17 e17Hi) (vc17 e17Hi kab17Hi) (⟨57, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho17 (tc17 e17Hi) (vc17 e17Hi kab17Hi) (⟨713, 500, by decide⟩ : RatV3) ∧
eClearAbove (vc20 e20Lo kab20Lo) (tc20 e20Lo) (sc20 e20Lo) (⟨-5689, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc20 e20Lo kab20Lo) (tc20 e20Lo) (sc20 e20Lo) (⟨-11377, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho20 (tc20 e20Lo) (vc20 e20Lo kab20Lo) (⟨67, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho20 (tc20 e20Lo) (vc20 e20Lo kab20Lo) (⟨419, 250, by decide⟩ : RatV3) ∧
eClearAbove (vc20 e20Lo kab20Hi) (tc20 e20Lo) (sc20 e20Lo) (⟨-5689, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc20 e20Lo kab20Hi) (tc20 e20Lo) (sc20 e20Lo) (⟨-11377, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho20 (tc20 e20Lo) (vc20 e20Lo kab20Hi) (⟨67, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho20 (tc20 e20Lo) (vc20 e20Lo kab20Hi) (⟨419, 250, by decide⟩ : RatV3) ∧
eClearAbove (vc20 e20Hi kab20Lo) (tc20 e20Hi) (sc20 e20Hi) (⟨-5689, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc20 e20Hi kab20Lo) (tc20 e20Hi) (sc20 e20Hi) (⟨-11377, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho20 (tc20 e20Hi) (vc20 e20Hi kab20Lo) (⟨67, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho20 (tc20 e20Hi) (vc20 e20Hi kab20Lo) (⟨419, 250, by decide⟩ : RatV3) ∧
eClearAbove (vc20 e20Hi kab20Hi) (tc20 e20Hi) (sc20 e20Hi) (⟨-5689, 5000, by decide⟩ : RatV3) ∧
  eClearBelow (vc20 e20Hi kab20Hi) (tc20 e20Hi) (sc20 e20Hi) (⟨-11377, 10000, by decide⟩ : RatV3) ∧
  rClearAbove rho20 (tc20 e20Hi) (vc20 e20Hi kab20Hi) (⟨67, 40, by decide⟩ : RatV3) ∧
  rClearBelow rho20 (tc20 e20Hi) (vc20 e20Hi kab20Hi) (⟨419, 250, by decide⟩ : RatV3) ∧
qLt (qMul (qOfInt 43) cDenHi) (qMul (qOfInt 100) (qMul (qOfInt 2) cNumLo)) ∧
  qLt (qMul (qOfInt 100) (qMul (qOfInt 2) cNumHi)) (qMul (qOfInt 47) cDenLo)

/-!
## E. the block cards

@block D.MO.4.1 | Alternating Exponential Brackets and the Finkelstein-Horowitz Virial Forms | Definition | Math
@type op("halfTerm"), op("expNegHalf"), op("tenthTerm"), op("expNegTenth") : NN -> bb(Q)[i] ; op("qPow") : bb(Q)[i] -> NN -> bb(Q)[i] ; op("uLo"), op("uHi"), op("e10Lo"), op("e10Hi") : bb(Q)[i] ; op("e2Lo"), op("e2Hi"), op("e25Lo"), op("e25Hi"), op("e3Lo"), op("e3Hi") : bb(Q)[i] ; op("s2Lo"), op("s2Hi"), op("t2Lo"), op("t2Hi"), op("v2Lo"), op("v2Hi"), op("s25Lo"), op("s25Hi"), op("t25Lo"), op("t25Hi"), op("v25Lo"), op("v25Hi"), op("s3Lo"), op("s3Hi"), op("t3Lo"), op("t3Hi"), op("v3Lo"), op("v3Hi") : bb(Q)[i] ; op("sR2"), op("tR2"), op("vR2"), op("sR25"), op("tR25"), op("vR25"), op("sR3"), op("tR3"), op("vR3") : bb(Q)[i] -> bb(Q)[i]
@semantics op("halfTerm")(k) := (-1)^k/(2^k k !) ; op("expNegHalf")(n) := sum_(k = 0)^(n) op("halfTerm")(k) ; op("tenthTerm")(k) := (-1)^k/(10^k k !) ; op("expNegTenth")(n) := sum_(k = 0)^(n) op("tenthTerm")(k) ; op("qPow")(a)(n) := a^n ; op("uLo") := 60653065/100000000 ; op("uHi") := 60653066/100000000 ; op("e10Lo") := 90483741/100000000 ; op("e10Hi") := 90483742/100000000 ; op("e2Lo") := op("qPow")(op("uLo"))(4) ; op("e2Hi") := op("qPow")(op("uHi"))(4) ; op("e25Lo") := op("qPow")(op("uLo"))(5) ; op("e25Hi") := op("qPow")(op("uHi"))(5) ; op("e3Lo") := op("qPow")(op("uLo"))(6) ; op("e3Hi") := op("qPow")(op("uHi"))(6) ; op("sR2")(e_1) := (13/3) e_1 ; op("tR2")(e_1) := (1/2)(1 + (5/3) e_1) ; op("vR2")(e_1) := -1 + (3/2) e_1^2 - (23/6) e_1 ; op("sR25")(e_1) := (67/12) e_1 ; op("tR25")(e_1) := (1/2)(1 + (17/12) e_1) ; op("vR25")(e_1) := -1 + (7/5) e_1^2 - (143/30) e_1 ; op("sR3")(e_1) := 7 e_1 ; op("tR3")(e_1) := (1/2)(1 + e_1) ; op("vR3")(e_1) := -1 + (4/3) e_1^2 - (17/3) e_1 ; op("s2Lo") := op("sR2")(op("e2Lo")) ; op("s2Hi") := op("sR2")(op("e2Hi")) ; op("t2Lo") := op("tR2")(op("e2Lo")) ; op("t2Hi") := op("tR2")(op("e2Hi")) ; op("v2Lo") := op("vR2")(op("e2Hi")) ; op("v2Hi") := op("vR2")(op("e2Lo")) ; op("s25Lo") := op("sR25")(op("e25Lo")) ; op("s25Hi") := op("sR25")(op("e25Hi")) ; op("t25Lo") := op("tR25")(op("e25Lo")) ; op("t25Hi") := op("tR25")(op("e25Hi")) ; op("v25Lo") := op("vR25")(op("e25Hi")) ; op("v25Hi") := op("vR25")(op("e25Lo")) ; op("s3Lo") := op("sR3")(op("e3Lo")) ; op("s3Hi") := op("sR3")(op("e3Hi")) ; op("t3Lo") := op("tR3")(op("e3Lo")) ; op("t3Hi") := op("tR3")(op("e3Hi")) ; op("v3Lo") := op("vR3")(op("e3Hi")) ; op("v3Hi") := op("vR3")(op("e3Lo"))
@basis D.BT.1.1, D.BT.3.3, D.AT.5.1, D.MO.1.1, D.MO.2.1
@math The alternating-series partial sums are expNegHalf n = sum over k from 0 to n of (-1)^k/(2^k k!) and expNegTenth n = sum over k from 0 to n of (-1)^k/(10^k k!). The eight-digit brackets are uLo = 60653065/100000000 < e^{-1/2} < uHi = 60653066/100000000 and e10Lo = 90483741/100000000 < e^{-1/10} < e10Hi = 90483742/100000000. At rho = 2, 5/2, 3 the powers e2 = u^4, e25 = u^5, e3 = u^6 bracket e^{-rho}, and the exact Finkelstein-Horowitz virial forms are S(rho, e1) = (1 + rho + rho^2/3) e1, T(rho, e1) = (1/2)(1 + (1 + rho - rho^2/3) e1), V(rho, e1) = -1 + (1 + 1/rho) e1^2 + (1/rho - 1 - 5 rho/3) e1. The cleared energy share is E* = -V^2/(4 T (1 + S)) and the cleared bond length is R* = 2 rho T/(-V). The endpoint shares s2Lo, s2Hi, t2Lo, t2Hi, v2Lo, v2Hi and their rho = 5/2, 3 analogues are the exact interval ends over u in the bracket from uLo to uHi.
@phys The Finkelstein-Horowitz one-corpus-electron H2+ problem in hydrogenic scaled form. The 1/rho attraction terms cancel in the sum -1/rho + 1/rho, so the virial forms are division-free. The point rho = 5/2 is the covalent minimum and rho = 2, 3 are its two neighbours. The coefficients 1 + rho - rho^2/3 and 1 + 1/rho are positive and 1/rho - 1 - 5 rho/3 is negative, so S and T increase while V decreases in e1; the intervals are therefore exact. Standard Math (Sugiura 1927, Z. Phys. 45, 484; Finkelstein & Horowitz 1928, Z. Phys. 48, 118; Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the Finkelstein-Horowitz scaled virial forms are standard analytic 3D integral forms evaluated algebraically on the corpus shares, standard analytic integral forms of the corpus electron.
@decl Qubiticks.MO4.halfTerm
@decl Qubiticks.MO4.expNegHalf
@decl Qubiticks.MO4.tenthTerm
@decl Qubiticks.MO4.expNegTenth
@decl Qubiticks.MO4.qPow
@decl Qubiticks.MO4.uLo
@decl Qubiticks.MO4.uHi
@decl Qubiticks.MO4.e10Lo
@decl Qubiticks.MO4.e10Hi
@decl Qubiticks.MO4.e2Lo
@decl Qubiticks.MO4.e2Hi
@decl Qubiticks.MO4.e25Lo
@decl Qubiticks.MO4.e25Hi
@decl Qubiticks.MO4.e3Lo
@decl Qubiticks.MO4.e3Hi
@decl Qubiticks.MO4.sR2
@decl Qubiticks.MO4.tR2
@decl Qubiticks.MO4.vR2
@decl Qubiticks.MO4.sR25
@decl Qubiticks.MO4.tR25
@decl Qubiticks.MO4.vR25
@decl Qubiticks.MO4.sR3
@decl Qubiticks.MO4.tR3
@decl Qubiticks.MO4.vR3
@decl Qubiticks.MO4.s2Lo
@decl Qubiticks.MO4.s2Hi
@decl Qubiticks.MO4.t2Lo
@decl Qubiticks.MO4.t2Hi
@decl Qubiticks.MO4.v2Lo
@decl Qubiticks.MO4.v2Hi
@decl Qubiticks.MO4.s25Lo
@decl Qubiticks.MO4.s25Hi
@decl Qubiticks.MO4.t25Lo
@decl Qubiticks.MO4.t25Hi
@decl Qubiticks.MO4.v25Lo
@decl Qubiticks.MO4.v25Hi
@decl Qubiticks.MO4.s3Lo
@decl Qubiticks.MO4.s3Hi
@decl Qubiticks.MO4.t3Lo
@decl Qubiticks.MO4.t3Hi
@decl Qubiticks.MO4.v3Lo
@decl Qubiticks.MO4.v3Hi

@block D.MO.4.2 | Weinbaum CI Virial Forms and the Dissociation Law | Definition | Math
@type op("S11"), op("S12") : bb(Q)[i] -> bb(Q)[i] ; op("Sc") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("T11"), op("T12") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("TcNum") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("V11"), op("V22") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("V12") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("VcNum") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("scD0"), op("tcD0"), op("vcD0"), op("scD1"), op("tcD1"), op("vcD1") : bb(Q)[i]
@semantics op("S11")(S) := 1 + S^2 ; op("S12")(S) := 2 S ; op("Sc")(S, c) := op("S11")(S)(1 + c^2) + 2 c op("S12")(S) ; op("T11")(S, a, b) := 2(a + S b) ; op("T12")(S, a, b) := 2(S a + b) ; op("TcNum")(S, a, b, c) := op("T11")(S, a, b)(1 + c^2) + 2 c op("T12")(S, a, b) ; op("V11")(S, a, b, c, d, e) := 2(a + S b) + c + d + op("S11")(S) e ; op("V22")(S, a, b, c, d, e) := 2(a + S b) + c + d + op("S11")(S) e ; op("V12")(S, a, b, c, d) := 2(S a + b) + 2 c + op("S12")(S) d ; op("VcNum")(S, a, b, c, d, e, f, g, h) := op("V11")(S, a, b, d, e, g) + h^2 op("V22")(S, a, b, c, e, g) + 2 h op("V12")(S, a, b, f, g) ; op("scD0") := op("Sc")(0, 0) ; op("tcD0") := op("TcNum")(0, 1/2, 0, 0) ; op("vcD0") := op("VcNum")(0, -1, 0, 5/8, 0, 0, 0, 0, 0) ; op("scD1") := op("Sc")(0, 1) ; op("tcD1") := op("TcNum")(0, 1/2, 0, 1) ; op("vcD1") := op("VcNum")(0, -1, 0, 5/8, 0, 0, 0, 0, 1)
@basis D.BT.1.1, D.BT.3.3, D.AT.5.1, D.MO.2.1, D.MO.2.2
@math The symbolic Weinbaum two-by-two forms over S, Taa, Tab, Vaa, Vab, Jaa, Jab, Lab, Kab, rInv and c. The overlap is S11 = 1 + S^2, S12 = 2 S and the committed overlap is Sc = S11(1 + c^2) + 2 c S12. The kinetic numerators are T11 = 2(Taa + S Tab), T12 = 2(S Taa + Tab) and TcNum = T11(1 + c^2) + 2 c T12. The potential numerators are V11 = 2(Vaa + S Vab) + Jab + Kab + S11 rInv, V22 = 2(Vaa + S Vab) + Jaa + Kab + S11 rInv, V12 = 2(S Vaa + Vab) + 2 Lab + S12 rInv, and VcNum = V11 + c^2 V22 + 2 c V12. The dissociation specialisations set S, Tab, Vab, Jab, Lab, Kab and rInv to zero with Taa = 1/2, Vaa = -1 and Jaa = 5/8 (the AT.5 committed share). The covalent c = 0 value is E* = -1 and the RHF c = 1 value is E = -11/16 at fixed exponent and E* = -729/1024 at the virial optimum.
@phys The Weinbaum covalent-ionic singlet basis of the two-corpus-electron molecule. The exact second-order perturbative virial identity is E* = -VcNum^2/(4 TcNum Sc). At dissociation the covalent choice reproduces the isolated hydrogen atom energy -1 without error, while the single-configuration RHF choice at unit exponent gives -11/16 with the known +5/16 error; the virial-optimized RHF value is -729/1024, strictly below the fixed-exponent value and strictly above the exact -1. Standard Math (Sugiura 1927, Z. Phys. 45, 484; Finkelstein & Horowitz 1928, Z. Phys. 48, 118; Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the Weinbaum two-centre covalent-ionic singlet integral forms are standard analytic 3D integral forms evaluated algebraically on the corpus shares; GenMO4Certificates.jl certifies rational brackets for those analytic formulas, standard analytic integral forms of the corpus electron.
@decl Qubiticks.MO4.S11
@decl Qubiticks.MO4.S12
@decl Qubiticks.MO4.Sc
@decl Qubiticks.MO4.T11
@decl Qubiticks.MO4.T12
@decl Qubiticks.MO4.TcNum
@decl Qubiticks.MO4.V11
@decl Qubiticks.MO4.V22
@decl Qubiticks.MO4.V12
@decl Qubiticks.MO4.VcNum
@decl Qubiticks.MO4.scD0
@decl Qubiticks.MO4.tcD0
@decl Qubiticks.MO4.vcD0
@decl Qubiticks.MO4.scD1
@decl Qubiticks.MO4.tcD1
@decl Qubiticks.MO4.vcD1

@block D.MO.4.3 | Three-Point Curvature and the Native H2 Well Witnesses | Definition | Math
@type op("curvNum") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("curvDen") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("kab15Lo"), op("kab15Hi"), op("kab17Lo"), op("kab17Hi"), op("kab20Lo"), op("kab20Hi"), op("e15Lo"), op("e15Hi"), op("e17Lo"), op("e17Hi"), op("e20Lo"), op("e20Hi") : bb(Q)[i] ; op("hS"), op("hTab"), op("hVab"), op("hSc"), op("hTc") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("hVaa"), op("hJab"), op("hLab") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("hVc") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("rho15"), op("rinv15"), op("rho17"), op("rinv17"), op("rho20"), op("rinv20") : bb(Q)[i] ; op("sc15"), op("tc15"), op("sc17"), op("tc17"), op("sc20"), op("tc20") : bb(Q)[i] -> bb(Q)[i] ; op("vc15"), op("vc17"), op("vc20") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("eClearAbove"), op("eClearBelow"), op("rClearAbove"), op("rClearBelow") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Prop") ; op("p15ELo"), op("p15EHi"), op("p15RLo"), op("p15RHi"), op("p17ELo"), op("p17EHi"), op("p17RLo"), op("p17RHi"), op("p20ELo"), op("p20EHi"), op("p20RLo"), op("p20RHi"), op("cNumLo"), op("cNumHi"), op("cDenLo"), op("cDenHi") : bb(Q)[i]
@semantics op("curvNum")(R_0, R_1, R_2, E_0, E_1, E_2) := (E_2 - E_1)(R_1 - R_0) + (E_0 - E_1)(R_2 - R_1) ; op("curvDen")(R_0, R_1, R_2) := (R_2 - R_0)(R_2 - R_1)(R_1 - R_0) ; op("kab15Lo") := 59367/200000 ; op("kab15Hi") := 74209/250000 ; op("kab17Lo") := 49517/200000 ; op("kab17Hi") := 123793/500000 ; op("kab20Lo") := 46039/250000 ; op("kab20Hi") := 184157/1000000 ; op("e15Lo") := op("qPow")(op("e10Lo"))(15) ; op("e15Hi") := op("qPow")(op("e10Hi"))(15) ; op("e17Lo") := op("qPow")(op("e10Lo"))(17) ; op("e17Hi") := op("qPow")(op("e10Hi"))(17) ; op("e20Lo") := op("qPow")(op("e10Lo"))(20) ; op("e20Hi") := op("qPow")(op("e10Hi"))(20) ; op("hS")(R, e_1) := (1 + R + R^2/3) e_1 ; op("hTab")(R, e_1) := (1/2) e_1 (1 + R - R^2/3) ; op("hVaa")(R, v, e_1) := -1 + (1 + v) e_1^2 - v ; op("hVab")(R, e_1) := -2 e_1 (1 + R) ; op("hJab")(R, v, e_1) := v - e_1^2 (v + 11/8 + 3 R/4 + R^2/6) ; op("hLab")(R, v, e_1) := e_1 (R + 1/8 + (5/16) v) + e_1^3 (-1/8 - (5/16) v) ; op("hSc")(R, e_1) := op("Sc")(op("hS")(R, e_1), 1/4) ; op("hTc")(R, e_1) := op("TcNum")(op("hS")(R, e_1), 1/2, op("hTab")(R, e_1), 1/4) ; op("hVc")(R, v, e_1, K) := op("VcNum")(op("hS")(R, e_1), op("hVaa")(R, v, e_1), op("hVab")(R, e_1), 5/8, op("hJab")(R, v, e_1), op("hLab")(R, v, e_1), K, v, 1/4) ; op("rho15") := 3/2 ; op("rinv15") := 2/3 ; op("rho17") := 17/10 ; op("rinv17") := 10/17 ; op("rho20") := 2 ; op("rinv20") := 1/2 ; op("sc15")(e_1) := op("hSc")(op("rho15"), e_1) ; op("tc15")(e_1) := op("hTc")(op("rho15"), e_1) ; op("vc15")(e_1, K) := op("hVc")(op("rho15"), op("rinv15"), e_1, K) ; op("sc17")(e_1) := op("hSc")(op("rho17"), e_1) ; op("tc17")(e_1) := op("hTc")(op("rho17"), e_1) ; op("vc17")(e_1, K) := op("hVc")(op("rho17"), op("rinv17"), e_1, K) ; op("sc20")(e_1) := op("hSc")(op("rho20"), e_1) ; op("tc20")(e_1) := op("hTc")(op("rho20"), e_1) ; op("vc20")(e_1, K) := op("hVc")(op("rho20"), op("rinv20"), e_1, K) ; op("eClearAbove")(V, T, S, a) <=> a 4 T S < - V V ; op("eClearBelow")(V, T, S, b) <=> - V V < b 4 T S ; op("rClearAbove")(r, T, V, a) <=> a - V < 2 r T ; op("rClearBelow")(r, T, V, b) <=> 2 r T < b - V ; op("p15ELo") := -5701/5000 ; op("p15EHi") := -11401/10000 ; op("p15RLo") := 1271/1000 ; op("p15RHi") := 159/125 ; op("p17ELo") := -287/250 ; op("p17EHi") := -11479/10000 ; op("p17RLo") := 57/40 ; op("p17RHi") := 713/500 ; op("p20ELo") := -5689/5000 ; op("p20EHi") := -11377/10000 ; op("p20RLo") := 67/40 ; op("p20RHi") := 419/250 ; op("cNumLo") := (op("p20ELo") - op("p17EHi"))(op("p17RLo") - op("p15RHi")) + (op("p15ELo") - op("p17EHi"))(op("p20RLo") - op("p17RHi")) ; op("cNumHi") := (op("p20EHi") - op("p17ELo"))(op("p17RHi") - op("p15RLo")) + (op("p15EHi") - op("p17ELo"))(op("p20RHi") - op("p17RLo")) ; op("cDenLo") := (op("p20RLo") - op("p15RHi"))(op("p20RLo") - op("p17RHi"))(op("p17RLo") - op("p15RHi")) ; op("cDenHi") := (op("p20RHi") - op("p15RLo"))(op("p20RHi") - op("p17RHi"))(op("p17RHi") - op("p15RLo"))
@basis D.BT.1.1, D.BT.3.3, D.AT.5.1, D.MO.1.2, D.MO.1.3, D.MO.2.1, D.MO.2.2, D.MO.4.1, D.MO.4.2
@math The three-point curvature numerator curvNum = (E2 - E1)(R1 - R0) + (E0 - E1)(R2 - R1) and denominator curvDen = (R2 - R0)(R2 - R1)(R1 - R0) are positive whenever R0 < R1 < R2 and E1 < E0, E1 < E2. The alternating bracket for e^{-1/10} is e10Lo = 90483741/100000000 < expNegTenth 9 < expNegTenth 8 < e10Hi = 90483742/100000000. The Sugiura exchange brackets are kab15 in (296835/1000000, 296836/1000000), kab17 in (247585/1000000, 247586/1000000), kab20 in (184156/1000000, 184157/1000000). At rho = 3/2, 17/10, 2 the exact c = 1/4 committed Weinbaum forms hSc, hTc, hVc use the two-centre integrals hS, hTab, hVaa, hVab, hJab, hLab with Jaa = 5/8; the four corners of the bracket box enclose the bond length and the energy in the boxes p15RLo to p20RHi and p15ELo to p20EHi. The cleared enclosure 43 cDenHi < 200 cNumLo and 200 cNumHi < 47 cDenLo gives the vibrational curvature in (43/100, 47/100) Ha/a0^2.
@phys The native two-corpus-electron H2 molecule at the committed c = 1/4 (the epsilon crit share of the AT.5 and MO.2 layers). The exact two-centre Sugiura exchange integral is certified by compute/src/GenMO4Certificates.jl from Sugiura's analytical formula with rigorous rational enclosures of gamma, ln and Ei, and the 6-digit brackets are the rational endpoints used in Lean; every elementary integral and Jaa = 5/8 is evaluated directly in Lean. The minimum sits at rho = 17/10 with D_e = 1479/10000 Ha; the single-zeta Weinbaum CI (c = 1/4) certifies the minimum radius R* in (57/40, 713/500) = (1425/1000, 1426/1000) a0, about 2 percent above the MO.1/MO.2 benchmark 7/5 and not containing it, and the three-point curvature encloses the harmonic force constant in (43/100, 47/100) Ha/a0^2, about 21 percent above the MO.1/MO.2 benchmark 37/100 and not containing it. Standard Math (Sugiura 1927, Z. Phys. 45, 484; Finkelstein & Horowitz 1928, Z. Phys. 48, 118; Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the two-centre Sugiura exchange and elementary integrals are standard analytic 3D integral forms; GenMO4Certificates.jl certifies rational brackets for those analytic formulas, while every elementary integral and Jaa = 5/8 is re-evaluated directly in Lean, standard analytic integral forms of the corpus electron.
@decl Qubiticks.MO4.curvNum
@decl Qubiticks.MO4.curvDen
@decl Qubiticks.MO4.kab15Lo
@decl Qubiticks.MO4.kab15Hi
@decl Qubiticks.MO4.kab17Lo
@decl Qubiticks.MO4.kab17Hi
@decl Qubiticks.MO4.kab20Lo
@decl Qubiticks.MO4.kab20Hi
@decl Qubiticks.MO4.e15Lo
@decl Qubiticks.MO4.e15Hi
@decl Qubiticks.MO4.e17Lo
@decl Qubiticks.MO4.e17Hi
@decl Qubiticks.MO4.e20Lo
@decl Qubiticks.MO4.e20Hi
@decl Qubiticks.MO4.hS
@decl Qubiticks.MO4.hTab
@decl Qubiticks.MO4.hVaa
@decl Qubiticks.MO4.hVab
@decl Qubiticks.MO4.hJab
@decl Qubiticks.MO4.hLab
@decl Qubiticks.MO4.hSc
@decl Qubiticks.MO4.hTc
@decl Qubiticks.MO4.hVc
@decl Qubiticks.MO4.rho15
@decl Qubiticks.MO4.rinv15
@decl Qubiticks.MO4.rho17
@decl Qubiticks.MO4.rinv17
@decl Qubiticks.MO4.rho20
@decl Qubiticks.MO4.rinv20
@decl Qubiticks.MO4.sc15
@decl Qubiticks.MO4.tc15
@decl Qubiticks.MO4.vc15
@decl Qubiticks.MO4.sc17
@decl Qubiticks.MO4.tc17
@decl Qubiticks.MO4.vc17
@decl Qubiticks.MO4.sc20
@decl Qubiticks.MO4.tc20
@decl Qubiticks.MO4.vc20
@decl Qubiticks.MO4.eClearAbove
@decl Qubiticks.MO4.eClearBelow
@decl Qubiticks.MO4.rClearAbove
@decl Qubiticks.MO4.rClearBelow
@decl Qubiticks.MO4.p15ELo
@decl Qubiticks.MO4.p15EHi
@decl Qubiticks.MO4.p15RLo
@decl Qubiticks.MO4.p15RHi
@decl Qubiticks.MO4.p17ELo
@decl Qubiticks.MO4.p17EHi
@decl Qubiticks.MO4.p17RLo
@decl Qubiticks.MO4.p17RHi
@decl Qubiticks.MO4.p20ELo
@decl Qubiticks.MO4.p20EHi
@decl Qubiticks.MO4.p20RLo
@decl Qubiticks.MO4.p20RHi
@decl Qubiticks.MO4.cNumLo
@decl Qubiticks.MO4.cNumHi
@decl Qubiticks.MO4.cDenLo
@decl Qubiticks.MO4.cDenHi

@block T.MO.4.1 | H2+ Native Virial Bond Well | Theorem | Math
@stmt op("uLo") < op("expNegHalf")(11) ; op("expNegHalf")(11) < op("expNegHalf")(12) ; op("expNegHalf")(12) < op("uHi") ; 0 < 5/3 ; 0 < 17/12 ; 0 < 1 ; 0 < 3/2 ; 0 < 7/5 ; 0 < 4/3 ; -23/6 < 0 ; -143/30 < 0 ; -17/3 < 0 ; op("v2Lo") < op("v2Hi") ; op("v2Hi") < 0 ; op("v25Lo") < op("v25Hi") ; op("v25Hi") < 0 ; op("v3Lo") < op("v3Hi") ; op("v3Hi") < 0 ; - op("v25Hi") op("v25Hi") < -586/1000 4 op("t25Hi") + op("s25Hi") ; -586/1000 < -578/1000 ; -578/1000 4 op("t3Lo") + op("s3Lo") < - op("v3Lo") op("v3Lo") ; - op("v3Hi") op("v3Hi") < -577/1000 4 op("t3Hi") + op("s3Hi") ; -577/1000 < -572/1000 ; -572/1000 4 op("t2Lo") + op("s2Lo") < - op("v2Lo") op("v2Lo") ; 4 op("t2Hi") < 165/100 - op("v2Lo") ; 165/100 < 201/100 ; 201/100 - op("v25Hi") < 5 op("t25Lo") ; 5 op("t25Hi") < 203/100 - op("v25Lo") ; 203/100 < 246/100 ; 246/100 - op("v3Hi") < 6 op("t3Lo")
@basis D.MO.4.1, D.BT.1.1, D.AT.5.1, D.MO.2.1
@math The theorem certifies the alternating e^{-1/2} bracket, the coefficient signs at rho = 2, 5/2, 3, and the strict cleared enclosures: the upper energy at rho = 5/2 is below -586/1000, the value -578/1000 is below the lower energy at rho = 3, the upper energy at rho = 3 is below -577/1000, and -572/1000 is below the lower energy at rho = 2; hence covalent binding D_e > 86/1000 Ha. The bond-length chain puts the upper bond length at rho = 2 below 165/100, the lower bond length at rho = 5/2 above 201/100, the upper bond length at rho = 5/2 below 203/100, and the lower bond length at rho = 3 above 246/100, placing the minimum at about 202/100 a0.
@phys The one-corpus-electron H2+ chemical bond from the Finkelstein-Horowitz scaled forms. The virial curve over the three scaled distances 2, 5/2, 3 exists strictly below the isolated hydrogen energy -1/2 Ha by more than 86/1000 Ha at the central point, and the bond-length bracket places the minimum at about 2 a0. Standard Math (Sugiura 1927, Z. Phys. 45, 484; Finkelstein & Horowitz 1928, Z. Phys. 48, 118; Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the Finkelstein-Horowitz scaled virial forms are standard analytic 3D integral forms evaluated algebraically on the corpus shares; these are standard analytic integral forms evaluated on corpus shares.
@proof op("uLo") < op("expNegHalf")(11) and op("expNegHalf")(11) < op("expNegHalf")(12) and op("expNegHalf")(12) < op("uHi") | [D.MO.4.1, D.BT.1.1]
@proof op("qZero") < 5/3 and op("qZero") < 17/12 and op("qZero") < op("qOne") and op("qZero") < 3/2 and op("qZero") < 7/5 and op("qZero") < 4/3 and -23/6 < op("qZero") and -143/30 < op("qZero") and -17/3 < op("qZero") | [D.MO.4.1, D.BT.1.1]
@proof op("v2Lo") < op("v2Hi") and op("v2Hi") < op("qZero") and op("v25Lo") < op("v25Hi") and op("v25Hi") < op("qZero") and op("v3Lo") < op("v3Hi") and op("v3Hi") < op("qZero") | [D.MO.4.1, D.BT.1.1]
@proof - op("v25Hi") op("v25Hi") < -586/1000 4 op("t25Hi") op("qOne") + op("s25Hi") and -586/1000 < -578/1000 and -578/1000 4 op("t3Lo") op("qOne") + op("s3Lo") < - op("v3Lo") op("v3Lo") and - op("v3Hi") op("v3Hi") < -577/1000 4 op("t3Hi") op("qOne") + op("s3Hi") and -577/1000 < -572/1000 and -572/1000 4 op("t2Lo") op("qOne") + op("s2Lo") < - op("v2Lo") op("v2Lo") | [D.MO.4.1, D.BT.1.1, D.AT.5.1]
@proof 4 op("t2Hi") < 165/100 - op("v2Lo") and 165/100 < 201/100 and 201/100 - op("v25Hi") < 5 op("t25Lo") and 5 op("t25Hi") < 203/100 - op("v25Lo") and 203/100 < 246/100 and 246/100 - op("v3Hi") < 6 op("t3Lo") | [D.MO.4.1, D.BT.1.1]
@decl Qubiticks.MO4.MO4_h2plus_native_virial_bond_well

@block T.MO.4.2 | Weinbaum CI Virial and Dissociation Law | Theorem | Math
@stmt forall S : bb(Q)[i] ; op("Sc")(S, 0) = op("S11")(S) and op("Sc")(S, 1) = 2 (1 + S)^2 and op("Sc")(S, -1) = 2 (1 - S)^2 ; op("scD0") = 1 and op("tcD0") = 1 and op("vcD0") = -2 and - op("vcD0") op("vcD0") = 4 op("tcD0") op("scD0") (-1) ; op("scD1") = 2 and op("tcD1") = 2 and op("vcD1") = -27/8 and 2 (-11/16) = 2 - 27/8 and - op("vcD1") op("vcD1") = 4 op("tcD1") op("scD1") (-729/1024) ; -1 < -729/1024 and -729/1024 < -11/16
@basis D.MO.4.2, D.BT.1.1, D.AT.5.1, D.MO.2.1
@math Over every symbolic choice the overlap limits Sc(0) = 1 + S^2, Sc(1) = 2(1 + S)^2 and Sc(-1) = 2(1 - S)^2 hold. At dissociation with S, Tab, Vab, Jab, Lab, Kab and rInv set to zero, Taa = 1/2, Vaa = -1 and Jaa = 5/8, the covalent c = 0 point has Sc = 1, TcNum = 1, VcNum = -2 and E* = -1, while the RHF c = 1 point has Sc = 2, TcNum = 2, VcNum = -27/8, giving the fixed-exponent value E = -11/16 and the virial-optimized E* = -729/1024. The strict ordering is -1 < -729/1024 < -11/16.
@phys The universal two-corpus-electron Weinbaum virial and the dissociation law. The covalent basis is exact at dissociation while the single RHF configuration at unit exponent carries the +5/16 error; optimizing the virial recovers -729/1024, strictly between the exact value and the fixed-exponent value. Standard Math (Sugiura 1927, Z. Phys. 45, 484; Finkelstein & Horowitz 1928, Z. Phys. 48, 118; Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the Weinbaum two-centre integral forms are standard analytic 3D integral forms evaluated algebraically on the corpus shares; GenMO4Certificates.jl certifies rational brackets for those analytic formulas, standard analytic integral forms of the corpus electron.
@proof forall S : bb(Q)[i] ; op("Sc")(S, op("qZero")) = op("S11")(S) and op("Sc")(S, op("qOne")) = 2 op("qOne") + S op("qOne") + S and op("Sc")(S, - op("qOne")) = 2 op("qOne") - S op("qOne") - S | [D.MO.4.2, D.MO.2.1]
@proof op("scD0") = op("qOne") and op("tcD0") = op("qOne") and op("vcD0") = - 2 and - op("vcD0") op("vcD0") = 4 op("tcD0") op("scD0") - op("qOne") | [D.MO.4.2, D.AT.5.1]
@proof op("scD1") = 2 and op("tcD1") = 2 and op("vcD1") = -27/8 and 2 -11/16 = 2 - 27/8 and - op("vcD1") op("vcD1") = 4 op("tcD1") op("scD1") -729/1024 | [D.MO.4.2, D.AT.5.1]
@proof - op("qOne") < -729/1024 and -729/1024 < -11/16 | [D.MO.4.2, D.BT.1.1]
@decl Qubiticks.MO4.MO4_weinbaum_ci_virial_and_dissociation_law

@block T.MO.4.3 | Convexity Curvature and the Native H2 Well | Theorem | Math
@stmt forall R_0, R_1, R_2, E_0, E_1, E_2 : bb(Q)[i] ; R_0 < R_1 ==> R_1 < R_2 ==> E_1 < E_0 ==> E_1 < E_2 ==> (0 < op("curvNum")(R_0, R_1, R_2, E_0, E_1, E_2) and 0 < op("curvDen")(R_0, R_1, R_2)) ; op("e10Lo") < op("expNegTenth")(9) ; op("expNegTenth")(9) < op("expNegTenth")(8) ; op("expNegTenth")(8) < op("e10Hi") ; op("eClearAbove")(op("vc15")(op("e15Lo"), op("kab15Lo")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -5701/5000) ; op("eClearBelow")(op("vc15")(op("e15Lo"), op("kab15Lo")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -11401/10000) ; op("rClearAbove")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Lo")), 1271/1000) ; op("rClearBelow")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Lo")), 159/125) ; op("eClearAbove")(op("vc15")(op("e15Lo"), op("kab15Hi")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -5701/5000) ; op("eClearBelow")(op("vc15")(op("e15Lo"), op("kab15Hi")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -11401/10000) ; op("rClearAbove")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Hi")), 1271/1000) ; op("rClearBelow")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Hi")), 159/125) ; op("eClearAbove")(op("vc15")(op("e15Hi"), op("kab15Lo")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -5701/5000) ; op("eClearBelow")(op("vc15")(op("e15Hi"), op("kab15Lo")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -11401/10000) ; op("rClearAbove")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Lo")), 1271/1000) ; op("rClearBelow")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Lo")), 159/125) ; op("eClearAbove")(op("vc15")(op("e15Hi"), op("kab15Hi")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -5701/5000) ; op("eClearBelow")(op("vc15")(op("e15Hi"), op("kab15Hi")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -11401/10000) ; op("rClearAbove")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Hi")), 1271/1000) ; op("rClearBelow")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Hi")), 159/125) ; op("eClearAbove")(op("vc17")(op("e17Lo"), op("kab17Lo")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -287/250) ; op("eClearBelow")(op("vc17")(op("e17Lo"), op("kab17Lo")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -11479/10000) ; op("rClearAbove")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Lo")), 57/40) ; op("rClearBelow")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Lo")), 713/500) ; op("eClearAbove")(op("vc17")(op("e17Lo"), op("kab17Hi")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -287/250) ; op("eClearBelow")(op("vc17")(op("e17Lo"), op("kab17Hi")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -11479/10000) ; op("rClearAbove")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Hi")), 57/40) ; op("rClearBelow")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Hi")), 713/500) ; op("eClearAbove")(op("vc17")(op("e17Hi"), op("kab17Lo")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -287/250) ; op("eClearBelow")(op("vc17")(op("e17Hi"), op("kab17Lo")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -11479/10000) ; op("rClearAbove")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Lo")), 57/40) ; op("rClearBelow")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Lo")), 713/500) ; op("eClearAbove")(op("vc17")(op("e17Hi"), op("kab17Hi")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -287/250) ; op("eClearBelow")(op("vc17")(op("e17Hi"), op("kab17Hi")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -11479/10000) ; op("rClearAbove")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Hi")), 57/40) ; op("rClearBelow")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Hi")), 713/500) ; op("eClearAbove")(op("vc20")(op("e20Lo"), op("kab20Lo")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -5689/5000) ; op("eClearBelow")(op("vc20")(op("e20Lo"), op("kab20Lo")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -11377/10000) ; op("rClearAbove")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Lo")), 67/40) ; op("rClearBelow")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Lo")), 419/250) ; op("eClearAbove")(op("vc20")(op("e20Lo"), op("kab20Hi")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -5689/5000) ; op("eClearBelow")(op("vc20")(op("e20Lo"), op("kab20Hi")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -11377/10000) ; op("rClearAbove")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Hi")), 67/40) ; op("rClearBelow")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Hi")), 419/250) ; op("eClearAbove")(op("vc20")(op("e20Hi"), op("kab20Lo")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -5689/5000) ; op("eClearBelow")(op("vc20")(op("e20Hi"), op("kab20Lo")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -11377/10000) ; op("rClearAbove")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Lo")), 67/40) ; op("rClearBelow")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Lo")), 419/250) ; op("eClearAbove")(op("vc20")(op("e20Hi"), op("kab20Hi")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -5689/5000) ; op("eClearBelow")(op("vc20")(op("e20Hi"), op("kab20Hi")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -11377/10000) ; op("rClearAbove")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Hi")), 67/40) ; op("rClearBelow")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Hi")), 419/250) ; 43 op("cDenHi") < 100 2 op("cNumLo") ; 100 2 op("cNumHi") < 47 op("cDenLo")
@basis D.MO.4.1, D.MO.4.2, D.MO.4.3, D.BT.1.1, D.AT.5.1, D.MO.1.2, D.MO.1.3, D.MO.2.1, D.MO.2.2
@math The universal three-point curvature shows that an interior bond well has strictly positive curvNum and curvDen. The e^{-1/10} bracket and the Sugiura exchange brackets are certified. At c = 1/4 the native Weinbaum curve at rho = 3/2, 17/10, 2 satisfies R* in (1271/1000, 1272/1000) and E* in (-11402/10000, -11401/10000), R* in (1425/1000, 1426/1000) and E* in (-11480/10000, -11479/10000), R* in (1675/1000, 1676/1000) and E* in (-11378/10000, -11377/10000), on all four corners of the bracket box. The cleared curvature enclosure 43 cDenHi < 200 cNumLo and 200 cNumHi < 47 cDenLo gives the vibrational force constant in (43/100, 47/100) Ha/a0^2.
@phys The native two-corpus-electron H2 bond at the committed c = 1/4. The Sugiura exchange bracket is certified by the companion Julia oracle from Sugiura's analytical formula, while every elementary integral and Jaa = 5/8 is re-decided by the Lean kernel. The minimum is at rho = 17/10 with D_e = 1479/10000 Ha; the single-zeta Weinbaum CI (c = 1/4) certifies the minimum radius R* in (57/40, 713/500) = (1425/1000, 1426/1000) a0, about 2 percent above the MO.1/MO.2 benchmark 7/5 and not containing it, and the three-point curvature encloses the harmonic force constant in (43/100, 47/100) Ha/a0^2, about 21 percent above the MO.1/MO.2 benchmark 37/100 and not containing it. Standard Math (Sugiura 1927, Z. Phys. 45, 484; Finkelstein & Horowitz 1928, Z. Phys. 48, 118; Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the two-centre Sugiura exchange and elementary integrals are standard analytic 3D integral forms; GenMO4Certificates.jl certifies rational brackets for those analytic formulas, while every elementary integral and Jaa = 5/8 is re-decided by the Lean kernel, standard analytic integral forms of the corpus electron.
@proof forall R_0, R_1, R_2, E_0, E_1, E_2 : bb(Q)[i] ; R_0 < R_1 ==> R_1 < R_2 ==> E_1 < E_0 ==> E_1 < E_2 ==> (0 < op("curvNum")(R_0, R_1, R_2, E_0, E_1, E_2) and 0 < op("curvDen")(R_0, R_1, R_2)) | [D.MO.4.3, D.BT.1.1]
@proof op("e10Lo") < op("expNegTenth")(9) and op("expNegTenth")(9) < op("expNegTenth")(8) and op("expNegTenth")(8) < op("e10Hi") | [D.MO.4.3, D.BT.1.1]
@proof op("eClearAbove")(op("vc15")(op("e15Lo"), op("kab15Lo")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -5701/5000) and op("eClearBelow")(op("vc15")(op("e15Lo"), op("kab15Lo")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -11401/10000) and op("rClearAbove")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Lo")), 1271/1000) and op("rClearBelow")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Lo")), 159/125) and op("eClearAbove")(op("vc15")(op("e15Lo"), op("kab15Hi")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -5701/5000) and op("eClearBelow")(op("vc15")(op("e15Lo"), op("kab15Hi")), op("tc15")(op("e15Lo")), op("sc15")(op("e15Lo")), -11401/10000) and op("rClearAbove")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Hi")), 1271/1000) and op("rClearBelow")(op("rho15"), op("tc15")(op("e15Lo")), op("vc15")(op("e15Lo"), op("kab15Hi")), 159/125) and op("eClearAbove")(op("vc15")(op("e15Hi"), op("kab15Lo")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -5701/5000) and op("eClearBelow")(op("vc15")(op("e15Hi"), op("kab15Lo")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -11401/10000) and op("rClearAbove")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Lo")), 1271/1000) and op("rClearBelow")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Lo")), 159/125) and op("eClearAbove")(op("vc15")(op("e15Hi"), op("kab15Hi")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -5701/5000) and op("eClearBelow")(op("vc15")(op("e15Hi"), op("kab15Hi")), op("tc15")(op("e15Hi")), op("sc15")(op("e15Hi")), -11401/10000) and op("rClearAbove")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Hi")), 1271/1000) and op("rClearBelow")(op("rho15"), op("tc15")(op("e15Hi")), op("vc15")(op("e15Hi"), op("kab15Hi")), 159/125) | [D.MO.4.3, D.MO.4.1, D.MO.4.2, D.AT.5.1]
@proof op("eClearAbove")(op("vc17")(op("e17Lo"), op("kab17Lo")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -287/250) and op("eClearBelow")(op("vc17")(op("e17Lo"), op("kab17Lo")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -11479/10000) and op("rClearAbove")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Lo")), 57/40) and op("rClearBelow")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Lo")), 713/500) and op("eClearAbove")(op("vc17")(op("e17Lo"), op("kab17Hi")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -287/250) and op("eClearBelow")(op("vc17")(op("e17Lo"), op("kab17Hi")), op("tc17")(op("e17Lo")), op("sc17")(op("e17Lo")), -11479/10000) and op("rClearAbove")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Hi")), 57/40) and op("rClearBelow")(op("rho17"), op("tc17")(op("e17Lo")), op("vc17")(op("e17Lo"), op("kab17Hi")), 713/500) and op("eClearAbove")(op("vc17")(op("e17Hi"), op("kab17Lo")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -287/250) and op("eClearBelow")(op("vc17")(op("e17Hi"), op("kab17Lo")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -11479/10000) and op("rClearAbove")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Lo")), 57/40) and op("rClearBelow")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Lo")), 713/500) and op("eClearAbove")(op("vc17")(op("e17Hi"), op("kab17Hi")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -287/250) and op("eClearBelow")(op("vc17")(op("e17Hi"), op("kab17Hi")), op("tc17")(op("e17Hi")), op("sc17")(op("e17Hi")), -11479/10000) and op("rClearAbove")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Hi")), 57/40) and op("rClearBelow")(op("rho17"), op("tc17")(op("e17Hi")), op("vc17")(op("e17Hi"), op("kab17Hi")), 713/500) and op("eClearAbove")(op("vc20")(op("e20Lo"), op("kab20Lo")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -5689/5000) and op("eClearBelow")(op("vc20")(op("e20Lo"), op("kab20Lo")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -11377/10000) and op("rClearAbove")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Lo")), 67/40) and op("rClearBelow")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Lo")), 419/250) and op("eClearAbove")(op("vc20")(op("e20Lo"), op("kab20Hi")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -5689/5000) and op("eClearBelow")(op("vc20")(op("e20Lo"), op("kab20Hi")), op("tc20")(op("e20Lo")), op("sc20")(op("e20Lo")), -11377/10000) and op("rClearAbove")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Hi")), 67/40) and op("rClearBelow")(op("rho20"), op("tc20")(op("e20Lo")), op("vc20")(op("e20Lo"), op("kab20Hi")), 419/250) and op("eClearAbove")(op("vc20")(op("e20Hi"), op("kab20Lo")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -5689/5000) and op("eClearBelow")(op("vc20")(op("e20Hi"), op("kab20Lo")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -11377/10000) and op("rClearAbove")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Lo")), 67/40) and op("rClearBelow")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Lo")), 419/250) and op("eClearAbove")(op("vc20")(op("e20Hi"), op("kab20Hi")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -5689/5000) and op("eClearBelow")(op("vc20")(op("e20Hi"), op("kab20Hi")), op("tc20")(op("e20Hi")), op("sc20")(op("e20Hi")), -11377/10000) and op("rClearAbove")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Hi")), 67/40) and op("rClearBelow")(op("rho20"), op("tc20")(op("e20Hi")), op("vc20")(op("e20Hi"), op("kab20Hi")), 419/250) | [D.MO.4.3, D.MO.4.1, D.MO.4.2, D.AT.5.1]
@proof 43 op("cDenHi") < 100 2 op("cNumLo") and 100 2 op("cNumHi") < 47 op("cDenLo") | [D.MO.4.3, D.BT.1.1]
@decl Qubiticks.MO4.MO4_convexity_curvature_and_native_h2_well

-/
end MO4

end Qubiticks
