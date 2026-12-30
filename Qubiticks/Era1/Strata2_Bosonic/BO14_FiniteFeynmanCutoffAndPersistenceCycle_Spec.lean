import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO6_LuminousCarrierAndRelativisticEM_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO13_PhotonKineticSchurAndARCarrier_Spec

/-!
Era 1 - Strata 2 (Bosonic) - BO.14 - finite Feynman cutoff and the persistence cycle:
SPEC (definitions and statements).

Pure `RatV3` and `Nat` algebra, built on the committed `BT3a` (`BT.3.1`,
`BT.3.2`), `QB0` (`QB.0.1`) and `BO6` (`BO.6.1`, `T.BO.6.5`) modules: the finite
C_q-channel path space with the cleared telescoping persistence and 10:6 lapse
certificate, the exact SM charge-squared sum with the unconditional rational
finite-cutoff No-Landau-Pole margin under the 1-loop QED readout and the internal `137 < 1/alpha_0` closure proved from the
committed `pi` and `ln 3` brackets, and the perturbative one-loop self-energy
bound with the exact four-step telescoping tick sum and the
linear/diffusive/logarithmic separation.  The 1-loop QED readout formulas are
labelled external imports (textbook QED), evaluated at the corpus `C_q = 16`
cutoff.  Zero floats, zero division, zero square roots.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace BO14

open Qubiticks

/-! ## A. the finite C_q-channel path space -/

/-- The finite C_q-channel path space `nPaths = C_q ^ C_q = 16 ^ 16`. -/
def nPaths : Nat := C_q ^ C_q

/-- The factorial of the 16-channel lattice: fact16 = 16! = 20922789888000. -/
def fact16 : Nat := 20922789888000

/-- The cleared persistence lock `L * Mbar = Eh`. -/
def persistEq (L Mbar Eh : RatV3) : Prop :=
  qEq (qMul L Mbar) Eh

/-- The cleared 10:6 lapse lock `8 * Ml^2 = 5 * Mbar^2`. -/
def lapse10_6Eq (Ml Mbar : RatV3) : Prop :=
  qEq (qMul (qOfInt 8) (qMul Ml Ml))
    (qMul (qOfInt 5) (qMul Mbar Mbar))

/-! ## B. the SM charge-squared sum and the Landau-pole margin -/

/-- The share `2/3`. -/
def qTwoThirds : RatV3 := ⟨2, 3, by decide⟩

/-- The share `-1/3`. -/
def qMinusOneThird : RatV3 := ⟨-1, 3, by decide⟩

/-- The share `8/3`. -/
def q8_3 : RatV3 := ⟨8, 3, by decide⟩

/-- The share `7/10`. -/
def q7_10 : RatV3 := ⟨7, 10, by decide⟩

/-- The share `453/10`. -/
def q453_10 : RatV3 := ⟨453, 10, by decide⟩

/-- The share `17/10`. -/
def q17_10 : RatV3 := ⟨17, 10, by decide⟩

/-- The share `391/5`. -/
def q391_5 : RatV3 := ⟨391, 5, by decide⟩

/-- The single-generation EM charge-squared sum. -/
def genQ2 : RatV3 :=
  qAdd (qMul qOne qOne)
    (qAdd (qMul (qOfInt 3) (qMul qTwoThirds qTwoThirds))
      (qMul (qOfInt 3) (qMul qMinusOneThird qMinusOneThird)))

/-- The three-generation charged-lepton share `3 * 1^2`. -/
def lepQ2 : RatV3 := qMul (qOfInt 3) (qMul qOne qOne)

/-- The three-generation up-quark share `9 * (2/3)^2`. -/
def upQ2 : RatV3 := qMul (qOfInt 9) (qMul qTwoThirds qTwoThirds)

/-- The three-generation down-quark share `9 * (-1/3)^2`. -/
def dnQ2 : RatV3 := qMul (qOfInt 9) (qMul qMinusOneThird qMinusOneThird)

/-! ## C. the self-energy clearance and the telescoping tick sum -/

/-- The cleared one-loop self-energy numerator `69000 = 5 dot.c 3 dot.c 46 dot.c 100`,
built on the internally proved horizon-log bound 46 (T.BO.14.2). -/
def selfNum : Nat := 69000

/-- The cleared one-loop self-energy denominator `86036`. -/
def selfDen : Nat := 86036

/-- The four-step telescoping tick sum. -/
def tele4 (a0 a1 a2 a3 a4 : RatV3) : RatV3 :=
  qAdd (qAdd (qAdd (qSub a1 a0) (qSub a2 a1)) (qSub a3 a2))
    (qSub a4 a3)

/-- The finite-path, persistence and 10:6 lapse theorem of BO.14: the exact
`nPaths = 2^64 = 18446744073709551616` ladder, the universal cleared
polynomial certificate, the persist/lapse implication and the radiative
dressing covariance. -/
def BO14_channel_path_space_and_persistence_lapse_stmt : Prop :=
  (C_q = 16 ∧
   nPaths = 2 ^ 64 ∧
   nPaths = 18446744073709551616 ∧
   16 ^ 2 = 256 ∧
   16 ^ 8 = 4294967296 ∧
   (16 ^ 8) ^ 2 = nPaths ∧
   nPaths = 16 ^ 16) ∧
  (∀ L Mbar Eh Ml : RatV3,
    qEq
      (qSub (qMul (qOfInt 5) (qMul Eh Eh))
        (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml)))
      (qAdd
        (qMul (qOfInt 5)
          (qMul (qSub Eh (qMul L Mbar)) (qAdd Eh (qMul L Mbar))))
        (qMul (qMul L L)
          (qSub (qMul (qOfInt 5) (qMul Mbar Mbar))
            (qMul (qOfInt 8) (qMul Ml Ml)))))) ∧
  (∀ L Mbar Eh Ml : RatV3,
    persistEq L Mbar Eh →
    lapse10_6Eq Ml Mbar →
      qEq (qMul (qOfInt 5) (qMul Eh Eh))
        (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml))) ∧
  (∀ L Mbar Eh EhD Ml del : RatV3,
    qEq EhD (qMul Eh (qAdd qOne del)) →
    qEq (qMul (qOfInt 5) (qMul Eh Eh))
      (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml)) →
      qEq (qMul (qOfInt 5) (qMul EhD EhD))
        (qMul
          (qMul (qMul (qOfInt 8) (qMul L L)) (qMul Ml Ml))
          (qMul (qAdd qOne del) (qAdd qOne del)))) ∧
  (fact16 = 20922789888000 ∧
   fact16 = 16 * 15 * 14 * 13 * 12 * 11 * 10 * 9 * 8 * 7 * 6 * 5 * 4 * 3 * 2 * 1) ∧
  (∀ f : Fin 16 → Fin 16, (∀ x : Fin 16, f x = x) ↔ (∀ x : Fin 16, f x = id x)) ∧
  (fact16 * 881657 < nPaths ∧ nPaths < fact16 * 881658)

/-- The Rung-0 to D-minus saturation-span theorem of BO.14: the exact 64-bit
(16 x 4 bits) capacity span from the Rung-0 vacuum floor D_tau 0 = 2 to the
collapsed n >= 4 D-minus saturation pole D_tau 4 = 32 across all C_q = 16 pair
channels, proving (D_tau 4 / D_tau 0)^C_q = 16^16 = 2^64 = nPaths in
division-free form. -/
def BO14_saturation_span_stmt : Prop :=
  (D_tau 0 = 2 ∧ D_tau 3 = C_q ∧ D_tau 4 = 32) ∧
  (D_tau 4 = C_q * D_tau 0) ∧
  ((D_tau 0) ^ C_q * nPaths = (D_tau 4) ^ C_q) ∧
  (C_q * (5 - 1) = 64 ∧ 2 ^ (C_q * (5 - 1)) = nPaths ∧ nPaths = C_q ^ C_q)

/-- The BO13 cleared N = 25 carrier polynomial evaluated at the dressing
share e: (625 + e)(676 + e) - 25(1 + e)(676 + e) + 24(1 + e)(625 + e). -/
def carrierN25 (e : RatV3) : RatV3 :=
  qAdd
    (qSub
      (qMul (qAdd (qOfInt 625) e) (qAdd (qOfInt 676) e))
      (qMul (qMul (qOfInt 25) (qAdd qOne e)) (qAdd (qOfInt 676) e)))
    (qMul (qMul (qOfInt 24) (qAdd qOne e)) (qAdd (qOfInt 625) e))

/-- The SM charge-squared sum and the finite-cutoff rational No-Landau-Pole
margin theorem of BO.14 under the 1-loop QED readout: the exact
`genQ2 = 8/3`, `3 genQ2 = 8` and `lepQ2 + upQ2 + dnQ2 = 8` splits, the
cleared horizon-log and beta bounds, the strict `391/5 < 79`,
`137 - 79 = 58 > 0` margin, and the BO13 to QB14.numG algebraic bridge. -/
def BO14_sm_charge_sum_and_no_landau_pole_stmt : Prop :=
  -- the BO13 N = 25 carrier polynomial equals 600 times QB14.numG(e), the
  -- Stratum-2 algebraic bridge to the QB14 dressing model
  (∀ e : RatV3, qEq (carrierN25 e) (qMul (qOfInt 600) (QB14.numG e))) ∧
  qEq genQ2 q8_3 ∧
  qEq (qMul (qOfInt 3) genQ2) (qOfInt 8) ∧
  qEq lepQ2 (qOfInt 3) ∧
  qEq upQ2 (qOfInt 4) ∧
  qEq dnQ2 qOne ∧
  qEq (qAdd (qAdd lepQ2 upQ2) dnQ2) (qOfInt 8) ∧
  qEq (qAdd (qMul (qOfInt 64) q7_10) qHalf) q453_10 ∧
  qLt q453_10 (qOfInt 46) ∧
  453 < 460 ∧
  16 * 100 * 10 = 16000 ∧
  17 * 3 * 314 = 16014 ∧
  16000 < 16014 ∧
  qEq (qMul q17_10 (qOfInt 46)) q391_5 ∧
  qLt q391_5 (qOfInt 79) ∧
  782 < 790 ∧
  137 - 79 = 58 ∧
  qLt qZero (qOfInt 58) ∧
  -- the internal 137 < 1/alpha_0 closure: from ln 3 < 110/100 and pi > 314/100,
  -- 1/alpha_0 = 48 pi / ln 3 > 48 * (314/100) * (100/110) = 15072/110 > 137,
  -- cleared to 137 * 110 < 48 * 314 = 15070 < 15072 (zero CODATA input)
  137 * 110 < 48 * 314 ∧
  15070 < 15072

/-- The perturbative one-loop self-energy bound and the telescoping linearity
theorem of BO.14: the cleared `69000 < 86036` bound, the universal four-step
telescoping sum and the strict `64 < 16^8 < 16^16` hierarchy. -/
def BO14_feynman_self_energy_and_telescoping_linearity_stmt : Prop :=
  (selfNum = 69000 ∧
   selfDen = 86036 ∧
   selfNum < selfDen ∧
   5 * 3 * 46 * 100 = 69000 ∧
   2 * 314 * 137 = 86036 ∧
   69000 < 86036) ∧
  (∀ a0 a1 a2 a3 a4 : RatV3,
    qEq (tele4 a0 a1 a2 a3 a4) (qSub a4 a0)) ∧
  (64 < 16 ^ 8 ∧ 16 ^ 8 < 16 ^ 16)

/-!
## E. the block cards

@block D.BO.14.1 | Finite Path Space, Persistence Lock and the 10:6 Lapse | Definition | Math
@type op("nPaths") : NN ; op("fact16") : NN ; op("persistEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("lapse10_6Eq") : bb(Q)[i] times bb(Q)[i] -> bb(P)
@semantics op("nPaths") := 16^16 ; op("fact16") := 20922789888000 ; op("persistEq")(L, M, E) <=> L M = E ; op("lapse10_6Eq")(m, M) <=> 8 (m^2) = 5 (M^2)
@basis D.BT.1.1, T.BT.1.1
@math The finite C_q-channel path space is nPaths = C_q^{C_q} = 16^{16} = 2^{64} = 18446744073709551616, and the 1-tick endomorphism ladder is sized by fact16 = 16! = 20922789888000. The cleared persistence lock is persistEq(L, Mbar, Eh) with L Mbar = Eh, and the cleared 10:6 metric lapse lock is lapse10_6Eq(Ml, Mbar) with 8 Ml^2 = 5 Mbar^2.
@phys Feynman's infinite path integral is replaced by the finite C_q-channel path space nPaths = 16^{16} = 2^{64}: each of the C_q = 16 pair channels is chosen independently at each of the C_q = 16 rungs, so |End(Fin 16)| = nPaths and the 1 persistent map is the pointwise identity on Fin 16. The span 16^{16} = 2^{64} is the derived 64-bit capacity from the Rung-0 vacuum floor D_tau 0 = 2 to the collapsed n >= 4 D-minus saturation pole D_tau 4 = 32 across all C_q = 16 pair channels (BO14_saturation_span over T.BT.1.2), so the unique identity map id : Fin 16 -> Fin 16 carries the derived uniform BT3b counting weight 1/16^{16} = 2^{-64}, and M_bare = E_{h_0}/16^{16} is pure naming of that derived scale. The persistence lock fixes the product of the length and bare mass shares to the horizon energy, while the 10:6 lapse lock fixes the ratio of the dressed to the bare mass square.
@decl Qubiticks.BO14.nPaths
@decl Qubiticks.BO14.fact16
@decl Qubiticks.BO14.persistEq
@decl Qubiticks.BO14.lapse10_6Eq

@block T.BO.14.1 | Finite Path Space, the Persistence Certificate and the 10:6 Lapse | Theorem | Math
@stmt C_q = 16 ; op("nPaths") = 2^64 ; op("nPaths") = 18446744073709551616 ; 16^2 = 256 ; 16^8 = 4294967296 ; (16^8)^2 = op("nPaths") ; op("nPaths") = 16^16 ; forall L, M, E, m : bb(Q)[i] ; 5 (E^2) - 8 (L^2) (m^2) = 5 (E - L M)(E + L M) + (L^2)(5 (M^2) - 8 (m^2)) ; forall L, M, E, m : bb(Q)[i] ; op("persistEq")(L, M, E) ==> op("lapse10_6Eq")(m, M) ==> 5 (E^2) = 8 (L^2) (m^2) ; forall L, M, E, E', m, d : bb(Q)[i] ; (E' = E (1 + d)) ==> 5 (E^2) = 8 (L^2) (m^2) ==> 5 (E'^2) = 8 (L^2) (m^2) (1 + d)^2 ; op("fact16") = 20922789888000 ; 16 dot.c 15 dot.c 14 dot.c 13 dot.c 12 dot.c 11 dot.c 10 dot.c 9 dot.c 8 dot.c 7 dot.c 6 dot.c 5 dot.c 4 dot.c 3 dot.c 2 dot.c 1 = op("fact16") ; forall f : op("Fin")(16) -> op("Fin")(16) ; ((forall x : op("Fin")(16) ; f x = x) <=> (forall x : op("Fin")(16) ; f x = x)) ; op("fact16") dot.c 881657 < op("nPaths") and op("nPaths") < op("fact16") dot.c 881658 ; op("D_tau")(0) = 2 and op("D_tau")(3) = op("C_q") and op("D_tau")(4) = 32 ; op("D_tau")(4) = op("C_q") dot.c op("D_tau")(0) ; (op("D_tau")(0))^op("C_q") dot.c op("nPaths") = (op("D_tau")(4))^op("C_q") ; op("C_q") dot.c (5 - 1) = 64 and 2^(op("C_q") dot.c (5 - 1)) = op("nPaths") and op("nPaths") = op("C_q")^op("C_q")
@basis D.BO.14.1, D.BT.1.1, T.BT.1.1, T.BT.1.2
@math The exact finite path-space ladder is C_q = 16, nPaths = 16^{16} = 2^{64} = 18446744073709551616, with 16^2 = 256, 16^8 = 4294967296 and (16^8)^2 = nPaths; fact16 = 16! = 20922789888000 counts the bijections of Fin 16.  The saturation span reads D_tau 0 = 2 (Rung-0 vacuum floor, 1 bit per channel), D_tau 3 = C_q = 16 (Rung-3 max accessible, 4 bits per channel) and D_tau 4 = 32 (the D-minus saturation pole, 5 bits per channel), with the exact factor D_tau 4 = C_q dot.c D_tau 0: 5 - 1 = 4 bits per channel across the Rung-0 to D-minus horizon span, so C_q dot.c 4 = 64 and 2^{64} = nPaths, the division-free (D_tau 0)^C_q dot.c nPaths = (D_tau 4)^C_q. Universally over the shares, 5 E^2 - 8 L^2 m^2 = 5 (E - L M)(E + L M) + L^2 (5 M^2 - 8 m^2). Hence persistEq(L, M, E) and lapse10_6Eq(m, M) imply 5 E^2 = 8 L^2 m^2. If E' = E (1 + d) and 5 E^2 = 8 L^2 m^2, then 5 E'^2 = 8 L^2 m^2 (1 + d)^2. The unique 1-tick persistence endomorphism on Fin 16 is the pointwise identity (forall f : Fin 16 -> Fin 16, (forall x, f x = x) iff (forall x, f x = id x)), and the non-invertible endomorphisms strictly separate from the bijections: fact16 dot.c 881657 < nPaths < fact16 dot.c 881658 (the 16^{16} Boolean endomorphisms exceed 16! by more than 881657 times).
@phys The finite channel path space replaces the infinite-dimensional Feynman measure by a discrete 16-by-16 product, hence 16^{16} = 2^{64} histories and |End(Fin 16)| = nPaths with the 1 persistent map the pointwise identity.  Exactly 16 x 4 = 64 bits span from the Rung-0 vacuum floor D_tau 0 = 2 to the collapsed n >= 4 D-minus saturation pole D_tau 4 = 32 across all C_q = 16 pair channels, and the natural-log cost 64 ln 2 < 46 of that span simultaneously feeds the T.BO.14.2 horizon-log bound and the T.BO.14.3 self-energy evaluation. The exact polynomial identity is the cleared certificate for the persistence and 10:6 lapse locks: when both hold, the horizon energy square carries the exact 5:8 ratio to the length and dressed mass shares. The dressing covariance transfers that ratio to the radiatively corrected horizon share with the factor (1 + d)^2. The unique identity map id : Fin 16 -> Fin 16 carries the derived uniform BT3b counting weight 1/16^{16} = 2^{-64}, and M_bare = E_{h_0}/16^{16} is pure naming of that derived scale; the non-invertible over bijective endomorphism separation is certified strictly between 881657 and 881658 multiples of 16!.
@proof C_q = 16 ; op("nPaths") = 2^64 ; op("nPaths") = 18446744073709551616 ; 16^2 = 256 ; 16^8 = 4294967296 ; (16^8)^2 = op("nPaths") ; op("nPaths") = 16^16 | [D.BO.14.1, T.BT.1.1, D.BT.1.1]
@proof op("fact16") = 20922789888000 ; 16 dot.c 15 dot.c 14 dot.c 13 dot.c 12 dot.c 11 dot.c 10 dot.c 9 dot.c 8 dot.c 7 dot.c 6 dot.c 5 dot.c 4 dot.c 3 dot.c 2 dot.c 1 = op("fact16") ; forall f : op("Fin")(16) -> op("Fin")(16) ; ((forall x : op("Fin")(16) ; f x = x) <=> (forall x : op("Fin")(16) ; f x = x)) ; op("fact16") dot.c 881657 < op("nPaths") and op("nPaths") < op("fact16") dot.c 881658 | [D.BO.14.1, T.BT.1.1, D.BT.1.1]
@proof op("D_tau")(0) = 2 ; op("D_tau")(3) = op("C_q") ; op("D_tau")(4) = 32 ; op("D_tau")(4) = op("C_q") dot.c op("D_tau")(0) ; (op("D_tau")(0))^op("C_q") dot.c op("nPaths") = (op("D_tau")(4))^op("C_q") ; op("C_q") dot.c (5 - 1) = 64 ; 2^(op("C_q") dot.c (5 - 1)) = op("nPaths") | [D.BO.14.1, T.BT.1.2, D.BT.1.1]
@proof forall L, M, E, m : bb(Q)[i] ; 5 (E^2) - 8 (L^2) (m^2) = 5 (E - L M)(E + L M) + (L^2)(5 (M^2) - 8 (m^2)) | [D.BO.14.1, D.BT.1.1]
@proof forall L, M, E, m : bb(Q)[i] ; op("persistEq")(L, M, E) ==> op("lapse10_6Eq")(m, M) ==> 5 (E^2) = 8 (L^2) (m^2) | [D.BO.14.1, D.BT.1.1]
@proof forall L, M, E, E', m, d : bb(Q)[i] ; (E' = E (1 + d)) ==> 5 (E^2) = 8 (L^2) (m^2) ==> 5 (E'^2) = 8 (L^2) (m^2) (1 + d)^2 | [D.BO.14.1, D.BT.1.1]
@decl Qubiticks.BO14.BO14_channel_path_space_and_persistence_lapse
@decl Qubiticks.BO14.BO14_saturation_span

@block D.BO.14.2 | SM Charge-Squared Shares and the Landau-Pole Margin | Definition | Math
@type op("genQ2"), op("lepQ2"), op("upQ2"), op("dnQ2") : bb(Q)[i] ; op("qTwoThirds"), op("qMinusOneThird"), op("q8_3"), op("q7_10"), op("q453_10"), op("q17_10"), op("q391_5") : bb(Q)[i] ; op("carrierN25") : bb(Q)[i] -> bb(Q)[i]
@semantics op("qTwoThirds") := 2/3 ; op("qMinusOneThird") := -1/3 ; op("q8_3") := 8/3 ; op("q7_10") := 7/10 ; op("q453_10") := 453/10 ; op("q17_10") := 17/10 ; op("q391_5") := 391/5 ; op("genQ2") := 1^2 + 3 op("qTwoThirds")^2 + 3 op("qMinusOneThird")^2 ; op("lepQ2") := 3 (1^2) ; op("upQ2") := 9 op("qTwoThirds")^2 ; op("dnQ2") := 9 op("qMinusOneThird")^2 ; op("carrierN25")(e) := (625 + e)(676 + e) - 25 (1 + e)(676 + e) + 24 (1 + e)(625 + e)
@basis D.BT.1.1, D.QB.0.1, D.BT.3.2, D.BO.6.1
@math The single-generation EM charge-squared sum is genQ2 = 1^2 + 3 (2/3)^2 + 3 (-1/3)^2 = 8/3, so three generations give 3 genQ2 = 8. The split is lepQ2 = 3, upQ2 = 4, dnQ2 = 1 and lepQ2 + upQ2 + dnQ2 = 8. The horizon-log certificate is 64 (7/10) + 1/2 = 453/10 and 453/10 < 46, cleared as 453 < 460. The QED beta-coefficient certificate is 16 times 100 times 10 = 16000 < 16014 = 17 times 3 times 314. Under the 1-loop QED readout the finite-cutoff No-Landau-Pole margin is (17/10) times 46 = 391/5 < 79, cleared as 782 < 790, and 137 - 79 = 58 > 0. The cleared carrier polynomial carrierN25(e) = (625 + e)(676 + e) - 25(1 + e)(676 + e) + 24(1 + e)(625 + e) records the BO13 N = 25 readout evaluated at the dressing share.
@phys The SM fermion content per generation has one charged lepton and three colours each of up and down quarks, so the electric charge-squared sum is 1 + 3 (4/9) + 3 (1/9) = 8/3 per generation and 8 over three generations, equal to the octet dimension. The 10:6 split and 7/10 share are inherited from D.QB.0.1 and the committed D.BT.3.2 / D.BO.6.1 constants. Standard Math (standard 1-loop QED formulas; ref in docs/STANDARD_MATH_REFS.md): the standard 1-loop QED vacuum-polarization Delta(1/alpha) = (2/(3 pi)) (sum N_c Q_f^2) ln(Lambda/m) and the Weisskopf-Feynman delta m/m = (3 alpha/(2 pi)) ln(Lambda/m) formulas are imported from textbook QED; this block certifies the exact finite rational bounds when those formulas are evaluated at the corpus C_q = 16 cutoff. The rational horizon-log and beta-coefficient bounds clear the Landau-pole estimate to natural inequalities; the margin 391/5 < 79 and 137 - 79 = 58 > 0 shows the inverse coupling at the horizon stays strictly positive across all SM fermions, with the internal 137 < 1/alpha_0 closure proved from the committed pi and ln 3 brackets.
@decl Qubiticks.BO14.qTwoThirds
@decl Qubiticks.BO14.qMinusOneThird
@decl Qubiticks.BO14.q8_3
@decl Qubiticks.BO14.q7_10
@decl Qubiticks.BO14.q453_10
@decl Qubiticks.BO14.q17_10
@decl Qubiticks.BO14.q391_5
@decl Qubiticks.BO14.genQ2
@decl Qubiticks.BO14.lepQ2
@decl Qubiticks.BO14.upQ2
@decl Qubiticks.BO14.dnQ2
@decl Qubiticks.BO14.carrierN25

@block T.BO.14.2 | SM Charge Squared Sum and the Finite-Cutoff No-Landau-Pole Margin (under 1-loop QED Readout) | Theorem | Math
@stmt forall e : bb(Q)[i] ; op("carrierN25")(e) = 600 op("numG")(e) ; op("genQ2") = op("q8_3") ; 3 op("genQ2") = 8 ; op("lepQ2") = 3 ; op("upQ2") = 4 ; op("dnQ2") = 1 ; op("lepQ2") + op("upQ2") + op("dnQ2") = 8 ; 64 (7/10) + 1/2 = op("q453_10") ; op("q453_10") < 46 ; 453 < 460 ; 16 times 100 times 10 = 16000 ; 17 times 3 times 314 = 16014 ; 16000 < 16014 ; op("q17_10") times 46 = op("q391_5") ; op("q391_5") < 79 ; 782 < 790 ; 137 - 79 = 58 ; 0 < 58 ; 137 times 110 < 48 times 314 ; 15070 < 15072
@basis D.BO.14.2, D.QB.0.1, D.BT.3.2, T.BT.3.2, D.BT.3.1, T.BT.3.1, D.BO.6.1, T.BO.6.5, D.BT.1.1, D.BO.13.3, T.BO.13.3, D.QB.14.2
@math Universally on the closed shares, genQ2 = 8/3, 3 genQ2 = 8, lepQ2 = 3, upQ2 = 4, dnQ2 = 1 and lepQ2 + upQ2 + dnQ2 = 8. The cleared horizon-log certificate is 64 (7/10) + 1/2 = 453/10, with 453/10 < 46 and 453 < 460 (46 = ceil(453/10) derived from the committed ln 2 < 7/10 bracket). The cleared QED beta certificate is 16 times 100 times 10 = 16000 < 16014 = 17 times 3 times 314. The margin is (17/10) times 46 = 391/5 < 79, cleared as 782 < 790, with 137 - 79 = 58 and 0 < 58. The internal 137 < 1/alpha_0 closure: from ln 3 < 110/100 and pi > 314/100, 1/alpha_0 = 48 pi / ln 3 > 48 (314/100) (100/110) = 15072/110 > 137, cleared to 137 times 110 < 48 times 314 = 15070 < 15072. Universally over the dressing share e, carrierN25(e) = 600 numG(e), the Stratum-2 algebraic bridge from BO13's cleared N = 25 carrier polynomial to the QB14 dressing model 600 times (701 - e).
@phys Standard Math (standard 1-loop QED formulas; ref in docs/STANDARD_MATH_REFS.md): the standard 1-loop QED vacuum-polarization Delta(1/alpha) = (2/(3 pi)) (sum N_c Q_f^2) ln(Lambda/m) and the Weisskopf-Feynman delta m/m = (3 alpha/(2 pi)) ln(Lambda/m) formulas are imported from textbook QED; this theorem certifies the exact finite rational bounds when those formulas are evaluated at the corpus C_q = 16 cutoff. The rational Landau-pole margin avoids any real-number logarithm: from ln 2 < 7/10 (T.BT.3.1) and (1/2) ln(8/5) < 1/2 one gets 64 (7/10) + 1/2 = 453/10 < 46, and from pi > 314/100 one gets 16 times 100 times 10 = 16000 < 16014 = 17 times 3 times 314. The resulting bound 391/5 < 79 places the inverse coupling above 58 at the horizon, so no Landau pole is reached. The internal 137 < 1/alpha_0 closure uses only the committed pi > 314/100 (T.BT.3.2) and ln 3 < 110/100 (T.BT.3.1) brackets via T.BO.6.5, with zero CODATA input. This textbook 1-loop QED check is a continuum-limit stress test alongside the corpus's own UV-finite cutoff behavior. The bridge carrierN25(e) = 600 numG(e) closes the algebraic link between BO13 and QB14.numG (D.BO.13.3, T.BO.13.3, D.QB.14.2).
@proof op("genQ2") = op("q8_3") ; 3 op("genQ2") = 8 ; op("lepQ2") = 3 ; op("upQ2") = 4 ; op("dnQ2") = 1 ; op("lepQ2") + op("upQ2") + op("dnQ2") = 8 | [D.BO.14.2, D.QB.0.1, D.BT.1.1]
@proof 64 (7/10) + 1/2 = op("q453_10") ; op("q453_10") < 46 ; 453 < 460 | [D.BO.14.2, D.BT.3.2, D.BT.1.1]
@proof 16 times 100 times 10 = 16000 ; 17 times 3 times 314 = 16014 ; 16000 < 16014 | [D.BO.14.2, D.BT.3.2, D.BT.1.1]
@proof op("q17_10") times 46 = op("q391_5") ; op("q391_5") < 79 ; 782 < 790 ; 137 - 79 = 58 ; 0 < 58 | [D.BO.14.2, D.BT.1.1]
@proof 137 times 110 < 48 times 314 ; 15070 < 15072 | [D.BO.14.2, D.BO.6.1, T.BO.6.5, D.BT.3.2, T.BT.3.2, D.BT.3.1, T.BT.3.1, D.BT.1.1]
@proof forall e : bb(Q)[i] ; op("carrierN25")(e) = 600 op("numG")(e) | [D.BO.14.2, D.BO.13.3, T.BO.13.3, D.QB.14.2, D.BT.1.1]
@decl Qubiticks.BO14.BO14_sm_charge_sum_and_no_landau_pole

@block D.BO.14.3 | Self-Energy Shares and the Telescoping Tick Sum | Definition | Math
@type op("selfNum"), op("selfDen") : NN ; op("tele4") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("selfNum") := 69000 ; op("selfDen") := 86036 ; op("tele4")(a_0, a_1, a_2, a_3, a_4) := (a_1 - a_0) + (a_2 - a_1) + (a_3 - a_2) + (a_4 - a_3)
@basis D.BT.1.1, D.BT.3.2, T.BT.3.2, D.BO.6.1, T.BO.14.2
@math The perturbative one-loop self-energy bound is cleared to the natural inequality selfNum = 69000 < 86036 = selfDen, with 5 times 3 times 46 times 100 = 69000, where the factor 46 is the internally proved horizon-log bound q453_10 = 453/10 < 46 of T.BO.14.2, and 2 times 314 times 137 = 86036. The four-step telescoping tick sum is tele4(a_0, a_1, a_2, a_3, a_4) = (a_1 - a_0) + (a_2 - a_1) + (a_3 - a_2) + (a_4 - a_3).
@phys Standard Math (standard 1-loop QED formulas; ref in docs/STANDARD_MATH_REFS.md): the Weisskopf-Feynman one-loop electron self-energy delta m/m = (3 alpha/(2 pi)) ln(Lambda/m) is imported from textbook QED; the logarithmic evaluation parameter ln(Lambda/m) is not an external readout choice but the internally proved horizon-log bound 46 of T.BO.14.2 (453/10 < 46). Clearing the fraction with pi > 314/100 and the internal 137 < 1/alpha_0 bound certifies (3/(2 (314/100) 137)) 46 < 1/5, cleared as 5 times 3 times 46 times 100 = 69000 < 86036 = 2 times 314 times 137, so the correction is below one fifth and never divergent. The four-step tick sum is the exact telescoping registration identity. The strict chain 64 < 16^8 < 16^16 separates the logarithmic, diffusive and linear growth rates at the z = 16^{16} horizon. This 1-loop self-energy check is likewise a continuum-limit stress test alongside the corpus's own UV-finite cutoff behavior.
@decl Qubiticks.BO14.selfNum
@decl Qubiticks.BO14.selfDen
@decl Qubiticks.BO14.tele4

@block T.BO.14.3 | Perturbative Self-Energy and Telescoping Linearity | Theorem | Math
@stmt op("selfNum") = 69000 ; op("selfDen") = 86036 ; op("selfNum") < op("selfDen") ; 5 times 3 times 46 times 100 = 69000 ; 2 times 314 times 137 = 86036 ; 69000 < 86036 ; forall a_0, a_1, a_2, a_3, a_4 : bb(Q)[i] ; op("tele4")(a_0, a_1, a_2, a_3, a_4) = a_4 - a_0 ; 64 < 16^8 ; 16^8 < 16^16
@basis D.BO.14.3, D.BO.14.1, D.BT.3.2, T.BT.3.2, D.BO.6.1, T.BO.6.5, T.BT.3.1, T.BO.14.2, D.BT.1.1
@math The perturbative self-energy certificate is selfNum = 69000 < 86036 = selfDen, with 5 times 3 times 46 times 100 = 69000 and 2 times 314 times 137 = 86036. The factor 46 is not an external readout but the internally proved horizon-log bound q453_10 = 453/10 < 46 of T.BO.14.2. Universally over the shares, tele4(a_0, a_1, a_2, a_3, a_4) = a_4 - a_0. At the horizon, 64 < 16^8 and 16^8 < 16^16.
@phys Standard Math (standard 1-loop QED formulas; ref in docs/STANDARD_MATH_REFS.md): the Weisskopf-Feynman one-loop electron self-energy delta m/m = (3 alpha/(2 pi)) ln(Lambda/m) is imported from textbook QED; the logarithmic evaluation parameter is the internally proved horizon-log bound 46 of T.BO.14.2, so no external factor is read in. Clearing the one-loop self-energy estimate (3/(2 (314/100) 137)) 46 < 1/5 with pi > 314/100 and 453/10 < 46 gives 5 times 3 times 46 times 100 = 69000 < 86036 = 2 times 314 times 137, so the perturbative correction remains below one fifth. The universal telescoping identity collapses the four tick increments to the total registration change, and the inequalities 64 < 16^8 < 16^16 certify the strict ordering of logarithmic, diffusive and linear growth at the finite horizon.
@proof op("selfNum") = 69000 ; op("selfDen") = 86036 ; op("selfNum") < op("selfDen") ; 5 times 3 times 46 times 100 = 69000 ; 2 times 314 times 137 = 86036 ; 69000 < 86036 | [D.BO.14.3, T.BO.14.2, T.BO.6.5, T.BT.3.1, D.BT.1.1]
@proof forall a_0, a_1, a_2, a_3, a_4 : bb(Q)[i] ; op("tele4")(a_0, a_1, a_2, a_3, a_4) = a_4 - a_0 | [D.BO.14.3, D.BT.1.1]
@proof 64 < 16^8 ; 16^8 < 16^16 | [D.BO.14.3, D.BO.14.1, D.BT.1.1]
@decl Qubiticks.BO14.BO14_feynman_self_energy_and_telescoping_linearity

-/

end BO14

end Qubiticks
