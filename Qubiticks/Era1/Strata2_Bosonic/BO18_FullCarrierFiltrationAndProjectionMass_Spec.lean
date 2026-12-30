import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_TickField_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB16_DedekindCutPrecisionClosure_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO7_CarrierGraphAndRadiativeOptima_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO11_LorentzHelixAndCarrierResolvents_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO15_PhotonDressingAndBosonMassBridge_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO17_ChiralCarrierAndElectroweakLadder_Spec

/-!
# BO.18 — Full 52x52 Rank-2 Universality, 4-Rung Nested Filtration & Rung-3 Projection Mass

Era 1 - Stratum 2 (Bosonic).  Definitions and statements only; proofs live in
BO18_FullCarrierFiltrationAndProjectionMass_Proofs.lean.

Strict Stratum 0-2 imports only (Core, BT, QB, BO).  Zero edits to any existing
locked spec.  Six carded blocks:
  D.BO.18.1 / T.BO.18.1  complete 52x52 rank-2 universality of Delta G_{26-25}(e)
  D.BO.18.2 / T.BO.18.2  4-rung nested filtration L_16 -> L_17 -> L_25 -> L_26 and
                         fractional-rung RungShare seats (W, H, t, v)
  D.BO.18.3 / T.BO.18.3  Rung-3 up-quark lapse projection and top-quark mass contraction
                         from QB16's true Dedekind-cut piCut enclosure.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedVariables false

namespace Qubiticks

namespace BO18

open Qubiticks

/-! ## A. Complete 52x52 Rank-2 Class Matrix (D.BO.18.1) -/

/-- Common cleared denominator D1(e) = (e + 1)(e + 625)(e + 676) = QB14.denG e. -/
def D1 (e : RatV3) : RatV3 := QB14.denG e

/-- Luminous-luminous numerator nLL(e) = 701 - e = QB14.numG e. -/
def nLL (e : RatV3) : RatV3 := QB14.numG e

/-- Luminous <-> D+ numerator nLp(e) = 51(e + 1). -/
def nLp (e : RatV3) : RatV3 := qMul (qOfInt 51) (qAdd e qOne)

/-- Luminous <-> D- numerator nLm(e) = -27(e + 625). -/
def nLm (e : RatV3) : RatV3 := qMul (qOfInt (-27)) (qAdd e (qOfInt 625))

/-- D+ <-> D+ gateway recoil numerator npp(e) = (e + 1)(e - 599). -/
def npp (e : RatV3) : RatV3 := qMul (qAdd e qOne) (qSub e (qOfInt 599))

/-- D+ <-> D- numerator npm(e) = -(e + 1)(e + 625). -/
def npm (e : RatV3) : RatV3 := qNeg (qMul (qAdd e qOne) (qAdd e (qOfInt 625)))

/-- D- <-> D- dark sink numerator nmm(e) = (e + 625)(e + 649). -/
def nmm (e : RatV3) : RatV3 := qMul (qAdd e (qOfInt 625)) (qAdd e (qOfInt 649))

/-- The 5x5 class-matrix accessor mapping classes 0, 2, 3 (F_core, EM, S_octet)
identically to the luminous row/column, class 1 to D+, and class 4 to D-. -/
def dGClassNum (e : RatV3) (a b : Fin 5) : RatV3 :=
  let la : Bool := a.val = 0 ∨ a.val = 2 ∨ a.val = 3
  let lb : Bool := b.val = 0 ∨ b.val = 2 ∨ b.val = 3
  if la then
    if lb then nLL e else if b.val = 1 then nLp e else nLm e
  else if a.val = 1 then
    if lb then nLp e else if b.val = 1 then npp e else npm e
  else
    if lb then nLm e else if b.val = 1 then npm e else nmm e

/-- Class multiplicities (F_core=15, D+=1, EM=1, S_octet=8, D-=1). -/
def clsSize : Fin 5 → RatV3
  | ⟨0, _⟩ => qOfInt 15
  | ⟨1, _⟩ => qOfInt 1
  | ⟨2, _⟩ => qOfInt 1
  | ⟨3, _⟩ => qOfInt 8
  | ⟨4, _⟩ => qOfInt 1

/-- Theorem statement: complete 52x52 rank-2 universality of Delta G_{26-25}(e). -/
def T_BO_18_1_rank2_universality_stmt : Prop :=
  (∀ e : RatV3, ∀ a b : Fin 5,
    (a.val = 0 ∨ a.val = 2 ∨ a.val = 3) →
    (b.val = 0 ∨ b.val = 2 ∨ b.val = 3) →
    dGClassNum e a b = QB14.numG e) ∧
  (15 + 1 + 8 = 24 ∧ 24 * 24 = 576) ∧
  (∀ e : RatV3,
    let d1 := D1 e
    let p1 := qAdd e qOne
    let p2 := qAdd e (qOfInt 625)
    let p3 := qAdd e (qOfInt 676)
    -- F_core: (1/600)*1/(e+1) + (575/600)*25/(e+625) + (1/650)*26/(e+676) - (24/25)*25/(e+625) = (701 - e)/D1(e)
    qEq (qSub (qAdd (qMul (qMul (⟨1, 600, by decide⟩ : RatV3) qOne) (qMul p2 p3))
              (qAdd (qMul (qMul (⟨575, 600, by decide⟩ : RatV3) (qOfInt 25)) (qMul p1 p3))
                    (qMul (qMul (⟨1, 650, by decide⟩ : RatV3) (qOfInt 26)) (qMul p1 p2))))
              (qMul (qMul (⟨24, 25, by decide⟩ : RatV3) (qOfInt 25)) (qMul p1 p3)))
        (nLL e)) ∧
  (∀ e : RatV3,
    let p1 := qAdd e qOne
    let p2 := qAdd e (qOfInt 625)
    let p3 := qAdd e (qOfInt 676)
    -- EM: (1/600)*1/(e+1) + (5/72)*25/(e+625) + (1/650)*26/(e+676) - (16/225)*25/(e+625) = (701 - e)/D1(e)
    qEq (qSub (qAdd (qMul (qMul (⟨1, 600, by decide⟩ : RatV3) qOne) (qMul p2 p3))
              (qAdd (qMul (qMul (⟨5, 72, by decide⟩ : RatV3) (qOfInt 25)) (qMul p1 p3))
                    (qMul (qMul (⟨1, 650, by decide⟩ : RatV3) (qOfInt 26)) (qMul p1 p2))))
              (qMul (qMul (⟨16, 225, by decide⟩ : RatV3) (qOfInt 25)) (qMul p1 p3)))
        (nLL e)) ∧
  (∀ e : RatV3,
    let p1 := qAdd e qOne
    let p2 := qAdd e (qOfInt 625)
    let p3 := qAdd e (qOfInt 676)
    -- S_octet: same non-cancelling (1, 25, 26) spectral weights as EM
    qEq (qAdd (qMul (⟨1, 600, by decide⟩ : RatV3) (qMul p2 p3))
        (qAdd (qMul (qMul (qSub (⟨5, 72, by decide⟩ : RatV3) (⟨16, 225, by decide⟩ : RatV3)) (qOfInt 25)) (qMul p1 p3))
              (qMul (qMul (⟨1, 650, by decide⟩ : RatV3) (qOfInt 26)) (qMul p1 p2))))
        (nLL e)) ∧
  (∀ e : RatV3,
    let p1 := qAdd e qOne
    let p2 := qAdd e (qOfInt 625)
    let p3 := qAdd e (qOfInt 676)
    -- D+: (25/26)*26/(e+676) - (24/25)*25/(e+625) = (e - 599)/((e+625)(e+676))
    qEq (qSub (qMul (qMul (⟨25, 26, by decide⟩ : RatV3) (qOfInt 26)) p2)
              (qMul (qMul (⟨24, 25, by decide⟩ : RatV3) (qOfInt 25)) p3))
        (qSub e (qOfInt 599))) ∧
  (∀ e : RatV3,
    let p1 := qAdd e qOne
    let p3 := qAdd e (qOfInt 676)
    -- D-: (24/25)/(e+1) + (1/25)/(e+676) = (e + 649)/((e+1)(e+676))
    qEq (qAdd (qMul (⟨24, 25, by decide⟩ : RatV3) p3)
              (qMul (⟨1, 25, by decide⟩ : RatV3) p1))
        (qAdd e (qOfInt 649))) ∧
  (∀ e : RatV3,
    qEq (qAdd (qAdd (qMul (qOfInt 24) (nLL e)) (nLp e)) (nLm e)) qZero ∧
    qEq (qAdd (qAdd (qMul (qOfInt 24) (nLp e)) (npp e)) (npm e)) qZero ∧
    qEq (qAdd (qAdd (qMul (qOfInt 24) (nLm e)) (npm e)) (nmm e)) qZero) ∧
  (∀ e : RatV3,
    let L := nLL e; let p := nLp e; let m := nLm e
    let pp := npp e; let pm := npm e; let mm := nmm e
    qEq (qMul (qOfInt 24)
      (qAdd (qSub (qMul L (qSub (qMul pp mm) (qMul pm pm)))
                  (qMul p (qSub (qMul p mm) (qMul pm m))))
            (qMul m (qSub (qMul p pm) (qMul pp m))))) qZero ∧
    qEq (qAdd (qAdd (qMul (qOfInt 24) L) pp) mm)
        (qMul (qOfInt 2) (qAdd (qAdd (qMul e e) (qMul (qOfInt 326) e)) (qOfInt 210925))) ∧
    qEq (qAdd (qAdd (qSub (qMul (qOfInt 24) (qMul L pp)) (qMul (qOfInt 24) (qMul p p)))
                    (qSub (qMul (qOfInt 24) (qMul L mm)) (qMul (qOfInt 24) (qMul m m))))
              (qSub (qMul pp mm) (qMul pm pm)))
        (qMul (qOfInt (-624)) (D1 e)))

/-! ## B. 4-Rung Nested Filtration & Fractional-Rung Seats (D.BO.18.2) -/

/-- Node class indicator for the nested 4-stage filtration (max class k in {1,2,3,4}). -/
def inStage (k : Nat) (i : Fin 26) : Bool := BO7.cls i ≤ k

/-- Degree of node i within stage k. -/
def degStage (k : Nat) (i : Fin 26) : Nat :=
  if inStage k i then
    (List.finRange 26).foldl
      (fun acc j => if inStage k j && BO7.adj i j then acc + 1 else acc) 0
  else 0

/-- Nested 26x26 graph Laplacian restricted to classes 0..k. -/
def lapStage (k : Nat) (i j : Fin 26) : Int :=
  if !(inStage k i && inStage k j) then 0
  else if i = j then (degStage k i : Int)
  else if BO7.adj i j then -1 else 0

/-- Stage-1 Laplacian L_16 (F_core + D+). -/
def lap16 (i j : Fin 26) : Int := lapStage 1 i j

/-- Stage-2 Laplacian L_17 (F_core + D+ + EM). -/
def lap17 (i j : Fin 26) : Int := lapStage 2 i j

/-- Stage-3 Laplacian L_25 (F_core + D+ + EM + S_octet). -/
def lap25 (i j : Fin 26) : Int := lapStage 3 i j

/-- Stage-4 Laplacian L_26 (full 26-node carrier). -/
def lap26 (i j : Fin 26) : Int := lapStage 4 i j

/-- Trace of a 26x26 integer matrix. -/
def tr26 (M : Fin 26 → Fin 26 → Int) : Int :=
  (List.finRange 26).foldl (fun acc i => acc + M i i) 0

/-- Fractional-rung seat for W (N = 16 = 8 * 2). -/
def seatW : QB1Tick.RungShare := ⟨2, qZero, by decide, by decide⟩

/-- Fractional-rung seat for H (N = 20 = 8 * (2 + 1/2)). -/
def seatH : QB1Tick.RungShare := ⟨2, qHalf, by decide, by decide⟩

/-- Fractional-rung seat for t (N = 24 = 8 * 3). -/
def seatT : QB1Tick.RungShare := ⟨3, qZero, by decide, by decide⟩

/-- Fractional-rung seat for v (N = 28 = 8 * (3 + 1/2)). -/
def seatV : QB1Tick.RungShare := ⟨3, qHalf, by decide, by decide⟩

/-- Effective rational rung n_eff = n + s. -/
def nEffRat (r : QB1Tick.RungShare) : RatV3 := qAdd (qOfInt (Int.ofNat r.n)) r.s

/-- Theorem statement: complete 4-rung nested filtration and fractional-rung seats. -/
def T_BO_18_2_nested_filtration_and_seats_stmt : Prop :=
  (∀ i j : Fin 26, lap26 i j = BO17.lap26 i j) ∧
  (∀ i j : Fin 26, lap25 i j = BO17.lap25Pad i j) ∧
  (tr26 lap16 = 240 ∧ tr26 lap17 = 272 ∧ tr26 lap25 = 584 ∧ tr26 lap26 = 586 ∧
   tr26 lap26 - tr26 lap25 = 2) ∧
  (degStage 1 ⟨0, by decide⟩ = 15 ∧ degStage 1 ⟨15, by decide⟩ = 15 ∧
   degStage 1 ⟨16, by decide⟩ = 0 ∧ degStage 1 ⟨17, by decide⟩ = 0 ∧ degStage 1 ⟨25, by decide⟩ = 0) ∧
  (degStage 2 ⟨0, by decide⟩ = 16 ∧ degStage 2 ⟨15, by decide⟩ = 16 ∧
   degStage 2 ⟨16, by decide⟩ = 16 ∧ degStage 2 ⟨17, by decide⟩ = 0 ∧ degStage 2 ⟨25, by decide⟩ = 0) ∧
  (degStage 3 ⟨0, by decide⟩ = 24 ∧ degStage 3 ⟨15, by decide⟩ = 24 ∧
   degStage 3 ⟨16, by decide⟩ = 16 ∧ degStage 3 ⟨17, by decide⟩ = 23 ∧ degStage 3 ⟨25, by decide⟩ = 0) ∧
  (degStage 4 ⟨0, by decide⟩ = 24 ∧ degStage 4 ⟨15, by decide⟩ = 25 ∧
   degStage 4 ⟨16, by decide⟩ = 16 ∧ degStage 4 ⟨17, by decide⟩ = 23 ∧ degStage 4 ⟨25, by decide⟩ = 1) ∧
  (∀ e : RatV3,
    let q256 := qAdd e (qOfInt 256)
    let q289 := qAdd e (qOfInt 289)
    let q625 := qAdd e (qOfInt 625)
    -- F_core: 16/(e+289) - 15/(e+256) = (e - 239)/((e+256)(e+289))
    qEq (qSub (qMul (qOfInt 16) q256) (qMul (qOfInt 15) q289)) (qSub e (qOfInt 239)) ∧
    -- F_core: 24/(e+625) - 16/(e+289) = 8*(e - 383)/((e+289)(e+625))
    qEq (qSub (qMul (qOfInt 24) q289) (qMul (qOfInt 16) q625))
        (qMul (qOfInt 8) (qSub e (qOfInt 383))) ∧
    -- EM: (128/9)/(e+256) + (16/9)/(e+625) - 16/(e+289) = 128*(1097 - e)/((e+256)(e+289)(e+625))
    qEq (qSub (qAdd (qMul (⟨128, 9, by decide⟩ : RatV3) (qMul q289 q625))
                    (qMul (⟨16, 9, by decide⟩ : RatV3) (qMul q256 q289)))
              (qMul (qOfInt 16) (qMul q256 q625)))
        (qMul (qOfInt 128) (qSub (qOfInt 1097) e))) ∧
  (qEq (qMul (qOfInt 8) (nEffRat seatW)) (qOfInt 16) ∧
   qEq (qMul (qOfInt 8) (nEffRat seatH)) (qOfInt 20) ∧
   qEq (qMul (qOfInt 8) (nEffRat seatT)) (qOfInt 24) ∧
   qEq (qMul (qOfInt 8) (nEffRat seatV)) (qOfInt 28) ∧
   qLt (nEffRat seatW) (nEffRat seatH) ∧
   qLt (nEffRat seatH) (nEffRat seatT) ∧
   qLt (nEffRat seatT) (nEffRat seatV))

/-! ## C. Rung-3 Up-Quark Lapse Projection & Top-Quark Mass Contraction (D.BO.18.3) -/

/-- Outward 6-digit pi lower endpoint 314159 / 100000. -/
def pi6Lo : RatV3 := ⟨314159, 100000, by decide⟩

/-- Outward 6-digit pi upper endpoint 314160 / 100000. -/
def pi6Hi : RatV3 := ⟨314160, 100000, by decide⟩

/-- Rational 1/6. -/
def q1_6 : RatV3 := ⟨1, 6, by decide⟩

/-- Rational 1/9 (down-quark phase shift). -/
def q1_9 : RatV3 := ⟨1, 9, by decide⟩

/-- Up-quark Zone-I angle lower endpoint pi6Lo/6 - 2/27. -/
def thULo : RatV3 := qSub (qMul pi6Lo q1_6) QB2.deltaQ

/-- Up-quark Zone-I angle upper endpoint pi6Hi/6 - 2/27. -/
def thUHi : RatV3 := qSub (qMul pi6Hi q1_6) QB2.deltaQ

/-- Down-quark Zone-I angle lower endpoint pi6Lo/6 - 1/9. -/
def thDLo : RatV3 := qSub (qMul pi6Lo q1_6) q1_9

/-- Down-quark Zone-I angle upper endpoint pi6Hi/6 - 1/9. -/
def thDHi : RatV3 := qSub (qMul pi6Hi q1_6) q1_9

/-- Electron Zone-I angle lower endpoint pi6Lo/6 - 2/9. -/
def thELo : RatV3 := qSub (qMul pi6Lo q1_6) QB2.deltaL

/-- Electron Zone-I angle upper endpoint pi6Hi/6 - 2/9. -/
def thEHi : RatV3 := qSub (qMul pi6Hi q1_6) QB2.deltaL

/-- Lower cosine bound for Omega_u^2 (odd partial cosSum 5 at thUHi). -/
def cULo : RatV3 := cosSum 5 thUHi

/-- Upper cosine bound for Omega_u^2 (even partial cosSum 6 at thULo). -/
def cUHi : RatV3 := cosSum 6 thULo

/-- Lower cosine bound for Omega_d^2 (odd partial cosSum 5 at thDHi). -/
def cDLo : RatV3 := cosSum 5 thDHi

/-- Upper cosine bound for Omega_d^2 (even partial cosSum 6 at thDLo). -/
def cDHi : RatV3 := cosSum 6 thDLo

/-- Lower cosine bound for Omega_e^2 (odd partial cosSum 5 at thEHi). -/
def cELo : RatV3 := cosSum 5 thEHi

/-- Upper cosine bound for Omega_e^2 (even partial cosSum 6 at thELo). -/
def cEHi : RatV3 := cosSum 6 thELo

/-- Certified rational Omega_u lower bound 94902 / 100000. -/
def omULo : RatV3 := ⟨94902, 100000, by decide⟩

/-- Certified rational Omega_u upper bound 94904 / 100000. -/
def omUHi : RatV3 := ⟨94904, 100000, by decide⟩

/-- Certified rational Omega_u^2 lower bound 90065 / 100000. -/
def cU_Lo : RatV3 := ⟨90065, 100000, by decide⟩

/-- Certified rational Omega_u^2 upper bound 90066 / 100000. -/
def cU_Hi : RatV3 := ⟨90066, 100000, by decide⟩

/-- Projected squared mass mProjSq(m, eps) = omegaSq(eps) * m^2. -/
def mProjSq (m eps : RatV3) : RatV3 := qMul (QB1.omegaSq eps) (qMul m m)

/-- Leaked squared mass mLeakSq(m, eps) = 4 * eps * m^2. -/
def mLeakSq (m eps : RatV3) : RatV3 := qMul (qMul (qOfInt 4) eps) (qMul m m)

/-- Theorem statement: Rung-3 up-quark lapse projection and top-quark mass contraction. -/
def T_BO_18_3_rung3_lapse_and_top_mass_stmt : Prop :=
  (cLt (ofRat pi6Lo) piCut ∧ cLt piCut (ofRat pi6Hi)) ∧
  (cLe (ofRat cULo) (cosRatCut thUHi) ∧ cLe (cosRatCut thULo) (ofRat cUHi)) ∧
  (∀ m eps : RatV3,
    qEq (qAdd (mProjSq m eps) (mLeakSq m eps)) (qMul m m) ∧
    qEq (mProjSq m qZero) (qMul m m)) ∧
  (qLt cU_Lo cULo ∧ qLt cUHi cU_Hi) ∧
  (qLt (⟨91612, 100000, by decide⟩ : RatV3) cDLo ∧ qLt cDHi (⟨91614, 100000, by decide⟩ : RatV3)) ∧
  (qLt (⟨95492, 100000, by decide⟩ : RatV3) cELo ∧ qLt cEHi (⟨95494, 100000, by decide⟩ : RatV3)) ∧
  (qLt qZero cU_Lo ∧ qLt cUHi cDLo ∧ qLt cDHi cELo ∧ qLt cEHi qOne) ∧
  (qLt (qMul omULo omULo) cU_Lo ∧ qLt cU_Hi (qMul omUHi omUHi)) ∧
  (qLt (⟨6972, 10000, by decide⟩ : RatV3) (qMul BO15.mtFrac omULo) ∧
   qLt (qMul BO15.mtFrac omUHi) (⟨6973, 10000, by decide⟩ : RatV3)) ∧
  (qLt (⟨6617, 10000, by decide⟩ : RatV3) (qMul BO15.mtFrac cU_Lo) ∧
   qLt (qMul BO15.mtFrac cU_Hi) (⟨6618, 10000, by decide⟩ : RatV3))

/-!
## Block cards

@block D.BO.18.1 | Complete 52x52 Rank-2 Class Matrix for Delta G_{26-25} | Definition | Math
@type op("D1"), op("nLL"), op("nLp"), op("nLm"), op("npp"), op("npm"), op("nmm"), op("dGClassNum"), op("clsSize") : bb(Q)
@semantics op("D1")(e) := (e+1)(e+625)(e+676) ; op("nLL")(e) := 701 - e ; op("nLp")(e) := 51(e+1) ; op("nLm")(e) := -27(e+625) ; op("npp")(e) := (e+1)(e-599) ; op("npm")(e) := -(e+1)(e+625) ; op("nmm")(e) := (e+625)(e+649) ; op("clsSize") := (15, 1, 1, 8, 1)
@basis D.BO.17.1, D.QB.14.2, D.BT.1.1
@math The common cleared denominator D1(e) = (e+1)(e+625)(e+676) carries all six distinct class-matrix numerators of the chiral resolvent shift Delta G_{26-25}(e) = M_26(b)^(-1) - M_25(b)^(-1) with e = b^2. The three luminous classes F_core (15), EM (1) and S_octet (8) share the identical numerator nLL(e) = 701 - e across all 24 dot.c 24 = 576 luminous-luminous entries, while D+ and D- couple through nLp, nLm, npp, npm and nmm.
@phys Exact Stratum-2 class decomposition of the 52x52 chiral carrier resolvent difference generated by the single dark edge between D+ and D-.
@decl Qubiticks.BO18.D1
@decl Qubiticks.BO18.nLL
@decl Qubiticks.BO18.nLp
@decl Qubiticks.BO18.nLm
@decl Qubiticks.BO18.npp
@decl Qubiticks.BO18.npm
@decl Qubiticks.BO18.nmm
@decl Qubiticks.BO18.dGClassNum
@decl Qubiticks.BO18.clsSize

@block T.BO.18.1 | Complete 52x52 Rank-2 Universality of Delta G_{26-25} | Theorem | Math
@stmt op("dGClassNum")(e, a, b) = 701 - e ; 15 + 1 + 8 = 24 ; 24 dot.c 24 = 576 ; 24 op("nLL") + op("nLp") + op("nLm") = 0 ; 24 op("nLp") + op("npp") + op("npm") = 0 ; 24 op("nLm") + op("npm") + op("nmm") = 0 ; op("det") = 0 ; op("Tr") = 2(e^2 + 326 e + 210925) ; op("M2") = -624 op("D1")(e)
@basis D.BO.18.1, T.BO.17.1, D.QB.14.2, D.BT.1.1
@math Every luminous-luminous entry (all 24 dot.c 24 = 576 pairs across F_core, EM and S_octet) of Delta G_{26-25}(e) equals QB14.numG(e)/QB14.denG(e) = (701 - e)/((e+1)(e+625)(e+676)). All five class resolvent differences match their exact L_26 minus L_25 spectral decompositions. All three weighted row sums vanish identically, the cleared 3x3 determinant vanishes, the trace equals 2(e^2 + 326 e + 210925), and the sum of 2x2 principal minors equals -624 D1(e).
@phys Establishes that the AR dressing (701 - e)/((e+1)(e+625)(e+676)) is universal across the entire 24-node luminous sector of the 52x52 chiral carrier, with an exact rank-2 dark-edge perturbation.
@proof op("a"), op("b") in {0, 2, 3} ==> op("dGClassNum")(e, a, b) = 701 - e ; 15 + 1 + 8 = 24 and 24 dot.c 24 = 576 | [D.BO.18.1, D.QB.14.2]
@proof (1/600)/(e+1) + (575/600)(25/(e+625)) + (1/650)(26/(e+676)) - (24/25)(25/(e+625)) = (701 - e)/op("D1")(e) | [D.BO.18.1, T.BO.17.1]
@proof 24 op("nLL") + op("nLp") + op("nLm") = 0 ; 24 op("nLp") + op("npp") + op("npm") = 0 ; 24 op("nLm") + op("npm") + op("nmm") = 0 | [D.BO.18.1, D.BT.1.1]
@proof op("det") = 0 ; op("Tr") = 2(e^2 + 326 e + 210925) ; op("M2") = -624 op("D1")(e) | [D.BO.18.1, D.BT.1.1]
@decl Qubiticks.BO18.T_BO_18_1_rank2_universality

@block D.BO.18.2 | Four-Rung Nested Filtration and Fractional-Rung Seats | Definition | Math
@type op("inStage"), op("degStage"), op("lapStage"), op("lap16"), op("lap17"), op("lap25"), op("lap26"), op("tr26"), op("seatW"), op("seatH"), op("seatT"), op("seatV"), op("nEffRat") : bb(Q)
@semantics op("lapStage")(k, i, j) := op("degStage")(k, i) (i = j) ; op("seatW") := (2, 0) ; op("seatH") := (2, 1/2) ; op("seatT") := (3, 0) ; op("seatV") := (3, 1/2) ; op("nEffRat")(r) := r_n + r_s
@basis D.BO.7.1, D.BO.17.1, D.BO.17.2, D.QB.1.1
@math Restricting the 26-node carrier graph BO7.adj to classes 0..k for k in {1, 2, 3, 4} yields the four nested Laplacians L_16, L_17, L_25 and L_26. The fractional-rung seats seatW = (2, 0), seatH = (2, 1/2), seatT = (3, 0) and seatV = (3, 1/2) encode the Schur-Weyl ranks N = 8(n + s) in {16, 20, 24, 28}.
@phys Nested algebraic construction of the 26-node carrier from the 16-node area core to the full dark-coupled carrier, paired with the fractional-rung seat positions of W, H, t and v.
@decl Qubiticks.BO18.inStage
@decl Qubiticks.BO18.degStage
@decl Qubiticks.BO18.lapStage
@decl Qubiticks.BO18.lap16
@decl Qubiticks.BO18.lap17
@decl Qubiticks.BO18.lap25
@decl Qubiticks.BO18.lap26
@decl Qubiticks.BO18.tr26
@decl Qubiticks.BO18.seatW
@decl Qubiticks.BO18.seatH
@decl Qubiticks.BO18.seatT
@decl Qubiticks.BO18.seatV
@decl Qubiticks.BO18.nEffRat

@block T.BO.18.2 | Nested Filtration Trace, Telescoping Shifts and Fractional-Rung Lock | Theorem | Math
@stmt op("tr26")(op("lap16")) = 240 ; op("tr26")(op("lap17")) = 272 ; op("tr26")(op("lap25")) = 584 ; op("tr26")(op("lap26")) = 586 ; 8 op("nEffRat")(op("seatW")) = 16 ; 8 op("nEffRat")(op("seatH")) = 20 ; 8 op("nEffRat")(op("seatT")) = 24 ; 8 op("nEffRat")(op("seatV")) = 28
@basis D.BO.18.2, D.BO.17.1, T.BO.17.2, D.BO.11.1, D.BT.1.1
@math The nested Laplacians agree identically with BO17.lap26 and BO17.lap25Pad, with traces 240, 272, 584 and 586 (jump 586 - 584 = 2 from the single dark edge). All class degrees match (15,15,0,0,0), (16,16,16,0,0), (24,24,16,23,0) and (24,25,16,23,1). Three cleared telescoping diagonal identities govern the shifts 16 -> 17 -> 25 for F_core and EM. The fractional-rung seats satisfy 8(n + s) in (16, 20, 24, 28) with strict ordering 2 < 5/2 < 3 < 7/2.
@phys Shows that W (n_eff = 2) and H (n_eff = 5/2) sit strictly below Rung 3, while t (n_eff = 3) fills the full 24-node luminous volume rung and v (n_eff = 7/2) closes the symmetric 28-node frame.
@proof op("lap26") = op("BO17.lap26") and op("lap25") = op("BO17.lap25Pad") ; op("tr26") = (240, 272, 584, 586) | [D.BO.18.2, D.BO.17.1]
@proof 16/(e+289) - 15/(e+256) = (e - 239)/((e+256)(e+289)) ; 24/(e+625) - 16/(e+289) = 8(e - 383)/((e+289)(e+625)) | [D.BO.18.2, D.BT.1.1]
@proof (128/9)/(e+256) + (16/9)/(e+625) - 16/(e+289) = 128(1097 - e)/((e+256)(e+289)(e+625)) | [D.BO.18.2, D.BO.11.1]
@proof 8 op("nEffRat") = (16, 20, 24, 28) ; 2 < 5/2 < 3 < 7/2 | [D.BO.18.2, T.BO.17.2]
@decl Qubiticks.BO18.T_BO_18_2_nested_filtration_and_seats

@block D.BO.18.3 | Rung-3 Lapse Angles and Projection Mass Split | Definition | Math
@type op("pi6Lo"), op("pi6Hi"), op("q1_6"), op("q1_9"), op("thULo"), op("thUHi"), op("thDLo"), op("thDHi"), op("thELo"), op("thEHi"), op("cULo"), op("cUHi"), op("cDLo"), op("cDHi"), op("cELo"), op("cEHi"), op("omULo"), op("omUHi"), op("cU_Lo"), op("cU_Hi"), op("mProjSq"), op("mLeakSq") : bb(Q)
@semantics op("pi6Lo") := 314159/100000 ; op("pi6Hi") := 314160/100000 ; op("mProjSq")(m, e) := (1 - 4 e) m^2 ; op("mLeakSq")(m, e) := 4 e m^2
@basis D.QB.16.2, D.QB.1.1, D.QB.2.4, D.BO.15.1, D.BT.3.2
@math Using the outward six-digit pi bracket (314159/100000, 314160/100000), the three Gen-1 Zone-I angles pi/6 - 2/27 (up), pi/6 - 1/9 (down) and pi/6 - 2/9 (electron) yield alternating cosine partial-sum brackets for Omega_u^2, Omega_d^2 and Omega_e^2. The lapse split partitions m^2 into projected mass (1 - 4 e) m^2 and leaked mass 4 e m^2.
@phys Exact rational angle and lapse definitions connecting the Rung-3 top-quark mass contraction to the Zone-I conformal factor of QB1 and the true piCut enclosure of QB16.
@decl Qubiticks.BO18.pi6Lo
@decl Qubiticks.BO18.pi6Hi
@decl Qubiticks.BO18.q1_6
@decl Qubiticks.BO18.q1_9
@decl Qubiticks.BO18.thULo
@decl Qubiticks.BO18.thUHi
@decl Qubiticks.BO18.thDLo
@decl Qubiticks.BO18.thDHi
@decl Qubiticks.BO18.thELo
@decl Qubiticks.BO18.thEHi
@decl Qubiticks.BO18.cULo
@decl Qubiticks.BO18.cUHi
@decl Qubiticks.BO18.cDLo
@decl Qubiticks.BO18.cDHi
@decl Qubiticks.BO18.cELo
@decl Qubiticks.BO18.cEHi
@decl Qubiticks.BO18.omULo
@decl Qubiticks.BO18.omUHi
@decl Qubiticks.BO18.cU_Lo
@decl Qubiticks.BO18.cU_Hi
@decl Qubiticks.BO18.mProjSq
@decl Qubiticks.BO18.mLeakSq

@block T.BO.18.3 | Rung-3 Up-Quark Lapse Projection and Top-Quark Mass Contraction | Theorem | Math
@stmt op("pi6Lo") < pi < op("pi6Hi") ; op("mProjSq")(m, e) + op("mLeakSq")(m, e) = m^2 ; 0 < op("cU_Lo") < op("cULo") <= op("cUHi") < op("cDLo") <= op("cDHi") < op("cELo") <= op("cEHi") < 1 ; 6972/10000 < (36/49) op("omULo") ; (36/49) op("omUHi") < 6973/10000 ; 6617/10000 < (36/49) op("cU_Lo") ; (36/49) op("cU_Hi") < 6618/10000
@basis D.BO.18.3, T.QB.16.2, D.BO.15.1, D.BT.3.2, T.BT.3.2, D.QB.1.1
@math QB16's fifteen-digit Dedekind-cut bracket on piCut implies the outward six-digit bracket pi6Lo < pi < pi6Hi and lifts cosSum 5 thUHi <= cos(thUHi) and cos(thULo) <= cosSum 6 thULo. The lapse conservation law mProjSq + mLeakSq = m^2 holds identically and reduces to zero contraction at the bosonic real pole e = 0. The Gen-1 squared lapses satisfy the strict hierarchy 0 < Omega_u^2 < Omega_d^2 < Omega_e^2 < 1 with certified brackets. The square-root bracket 94902/100000 < Omega_u < 94904/100000 certifies the 1st-projection top-mass ratio (36/49) Omega_u in (6972/10000, 6973/10000) and the 2nd-projection ratio (36/49) Omega_u^2 in (6617/10000, 6618/10000).
@phys Empirical Comparison: at the empirical Higgs VEV v = 24622/100 GeV, the 1st-projection ratio (6972/10000, 6973/10000) corresponds to (17166/100, 17169/100) GeV (compared with PDG m_t(M_Z) approx 1717/10 GeV and m_t(pole) approx 17257/100 GeV), and the 2nd-projection ratio (6617/10000, 6618/10000) corresponds to (16292/100, 16295/100) GeV (compared with PDG m_t(m_t) approx 1625/10 GeV), while colorless bosons W, H and v at e = 0 suffer zero projection contraction.
@proof op("pi6Lo") < op("piLoT") < pi < op("piHiT") < op("pi6Hi") ==> op("pi6Lo") < pi < op("pi6Hi") | [D.BO.18.3, T.QB.16.2]
@proof op("mProjSq")(m, e) + op("mLeakSq")(m, e) = (1 - 4 e + 4 e) m^2 = m^2 ; op("mProjSq")(m, 0) = m^2 | [D.BO.18.3, D.QB.1.1]
@proof 0 < 90065/100000 < op("cULo") <= op("cUHi") < 91612/100000 < op("cDLo") <= op("cDHi") < 95492/100000 < op("cELo") <= op("cEHi") < 1 | [D.BO.18.3, D.BT.3.2]
@proof 6972/10000 < (36/49) op("omULo") and (36/49) op("omUHi") < 6973/10000 ; 6617/10000 < (36/49) op("cU_Lo") and (36/49) op("cU_Hi") < 6618/10000 | [D.BO.18.3, D.BO.15.1]
@decl Qubiticks.BO18.T_BO_18_3_rung3_lapse_and_top_mass

-/

end BO18

end Qubiticks
