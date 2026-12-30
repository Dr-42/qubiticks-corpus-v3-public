import Qubiticks.Era0.Strata1_Qubitic.QB1_CutSqrt_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 extension — continuous tick field, SPEC.

The continuous tick field is now constructed from the constructive cut square
root:
  omega(eps) = sqrtCut (varpi eps),   h(eps) = omega(eps) * h0,
with varpi(eps) = 1 - 4 eps and h0 a positive located cut.  No order or equality
law for omega or h is carried as a field of TickField.  All such laws are proved
for the definitions in QB1_TickField_Proofs from the square-root and cut-order
lemmas in QB1_CutSqrt_Proofs and QB1_CutOrder_Proofs.

The five continuous sliders are not a Fin 5 enumeration.  vac is the matter
locus at epsilon = 0; elec, muon, tau and pole are symbolic cut-parameterised
constructors with no measured value.
-/

namespace Qubiticks
open Qubiticks.QB1CutSqrt
namespace QB1Tick

-- ---------------------------------------------------------------------------
-- fractional rung occupancy and its Dedekind-cut extension
-- ---------------------------------------------------------------------------

/-- A fractional rung occupancy: an integer rung index n together with an exact
share s in [0, 1]. -/
structure RungShare where
  n : Nat
  s : RatV3
  s_nonneg : qLe qZero s
  s_le_one : qLe s qOne

/-- The Dedekind-cut extension of a fractional rung occupancy to [0, inf). -/
def nEffCut (r : RungShare) : Cut :=
  cAdd (ofRat (qOfInt (Int.ofNat r.n))) (ofRat r.s)

-- ---------------------------------------------------------------------------
-- tick zones and loci
-- ---------------------------------------------------------------------------

/-- The three tick zones. -/
inductive TickZone where
  | matter
  | horizon
  | virtual

/-- Membership of a located cut coordinate in a tick zone:
matter is [0, 1/4), horizon is {1/4}, virtual is (1/4, 1/2]. -/
def InZone : TickZone → Cut → Prop
  | TickZone.matter, eps => IsReal eps ∧ cLe (ofRat qZero) eps ∧ cLt eps (ofRat qQuarter)
  | TickZone.horizon, eps => IsReal eps ∧ cEq eps (ofRat qQuarter)
  | TickZone.virtual, eps => IsReal eps ∧ cLt (ofRat qQuarter) eps ∧ cLe eps (ofRat qHalf)

/-- A continuous tick locus: a located cut coordinate, its zone, and the proof
that the coordinate lies in that zone. -/
structure TickLocus where
  epsilon : Cut
  epsilon_real : IsReal epsilon
  zone : TickZone
  inZone : InZone zone epsilon

/-- The conformal factor varpi(eps) = 1 - 4 eps. -/
def varpi (eps : Cut) : Cut :=
  cSub (ofRat qOne) (cMul (ofRat qFour) eps)

-- ---------------------------------------------------------------------------
-- continuous tick-field data
-- ---------------------------------------------------------------------------

/-- The scaling data carried by a tick field: a positive located reference h0.
The field omega and the scaling field h are defined below; no order or equality
law for them is assumed. -/
structure TickField where
  h0 : Cut
  h0_real : IsReal h0
  h0_pos : cLt zero h0

/-- The positive-root tick field on matter loci. -/
def omega (eps : Cut) : Cut :=
  sqrtCut (varpi eps)

/-- The scaling field h(eps) = omega(eps) * h0. -/
@[reducible] def h (F : TickField) (eps : Cut) : Cut :=
  cMul (omega eps) F.h0

-- ---------------------------------------------------------------------------
-- cross-multiplied ratio equality
-- ---------------------------------------------------------------------------

/-- Cross-multiplied quotient equality: a/b = c/d is expressed without division
as a*d = b*c.  In every use below the denominators are positive cuts. -/
def CutQuotEq (a b c d : Cut) : Prop :=
  cEq (cMul a d) (cMul b c)

-- ---------------------------------------------------------------------------
-- symbolic nucleon-window expressions
-- ---------------------------------------------------------------------------

/-- The two-locus typed difference: pole counts on h(eps_pole) minus the EM
self-energy on h(eps_e).  poleWeightP and poleWeightN are natural pole counts;
no measured value is supplied. -/
def nucleonWindowTwo (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_EM eps_pole eps_e : Cut) : Cut :=
  cSub
    (cMul (ofRat (qOfInt ((poleWeightP : Int) - (poleWeightN : Int))))
      (h F eps_pole))
    (cMul eps_EM (h F eps_e))

/-- The two-locus expression with the effective coupling eps_eff placed on
h(eps_e). -/
def nucleonWindowShifted (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_eff eps_pole eps_e : Cut) : Cut :=
  cSub
    (cMul (ofRat (qOfInt ((poleWeightP : Int) - (poleWeightN : Int))))
      (h F eps_pole))
    (cMul eps_eff (h F eps_e))

/-- The v2 single-h form at one locus eps. -/
def nucleonWindowSingle (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_EM eps : Cut) : Cut :=
  cSub
    (cMul (ofRat (qOfInt ((poleWeightP : Int) - (poleWeightN : Int))))
      (h F eps))
    (cMul eps_EM (h F eps))

-- ---------------------------------------------------------------------------
-- five continuous sliders (not a Fin 5 enumeration)
-- ---------------------------------------------------------------------------

/-- A continuous locus in a given zone. -/
def locus (z : TickZone) (eps : Cut) (hreal : IsReal eps)
    (hzone : InZone z eps) : TickLocus where
  epsilon := eps
  epsilon_real := hreal
  zone := z
  inZone := hzone

/-- A matter locus. -/
def matterLocus (eps : Cut) (hreal : IsReal eps)
    (hzone : InZone TickZone.matter eps) : TickLocus :=
  locus TickZone.matter eps hreal hzone

/-- The vacuum slider epsilon = 0. -/
@[reducible] def vacEps : Cut := ofRat qZero

/-- Symbolic electron slider, cut parameterised. -/
def elec (eps : Cut) (hreal : IsReal eps)
    (hzone : InZone TickZone.matter eps) : TickLocus :=
  matterLocus eps hreal hzone

/-- Symbolic muon slider, cut parameterised. -/
def muon (eps : Cut) (hreal : IsReal eps)
    (hzone : InZone TickZone.matter eps) : TickLocus :=
  matterLocus eps hreal hzone

/-- Symbolic tau slider, cut parameterised. -/
def tau (eps : Cut) (hreal : IsReal eps)
    (hzone : InZone TickZone.matter eps) : TickLocus :=
  matterLocus eps hreal hzone

/-- Symbolic pole slider, cut parameterised. -/
def pole (eps : Cut) (hreal : IsReal eps)
    (hzone : InZone TickZone.matter eps) : TickLocus :=
  matterLocus eps hreal hzone

-- ---------------------------------------------------------------------------
-- Kerr-ready ADM record
-- ---------------------------------------------------------------------------

/-- Kerr-ready ADM data.  The shift energy Q is only constrained to be
nonnegative; no field forces it to vanish.  N^2 is defined as varpi(eps) + Q,
and N and Omega are the corresponding constructed square roots. -/
structure ADMRecord where
  eps : Cut
  eps_real : IsReal eps
  eps_zone : InZone TickZone.matter eps
  Q : Cut
  Q_real : IsReal Q
  Q_nonneg : cLe zero Q

/-- N_sq := varpi(eps) + Q. -/
def ADMNsq (A : ADMRecord) : Cut :=
  cAdd (varpi A.eps) A.Q

/-- The lapse N, constructed from N_sq. -/
def ADMN (A : ADMRecord) : Cut :=
  sqrtCut (ADMNsq A)

/-- The conformal lapse Omega(eps), on the same locus as N. -/
def ADMOmega (A : ADMRecord) : Cut :=
  omega A.eps

-- ---------------------------------------------------------------------------
-- statements
-- ---------------------------------------------------------------------------

/-- The rational share of a fractional rung lies in [0, 1]. -/
def T_QB1Tick_rung_bounds_stmt (r : RungShare) : Prop :=
  qLe qZero r.s ∧ qLe r.s qOne

/-- The exact omega square law on matter loci. -/
def T_QB1Tick_omega_sq_stmt (_F : TickField) (eps : Cut) : Prop :=
  InZone TickZone.matter eps →
    cEq (cMul (omega eps) (omega eps)) (varpi eps)

/-- The scaling-field square law on matter loci. -/
def T_QB1Tick_h_sq_stmt (F : TickField) (eps : Cut) : Prop :=
  InZone TickZone.matter eps →
    cEq (cMul (h F eps) (h F eps)) (cMul (varpi eps) (cMul F.h0 F.h0))

/-- Injectivity of omega on matter loci, in cut equality. -/
def T_QB1Tick_omega_inj_iff_stmt (_F : TickField) (e1 e2 : Cut) : Prop :=
  InZone TickZone.matter e1 → InZone TickZone.matter e2 →
    (cEq (omega e1) (omega e2) ↔ cEq e1 e2)

/-- Strict anti-monotonicity of omega on matter loci. -/
def T_QB1Tick_omega_strict_anti_stmt (_F : TickField) (e1 e2 : Cut) : Prop :=
  InZone TickZone.matter e1 → InZone TickZone.matter e2 →
    cLt e1 e2 → cLt (omega e2) (omega e1)

/-- Strict monotonicity of both fields on matter loci. -/
def T_QB1Tick_strict_monotone_stmt (F : TickField) (e1 e2 : Cut) : Prop :=
  InZone TickZone.matter e1 → InZone TickZone.matter e2 →
    cLt e1 e2 →
      (cLt zero (omega e2) ∧ cLt (omega e2) (omega e1) ∧
        cLe (omega e1) (ofRat qOne)) ∧
      (cLt zero (h F e2) ∧ cLt (h F e2) (h F e1) ∧ cLe (h F e1) F.h0)

/-- Tick-ratio transport in cross-multiplied form.  Multiplying
X / h(e2) = X * (omega(e1) / omega(e2)) / h(e1) through by
h(e2) * h(e1) * omega(e2) and factoring the common numerator X gives
X * (h(e1) * omega(e2)) = X * (omega(e1) * h(e2)). -/
def T_QB1Tick_transport_stmt (F : TickField) (e1 e2 X : Cut) : Prop :=
  InZone TickZone.matter e1 → InZone TickZone.matter e2 →
    cEq (cMul X (cMul (h F e1) (omega e2)))
        (cMul X (cMul (omega e1) (h F e2)))

/-- The two-locus lapse factors agree iff the two matter loci agree. -/
def T_QB1Tick_nucleon_single_iff_stmt (F : TickField) (e1 e2 : Cut) : Prop :=
  InZone TickZone.matter e1 → InZone TickZone.matter e2 →
    (cEq (h F e1) (h F e2) ↔ cEq e1 e2)

/-- Reduction of the two-locus difference to the single-h form when the two
loci coincide. -/
def T_QB1Tick_nucleon_reduce_stmt (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_EM e1 e2 : Cut) : Prop :=
  InZone TickZone.matter e1 → InZone TickZone.matter e2 → cEq e1 e2 →
    cEq (nucleonWindowTwo F poleWeightP poleWeightN eps_EM e1 e2)
        (nucleonWindowSingle F poleWeightP poleWeightN eps_EM e1)

/-- The effective-coupling transport: the cross-multiplied ratio
eps_eff * omega(e) = eps_EM * omega(pole) gives
eps_eff * h(e) = eps_EM * h(pole). -/
def T_QB1Tick_eff_transport_stmt (F : TickField)
    (eps_eff eps_EM eps_pole eps_e : Cut) : Prop :=
  InZone TickZone.matter eps_pole → InZone TickZone.matter eps_e →
    IsReal eps_eff → IsReal eps_EM →
    CutQuotEq eps_eff eps_EM (omega eps_pole) (omega eps_e) →
      cEq (cMul eps_eff (h F eps_e)) (cMul eps_EM (h F eps_pole))

/-- The shifted two-locus window equals the single-h form at eps_pole. -/
def T_QB1Tick_window_shift_stmt (F : TickField) (poleWeightP poleWeightN : Nat)
    (eps_EM eps_eff eps_pole eps_e : Cut) : Prop :=
  InZone TickZone.matter eps_pole → InZone TickZone.matter eps_e →
    IsReal eps_eff → IsReal eps_EM →
    CutQuotEq eps_eff eps_EM (omega eps_pole) (omega eps_e) →
      cEq (nucleonWindowShifted F poleWeightP poleWeightN eps_eff eps_pole eps_e)
          (nucleonWindowSingle F poleWeightP poleWeightN eps_EM eps_pole)

/-- Nonnegativity of the ADM shift term. -/
def T_QB1Tick_adm_Q_nonneg_stmt (A : ADMRecord) : Prop :=
  cLe zero A.Q

/-- The ADM lapse decomposition N^2 = Omega^2 + Q. -/
def T_QB1Tick_adm_lapse_split_stmt (A : ADMRecord) : Prop :=
  cEq (cMul (ADMN A) (ADMN A))
    (cAdd (cMul (ADMOmega A) (ADMOmega A)) A.Q)

/-- The ADM lapse inequality N^2 >= Omega^2. -/
def T_QB1Tick_adm_lapse_ge_stmt (A : ADMRecord) : Prop :=
  cLe (cMul (ADMOmega A) (ADMOmega A)) (cMul (ADMN A) (ADMN A))

/-- Equality of the two squared lapse pieces iff the shift energy vanishes. -/
def T_QB1Tick_adm_lapse_eq_iff_stmt (A : ADMRecord) : Prop :=
  cEq (cMul (ADMN A) (ADMN A)) (cMul (ADMOmega A) (ADMOmega A)) ↔ cEq A.Q zero

/-- A strictly positive shift energy forbids equality of the squared lapse
pieces.  This witnesses that nonzero shifts are allowed. -/
def T_QB1Tick_adm_shift_nonzero_stmt (A : ADMRecord) : Prop :=
  cLt zero A.Q → ¬ cEq (cMul (ADMN A) (ADMN A)) (cMul (ADMOmega A) (ADMOmega A))


/-! ## D. the block cards -/

/-!
@block D.QB.1c.1 | Rung Shares, Tick Zones, the Cut Tick Field and the ADM Record | Definition | Math
@type op("RungShare") := { n : NN, s : bb(Q) } ; op("nEffCut") : op("RungShare") -> bb(R) ; op("TickZone") := { op("matter"), op("horizon"), op("virtual") } ; op("InZone") : op("TickZone") times bb(R) -> op("Prop") ; op("TickLocus") := { epsilon : bb(R), z : op("TickZone") } ; op("varpi") : bb(R) -> bb(R) ; op("TickField") := { h_0 : bb(R), 0 < h_0 } ; op("omega") : bb(R) -> bb(R) ; op("h") : op("TickField") times bb(R) -> bb(R) ; op("CutQuotEq") : bb(R) times bb(R) times bb(R) times bb(R) -> op("Prop") ; op("ADMRecord") := { eps : bb(R), Q : bb(R), 0 <= Q } ; op("ADMNsq"), op("ADMN"), op("ADMOmega") : op("ADMRecord") -> bb(R)
@semantics op("nEffCut")(r) := op("n")(r) + op("s")(r) ; op("InZone")(op("matter"), eps) <=> op("isReal")(eps) and 0 <= eps and eps < 1/4 ; op("InZone")(op("horizon"), eps) <=> op("isReal")(eps) and eps = 1/4 ; op("InZone")(op("virtual"), eps) <=> op("isReal")(eps) and 1/4 < eps and eps <= 1/2 ; op("varpi")(eps) := 1 - 4 eps ; op("omega")(eps) := op("sqrtCut")(op("varpi")(eps)) ; op("h")(F, eps) := op("omega")(eps) h_0(F) ; op("CutQuotEq")(a, b, c, d) <=> a d = b c ; op("ADMNsq")(A) := op("varpi")(op("eps")(A)) + op("Q")(A) ; op("ADMN")(A) := op("sqrtCut")(op("ADMNsq")(A)) ; op("ADMOmega")(A) := op("omega")(op("eps")(A))
@basis D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math A fractional rung occupancy is an integer rung index together with a rational share in the closed unit interval, and its cut extension is the integer index plus the share. The tick zone partitions the located cuts into the matter zone [0, 1/4), the horizon point 1/4 and the virtual zone (1/4, 1/2]. The conformal factor is one minus four eps, the tick field is the square-root cut of that factor, and the scaling field is the tick field times the positive located reference. Cross-multiplied quotient equality states a d = b c. The ADM record carries a matter locus and a non-negative shift energy Q; its squared lapse is the conformal factor plus Q, the lapse is the square-root cut of that square, and the conformal lapse is the tick field on the same locus.
@phys The naming of the three zones as matter, horizon and virtual, of the reference as h_0, and of the record as an ADM lapse N with shift energy Q and conformal lapse Omega, is the physical lapse readout of the QB.1 extension; the field laws are Dedekind-cut identities and no measured numeric value enters.
@decl Qubiticks.QB1Tick.RungShare
@decl Qubiticks.QB1Tick.nEffCut
@decl Qubiticks.QB1Tick.TickZone
@decl Qubiticks.QB1Tick.InZone
@decl Qubiticks.QB1Tick.TickLocus
@decl Qubiticks.QB1Tick.varpi
@decl Qubiticks.QB1Tick.TickField
@decl Qubiticks.QB1Tick.omega
@decl Qubiticks.QB1Tick.h
@decl Qubiticks.QB1Tick.CutQuotEq
@decl Qubiticks.QB1Tick.ADMRecord
@decl Qubiticks.QB1Tick.ADMNsq
@decl Qubiticks.QB1Tick.ADMN
@decl Qubiticks.QB1Tick.ADMOmega

@block D.QB.1c.2 | The Five Continuous Sliders and the Nucleon Window Expressions | Definition | Math
@type op("nucleonWindowTwo"), op("nucleonWindowShifted") : op("TickField") times NN times NN times bb(R) times bb(R) times bb(R) -> bb(R) ; op("nucleonWindowSingle") : op("TickField") times NN times NN times bb(R) times bb(R) -> bb(R) ; op("locus") : op("TickZone") times bb(R) -> op("TickLocus") ; op("matterLocus") : bb(R) -> op("TickLocus") ; op("vacEps") : bb(R) ; op("elec"), op("muon"), op("tau"), op("pole") : bb(R) -> op("TickLocus")
@semantics op("nucleonWindowTwo")(F, p, n, eps_0, eps_p, eps_e) := (p - n) op("h")(F, eps_p) - eps_0 op("h")(F, eps_e) ; op("nucleonWindowShifted")(F, p, n, eps_c, eps_p, eps_e) := (p - n) op("h")(F, eps_p) - eps_c op("h")(F, eps_e) ; op("nucleonWindowSingle")(F, p, n, eps_0, eps) := (p - n) op("h")(F, eps) - eps_0 op("h")(F, eps) ; op("locus")(z, eps) := (eps, z) ; op("matterLocus")(eps) := op("locus")(op("matter"), eps) ; op("vacEps") := 0 ; op("elec")(eps) := op("matterLocus")(eps) ; op("muon")(eps) := op("matterLocus")(eps) ; op("tau")(eps) := op("matterLocus")(eps) ; op("pole")(eps) := op("matterLocus")(eps)
@basis D.QB.1c.1, D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math A continuous tick locus is a located cut coordinate together with its tick zone. The two-locus nucleon window is the pole count difference times the scaling field at the pole locus minus the electromagnetic self-energy times the scaling field at the electron locus; the shifted window replaces the self-energy by an effective coupling, and the single-locus window evaluates both terms at one locus. The vacuum slider is the rational zero, and the four matter sliders are symbolic cut-parameterised constructors: no slider carries a measured value.
@phys The naming of the five sliders as the vacuum, electron, muon, tau and pole loci, and the two-locus nucleon window as pole count times lapse minus self-energy times lapse, is the physical readout of the cosmological-constant window on the tick ladder; the sliders are symbolic cuts with no numerical value.
@decl Qubiticks.QB1Tick.nucleonWindowTwo
@decl Qubiticks.QB1Tick.nucleonWindowShifted
@decl Qubiticks.QB1Tick.nucleonWindowSingle
@decl Qubiticks.QB1Tick.locus
@decl Qubiticks.QB1Tick.matterLocus
@decl Qubiticks.QB1Tick.vacEps
@decl Qubiticks.QB1Tick.elec
@decl Qubiticks.QB1Tick.muon
@decl Qubiticks.QB1Tick.tau
@decl Qubiticks.QB1Tick.pole

@block T.QB.1c.1 | Rung Bounds, Square Laws and Strict Monotonicity of the Tick Field | Theorem | Math
@stmt forall r : op("RungShare") ; 0 <= op("s")(r) and op("s")(r) <= 1 ; forall F : op("TickField"), eps : bb(R) ; op("InZone")(op("matter"), eps) ==> op("omega")(eps)^2 = op("varpi")(eps) ; forall F : op("TickField"), eps : bb(R) ; op("InZone")(op("matter"), eps) ==> op("h")(F, eps)^2 = op("varpi")(eps) h_0(F)^2 ; forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) ==> (op("omega")(e_1) = op("omega")(e_2) <=> e_1 = e_2) ; forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) and e_1 < e_2 ==> op("omega")(e_2) < op("omega")(e_1) ; forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) and e_1 < e_2 ==> (0 < op("omega")(e_2) and op("omega")(e_2) < op("omega")(e_1) and op("omega")(e_1) <= 1) and (0 < op("h")(F, e_2) and op("h")(F, e_2) < op("h")(F, e_1) and op("h")(F, e_1) <= h_0(F))
@basis D.QB.1c.1, D.QB.1c.2, D.QB.1b.1, D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math Every fractional rung share lies in the closed unit interval. On the matter zone the tick field squares to the conformal factor and the scaling field squares to the conformal factor times the squared reference. The tick field is injective and strictly anti-monotone there, and both the tick field and the scaling field decrease strictly from the horizon toward the vacuum and stay bounded above by one and by the reference respectively.
@phys The conformal tick field omega and the scaling field h with reference h_0 are the physical fields of the QB.1 extension, with the matter zone below the quarter share the ordinary-signature regime; the monotonicity and square laws are Dedekind-cut statements and no numerical extraction occurs.
@proof forall r : op("RungShare") ; 0 <= op("s")(r) and op("s")(r) <= 1 | [D.QB.1c.1, D.BT.1.1]
@proof forall F : op("TickField"), eps : bb(R) ; op("InZone")(op("matter"), eps) ==> op("omega")(eps)^2 = op("varpi")(eps) and op("h")(F, eps)^2 = op("varpi")(eps) h_0(F)^2 | [D.QB.1c.1, D.QB.1b.1, D.QB.1b.1, D.BT.2.2]
@proof forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) ==> (op("omega")(e_1) = op("omega")(e_2) <=> e_1 = e_2) and (e_1 < e_2 ==> op("omega")(e_2) < op("omega")(e_1)) | [D.QB.1c.1, D.QB.1b.1, D.QB.1b.1, D.BT.2.2]
@proof forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) and e_1 < e_2 ==> (0 < op("omega")(e_2) and op("omega")(e_2) < op("omega")(e_1) and op("omega")(e_1) <= 1) and (0 < op("h")(F, e_2) and op("h")(F, e_2) < op("h")(F, e_1) and op("h")(F, e_1) <= h_0(F)) | [D.QB.1c.1, D.QB.1b.1, D.QB.1b.1, D.BT.2.2]
@decl Qubiticks.QB1Tick.T_QB1Tick_rung_bounds
@decl Qubiticks.QB1Tick.T_QB1Tick_omega_sq
@decl Qubiticks.QB1Tick.T_QB1Tick_h_sq
@decl Qubiticks.QB1Tick.T_QB1Tick_omega_inj_iff
@decl Qubiticks.QB1Tick.T_QB1Tick_omega_strict_anti
@decl Qubiticks.QB1Tick.T_QB1Tick_strict_monotone

@block T.QB.1c.2 | Tick Transport and the Nucleon Window Reduction | Theorem | Math
@stmt forall F : op("TickField"), e_1, e_2, X : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) ==> X op("h")(F, e_1) op("omega")(e_2) = X op("omega")(e_1) op("h")(F, e_2) ; forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) ==> (op("h")(F, e_1) = op("h")(F, e_2) <=> e_1 = e_2) ; forall F : op("TickField"), p, n : NN, eps_0, e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) and e_1 = e_2 ==> op("nucleonWindowTwo")(F, p, n, eps_0, e_1, e_2) = op("nucleonWindowSingle")(F, p, n, eps_0, e_1) ; forall F : op("TickField"), eps_c, eps_0, eps_p, eps_e : bb(R) ; op("InZone")(op("matter"), eps_p) and op("InZone")(op("matter"), eps_e) and op("isReal")(eps_c) and op("isReal")(eps_0) and op("CutQuotEq")(eps_c, eps_0, op("omega")(eps_p), op("omega")(eps_e)) ==> eps_c op("h")(F, eps_e) = eps_0 op("h")(F, eps_p) ; forall F : op("TickField"), p, n : NN, eps_0, eps_c, eps_p, eps_e : bb(R) ; op("InZone")(op("matter"), eps_p) and op("InZone")(op("matter"), eps_e) and op("isReal")(eps_c) and op("isReal")(eps_0) and op("CutQuotEq")(eps_c, eps_0, op("omega")(eps_p), op("omega")(eps_e)) ==> op("nucleonWindowShifted")(F, p, n, eps_c, eps_p, eps_e) = op("nucleonWindowSingle")(F, p, n, eps_0, eps_p)
@basis D.QB.1c.1, D.QB.1c.2, D.QB.1b.1, D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math Transport carries a numerator across two matter loci: X times the scaling field at the first and the tick field at the second equals X times the tick field at the first and the scaling field at the second. The scaling field is injective on the matter zone, so the two-locus window collapses to the single-locus form exactly when the two loci coincide. A cross-multiplied ratio of the effective coupling to the electromagnetic coupling transports the scaling field from the electron locus to the pole locus, and the shifted window then equals the single-locus window at the pole locus.
@phys The transport of the nucleon window between the electron and pole loci through the scaling field, and the effective-coupling replacement of the self-energy by the renormalised coupling, are the physical readout of the cosmological-constant window on the tick ladder; the identities are Dedekind-cut algebraic laws.
@proof forall F : op("TickField"), e_1, e_2, X : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) ==> X op("h")(F, e_1) op("omega")(e_2) = X op("omega")(e_1) op("h")(F, e_2) | [D.QB.1c.1, D.BT.2.2]
@proof forall F : op("TickField"), e_1, e_2 : bb(R) ; op("InZone")(op("matter"), e_1) and op("InZone")(op("matter"), e_2) ==> (op("h")(F, e_1) = op("h")(F, e_2) <=> e_1 = e_2) and (e_1 = e_2 ==> op("nucleonWindowTwo")(F, 0, 0, 0, e_1, e_2) = op("nucleonWindowSingle")(F, 0, 0, 0, e_1)) | [D.QB.1c.1, D.QB.1c.2, D.QB.1b.1, D.BT.2.2]
@proof forall F : op("TickField"), eps_c, eps_0, eps_p, eps_e : bb(R) ; op("InZone")(op("matter"), eps_p) and op("InZone")(op("matter"), eps_e) and op("CutQuotEq")(eps_c, eps_0, op("omega")(eps_p), op("omega")(eps_e)) ==> eps_c op("h")(F, eps_e) = eps_0 op("h")(F, eps_p) | [D.QB.1c.1, D.QB.1c.2, D.BT.2.2, D.BT.1.1]
@proof forall F : op("TickField"), p, n : NN, eps_0, eps_c, eps_p, eps_e : bb(R) ; op("InZone")(op("matter"), eps_p) and op("InZone")(op("matter"), eps_e) and op("CutQuotEq")(eps_c, eps_0, op("omega")(eps_p), op("omega")(eps_e)) ==> op("nucleonWindowShifted")(F, p, n, eps_c, eps_p, eps_e) = op("nucleonWindowSingle")(F, p, n, eps_0, eps_p) | [D.QB.1c.1, D.QB.1c.2, D.BT.2.2]
@decl Qubiticks.QB1Tick.T_QB1Tick_transport
@decl Qubiticks.QB1Tick.T_QB1Tick_nucleon_single_iff
@decl Qubiticks.QB1Tick.T_QB1Tick_nucleon_reduce
@decl Qubiticks.QB1Tick.T_QB1Tick_eff_transport
@decl Qubiticks.QB1Tick.T_QB1Tick_window_shift

@block T.QB.1c.3 | The Lapse Decomposition and the ADM Shift Energy | Theorem | Math
@stmt forall A : op("ADMRecord") ; 0 <= op("Q")(A) ; forall A : op("ADMRecord") ; op("ADMN")(A)^2 = op("ADMOmega")(A)^2 + op("Q")(A) ; forall A : op("ADMRecord") ; op("ADMOmega")(A)^2 <= op("ADMN")(A)^2 ; forall A : op("ADMRecord") ; (op("ADMN")(A)^2 = op("ADMOmega")(A)^2 <=> op("Q")(A) = 0) ; forall A : op("ADMRecord") ; 0 < op("Q")(A) ==> not (op("ADMN")(A)^2 = op("ADMOmega")(A)^2)
@basis D.QB.1c.1, D.QB.1c.2, D.QB.1b.1, D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math The shift energy of an ADM record is non-negative, and the squared lapse is the sum of the squared conformal lapse and the shift energy. Hence the squared conformal lapse is at most the squared lapse, equality holds exactly when the shift energy vanishes, and a strictly positive shift energy forbids equality. Every ADM record therefore splits its squared lapse into the conformal piece and a non-negative shift.
@phys The ADM decomposition of the lapse into N squared equals Omega squared plus Q, with Q the shift energy of a Kerr-ready record, is the physical lapse readout of the QB.1 extension; the record is symbolic and no measured value enters the inequality.
@proof forall A : op("ADMRecord") ; 0 <= op("Q")(A) | [D.QB.1c.1, D.BT.2.2]
@proof forall A : op("ADMRecord") ; op("ADMN")(A)^2 = op("ADMOmega")(A)^2 + op("Q")(A) and op("ADMOmega")(A)^2 <= op("ADMN")(A)^2 | [D.QB.1c.1, D.QB.1b.1, D.QB.1b.1, D.BT.2.2]
@proof forall A : op("ADMRecord") ; (op("ADMN")(A)^2 = op("ADMOmega")(A)^2 <=> op("Q")(A) = 0) and (0 < op("Q")(A) ==> not (op("ADMN")(A)^2 = op("ADMOmega")(A)^2)) | [D.QB.1c.1, D.BT.2.2, D.BT.1.1]
@decl Qubiticks.QB1Tick.T_QB1Tick_adm_Q_nonneg
@decl Qubiticks.QB1Tick.T_QB1Tick_adm_lapse_split
@decl Qubiticks.QB1Tick.T_QB1Tick_adm_lapse_ge
@decl Qubiticks.QB1Tick.T_QB1Tick_adm_lapse_eq_iff
@decl Qubiticks.QB1Tick.T_QB1Tick_adm_shift_nonzero
-/

end QB1Tick
end Qubiticks
