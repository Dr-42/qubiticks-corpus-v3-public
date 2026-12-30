import Qubiticks.Era1.Strata2_Bosonic.BO2_Carrier_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.0 — SPEC DRAFT (definitions and statements only).

This draft introduces the leptonic observation tier: the observation-path bit
budget and hidden bit-energy, the two-leg radar resolvent and its minimal ping
window, the unique causal round-trip order and the exact four-point cyclotomic
transform over the Gaussian shares, and the three read classes with the lepton
spacetime polygon floor.  Every object is constructive over exact rational
shares and natural numbers; no choice principle and no measured value enters.

The four definition cards D.LP.0.1 through D.LP.0.4 and the four theorem cards
T.LP.0.1 through T.LP.0.4 carry the block lines, the card fields and the
declaration lists.  Eight theorems, eight proofs.

@block D.LP.0.1 | Observation Paths, Hidden Bit-Energy, Charge-Spin Split and Region Masks | Definition | Math
@type op("infoBudget") : NN times NN -> NN ; op("hiddenBits") : NN times NN -> NN ; op("singleVertexHidden") : NN -> NN ; op("chargeSteps") : NN ; op("spinSteps") : NN -> NN ; op("regionMaskDim") : bb(B) times bb(B) -> NN ; op("boundaryAlgExcess") : NN -> NN ; op("validRegionDim") : NN -> bb(P)
@semantics op("infoBudget")(h, t) := op("min")(h, 4 t) ; op("hiddenBits")(e, v) := e - v ; op("singleVertexHidden")(d) := d - 1 ; op("chargeSteps") := 2 ; op("spinSteps")(h) := h - 2 ; op("regionMaskDim")(e, s) := 9 + [e] + 8 [s] ; op("boundaryAlgExcess")(N) := N N - N ; op("validRegionDim")(d) <=> d = 9 or d = 10 or d = 17 or d = 18
@basis D.BT.1.1, D.BO.2.1
@math The information budget is the minimum of the path depth and four times the duration, the hidden bit-energy is the excess of the total bit count over the visible one, and the single-vertex hidden bit is the degree minus one. The charge part takes two steps and the spin part takes the remaining depth. The region mask has nine base directions, one electromagnetic direction when present and eight strong directions when present, while the boundary algebra excess is the square of the dimension minus the dimension itself.
@phys The observation path spends at most one bit per step and at most four bits per tick, with the loss parked at each vertex; the charge sits in two steps and the spin in the rest. The region mask lists nine core directions plus the electromagnetic one and the eight strong ones, and the boundary algebra grows from the torus by the off-diagonal excess.
@decl Qubiticks.LP0.infoBudget
@decl Qubiticks.LP0.hiddenBits
@decl Qubiticks.LP0.singleVertexHidden
@decl Qubiticks.LP0.chargeSteps
@decl Qubiticks.LP0.spinSteps
@decl Qubiticks.LP0.regionMaskDim
@decl Qubiticks.LP0.boundaryAlgExcess
@decl Qubiticks.LP0.validRegionDim

@block D.LP.0.2 | Two-Leg Radar Resolvent and Window Economy | Definition | Math
@type op("radarLegPlus") : bb(Q) times bb(Q) -> bb(Q) ; op("radarLegMinus") : bb(Q) times bb(Q) -> bb(Q) ; op("radarRoundTrip") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("radarLapseRead") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("radarShiftRead") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("minRadarWindow") : NN -> NN
@semantics op("radarLegPlus")(ell, a) := ell a ; op("radarLegMinus")(ell, b) := ell b ; op("radarRoundTrip")(ell, a, b) := op("radarLegPlus")(ell, a) + op("radarLegMinus")(ell, b) ; op("radarLapseRead")(ell, a, b) := (1/2) op("radarRoundTrip")(ell, a, b) ; op("radarShiftRead")(ell, a, b) := (1/2)(op("radarLegPlus")(ell, a) - op("radarLegMinus")(ell, b)) ; op("minRadarWindow")(k) := 2 k
@basis D.BT.1.1
@math The plus leg and the minus leg are the two products of the leg length with the explicit inverse shares, the round trip is their sum, the lapse read is half the round trip and the shift read is half their difference. The minimal radar window is twice the law degree.
@phys The radar sends two legs whose inverse factors are the inverses of the frequency offset and the frequency sum; their average gives the lapse reading and their half difference gives the shift reading. A degree-k law needs a ping window of width twice k to see both legs.
@decl Qubiticks.LP0.radarLegPlus
@decl Qubiticks.LP0.radarLegMinus
@decl Qubiticks.LP0.radarRoundTrip
@decl Qubiticks.LP0.radarLapseRead
@decl Qubiticks.LP0.radarShiftRead
@decl Qubiticks.LP0.minRadarWindow

@block D.LP.0.3 | Unique Causal Round-Trip Order and Exact Four-Point Cyclotomic Transform | Definition | Math
@type op("IsBijectionPos") : NN -> (op("Fin")(2 n) -> op("Fin")(2 n)) -> bb(P) ; op("IsCausalSchedule") : NN -> (op("Fin")(2 n) -> op("Fin")(2 n)) -> bb(P) ; op("IsStrictMonoFin") : (op("Fin")(m) -> op("Fin")(m)) -> bb(P) ; op("zeta4Pow") : NN -> bb(Q)[i] ; op("zeta4InvPow") : NN -> bb(Q)[i] ; op("gsumF4") : (op("Fin")(4) -> bb(Q)[i]) -> bb(Q)[i] ; op("dft4") : (op("Fin")(4) -> bb(Q)[i]) -> op("Fin")(4) -> bb(Q)[i] ; op("idft4") : (op("Fin")(4) -> bb(Q)[i]) -> op("Fin")(4) -> bb(Q)[i] ; op("energy4") : (op("Fin")(4) -> bb(Q)[i]) -> bb(Q)
@semantics op("IsBijectionPos")(n, p) <=> forall a, b : p(a) = p(b) ==> a = b ; op("IsCausalSchedule")(n, p) <=> (forall j : p(2 j) < p(2 j + 1)) and (forall j : p(2 j + 1) < p(2 j + 2)) ; op("IsStrictMonoFin")(p) <=> forall a, b : a < b ==> p(a) < p(b) ; op("zeta4Pow")(k) := 1 (k mod 4 = 0) ; op("zeta4Pow")(k) := i (k mod 4 = 1) ; op("zeta4Pow")(k) := -1 (k mod 4 = 2) ; op("zeta4Pow")(k) := -i (k mod 4 = 3) ; op("zeta4InvPow")(k) := op("gConj")(op("zeta4Pow")(k)) ; op("gsumF4")(f) := sum_(t = 0)^3 f(t) ; op("dft4")(W, j) := (1/4) sum_(t = 0)^3 W(t) op("zeta4InvPow")(j t) ; op("idft4")(W, t) := sum_(j = 0)^3 W(j) op("zeta4Pow")(j t) ; op("energy4")(W) := sum_(t = 0)^3 abs(W(t))^2
@basis D.BT.1.1, D.BT.3.3, D.QB.0.4
@math On two-n events a causal schedule requires each emission to precede its reception and each reception to precede the next emission, and the schedule is a bijection and strictly monotone; the adjacent inequalities force the identity alternating order. The fourth cyclotomic power cycles one, i, minus one and minus i, its conjugate is the inverse power, and the four-point transform uses the quarter share with the inverse powers while its inverse uses the forward powers. The four-point energy is the sum of the squared norms of the entries.
@phys The ping schedule has a unique causal order because every emission is immediately followed by its reception and every reception by the next emission, so the forced linear order is the identity. The four-point discrete transform is an exact rational rotation on the four-point cycle with unit energy up to the factor four.
@decl Qubiticks.LP0.IsBijectionPos
@decl Qubiticks.LP0.IsCausalSchedule
@decl Qubiticks.LP0.IsStrictMonoFin
@decl Qubiticks.LP0.zeta4Pow
@decl Qubiticks.LP0.zeta4InvPow
@decl Qubiticks.LP0.gsumF4
@decl Qubiticks.LP0.dft4
@decl Qubiticks.LP0.idft4
@decl Qubiticks.LP0.energy4

@block D.LP.0.4 | Three Read Classes and the Lepton Spacetime Polygon Floor | Definition | Math
@type op("ReadClass") := { op("endCharge"), op("intWinding"), op("colorSeal") } ; op("allReadClasses") : op("List")(op("ReadClass")) ; op("polyEint") : NN -> NN ; op("polyDirEdges") : NN -> NN ; op("polyBetti1") : NN -> NN ; op("colorlessMaskDim") : bb(B) -> NN
@semantics op("ReadClass") := { op("endCharge"), op("intWinding"), op("colorSeal") } ; op("allReadClasses") := [op("endCharge"), op("intWinding"), op("colorSeal")] ; op("polyEint")(L) := L ; op("polyDirEdges")(L) := 2 L ; op("polyBetti1")(L) := L + 1 ; op("colorlessMaskDim")(e) := op("regionMaskDim")(e, 0)
@basis D.LP.0.1, D.BO.1.1, D.BO.2.1
@math The three read classes are the end charge, the integer winding and the colour seal. A polygon with L vertices has L interior edges, two L directed edges and first Betti number L plus one, and the colourless mask dimension is the region mask without the strong directions.
@phys A lepton event is read in exactly three ways: by the charge at its end, by its integer winding and by its colour seal. The lepton spacetime polygon has twice as many directed edges as vertices, so its first Betti number is the vertex count plus one, and the colourless mask keeps only the electromagnetic direction alongside the nine core directions.
@decl Qubiticks.LP0.ReadClass
@decl Qubiticks.LP0.allReadClasses
@decl Qubiticks.LP0.polyEint
@decl Qubiticks.LP0.polyDirEdges
@decl Qubiticks.LP0.polyBetti1
@decl Qubiticks.LP0.colorlessMaskDim

@block T.LP.0.1 | Information Cap, Charge-Spin Split and Region Mask Dimensions | Theorem | Math
@stmt (forall h, t in NN : op("infoBudget")(h, t) <= h and op("infoBudget")(h, t) <= 4 t) and (forall v, e in NN : v <= e ==> op("hiddenBits")(e, v) + v = e) and (forall d in NN : 2 <= d ==> 0 < op("singleVertexHidden")(d)) and (forall h in NN : 2 <= h ==> op("chargeSteps") + op("spinSteps")(h) = h) and (forall N in NN : 1 <= N ==> op("boundaryAlgExcess")(N) + N = N N) and (forall e, s in bb(B) : op("validRegionDim")(op("regionMaskDim")(e, s)) and op("regionMaskDim")(e, s) <= 18) and op("regionMaskDim")(1, 1) = 18 and op("regionMaskDim")(0, 0) = 9 and (forall e in bb(B) : op("colorlessMaskDim")(e) = 9 or op("colorlessMaskDim")(e) = 10)
@basis D.LP.0.1, D.LP.0.4, D.BT.1.1
@math The information budget is bounded by both the path depth and four times the duration, the hidden bit-energy plus the visible part recovers the total bit count, every single vertex of degree at least two hides a positive bit, the charge and spin steps add to the depth and the boundary algebra excess plus the dimension is the dimension square. The four region-mask dimensions are exactly nine, ten, seventeen and eighteen, the full mask is eighteen, the empty mask is nine, and the colourless mask is nine or ten.
@phys Every observation path loses at most one bit per step and four bits per tick, with the hidden loss at each vertex. The charge-spin split exhausts the path depth, and the region mask only takes the four admissible dimensions: nine core directions, plus electromagnetic or strong or both. The lepton polygon floor is the colourless nine-or-ten mask.
@proof op("infoBudget")(h, t) = op("min")(h, 4 t) ==> op("infoBudget")(h, t) <= h and op("infoBudget")(h, t) <= 4 t | [D.LP.0.1]
@proof op("hiddenBits")(e, v) + v = e (v <= e) ; op("singleVertexHidden")(d) > 0 (2 <= d) | [D.LP.0.1, D.BT.1.1]
@proof op("chargeSteps") + op("spinSteps")(h) = h (2 <= h) ; op("boundaryAlgExcess")(N) + N = N N (1 <= N) | [D.LP.0.1, D.BT.1.1]
@proof op("regionMaskDim")(e, s) <= 18 ; op("colorlessMaskDim")(e) in { 9, 10 } | [D.LP.0.1, D.LP.0.4]
@decl Qubiticks.LP0.T_LP_0_1_info_split
@decl Qubiticks.LP0.T_LP_0_1_region_masks

@block T.LP.0.2 | Two-Leg Radar Resolvent and Window Economy | Theorem | Math
@stmt (forall ell, w, s, a, b in bb(Q) : (w - s) a approx 1 ==> (w + s) b approx 1 ==> (w^2 - s^2) op("radarRoundTrip")(ell, a, b) approx 2 ell w and (w^2 - s^2) op("radarLapseRead")(ell, a, b) approx ell w and (w^2 - s^2) op("radarShiftRead")(ell, a, b) approx ell s and (0 < ell ==> (op("radarShiftRead")(ell, a, b) approx 0 <=> s approx 0))) and (forall n, k in NN : k <= n - k <=> op("minRadarWindow")(k) <= n) and (forall k in NN : k <= op("minRadarWindow")(k) - k) and (forall k, n in NN : n < op("minRadarWindow")(k) ==> not (k <= n - k))
@basis D.LP.0.2, D.BT.1.1, T.BT.1.3
@math Multiplying the squared difference by the two-leg round trip gives twice the coupling times the frequency, multiplying the lapse read gives the coupling times the frequency, multiplying the shift read gives the coupling times the shift, and for a positive coupling the shift read vanishes exactly when the shift does. The minimal window is twice the degree, so a window of width n supports a degree k law exactly when k is at most n minus k.
@phys The two legs cancel the denominator and return the frequency and shift readings as exact shares; the vanishing of the shift reading is exactly the vanishing of the shift itself. A ping window of width twice k is necessary and sufficient for a degree-k law.
@proof (w^2 - s^2) (ell a + ell b) = (w + s)((w - s) a) + (w - s)((w + s) b) | [D.LP.0.2, T.BT.1.3]
@proof (w^2 - s^2) op("radarLapseRead")(ell, a, b) = ell w ; (w^2 - s^2) op("radarShiftRead")(ell, a, b) = ell s | [D.LP.0.2, D.BT.1.1]
@proof op("radarShiftRead")(ell, a, b) approx 0 <=> ell s approx 0 <=> s approx 0 (0 < ell) | [D.LP.0.2, T.BT.1.3]
@proof k <= n - k <=> 2 k <= n ; k <= 2 k - k ; n < 2 k ==> not (k <= n - k) | [D.LP.0.2]
@decl Qubiticks.LP0.T_LP_0_2_radar_resolvent
@decl Qubiticks.LP0.T_LP_0_2_window_economy

@block T.LP.0.3 | Unique Causal Round-Trip Order and Exact Four-Point Cyclotomic Transform | Theorem | Math
@stmt (forall n in NN, p in (op("Fin")(2 n) -> op("Fin")(2 n)) : op("IsCausalSchedule")(n, p) ==> op("IsStrictMonoFin")(p) and op("IsBijectionPos")(n, p) and forall k in op("Fin")(2 n) : p(k) = k) and op("zeta4Pow")(1)^2 + 1 approx 0 and (forall j, k in op("Fin")(4) : sum_(t = 0)^3 op("zeta4Pow")(j t) op("zeta4InvPow")(k t) approx [j = k] 4) and (forall W in (op("Fin")(4) -> bb(Q)[i]), t in op("Fin")(4) : op("idft4")(op("dft4")(W), t) approx W(t)) and (forall W in (op("Fin")(4) -> bb(Q)[i]) : op("energy4")(W) approx 4 op("energy4")(op("dft4")(W)))
@basis D.LP.0.3, D.BT.1.1, D.BT.3.3
@math Every causal schedule is strictly monotone, injective and the identity alternating order. The fourth cyclotomic power squares to minus one, the four-point orthogonality sum is four on the diagonal and zero off it, the inverse transform recovers every signal, and the energy of the signal is four times the energy of its forward transform.
@phys A ping schedule has one causal order only: its adjacent emissions and receptions are forced, so its position map is the identity. The four-point cyclotomic transform is an exact invertible rational transform with the factor four in its Parseval energy law.
@proof op("IsCausalSchedule")(n, p) ==> p(2 j) < p(2 j + 1) and p(2 j + 1) < p(2 j + 2) | [D.LP.0.3]
@proof op("IsStrictMonoFin")(p) and op("IsBijectionPos")(n, p) and p(k) = k | [D.LP.0.3, D.BT.1.1]
@proof op("zeta4Pow")(1)^2 + 1 approx 0 ; sum_(t = 0)^3 op("zeta4Pow")(j t) op("zeta4InvPow")(k t) approx [j = k] 4 | [D.LP.0.3, D.BT.3.3]
@proof op("idft4")(op("dft4")(W), t) approx W(t) ; op("energy4")(W) approx 4 op("energy4")(op("dft4")(W)) | [D.LP.0.3, D.BT.1.1]
@decl Qubiticks.LP0.T_LP_0_3_causal_order
@decl Qubiticks.LP0.T_LP_0_3_dft4_exact

@block T.LP.0.4 | Three Read Classes, Dark Exclusion and Spacetime Polygon Floor | Theorem | Math
@stmt op("len")(op("allReadClasses")) = 3 and (forall r in op("ReadClass") : r = op("endCharge") or r = op("intWinding") or r = op("colorSeal")) and (forall n in NN : n <= 3 ==> (op("inRung")(n, op("Dm")) = 0 and forall p in bb(Q) : op("pDMinus")(n, p) approx 0)) and op("inRung")(2, op("EM")) = 1 and op("inRung")(2, op("S")) = 0 and (forall L in NN : 2 <= L ==> op("polyEint")(L) = L and op("polyDirEdges")(L) = 2 L and op("polyBetti1")(L) + L = op("polyDirEdges")(L) + 1) and (forall f in (NN -> op("Fin")(3)) : exists a, b in NN : 2 <= a and 2 <= b and a != b and f(a) = f(b)) and (forall f in (NN -> bb(B)) : exists a, b in NN : 2 <= a and 2 <= b and a != b and f(a) = f(b))
@basis D.LP.0.4, D.BO.1.1, D.BO.2.1, D.BT.1.1
@math The three read classes have length three and exhaust the read class. Below the fourth rung the dark interface is absent and the dark density vanishes. The electromagnetic interface is on at the second rung and the strong interface is off there. Every polygon with at least two vertices has interior count equal to the vertex count, twice as many directed edges and Betti number one more than the vertex count, and the finite charge codomain of three values and the colourless mask codomain of two values necessarily identify two members of every infinite family.
@phys The lepton reads are exactly three: end charge, integer winding and colour seal. Below the fourth rung no dark interface exists, and the second rung carries the electromagnetic interface without the strong one. Every spacetime polygon family is forced to repeat charge or colourless mask values, which is the floor that opens the leptonic polygon tower.
@proof op("len")(op("allReadClasses")) = 3 ; r = op("endCharge") or r = op("intWinding") or r = op("colorSeal") | [D.LP.0.4]
@proof op("inRung")(n, op("Dm")) = 0 (n <= 3) ; op("pDMinus")(n, p) approx 0 (n <= 3) | [D.LP.0.4, D.BO.2.1, D.BO.1.1]
@proof op("polyBetti1")(L) + L = op("polyDirEdges")(L) + 1 (2 <= L) ; exists a, b in NN : 2 <= a and 2 <= b and a != b and f(a) = f(b) | [D.LP.0.4, D.BT.1.1]
@proof op("inRung")(2, op("EM")) = 1 ; op("inRung")(2, op("S")) = 0 | [D.LP.0.4, D.BO.2.1]
@decl Qubiticks.LP0.T_LP_0_4_three_reads
@decl Qubiticks.LP0.T_LP_0_4_polygon_floor
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP0

open Qubiticks.QB0

/-! ## D.LP.0.1 — observation paths, hidden bit-energy, charge-spin split and region masks -/

/-- The information budget in bits for a path of depth dh and duration dtau. -/
def infoBudget (dh dtau : Nat) : Nat := min dh (4 * dtau)

/-- The hidden bit-energy between the total and visible bit counts. -/
def hiddenBits (eTot eVis : Nat) : Nat := eTot - eVis

/-- The hidden bits at a single vertex of degree deg. -/
def singleVertexHidden (deg : Nat) : Nat := deg - 1

/-- The two charge steps. -/
def chargeSteps : Nat := 2

/-- The spin steps remaining after the two charge steps. -/
def spinSteps (dh : Nat) : Nat := dh - 2

/-- The dimension of the region mask: nine base directions plus the
electromagnetic direction and the eight strong directions. -/
def regionMaskDim (hasEM hasS : Bool) : Nat :=
  9 + (if hasEM then 1 else 0) + (if hasS then 8 else 0)

/-- The excess of the boundary algebra over the diagonal torus. -/
def boundaryAlgExcess (N : Nat) : Nat := N * N - N

/-- The four admissible region-mask dimensions. -/
def validRegionDim (d : Nat) : Prop :=
  d = 9 ∨ d = 10 ∨ d = 17 ∨ d = 18

/-! ## D.LP.0.2 — the two-leg radar resolvent and the window economy -/

/-- The plus leg of the radar resolvent. -/
def radarLegPlus (ell invMinus : RatV3) : RatV3 := qMul ell invMinus

/-- The minus leg of the radar resolvent. -/
def radarLegMinus (ell invPlus : RatV3) : RatV3 := qMul ell invPlus

/-- The two-leg round trip of the radar resolvent. -/
def radarRoundTrip (ell invMinus invPlus : RatV3) : RatV3 :=
  qAdd (radarLegPlus ell invMinus) (radarLegMinus ell invPlus)

/-- The lapse read of the radar resolvent. -/
def radarLapseRead (ell invMinus invPlus : RatV3) : RatV3 :=
  qMul qHalf (radarRoundTrip ell invMinus invPlus)

/-- The shift read of the radar resolvent. -/
def radarShiftRead (ell invMinus invPlus : RatV3) : RatV3 :=
  qMul qHalf (qSub (radarLegPlus ell invMinus) (radarLegMinus ell invPlus))

/-- The minimal ping window of a degree-k law. -/
def minRadarWindow (k : Nat) : Nat := 2 * k

/-! ## D.LP.0.3 — the causal round-trip order and the four-point cyclotomic DFT -/

/-- A position map is injective on the two-n event set. -/
def IsBijectionPos (n : Nat) (pos : Fin (2 * n) → Fin (2 * n)) : Prop :=
  ∀ a b, pos a = pos b → a = b

/-- The causal ping schedule on two-n events: every emission precedes its
reception and every reception precedes the next emission. -/
def IsCausalSchedule (n : Nat) (pos : Fin (2 * n) → Fin (2 * n)) : Prop :=
  (∀ j : Fin n,
    (pos ⟨2 * j.val, by omega⟩).val < (pos ⟨2 * j.val + 1, by omega⟩).val) ∧
  (∀ j : Nat, (h : j + 1 < n) →
    (pos ⟨2 * j + 1, by omega⟩).val < (pos ⟨2 * (j + 1), by omega⟩).val)

/-- Strict monotonicity of a position map on a finite ordinal. -/
def IsStrictMonoFin {m : Nat} (pos : Fin m → Fin m) : Prop :=
  ∀ a b : Fin m, a.val < b.val → (pos a).val < (pos b).val

/-- The k-th power of the fourth cyclotomic root of unity, cyclic of period four. -/
def zeta4Pow (k : Nat) : GaussianRat :=
  match k % 4 with
  | 0 => gOne
  | 1 => gI
  | 2 => gNeg gOne
  | _ => gNeg gI

/-- The conjugate of the k-th cyclotomic power, the inverse power. -/
def zeta4InvPow (k : Nat) : GaussianRat := gConj (zeta4Pow k)

/-- The finite Gaussian sum over the four indices. -/
def gsumF4 (f : Fin 4 → GaussianRat) : GaussianRat :=
  BO0.gsumL ((List.finRange 4).map f)

/-- The exact four-point discrete Fourier transform over the Gaussian shares. -/
def dft4 (W : Fin 4 → GaussianRat) (j : Fin 4) : GaussianRat :=
  gMul gQuarter (gsumF4 (fun t => gMul (W t) (zeta4InvPow (j.val * t.val))))

/-- The exact four-point inverse Fourier transform over the Gaussian shares. -/
def idft4 (What : Fin 4 → GaussianRat) (t : Fin 4) : GaussianRat :=
  gsumF4 (fun j => gMul (What j) (zeta4Pow (j.val * t.val)))

/-- The four-point energy, the sum of the squared norms of the entries. -/
def energy4 (W : Fin 4 → GaussianRat) : RatV3 :=
  BO0.qsumF4 (fun t => BO0.gNormSq (W t))

/-! ## D.LP.0.4 — the three read classes and the lepton spacetime polygon floor -/

/-- The three read classes of the leptonic tier. -/
inductive ReadClass
  | endCharge
  | intWinding
  | colorSeal
  deriving DecidableEq

/-- The three read classes in canonical order. -/
def allReadClasses : List ReadClass := [.endCharge, .intWinding, .colorSeal]

/-- The number of interior edges of a polygon with L vertices. -/
def polyEint (L : Nat) : Nat := L

/-- The number of directed edges of the polygon. -/
def polyDirEdges (L : Nat) : Nat := 2 * L

/-- The first Betti number of the directed polygon graph. -/
def polyBetti1 (L : Nat) : Nat := L + 1

/-- The colourless region-mask dimension. -/
def colorlessMaskDim (hasEM : Bool) : Nat := regionMaskDim hasEM false

/-! ## T.LP.0.1 — information cap, charge-spin split and region mask dimensions -/

/-- The information cap, the hidden bit-energy, the single-vertex hidden bit and
the charge-spin split. -/
def T_LP_0_1_info_split_stmt : Prop :=
  (∀ dh dtau : Nat,
    infoBudget dh dtau ≤ dh ∧ infoBudget dh dtau ≤ 4 * dtau) ∧
  (∀ eVis eTot : Nat,
    eVis ≤ eTot → hiddenBits eTot eVis + eVis = eTot) ∧
  (∀ deg : Nat, 2 ≤ deg → 0 < singleVertexHidden deg) ∧
  (∀ dh : Nat, 2 ≤ dh → chargeSteps + spinSteps dh = dh) ∧
  (∀ N : Nat, 1 ≤ N → boundaryAlgExcess N + N = N * N)

/-- The four admissible region-mask dimensions and the colourless masks. -/
def T_LP_0_1_region_masks_stmt : Prop :=
  (∀ hasEM hasS : Bool,
    validRegionDim (regionMaskDim hasEM hasS) ∧ regionMaskDim hasEM hasS ≤ 18) ∧
  regionMaskDim true true = 18 ∧
  regionMaskDim false false = 9 ∧
  (∀ hasEM : Bool, colorlessMaskDim hasEM = 9 ∨ colorlessMaskDim hasEM = 10)

/-! ## T.LP.0.2 — the two-leg radar resolvent and the window economy -/

/-- The exact two-leg resolvent identities and the shift vanishing criterion. -/
def T_LP_0_2_radar_resolvent_stmt : Prop :=
  ∀ ell om s invMinus invPlus : RatV3,
    qEq (qMul (qSub om s) invMinus) qOne →
    qEq (qMul (qAdd om s) invPlus) qOne →
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (radarRoundTrip ell invMinus invPlus))
      (qMul qTwo (qMul ell om)) ∧
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (radarLapseRead ell invMinus invPlus))
      (qMul ell om) ∧
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (radarShiftRead ell invMinus invPlus))
      (qMul ell s) ∧
    (qLt qZero ell →
      (qEq (radarShiftRead ell invMinus invPlus) qZero ↔ qEq s qZero))

/-- The minimal ping window and its economy inequalities. -/
def T_LP_0_2_window_economy_stmt : Prop :=
  (∀ n k : Nat, k ≤ n - k ↔ minRadarWindow k ≤ n) ∧
  (∀ k : Nat, k ≤ minRadarWindow k - k) ∧
  (∀ k n : Nat, n < minRadarWindow k → ¬ (k ≤ n - k))

/-! ## T.LP.0.3 — the unique causal round-trip order and the exact cyclotomic DFT -/

/-- Every causal ping schedule is the identity alternating order. -/
def T_LP_0_3_causal_order_stmt : Prop :=
  ∀ (n : Nat) (pos : Fin (2 * n) → Fin (2 * n)),
    IsCausalSchedule n pos →
      IsStrictMonoFin pos ∧ IsBijectionPos n pos ∧ ∀ k : Fin (2 * n), pos k = k

/-- The fourth cyclotomic root, the orthogonality sum, the exact inverse
transform and the Parseval energy identity. -/
def T_LP_0_3_dft4_exact_stmt : Prop :=
  gEq (gAdd (gMul (zeta4Pow 1) (zeta4Pow 1)) gOne) gZero ∧
  (∀ j k : Fin 4,
    gEq (gsumF4 (fun t =>
      gMul (zeta4Pow (j.val * t.val)) (zeta4InvPow (k.val * t.val))))
      (if j = k then gOfRat qFour else gZero)) ∧
  (∀ (W : Fin 4 → GaussianRat) (t : Fin 4),
    gEq (idft4 (dft4 W) t) (W t)) ∧
  (∀ W : Fin 4 → GaussianRat,
    qEq (energy4 W) (qMul qFour (energy4 (dft4 W))))

/-! ## T.LP.0.4 — the three read classes, the dark exclusion and the polygon floor -/

/-- The three read classes, their exhaustion and the dark exclusion below the
fourth rung. -/
def T_LP_0_4_three_reads_stmt : Prop :=
  allReadClasses.length = 3 ∧
  (∀ r : ReadClass,
    r = .endCharge ∨ r = .intWinding ∨ r = .colorSeal) ∧
  (∀ n : Nat, n ≤ 3 →
    (BO2.inRung n .Dm = false ∧
      ∀ p : RatV3, qEq (BO1.pDMinus n p) qZero))

/-- The lepton spacetime polygon floor and the pigeonhole non-injectivity of the
finite charge and colourless-mask codomains. -/
def T_LP_0_4_polygon_floor_stmt : Prop :=
  BO2.inRung 2 .EM = true ∧
  BO2.inRung 2 .S = false ∧
  (∀ L : Nat, 2 ≤ L →
    polyEint L = L ∧ polyDirEdges L = 2 * L ∧
    polyBetti1 L + L = polyDirEdges L + 1) ∧
  (∀ f : Nat → Fin 3,
    ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a ≠ b ∧ f a = f b) ∧
  (∀ f : Nat → Bool,
    ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a ≠ b ∧ f a = f b)

end LP0

end Qubiticks
