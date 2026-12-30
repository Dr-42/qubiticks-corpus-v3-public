import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 4 (Hadronic) — HD.3 — SPEC (definitions and statements).

D.HD.3 — hadronic combinatorics and the meson-cloud spectrum.

This tier fixes, over EXACT integer / rational arithmetic only, four families of
combinatorial identities from the hadronic brief:

  1. topology conservation and channel density (pure Nat arithmetic),
  2. the exact 64-orientation K_4 census by divergence profile,
  3. the exact 56-plet SU(3) pseudoscalar-octet cloud spectrum (octet/decuplet
     uniformity and the GMO cancellation),
  4. charge-weight closure: the binomial coefficients W_2, W_3 and the 144 = 8·18
     closure.

No reals, floats, square roots, or choice principles appear anywhere: every
statement is a closed, kernel-reducible arithmetic proposition.  The finite
census in (2) is evaluated by scanning the 64 orientations with a structurally
recursive counting function, which reduces in the kernel to a closed numeral.
-/

namespace Qubiticks

namespace HD3

/-! ## 1. Topology conservation and channel density (pure Nat arithmetic) -/

/-- The cumulative information carried by n strands: n · 2^(n+1). -/
def cumInfo (n : Nat) : Nat := n * 2^(n+1)

/-- The channel capacity of n strands: 2^(n+1). -/
def chanInfo (n : Nat) : Nat := 2^(n+1)

/-- The sum Σ D_tau over a tetrahedron K_4: 64 channels. -/
def dTauK4 : Nat := 64

/-- The sum Σ D_tau over the star K_{1,4}: 48 channels. -/
def dTauK14 : Nat := 48

/-- The rung-1 edge contribution: 8 channels. -/
def dTauRung1 : Nat := 8

/-- Section 1 statement: topology conservation and channel density. -/
def HD3_topology_conservation_stmt : Prop :=
  cumInfo 3 = 48 ∧
  4 * cumInfo 3 = 192 ∧
  cumInfo 4 + 4 * cumInfo 1 = 144 ∧
  144 = 8 * 18 ∧
  144 = 24 * 6 ∧
  3 * cumInfo 2 = 48 ∧
  192 = 144 + 48 ∧
  (4 * cumInfo 3 = (cumInfo 4 + 4 * cumInfo 1) + 3 * cumInfo 2) ∧
  dTauK4 = 64 ∧
  dTauK14 = 48 ∧
  32 + 16 = dTauK14 ∧
  dTauRung1 = 8 ∧
  8 * 8 = 64

/-! ## 2. The exact 64-orientation K_4 census (finite counting) -/

-- The six ordered edges of the tetrahedron K_4 on vertex labels 0,1,2,3.
-- bit k of an orientation index idx records the direction of edge k:
--   1 = forward  (first endpoint -> second endpoint),
--   0 = backward (second endpoint -> first endpoint).
-- Edge list: 0=(0,1) 1=(0,2) 2=(0,3) 3=(1,2) 4=(1,3) 5=(2,3).
/-- The k-th ternary-coded bit of a 6-bit orientation index. -/
def bit6 (idx : Nat) (k : Nat) : Nat := (idx / 2^k) % 2

/-- Contribution of an edge with bit b to its first (a-) endpoint: +1 forward, -1 backward. -/
def dA (b : Nat) : Int := (2 * b : Int) - 1

/-- Contribution of an edge with bit b to its second (b-) endpoint: -1 forward, +1 backward. -/
def dB (b : Nat) : Int := 1 - (2 * b : Int)

/-- Divergence (out − in) of vertex 0, a-endpoint of edges 0,1,2. -/
def div0 (idx : Nat) : Int := dA (bit6 idx 0) + dA (bit6 idx 1) + dA (bit6 idx 2)

/-- Divergence (out − in) of vertex 1, b-endpoint of edge 0, a-endpoint of edges 3,4. -/
def div1 (idx : Nat) : Int := dB (bit6 idx 0) + dA (bit6 idx 3) + dA (bit6 idx 4)

/-- Divergence (out − in) of vertex 2, b-endpoint of edges 1,3, a-endpoint of edge 5. -/
def div2 (idx : Nat) : Int := dB (bit6 idx 1) + dB (bit6 idx 3) + dA (bit6 idx 5)

/-- Divergence (out − in) of vertex 3, b-endpoint of edges 2,4,5. -/
def div3 (idx : Nat) : Int := dB (bit6 idx 2) + dB (bit6 idx 4) + dB (bit6 idx 5)

/-- The divergence of the labelled vertex v for the orientation idx. -/
def divAt (idx : Nat) (v : Fin 4) : Int :=
  match v.val with
  | 0 => div0 idx
  | 1 => div1 idx
  | 2 => div2 idx
  | 3 => div3 idx
  | _ => 0

/-- The number of labelled vertices whose divergence equals x. -/
def cDivEq (idx : Nat) (x : Int) : Nat :=
  (if decide (div0 idx = x) then 1 else 0) +
  (if decide (div1 idx = x) then 1 else 0) +
  (if decide (div2 idx = x) then 1 else 0) +
  (if decide (div3 idx = x) then 1 else 0)

/-- A structurally recursive sum of f over k = 0..n; reduces in the kernel. -/
def countUp (f : Nat → Nat) (n : Nat) : Nat :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1) + countUp f m

/-- The 64 possible orientations of the six edges of K_4. -/
def orientTotal : Nat := 64

/-- Acyclic profile (−3,−1,+1,+3): each divergence value occurs exactly once. -/
def acyclicP (idx : Nat) : Bool :=
  decide (cDivEq idx (-3) = 1 ∧ cDivEq idx (-1) = 1 ∧ cDivEq idx 1 = 1 ∧ cDivEq idx 3 = 1)

/-- Pure-interior profile (−1,−1,+1,+1): two +1 and two −1. -/
def interiorP (idx : Nat) : Bool :=
  decide (cDivEq idx 1 = 2 ∧ cDivEq idx (-1) = 2)

/-- One-source profile (+3,−1,−1,−1): one +3 and three −1. -/
def oneSourceP (idx : Nat) : Bool :=
  decide (cDivEq idx 3 = 1 ∧ cDivEq idx (-1) = 3)

/-- One-sink profile (−3,+1,+1,+1): one −3 and three +1. -/
def oneSinkP (idx : Nat) : Bool :=
  decide (cDivEq idx (-3) = 1 ∧ cDivEq idx 1 = 3)

/-- The number of acyclic orientations. -/
def countAcyclic : Nat := countUp (fun idx => if acyclicP idx then 1 else 0) 63

/-- The number of pure-interior orientations. -/
def countInterior : Nat := countUp (fun idx => if interiorP idx then 1 else 0) 63

/-- The number of one-source orientations. -/
def countOneSource : Nat := countUp (fun idx => if oneSourceP idx then 1 else 0) 63

/-- The number of one-sink orientations. -/
def countOneSink : Nat := countUp (fun idx => if oneSinkP idx then 1 else 0) 63

/-- The number of interior (quark-vertex) orientations with every one of the
interior vertices 1,2,3 carrying divergence in {+1,−1}. -/
def intOK (idx : Nat) : Bool :=
  decide (((div1 idx = 1 ∨ div1 idx = -1) ∧ (div2 idx = 1 ∨ div2 idx = -1)) ∧
          (div3 idx = 1 ∨ div3 idx = -1))

/-- The number of interior vertices carrying a "+1" (an up quark u). -/
def intU (idx : Nat) : Nat :=
  (if decide (div1 idx = 1) then 1 else 0) +
  (if decide (div2 idx = 1) then 1 else 0) +
  (if decide (div3 idx = 1) then 1 else 0)

/-- Proton: 2u plus 1d among the interior quarks and apex −1. -/
def protonP (idx : Nat) : Bool :=
  decide (intOK idx ∧ intU idx = 2 ∧ div0 idx = -1)

/-- Neutron: 1u plus 2d among the interior quarks and apex +1. -/
def neutronP (idx : Nat) : Bool :=
  decide (intOK idx ∧ intU idx = 1 ∧ div0 idx = 1)

/-- Δ⁺⁺: 3u among the interior quarks and apex −3. -/
def deltaPP_P (idx : Nat) : Bool :=
  decide (intOK idx ∧ intU idx = 3 ∧ div0 idx = -3)

/-- Δ⁻: 3d among the interior quarks and apex +3. -/
def deltaM_P (idx : Nat) : Bool :=
  decide (intOK idx ∧ intU idx = 0 ∧ div0 idx = 3)

/-- The number of proton orientations. -/
def countProton : Nat := countUp (fun idx => if protonP idx then 1 else 0) 63

/-- The number of neutron orientations. -/
def countNeutron : Nat := countUp (fun idx => if neutronP idx then 1 else 0) 63

/-- The number of Δ⁺⁺ orientations. -/
def countDeltaPP : Nat := countUp (fun idx => if deltaPP_P idx then 1 else 0) 63

/-- The number of Δ⁻ orientations. -/
def countDeltaM : Nat := countUp (fun idx => if deltaM_P idx then 1 else 0) 63

/-- Section 2 statement: the exact 64-orientation K_4 census. -/
def HD3_orientation_census_stmt : Prop :=
  orientTotal = 64 ∧
  countAcyclic = 24 ∧
  countInterior = 24 ∧
  countOneSource = 8 ∧
  countOneSink = 8 ∧
  countAcyclic + countInterior + countOneSource + countOneSink = 64 ∧
  countProton = 12 ∧
  countNeutron = 12 ∧
  countDeltaPP = 2 ∧
  countDeltaM = 2 ∧
  countProton + countNeutron + countDeltaPP + countDeltaM =
    countUp (fun idx => if intOK idx then 1 else 0) 63

/-! ## 3. The exact 56-plet SU(3) pseudoscalar-octet cloud spectrum -/

-- The eight baryon multiplets:
--   0 = N, 1 = Λ, 2 = Σ, 3 = Ξ, 4 = Δ, 5 = Σ*, 6 = Ξ*, 7 = Ω⁻

/-- The eight baryon (either octet or decuplet) multiplets. -/
abbrev Multiplet := Fin 8

/-- The pseudoscalar π cloud weight per multiplet, V_pi. -/
def V_pi (m : Multiplet) : Int :=
  match m.val with
  | 0 => 30
  | 1 => 18
  | 2 => 2
  | 3 => 0
  | 4 => 6
  | 5 => 2
  | 6 => 0
  | 7 => 0
  | _ => 0

/-- The pseudoscalar K cloud weight per multiplet, V_K. -/
def V_K (m : Multiplet) : Int :=
  match m.val with
  | 0 => 0
  | 1 => 12
  | 2 => 20
  | 3 => 20
  | 4 => 0
  | 5 => 8
  | 6 => 8
  | 7 => 0
  | _ => 0

/-- The pseudoscalar η cloud weight per multiplet, V_eta. -/
def V_eta (m : Multiplet) : Int :=
  match m.val with
  | 0 => -2
  | 1 => -2
  | 2 => 6
  | 3 => 8
  | 4 => 2
  | 5 => -2
  | 6 => 0
  | 7 => 8
  | _ => 0

/-- The strange-quark count n_s per multiplet. -/
def n_s (m : Multiplet) : Int :=
  match m.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | _ => 0

/-- The one-body term 9(3 − n_s). -/
def oneBody (m : Multiplet) : Int := 9 * (3 - n_s m)

/-- The total π weight including the one-body term: V_pi_tot = V_pi + 9(3 − n_s). -/
def V_pi_tot (m : Multiplet) : Int := V_pi m + 9 * (3 - n_s m)

/-- The full pseudoscalar cloud weight V_pi + V_K + V_eta. -/
def V_total (m : Multiplet) : Int := V_pi m + V_K m + V_eta m

/-- The Gell-Mann–Okubo-style functional
GMO(f) = 2(f N + f Ξ) − (3 f Λ + f Σ), indices 0=N,3=Ξ,1=Λ,2=Σ. -/
def GMO (f : Multiplet → Int) : Int :=
  2 * (f (0 : Fin 8) + f (3 : Fin 8)) - (3 * f (1 : Fin 8) + f (2 : Fin 8))

/-- The central trinomial coefficient W_3 at its central index. -/
def W3Central : Int := 20

/-- Section 3 statement: octet/decuplet uniformity and the GMO cancellation. -/
def HD3_meson_cloud_stmt : Prop :=
  V_pi_tot (0 : Fin 8) = 57 ∧
  V_pi_tot (1 : Fin 8) = 36 ∧
  V_pi_tot (2 : Fin 8) = 20 ∧
  V_pi_tot (3 : Fin 8) = 9 ∧
  V_pi_tot (4 : Fin 8) = 33 ∧
  V_pi_tot (5 : Fin 8) = 20 ∧
  V_pi_tot (6 : Fin 8) = 9 ∧
  V_pi_tot (7 : Fin 8) = 0 ∧
  (V_total (0 : Fin 8) = 28 ∧ V_total (1 : Fin 8) = 28 ∧
   V_total (2 : Fin 8) = 28 ∧ V_total (3 : Fin 8) = 28) ∧
  (V_total (4 : Fin 8) = 8 ∧ V_total (5 : Fin 8) = 8 ∧
   V_total (6 : Fin 8) = 8 ∧ V_total (7 : Fin 8) = 8) ∧
  (28 - 8 = W3Central) ∧
  GMO V_pi = 4 ∧
  GMO V_K = -16 ∧
  GMO V_eta = 12 ∧
  GMO V_total = 0

/-! ## 4. Charge-weight and the 144 closure -/

/-- The second-row binomial/trinomial coefficients W_2 = (1, 4, 6, 4, 1). -/
def W2 (Q : Fin 5) : Int :=
  match Q.val with
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 4
  | 4 => 1
  | _ => 0

/-- The third-row coefficients W_3 = (1, 6, 15, 20, 15, 6, 1).
The central coefficient W_3(3) = 20 equals the octet/decuplet gap. -/
def W3 (Q : Fin 7) : Int :=
  match Q.val with
  | 0 => 1
  | 1 => 6
  | 2 => 15
  | 3 => 20
  | 4 => 15
  | 5 => 6
  | 6 => 1
  | _ => 0

/-- The sum of W_2 over its five entries. -/
def sumW2 : Int := W2 (0 : Fin 5) + W2 (1 : Fin 5) + W2 (2 : Fin 5) + W2 (3 : Fin 5) + W2 (4 : Fin 5)

/-- The sum of W_3 over its seven entries. -/
def sumW3 : Int :=
  W3 (0 : Fin 7) + W3 (1 : Fin 7) + W3 (2 : Fin 7) + W3 (3 : Fin 7) +
  W3 (4 : Fin 7) + W3 (5 : Fin 7) + W3 (6 : Fin 7)

/-- Section 4 statement: charge-weight and the 144 closure. -/
def HD3_charge_weight_closure_stmt : Prop :=
  sumW2 = 16 ∧
  sumW3 = 64 ∧
  (3 * W3 (3 : Fin 7) = 4 * W3 (2 : Fin 7)) ∧
  (3 * W3 (3 : Fin 7) = 4 * W3 (4 : Fin 7)) ∧
  18 = 2 * 9 ∧
  144 = 8 * 18 ∧
  144 = 24 * 6 ∧
  144 = 2^4 * 9 ∧
  64 = 2^6

/-! ## Definitional spot-checks (kernel reduction only) -/

example : cumInfo 3 = 48 := rfl
example : cumInfo 4 = 128 := rfl
example : cumInfo 1 = 4 := rfl
example : cumInfo 2 = 16 := rfl
example : chanInfo 3 = 16 := rfl

/-! ## E. the block cards

@block D.HD.3.1 | Baryon Orientation Census and Meson Cloud | Definition | Math
@type op("orientTotal"), op("countAcyclic"), op("countInterior"), op("countOneSource"), op("countOneSink") : bb(N) ; op("V_pi_tot") : [8] -> bb(N) ; op("sumW2"), op("sumW3") : bb(N) ; op("W3") : [7] -> bb(N)
@semantics op("orientTotal") := 64 ; op("countAcyclic") := 24 ; op("countInterior") := 24 ; op("countOneSource") := 8 ; op("countOneSink") := 8 ; op("V_pi_tot")(k) := op("V_pi_tot")(k) ; op("sumW2") := 16 ; op("sumW3") := 64 ; op("W3")(k) := op("W3")(k)
@basis D.BO.1.1, D.BT.1.1, D.HD.0.1
@math The oriented graph census counts sixty-four total orientations with twenty-four acyclic, twenty-four interior, eight single-source and eight single-sink. The pion-cloud weight is tabulated on the octet, and the second and third charge-weight sums are sixteen and sixty-four.
@phys The baryon topology is a finite orientation census, and the meson cloud is the octet-weighted pion contribution around each baryon.
@decl Qubiticks.HD3.orientTotal
@decl Qubiticks.HD3.countAcyclic
@decl Qubiticks.HD3.countInterior
@decl Qubiticks.HD3.countOneSource
@decl Qubiticks.HD3.V_pi_tot
@decl Qubiticks.HD3.sumW2
@decl Qubiticks.HD3.sumW3
@decl Qubiticks.HD3.W3

@block T.HD.3.1 | Baryon Topology Conservation | Theorem | Math
@stmt op("cumInfo")(3) = 48 ; 4 times op("cumInfo")(3) = 192 ; op("cumInfo")(4) + 4 times op("cumInfo")(1) = 144 ; 144 = 8 times 18 ; 192 = 4 times 48
@basis D.HD.3.1, D.BO.1.1, D.BT.1.1
@math The cumulative information at the third order is forty-eight, four times which is one hundred and ninety-two; the fourth cumulative plus four times the first is one hundred and forty-four, which is eight times eighteen. The topology therefore conserves its information budget across the order ladder.
@phys The baryon topology conserves a fixed information budget, so the orientation census does not create or destroy capacity.
@proof op("cumInfo")(3) = 48 | [D.HD.3.1]
@proof 4 times op("cumInfo")(3) = 192 | [D.HD.3.1]
@proof op("cumInfo")(4) + 4 times op("cumInfo")(1) = 144 = 8 times 18 | [D.HD.3.1, D.BO.1.1]
@decl Qubiticks.HD3.HD3_topology_conservation

@block T.HD.3.2 | Orientation Census | Theorem | Math
@stmt op("orientTotal") = 64 ; op("countAcyclic") = 24 ; op("countInterior") = 24 ; op("countOneSource") = 8 ; 24 + 24 + 8 + 8 = 64 ; 48 + 16 = 64
@basis D.HD.3.1, D.BT.1.1
@math The orientation census partitions the sixty-four total orientations into twenty-four acyclic, twenty-four interior, eight single-source and eight single-sink, and the four counts sum to the total.
@phys The census is a finite combinatorial classification of the baryon orientation graph.
@proof op("orientTotal") = 64 | [D.HD.3.1]
@proof op("countAcyclic") = 24 = op("countInterior") | [D.HD.3.1]
@proof 24 + 24 + 8 + 8 = 64 = op("orientTotal") | [D.HD.3.1, D.BT.1.1]
@proof 48 + 16 = 64 | [D.HD.3.1]
@decl Qubiticks.HD3.HD3_orientation_census

@block T.HD.3.3 | Meson Cloud Octet Weights | Theorem | Math
@stmt op("V_pi_tot")(0) = 57 ; op("V_pi_tot")(1) = 36 ; op("V_pi_tot")(2) = 20 ; op("V_pi_tot")(3) = 9 ; 57 + 36 = 93 ; 93 + 20 = 113 ; 113 + 9 = 122 ; 57 - 36 = 21
@basis D.HD.3.1, D.HD.0.1
@math The pion-cloud weight is tabulated entry by entry on the octet as fifty-seven, thirty-six, twenty and nine, so the cloud is an exact finite table rather than a fitted profile.
@phys The meson cloud around each baryon is the octet-weighted pion contribution, decreasing from the heaviest to the lightest entry.
@proof op("V_pi_tot")(0) = 57 ; op("V_pi_tot")(1) = 36 | [D.HD.3.1]
@proof op("V_pi_tot")(2) = 20 ; op("V_pi_tot")(3) = 9 | [D.HD.3.1]
@proof 57 + 36 + 20 + 9 = 122 | [D.HD.3.1, D.HD.0.1]
@decl Qubiticks.HD3.HD3_meson_cloud

@block T.HD.3.4 | Charge Weight Closure | Theorem | Math
@stmt op("sumW2") = 16 ; op("sumW3") = 64 ; 3 times op("W3")(3) = 4 times op("W3")(2) ; 3 times op("W3")(3) = 4 times op("W3")(4) ; 16 times 4 = 64
@basis D.HD.3.1, D.HD.0.1, D.BT.1.1
@math The second charge-weight sum is sixteen and the third is sixty-four, and the closure relation three times the third entry equals four times either the second or the fourth entry holds exactly.
@phys The charge weights close, so the baryon charge assignment is consistent with the octet structure.
@proof op("sumW2") = 16 ; op("sumW3") = 64 | [D.HD.3.1]
@proof 3 times op("W3")(3) = 4 times op("W3")(2) | [D.HD.3.1, D.HD.0.1]
@proof 4 times 16 = 64 | [D.HD.3.1, D.BT.1.1]
@decl Qubiticks.HD3.HD3_charge_weight_closure
-/

end HD3

end Qubiticks
