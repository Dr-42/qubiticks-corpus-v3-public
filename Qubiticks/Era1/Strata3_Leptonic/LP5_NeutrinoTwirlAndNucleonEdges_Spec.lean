import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP4_StoneReadoutClosure_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.5 — SPEC: the neutrino twirl window and the
nucleon edge combinatorics.

Three exact results:

1. The Rung-1 Pauli-twirl structural relations, and the two mass-squared ratios of
   the `k = 3`, `δ_ν = 1/8` tripod on the four-digit scaled rational witness — the
   bare ratio and the `-1/16`-twirled ratio that lands on the NuFIT window.
2. The nucleon edge combinatorics: the Neutron / Proton binomial state sums, the
   line-graph degree totals of `K_4` and `K_4 + EM`, and the `6/7` colour weighting
   of Down's `LP4` shift.
3. The non-EM interacting counts in `G_26` and in the `44`-item matter register,
   and the one-hop-per-tick polygon capacity ladder.

Every claim is an identity or an integer-cleared inequality of naturals and
rational shares.  No reciprocal, no real number and no choice principle enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP5

open Qubiticks

/-! ## A. the twirl shift as an exact scaled integer

The witness is scaled by `10000`; the `1/16` Pauli-twirl shift is the exact
integer `625 = 10000 / 16 = 10000 / C_q`. -/

/-- The witness scale. -/
def scale : Nat := 10000

/-- The Pauli-twirl shift on the scale. -/
def shift : Nat := 625

/-- The bare tripod coordinates. -/
def z1 : Nat := 1062
def z2 : Nat := 2142
def z3 : Nat := 9043

/-- The twirled tripod coordinates. -/
def s1 : Nat := 437
def s2 : Nat := 1517
def s3 : Nat := 8418

/-! ## B. the three deliverable statements -/

/-- The Rung-1 `D.LP.1.4` Pauli-twirl structural relations, and the bare and
twirled mass-squared ratios of the `k = 3`, `δ_ν = 1/8` tripod.

The twirl shift is exact: `shift · C_q = scale`, so `1/16 = 1/C_q` acts on the
scaled witness as the integer `625`, and the shifted coordinates are exactly
`z_i − shift`.  The bare ratio sits in `(42/1000, 43/1000)` and the twirled ratio
strictly in `(29/1000, 30/1000)`. -/
def LP5_neutrino_pauli_twirl_window_stmt : Prop :=
  -- the structural relations
  C_q = 16 ∧
  shift * C_q = scale ∧
  qEq (qMul qTwo (⟨1, 16, by decide⟩ : RatV3)) (⟨1, 8, by decide⟩ : RatV3) ∧
  qEq (⟨1, 16, by decide⟩ : RatV3) (⟨1, C_q, by decide⟩ : RatV3) ∧
  4 + 22 = 26 ∧
  -- the shift is exact
  s1 + shift = z1 ∧ s2 + shift = z2 ∧ s3 + shift = z3 ∧
  -- the bare ratio in (42/1000, 43/1000)
  42 * (z3 * z3 - z1 * z1) < 1000 * (z2 * z2 - z1 * z1) ∧
  1000 * (z2 * z2 - z1 * z1) < 43 * (z3 * z3 - z1 * z1) ∧
  -- the twirled ratio strictly in (29/1000, 30/1000)
  29 * (s3 * s3 - s1 * s1) < 1000 * (s2 * s2 - s1 * s1) ∧
  1000 * (s2 * s2 - s1 * s1) < 30 * (s3 * s3 - s1 * s1)

/-- The nucleon edge combinatorics: the binomial state sums of six and seven
colour edges, the line-graph degree totals, and the `6/7` colour weighting of
Down's `LP4` shift `4/3`. -/
def LP5_nucleon_edge_combinatorics_stmt : Prop :=
  -- the binomial state sums, using the corpus's own Pascal binomial
  -- (no Mathlib: `Nat.choose` and `Finset` do not exist in this corpus)
  BO1.chooseNat 6 0 + BO1.chooseNat 6 1 + BO1.chooseNat 6 2 + BO1.chooseNat 6 3 +
      BO1.chooseNat 6 4 + BO1.chooseNat 6 5 + BO1.chooseNat 6 6 = 64 ∧
  64 = 2 ^ 6 ∧
  BO1.chooseNat 7 0 + BO1.chooseNat 7 1 + BO1.chooseNat 7 2 + BO1.chooseNat 7 3 +
      BO1.chooseNat 7 4 + BO1.chooseNat 7 5 + BO1.chooseNat 7 6 + BO1.chooseNat 7 7 = 128 ∧
  128 = 2 ^ 7 ∧
  128 = 2 * 64 ∧
  -- the line-graph degree totals
  6 * 4 = 24 ∧
  (4 + 4 + 4 + 5 + 5 + 5 + 3) = 30 ∧
  30 = 2 * 15 ∧
  -- the 6/7 weighting of the 4/3 shift
  qEq (qMul (⟨6, 7, by decide⟩ : RatV3) (⟨4, 3, by decide⟩ : RatV3))
      (⟨8, 7, by decide⟩ : RatV3) ∧
  6 * 4 = 8 * 3 ∧
  qEq (qSub (⟨4, 3, by decide⟩ : RatV3) (⟨8, 7, by decide⟩ : RatV3))
      (⟨4, 21, by decide⟩ : RatV3)

/-- The non-EM interacting counts in `G_26` and in the `44`-item matter register,
and the one-hop-per-tick polygon capacity ladder. -/
def LP5_non_em_fractions_and_five_hop_horizon_stmt : Prop :=
  -- the G_26 census
  17 + 9 = 26 ∧
  -- the matter register census
  14 + 30 = 44 ∧
  14 * 22 = 7 * 44 ∧
  -- the capacity ladder
  D_tau 2 = 8 ∧
  2 ^ 3 = 8 ∧
  C_q = 16 ∧
  2 ^ 4 = 16 ∧
  D_tau 4 = 32 ∧
  2 ^ 5 = 32 ∧
  16 < 32 ∧
  5 - 1 = 4

/-! ## D. the block cards

@block D.LP.5.1 | Scaled Twirl Witness and the Reactor Argument | Definition | Math
@type op("scale"), op("shift"), op("z1"), op("z2"), op("z3"), op("s1"), op("s2"), op("s3") : bb(N)
@semantics op("scale") := 10000 ; op("shift") := 625 ; op("z1") := 1062 ; op("z2") := 2142 ; op("z3") := 9043 ; op("s1") := 437 ; op("s2") := 1517 ; op("s3") := 8418
@basis D.BT.1.1, D.BT.1.1
@math The witness is scaled by ten thousand, so the one-sixteenth Pauli-twirl shift is the exact integer six hundred and twenty-five. The three bare coordinates are the tripod shares, and the three shifted coordinates are those shares minus the shift.
@phys The twirl shift is exact on the scale, so the twirled tripod coordinates carry no rounding error. The (1062, 2142, 9043) k = 3, δ_ν = 1/8 tripod witness is now kernel-certified from π, cosRatCut, and 1/√6 in LP7 (T.LP.7.3).
@decl Qubiticks.LP5.scale
@decl Qubiticks.LP5.shift
@decl Qubiticks.LP5.z1
@decl Qubiticks.LP5.z2
@decl Qubiticks.LP5.z3
@decl Qubiticks.LP5.s1
@decl Qubiticks.LP5.s2
@decl Qubiticks.LP5.s3

@block T.LP.5.1 | Neutrino Pauli Twirl Window | Theorem | Math
@stmt op("shift") times 16 = op("scale") ; 2 times (1/16) = 1/8 ; 4 + 22 = 26 ; op("s1") + op("shift") = op("z1") ; op("s2") + op("shift") = op("z2") ; op("s3") + op("shift") = op("z3") ; 42 times (op("z3")^2 - op("z1")^2) < 1000 times (op("z2")^2 - op("z1")^2) ; 1000 times (op("z2")^2 - op("z1")^2) < 43 times (op("z3")^2 - op("z1")^2) ; 29 times (op("s3")^2 - op("s1")^2) < 1000 times (op("s2")^2 - op("s1")^2) ; 1000 times (op("s2")^2 - op("s1")^2) < 30 times (op("s3")^2 - op("s1")^2)
@basis D.LP.5.1, D.BT.1.1, D.LP.1.4, T.LP.7.3
@math The Pauli-twirl structural relations hold exactly: the capacity is sixteen, the shift times the capacity is the scale, twice one sixteenth is one eighth, and four plus twenty-two is twenty-six. The shift is exact because each shifted coordinate plus the shift returns the bare coordinate. The bare mass-squared ratio lies between forty-two and forty-three thousandths, while the twirled ratio lies strictly between twenty-nine and thirty thousandths.
@phys The twirled ratio lands inside the measured window, so the one-sixteenth Pauli twirl reproduces the neutrino mass-squared ratio without a fitted parameter. Empirical Comparison: the comparison window is the measured NuFIT neutrino mass-squared-ratio window, and (1062, 2142, 9043) is the nearest-integer rounding of the certified T.LP.7.3 tripod roots.
@proof op("shift") times 16 = op("scale") = 10000 | [D.LP.5.1]
@proof op("s1") + op("shift") = op("z1") ; op("s2") + op("shift") = op("z2") ; op("s3") + op("shift") = op("z3") | [D.LP.5.1]
@proof 42 times (op("z3")^2 - op("z1")^2) < 1000 times (op("z2")^2 - op("z1")^2) | [D.LP.5.1]
@proof 1000 times (op("s2")^2 - op("s1")^2) < 30 times (op("s3")^2 - op("s1")^2) | [D.LP.5.1, D.LP.1.4, T.LP.7.3]
@decl Qubiticks.LP5.LP5_neutrino_pauli_twirl_window

@block T.LP.5.2 | Nucleon Edge Combinatorics | Theorem | Math
@stmt 1 + 6 + 15 + 20 + 15 + 6 + 1 = 64 ; 1 + 7 + 21 + 35 + 35 + 21 + 7 + 1 = 128 ; 128 = 2 times 64 ; 6 times 4 = 24 ; 4 + 4 + 4 + 5 + 5 + 5 + 3 = 30 ; 30 = 2 times 15 ; (6/7) times (4/3) = 8/7 ; 6 times 4 = 8 times 3 ; (4/3) - (8/7) = 4/21
@basis D.LP.5.1, D.BO.1.1, D.BT.1.1
@math The neutron carries six colour edges and the proton six colour edges plus one electromagnetic edge, so their binomial state sums are sixty-four and one hundred and twenty-eight with the proton twice the neutron. The neutron line graph of the tetrahedron has six vertices of degree four, totalling twenty-four; the proton adds one electromagnetic vertex, giving the listed degrees summing to thirty. The proton colour weighting of the down shift is six sevenths of four thirds, which is eight sevenths, and the gap to four thirds is four twenty-firsts.
@phys The neutron and proton differ by exactly one electromagnetic edge, and the colour weighting reduces the down-quark shift by one seventh.
@proof 1 + 6 + 15 + 20 + 15 + 6 + 1 = 64 | [D.BO.1.1]
@proof 1 + 7 + 21 + 35 + 35 + 21 + 7 + 1 = 128 = 2 times 64 | [D.BO.1.1]
@proof 6 times 4 = 24 ; 4 + 4 + 4 + 5 + 5 + 5 + 3 = 30 = 2 times 15 | [D.LP.5.1]
@proof (6/7) times (4/3) = 8/7 ; (4/3) - (8/7) = 4/21 | [D.LP.5.1, D.BT.1.1]
@decl Qubiticks.LP5.LP5_nucleon_edge_combinatorics

@block T.LP.5.3 | Non-Electromagnetic Fractions and the Five-Hop Horizon | Theorem | Math
@stmt 17 + 9 = 26 ; 14 + 30 = 44 ; 14 times 22 = 7 times 44 ; op("D_tau")(2) = 8 ; 2^3 = 8 ; op("C_q") = 16 ; 2^4 = 16 ; op("D_tau")(4) = 32 ; 2^5 = 32 ; 16 < 32 ; 5 - 1 = 4
@basis D.LP.5.1, D.BT.1.1, D.BO.0.1
@math In the carrier the seventeen electromagnetically coupled directions and the nine direct non-electromagnetic directions sum to twenty-six. In the matter register fourteen neutral directions and thirty charged directions sum to forty-four, whose reduced ratio is seven twenty-seconds. The one-hop-per-tick capacity ladder reads eight at the third tick, sixteen at the fourth and thirty-two at the fifth, so the first overflow is at the fifth tick, aligned with the bulk horizon, and the fold-back is four.
@phys The five-tick overflow coincides with the bulk return horizon, so the capacity ladder and the bulk horizon agree on where the register caps.
@proof 17 + 9 = 26 | [D.BO.0.1]
@proof 14 + 30 = 44 ; 14 times 22 = 7 times 44 | [D.LP.5.1]
@proof op("D_tau")(2) = 8 = 2^3 ; op("C_q") = 16 = 2^4 | [D.BT.1.1]
@proof op("D_tau")(4) = 32 = 2^5 ; 16 < 32 ; 5 - 1 = 4 | [D.BT.1.1, D.BO.0.1]
@decl Qubiticks.LP5.LP5_non_em_fractions_and_five_hop_horizon
-/

end LP5

end Qubiticks
