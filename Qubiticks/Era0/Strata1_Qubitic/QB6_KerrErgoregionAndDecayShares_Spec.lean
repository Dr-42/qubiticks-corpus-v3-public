import Qubiticks.Era0.Strata1_Qubitic.QB3_CartanClosureAndVacuumDrop_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.6 — SPEC: the Kerr ergoregion–Bloch bridge, the
Born-helix triangle and the exact W/Z decay shares.

Everything is exact rational arithmetic stated division-free as cleared integer
or rational identities; nothing here is measured and no logarithm is taken.

  * **Kerr horizon landmarks.**  For a spin pair `(chi, s)` with `chi^2 + s^2 =
    1`, the horizon radii `r_+/r_g = 1 + s`, `r_- / r_g = 1 - s` satisfy
    `r_+ + r_- = 2 r_g` and `r_+ r_- = chi^2 r_g^2`; the horizon phase
    `eps_q(r_+) = 1/(2(1+s))` is cleared as `2 (1 + s) eps = 1`; the lapse is
    cancelled exactly by `|N|^2 = (1-s)/(1+s)` (`Omega^2 + |N|^2 = 0`); and the
    horizon angular velocity satisfies
    `Omega_H r_g ((r_+/r_g)^2 + chi^2) = chi`.  Across the six exact Pythagorean
    landmarks the horizon phase is strictly increasing in `[1/4, 1/2]`, from
    Schwarzschild `1/4` to extremal Kerr `1/2`.

  * **Born helix.**  At the Born minimum `(p^2/m^2, E^2/m^2) = (3/4, 7/4)` the
    beta square is `3/7`, the lapse square `4/7` and the squeezing share
    `3/28`; the helical axial charge square is `(5/3)^2 (4/7) = 100/63` and the
    Gamow–Teller plus Fermi weight is `1 + 3 (100/63) = 121/21 = 11^2/21`.
    The `2T` real-floor conservation is `4 = 3 (4/3)` and `|2T| 2 pi = 48 pi`.

  * **Buchdahl kinematics** at `c = 8/9`, `eps_q = 2/9`: `Omega^2 = 1/9`,
    `gamma_H = 3`, `beta_perp^2 = 8/9`, `1 - Omega = 2/3`, `gamma_H - 1 = 2`.

  * **W± and Z^0 decay shares** — the `W±` width law `9 16^4 / (12 28^4) =
    192/2401`, the per-channel share `16^6 / (12 28^4) = 16384/7203`, and the
    `Z^0` weights at `s^2 = 1/4` (`24D`) and `s^2 = 3/13` (`26D`) with their
    normalized shares, the `3 nu / 1 ell` ratio and `R_Z^(0)`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Qubiticks

namespace QB6

open Qubiticks

/-! ## A. the Kerr horizon landmark relation -/

/-- The cleared Kerr horizon landmark relation for the spin pair `(chi, s)` with
the horizon phase `eps`, the lapse magnitude `|N|^2` and the horizon angular
velocity `om = Omega_H r_g`. -/
def kerrRel (chi s eps nm2 om : RatV3) : Prop :=
  qEq (qAdd (qMul chi chi) (qMul s s)) qOne ∧
  qEq (qAdd (qAdd qOne s) (qSub qOne s)) qTwo ∧
  qEq (qMul (qAdd qOne s) (qSub qOne s)) (qMul chi chi) ∧
  qEq (qMul (qMul qTwo (qAdd qOne s)) eps) qOne ∧
  qEq (qMul (qAdd qOne s) nm2) (qSub qOne s) ∧
  qEq (qAdd (qSub qOne (qMul qFour eps)) nm2) qZero ∧
  qEq (qMul om (qAdd (qMul (qAdd qOne s) (qAdd qOne s)) (qMul chi chi))) chi

/-- The six exact Pythagorean Kerr landmarks: Schwarzschild `(0, 1)`, the three
intermediate pairs `(3/5, 4/5)`, `(4/5, 3/5)`, `(12/13, 5/13)`, `(24/25, 7/25)`
and extremal Kerr `(1, 0)`; their horizon phases `1/4, 5/18, 5/16, 13/36,
25/64, 1/2` are strictly increasing across the whole Bloch hemisphere
`[1/4, 1/2]`. -/
def QB6_kerr_ergoregion_bloch_bridge_stmt : Prop :=
  kerrRel qZero qOne (⟨1, 4, by decide⟩ : RatV3) qZero qZero ∧
  kerrRel (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)
          (⟨5, 18, by decide⟩ : RatV3) (⟨1, 9, by decide⟩ : RatV3)
          (⟨1, 6, by decide⟩ : RatV3) ∧
  kerrRel (⟨4, 5, by decide⟩ : RatV3) (⟨3, 5, by decide⟩ : RatV3)
          (⟨5, 16, by decide⟩ : RatV3) (⟨1, 4, by decide⟩ : RatV3)
          (⟨1, 4, by decide⟩ : RatV3) ∧
  kerrRel (⟨12, 13, by decide⟩ : RatV3) (⟨5, 13, by decide⟩ : RatV3)
          (⟨13, 36, by decide⟩ : RatV3) (⟨4, 9, by decide⟩ : RatV3)
          (⟨1, 3, by decide⟩ : RatV3) ∧
  kerrRel (⟨24, 25, by decide⟩ : RatV3) (⟨7, 25, by decide⟩ : RatV3)
          (⟨25, 64, by decide⟩ : RatV3) (⟨9, 16, by decide⟩ : RatV3)
          (⟨3, 8, by decide⟩ : RatV3) ∧
  kerrRel qOne qZero (⟨1, 2, by decide⟩ : RatV3) qOne
          (⟨1, 2, by decide⟩ : RatV3) ∧
  qLt (⟨1, 4, by decide⟩ : RatV3) (⟨5, 18, by decide⟩ : RatV3) ∧
  qLt (⟨5, 18, by decide⟩ : RatV3) (⟨5, 16, by decide⟩ : RatV3) ∧
  qLt (⟨5, 16, by decide⟩ : RatV3) (⟨13, 36, by decide⟩ : RatV3) ∧
  qLt (⟨13, 36, by decide⟩ : RatV3) (⟨25, 64, by decide⟩ : RatV3) ∧
  qLt (⟨25, 64, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)

/-! ## B. the Born-helix triangle and the Buchdahl kinematics -/

/-- The Born minimum `p^2/m^2 = 3/4`. -/
def pBornSq : RatV3 := ⟨3, 4, by decide⟩

/-- The Born minimum `E^2/m^2 = 7/4`. -/
def eBornSq : RatV3 := ⟨7, 4, by decide⟩

/-- The Born beta square `beta^2 = p^2/E^2 = 3/7`. -/
def betaBornSq : RatV3 := ⟨3, 7, by decide⟩

/-- The Born lapse square `Omega^2 = 1 - beta^2 = 4/7`. -/
def omegaBornSq : RatV3 := ⟨4, 7, by decide⟩

/-- The Born squeezing share `eps = (1 - Omega^2)/4 = 3/28`. -/
def epsBorn : RatV3 := ⟨3, 28, by decide⟩

/-- The helical axial charge square `(g_A^helix)^2 = (5/3)^2 (4/7) = 100/63`. -/
def gABornSq : RatV3 := ⟨100, 63, by decide⟩

/-- The Gamow–Teller plus Fermi weight `1 + 3 (g_A^helix)^2 = 121/21`. -/
def gtWeight : RatV3 := ⟨121, 21, by decide⟩

/-- The Buchdahl Lorentz factor `gamma_H = 3`. -/
def gammaH : RatV3 := ⟨3, 1, by decide⟩

/-- The Buchdahl inverse Lorentz factor `Omega = 1/3`. -/
def omegaH : RatV3 := ⟨1, 3, by decide⟩

/-- The Buchdahl transverse beta square `beta_perp^2 = 8/9`. -/
def betaPerpSq : RatV3 := ⟨8, 9, by decide⟩

/-- The Buchdahl quark share `eps_q(8/9) = 2/9`. -/
def epsBuchdahl : RatV3 := ⟨2, 9, by decide⟩

/-- The Buchdahl lapse square `Omega^2(8/9) = 1/9`. -/
def omegaSqBuchdahl : RatV3 := ⟨1, 9, by decide⟩

/-- The `2T` real-floor conservation, the Born-helix triangle and the Buchdahl
kinematics. -/
def QB6_2t_real_floor_entropy_and_born_helix_stmt : Prop :=
  (3 * 4 = 4 * 3) ∧
  (24 * 2 = 48) ∧
  qEq (qSub eBornSq pBornSq) qOne ∧
  qEq (qMul betaBornSq eBornSq) pBornSq ∧
  qEq (qMul qFour epsBorn) betaBornSq ∧
  qEq (qAdd omegaBornSq betaBornSq) qOne ∧
  qEq (qMul (qMul (⟨5, 3, by decide⟩ : RatV3) (⟨5, 3, by decide⟩ : RatV3))
           omegaBornSq) gABornSq ∧
  qEq (qAdd qOne (qMul qThree gABornSq)) gtWeight ∧
  (21 + 100 = 121) ∧
  (121 = 11 * 11) ∧
  qEq (qMul (⟨8, 9, by decide⟩ : RatV3) qQuarter) epsBuchdahl ∧
  qEq (qSub qOne (⟨8, 9, by decide⟩ : RatV3)) omegaSqBuchdahl ∧
  qEq (qMul gammaH omegaH) qOne ∧
  qEq (qMul omegaH omegaH) omegaSqBuchdahl ∧
  qEq betaPerpSq (qSub qOne omegaSqBuchdahl) ∧
  qEq (qSub qOne omegaH) (⟨2, 3, by decide⟩ : RatV3) ∧
  qEq (qSub gammaH qOne) qTwo

/-! ## C. the exact W/Z decay shares -/

/-- The neutrino weight `w_nu = 3/2` (the same at both `sin^2` anchors). -/
def wNu : RatV3 := ⟨3, 2, by decide⟩

/-- The charged-lepton weight at `s^2 = 1/4` (`24D`). -/
def wLept24 : RatV3 := ⟨3, 4, by decide⟩

/-- The up-quark weight at `s^2 = 1/4`. -/
def wUp24 : RatV3 := ⟨5, 3, by decide⟩

/-- The down-quark weight at `s^2 = 1/4`. -/
def wDown24 : RatV3 := ⟨13, 4, by decide⟩

/-- The hadronic weight `w_u + w_d` at `s^2 = 1/4`. -/
def wHad24 : RatV3 := ⟨59, 12, by decide⟩

/-- The total weight at `s^2 = 1/4`. -/
def wTot24 : RatV3 := ⟨43, 6, by decide⟩

/-- The charged-lepton weight at `s^2 = 3/13` (`26D`). -/
def wLept26 : RatV3 := ⟨255, 338, by decide⟩

/-- The up-quark weight at `s^2 = 3/13`. -/
def wUp26 : RatV3 := ⟨291, 169, by decide⟩

/-- The down-quark weight at `s^2 = 3/13`. -/
def wDown26 : RatV3 := ⟨1125, 338, by decide⟩

/-- The hadronic weight `w_u + w_d` at `s^2 = 3/13`. -/
def wHad26 : RatV3 := ⟨1707, 338, by decide⟩

/-- The total weight at `s^2 = 3/13`. -/
def wTot26 : RatV3 := ⟨2469, 338, by decide⟩

/-- The exact W/Z decay shares: the W width law and per-channel share, cleared
of division; and the Z0 weights at both `sin^2` anchors with their hadronic
sums, totals, normalized shares, `3 nu / 1 ell` ratio and `R_Z^(0)`. -/
def QB6_wz_exact_rational_decay_shares_stmt : Prop :=
  (9 * 16 ^ 4 * 2401 = 192 * 12 * 28 ^ 4) ∧
  (192 = 4 * 48) ∧
  (2401 = 7 ^ 4) ∧
  (16 ^ 6 * 7203 = 16384 * 12 * 28 ^ 4) ∧
  (16 ^ 6 = 16777216) ∧
  (7203 = 3 * 2401) ∧
  qEq (qAdd wUp24 wDown24) wHad24 ∧
  qEq (qAdd (qAdd wNu wLept24) wHad24) wTot24 ∧
  qEq (qAdd (qAdd (⟨9, 43, by decide⟩ : RatV3) (⟨9, 86, by decide⟩ : RatV3))
            (⟨59, 86, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul qThree wNu) (qMul (⟨6, 1, by decide⟩ : RatV3) wLept24) ∧
  qEq (qMul qThree wHad24) (qMul wLept24 (⟨59, 3, by decide⟩ : RatV3)) ∧
  qEq (qAdd wUp26 wDown26) wHad26 ∧
  qEq (qAdd (qAdd wNu wLept26) wHad26) wTot26 ∧
  qEq (qAdd (qAdd (⟨169, 823, by decide⟩ : RatV3) (⟨85, 823, by decide⟩ : RatV3))
            (⟨569, 823, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul qThree wNu) (qMul (⟨507, 85, by decide⟩ : RatV3) wLept26) ∧
  qEq (qMul qThree wHad26) (qMul wLept26 (⟨1707, 85, by decide⟩ : RatV3))

/-! ## D. the block cards

@block D.QB.6.1 | Kerr Horizon Landmarks, Born Helix and Decay Shares | Definition | Math
@type op("kerrRel") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(B) ; op("pBornSq"), op("eBornSq"), op("betaBornSq"), op("omegaBornSq"), op("epsBorn"), op("gABornSq"), op("gtWeight"), op("gammaH"), op("omegaH"), op("betaPerpSq"), op("epsBuchdahl"), op("omegaSqBuchdahl") : bb(Q)[i] ; op("wNu"), op("wLept24"), op("wUp24"), op("wDown24"), op("wHad24"), op("wTot24"), op("wLept26"), op("wUp26"), op("wDown26"), op("wHad26"), op("wTot26") : bb(Q)[i]
@semantics op("kerrRel")(chi, s, eps, n, w) := (chi^2 + s^2 = 1) and ((1 + s) + (1 - s) = 2) and ((1 + s)(1 - s) = chi^2) and 2 (1 + s) eps = 1 and (1 + s) n = 1 - s and (1 - 4 eps) + n = 0 and w ((1 + s)^2 + chi^2) = chi ; op("pBornSq") := 3/4 ; op("eBornSq") := 7/4 ; op("betaBornSq") := 3/7 ; op("omegaBornSq") := 4/7 ; op("epsBorn") := 3/28 ; op("gABornSq") := 100/63 ; op("gtWeight") := 121/21 ; op("gammaH") := 3 ; op("omegaH") := 1/3 ; op("betaPerpSq") := 8/9 ; op("epsBuchdahl") := 2/9 ; op("omegaSqBuchdahl") := 1/9 ; op("wNu") := 3/2 ; op("wLept24") := 3/4 ; op("wUp24") := 5/3 ; op("wDown24") := 13/4 ; op("wHad24") := 59/12 ; op("wTot24") := 43/6 ; op("wLept26") := 255/338 ; op("wUp26") := 291/169 ; op("wDown26") := 1125/338 ; op("wHad26") := 1707/338 ; op("wTot26") := 2469/338
@basis D.QB.3.1, D.QB.2.1, D.BT.1.1
@math The Kerr horizon relation is stated cleared of division: the spin pair is Pythagorean, the two horizon radii add to two and multiply to the squared spin, the horizon phase is one over twice one plus the spin, the lapse magnitude is one minus the spin over one plus the spin, the lapse cancels the horizon phase exactly, and the horizon angular velocity times the sum of the squared plus radius and the squared spin is the spin. The Born helix carries the three-shares seven triangle with squared beta three sevenths and squeezing three twenty eighths, and the axial weight is one plus three times one hundred sixty thirds. The W and Z weights are exact rational shares at the two electroweak anchors.
@phys The six Kerr landmarks sweep the ergoregion hemisphere from Schwarzschild to extremal Kerr; the Born helix is the minimum of the relativistic triangle; and the W and Z shares are the exact rational content of the electroweak decay widths.
@decl Qubiticks.QB6.kerrRel
@decl Qubiticks.QB6.pBornSq
@decl Qubiticks.QB6.eBornSq
@decl Qubiticks.QB6.betaBornSq
@decl Qubiticks.QB6.omegaBornSq
@decl Qubiticks.QB6.epsBorn
@decl Qubiticks.QB6.gABornSq
@decl Qubiticks.QB6.gtWeight
@decl Qubiticks.QB6.gammaH
@decl Qubiticks.QB6.omegaH
@decl Qubiticks.QB6.betaPerpSq
@decl Qubiticks.QB6.epsBuchdahl
@decl Qubiticks.QB6.omegaSqBuchdahl
@decl Qubiticks.QB6.wNu
@decl Qubiticks.QB6.wLept24
@decl Qubiticks.QB6.wUp24
@decl Qubiticks.QB6.wDown24
@decl Qubiticks.QB6.wHad24
@decl Qubiticks.QB6.wTot24
@decl Qubiticks.QB6.wLept26
@decl Qubiticks.QB6.wUp26
@decl Qubiticks.QB6.wDown26
@decl Qubiticks.QB6.wHad26
@decl Qubiticks.QB6.wTot26

@block T.QB.6.1 | Kerr Ergoregion Bloch Bridge | Theorem | Math
@stmt op("kerrRel")(0, 1, 1/4, 0, 0) ; op("kerrRel")(3/5, 4/5, 5/18, 1/9, 1/6) ; op("kerrRel")(4/5, 3/5, 5/16, 1/4, 1/4) ; op("kerrRel")(12/13, 5/13, 13/36, 4/9, 1/3) ; op("kerrRel")(24/25, 7/25, 25/64, 9/16, 3/8) ; op("kerrRel")(1, 0, 1/2, 1, 1/2) ; 1/4 < 5/18 < 5/16 < 13/36 < 25/64 < 1/2
@basis D.QB.6.1, D.QB.3.1, D.BT.1.1
@math Across the six exact Pythagorean landmarks the horizon phase takes the values one quarter, five eighteenths, five sixteenths, thirteen thirty sixths, twenty five sixty fourths and one half, strictly increasing from Schwarzschild to extremal Kerr, with the lapse magnitude cancelled exactly and the horizon angular velocity satisfying its cleared relation.
@phys The ergoregion hemisphere is exactly the range in which the lapse square is negative, and the horizon phase sweeps it from the Schwarzschild endpoint to the extremal endpoint.
@proof op("kerrRel")(0, 1, 1/4, 0, 0) ; op("kerrRel")(1, 0, 1/2, 1, 1/2) | [D.QB.6.1]
@proof op("kerrRel")(3/5, 4/5, 5/18, 1/9, 1/6) ; op("kerrRel")(4/5, 3/5, 5/16, 1/4, 1/4) | [D.QB.6.1]
@proof op("kerrRel")(12/13, 5/13, 13/36, 4/9, 1/3) ; op("kerrRel")(24/25, 7/25, 25/64, 9/16, 3/8) | [D.QB.6.1]
@proof 1/4 < 5/18 < 5/16 < 13/36 < 25/64 < 1/2 | [D.QB.3.1, D.BT.1.1]
@decl Qubiticks.QB6.QB6_kerr_ergoregion_bloch_bridge

@block T.QB.6.2 | Two-Torus Real Floor and Born Helix | Theorem | Math
@stmt 3 times 4 = 4 times 3 ; 24 times 2 = 48 ; op("betaBornSq") = 3/7 ; op("omegaBornSq") = 4/7 ; op("epsBorn") = 3/28 ; op("gABornSq") = 100/63 ; op("gtWeight") = 121/21 ; 21 + 100 = 121 ; 11 times 11 = 121 ; op("gammaH") = 3 ; op("betaPerpSq") = 8/9 ; 1 - 1/3 = 2/3
@basis D.QB.6.1, D.BT.1.1
@math The two-torus real-floor conservation clears to three times four equals four times three and twenty four times two equals forty eight. At the Born minimum the beta square is three sevenths, the lapse square four sevenths, the squeezing share three twenty eighths, the helical axial charge square one hundred sixty thirds, and the Gamow Teller plus Fermi weight is one hundred twenty one twenty firsts with twenty one plus one hundred equal to eleven squared. The Buchdahl kinematics read lapse square one ninth, Lorentz factor three, transverse beta square eight ninths, one minus the inverse Lorentz factor two thirds and Lorentz factor minus one two.
@phys Standard Math (standard weak-decay and Born-helix formulas; ref in docs/STANDARD_MATH_REFS.md): the Born-helix axial-charge / Gamow-Teller identification and the two-torus real floor are standard readouts of the axial conservation law evaluated algebraically on the corpus shares; the two-torus real floor is the exact conservation behind the entropy shift; the Born helix is the relativistic triangle at its minimum; and the Buchdahl kinematics is the same ergoregion bridge read at the Buchdahl compactness.
@proof 3 times 4 = 4 times 3 ; 24 times 2 = 48 | [D.BT.1.1]
@proof op("betaBornSq") = 3/7 ; op("epsBorn") = 3/28 ; op("gABornSq") = 100/63 | [D.QB.6.1]
@proof op("gtWeight") = 121/21 ; 21 + 100 = 121 ; 11 times 11 = 121 | [D.QB.6.1]
@proof op("gammaH") = 3 ; op("betaPerpSq") = 8/9 ; 1 - 1/3 = 2/3 | [D.QB.6.1, D.BT.1.1]
@decl Qubiticks.QB6.QB6_2t_real_floor_entropy_and_born_helix

@block T.QB.6.3 | Exact W and Z Decay Shares | Theorem | Math
@stmt 9 times 16^4 times 2401 = 192 times 12 times 28^4 ; 16^6 times 7203 = 16384 times 12 times 28^4 ; op("wHad24") = op("wUp24") + op("wDown24") ; op("wTot24") = op("wNu") + op("wLept24") + op("wHad24") ; 9/43 + 9/86 + 59/86 = 1 ; op("wHad26") = op("wUp26") + op("wDown26") ; 169/823 + 85/823 + 569/823 = 1
@basis D.QB.6.1, D.BT.1.1
@math The W width law clears without division to nine times sixteen to the fourth times two thousand four hundred one equals one hundred ninety two times twelve times twenty eight to the fourth, with one hundred ninety two equal to four times forty eight and two thousand four hundred one equal to seven to the fourth. The per-channel share uses sixteen to the sixth over twelve times twenty eight to the fourth. The Z weights close at both anchors: the hadronic weight is the up plus down weight, the total is the sum of the three channels, the normalized shares sum to one, the three neutrino to one lepton ratio is six at the first anchor and five hundred seven over eighty five at the second, and the Z return ratio is fifty nine thirds and one thousand seven hundred seven over eighty five.
@phys Standard Math (standard weak-decay and Born-helix formulas; ref in docs/STANDARD_MATH_REFS.md): the tree-level W/Z partial decay-width formulas evaluated on the corpus electroweak shares; the W and Z widths are exact rational shares of the same electroweak weights that the ambient ladder carries; the two anchors are the twenty-four dimensional and twenty-six dimensional carrier shares.
@proof 9 times 16^4 times 2401 = 192 times 12 times 28^4 ; 16^6 times 7203 = 16384 times 12 times 28^4 | [D.QB.6.1]
@proof op("wHad24") = op("wUp24") + op("wDown24") ; op("wTot24") = op("wNu") + op("wLept24") + op("wHad24") | [D.QB.6.1]
@proof op("wTot26") = op("wNu") + op("wLept26") + op("wHad26") ; op("wLept26") = 255/338 | [D.QB.6.1, D.BT.1.1]
@proof 9/43 + 9/86 + 59/86 = 1 ; 169/823 + 85/823 + 569/823 = 1 | [D.QB.6.1]
@decl Qubiticks.QB6.QB6_wz_exact_rational_decay_shares
-/

end QB6

end Qubiticks
