# Sealing Report — Qubiticks v3

This report records the removal of the "defined instead of derived" seams in the
Qubitic -> Bosonic -> Leptonic -> Hadronic stack.  Stratum 0 (Bitic) and QB.0 were
not touched.  Every new theorem was checked with the fresh transitive kernel
replay and the exact-rational Julia verifiers.

## (a) Former hardcoded literals replaced by derived definitions/theorems

| Former hardcoded item | Replacement | Theorem / proof |
|---|---|---|
| Koide channel steps `deltaQ = 2/27`, `deltaNu = 1/8`, `deltaL = 2/9` in `D.QB.2.4` | `dimK1 = QB1.dimPair`, `dimRotationTriple = QB0.mpDim`, `c3TransferTrace = QB0.mpDim`, `dimFamilyCarrier = dimRotationTriple * c3TransferTrace = 9`, `nColour = QB0.pmDim`, `dimColoredFamilyCarrier = dimFamilyCarrier * nColour = 27`, and `delta = qNatRatio qTwo dim` | `T_QB_2_4_koide_lock` proves the lock from the computed dimensions; `cd` dimensions are `16, 9, 27`. |
| Quark charge table `(2/3, -1/3, 1/6)` in `D.HD.0.1` | `qInvColors = 1/nColors`, `qUpCharge = (qInvColors + 1)/2`, `qDownCharge = (qInvColors - 1)/2`, `quarkCharges`, `qLegQ` and `qLegY = qLegQ - qLegT3` | `T_HD_0_1_fractional_charges_unique` proves that the doublet splitting one plus generation anomaly cancellation force `qu = qUpCharge`, `qd = qDownCharge`, and both left hypercharges are one sixth; `T_HD_0_3_composite_charges` then holds on the derived table. |
| Nucleon pole reads `poleN = 1280`, `poleP = 960` in `D.HD.0.4` | `EIntTetra = platE .tetra`, `poleN = 2^EIntTetra * chargeWeight 3 0`, `poleP = 2^EIntTetra * chargeWeight 3 1` | `T_HD_0_4_pole_reads` proves `EIntTetra = QB1.E_int = 6`, `poleN = 1280`, `poleP = 960`, and `3 * poleN = 4 * poleP`. |
| Interface rank lookup in `D.BO.2.1` | `ifaceRank` built from `QB0.mpDim`, `QB0.mmDim`, `QB0.ppDim`, `QB0.pmDim`, `dimQuadrupole = 5`, `dimSigma = 1`, `dimTimeScalar = 1`, `su3Rank = 8`, `dimCenterU2 = 1`, `dimOverflow = 1`; `inRung` computed from `ifaceLayer` | `T_BO_2_1_rung_derivation` proves `6 -> 16 -> 17 -> 25 -> 26` and the `su(N)` no-go (`N >= 4 => 9 < N^2 - 1`); `T_BO_2_1_signs_from_twist` proves `10 + 1 + 8 = 19`, `6 + 1 = 7`, and `F_* = -1`. |
| `isMasslessSector` raw enum lookup `{EM, S}` | `photonMassSq` (electroweak Gram kernel), `colourMassSq` (commutator with the colour-singlet background), `sectorMassSq`, and `isMasslessSector = qEqB (sectorMassSq A) qZero` | `T_BO_2_3_massless_from_gram` proves the photon kernel, the vanishing colour commutator mass, the strict positivity of the charged and neutral electroweak masses, and that the massless interfaces are exactly `EM` and `S`. |
| `nClosureBase = 82`, `nClosureTotal = 126` in `D.QB.1.3` | kept only through the named typed `AtomicShellReference` / `stratum5ShellRef` (Stratum-5 atomic shell closure reference, the D.AT.1.1 anchor) | not derived in QB.1; isolated as an external reference. |

The full metric upgrade and the linearized Einstein operator are additions rather
than literal replacements:

* `gBar`, `gMetric`, `detBar`, `adj3`, `inv3`, `PositiveDefinite3`,
  `T_QB_1_1_full_signature`: the ten-component symmetric metric from the
  `E_++ + E_+-` sector data, the traceless shear trace `hhatTrace = 0`, the
  adjugate and inverse Schur determinant formulas, positivity of the determinant on
  positive-definite spatial blocks, and the conformal diagonal reduction.
* `linEinstein`, `linEinsteinCore`, `gaugeShift`, `T_QB_1_1_lin_einstein_gauge`,
  `T_QB_1_1_spin2_polarization`: the exact polynomial linearized Einstein operator
  on jet data, pure diffeomorphism gauge invariance, and `5 - 3 = 2`.
* `T_QB_1_1_offpole`: `[Sigma, J_i] = 4 K_i != 0`, `[Sigma, K_i] = -4 J_i != 0`,
  the summed bracket `= 2 Sigma != 0`, paired with the irrationality of log_2 3 and
  the `(17/100, 18/100)` bracket for `ln 3 / (2 pi)`.

## (b) The two explicitly isolated non-algebraic bridges

1. **`CoarseGrainingGR`** (`QB2_Seal_Spec.lean`, namespace `Qubiticks.QB2`).
   Fields: continuum-limit order `ordDomTau <= 2` (Lovelock handoff to the
   Einstein-Hilbert tensor), the boundary tiling `n_R * h0^2 = areaPhys` with one
   bit per edge, and the exact bit and circle coefficients.  `NewtonMatching`
   carries the quarter-area matching and the Einstein normalization `kappa^2 = 8 pi G_N`.
   The bridge carries dimensionless exact coefficients `bitValue` and `circleValue`
   for the one-bit and circle values, so that the matching is pure rational algebra;
   `T_QB_2_3_newton_bridge` proves the matching consequences in multiplied form
   `4 G_N bit = h0^2` and `kappaSq bit = 2 circle h0^2`.  Since the bridge records
   `bitValue > 0`, these are equivalent to the quotient forms
   `G_N = h0^2/(4 bit)` and `kappa^2 = 2 circle h0^2/bit`.
2. **`TranslationRotationLock`** (`QB1_Seal_Spec.lean`, namespace `Qubiticks.QB1`).
   The single dimensionless calibration lock: `hActionCut = ln 3 + ln 3`, the
   minimum-uncertainty equivalence `4 pi u = h_act <-> 2 pi u = ln 3`, and the
   bracketing of `ln 3/(2 pi)` between 17/100 and 18/100.  `T_QB_1_1_action_lock`
   proves the lock structure.

## (c) Open orientation convention

**Orientation A** in `T.LP.2.4` remains the one declared orientation convention:
the lepton angles follow `theta_j(delta) = (pi/6 - delta) + 2 pi j / 3` with
`delta_l = 2/9`; the causal-sign proof selecting this orientation is still open
and must be completed before the Standard-Model quark/lepton mass pass resumes.

## Verification (final full gate)

`./tools/remote_run.sh "./tools/check_all.sh"` exited 0:

```text
Build completed successfully (214 jobs).
ledger: 109 blocks, 1106 declarations, 939 derivation steps
statement-type sweep: 503 definitions, none carrying Classical.choice/sorryAx/ofReduceBool/trustCompiler
[a] OK: all 1106 @decl names resolve to verified declarations in 109 blocks
[b] OK: no declaration carries sorryAx, Classical.choice, Lean.ofReduceBool or Lean.trustCompiler
[c] OK: every T.* footprint is [] outside the {propext, Quot.sound} ceiling and within it inside
[d] OK: every A.*/D.* card carries @type + @semantics and every T.* card carries @stmt + >= 3 resolvable @proof steps
[cert] OK: Stratum 0: 6-kernel certified (391 decls) | Stratum 1+: fresh-kernel verified (715 decls), 6-kernel deferred
VerifyAll: ALL THIRTEEN VERIFIERS PASSED (exact coverage, zero fallback)
build_book: emitted corpus.typ (109 blocks, 1106 declarations)
build_book: PDF page count = 135
rendered artifact: 0 math-source tokens, 0 stale badge strings
ALL CHECKS PASSED
```

The 16 concrete gauge-jet reflection theorems are the slow part of the proof
module; the fresh transitive `leanchecker --fresh Qubiticks` replay finished
successfully.  Zero `sorry`, zero custom axioms, zero `Classical.choice`;
all audited footprints are `[]` or within `{propext, Quot.sound}`.
