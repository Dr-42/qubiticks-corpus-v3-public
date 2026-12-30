# Changelog — Qubiticks Corpus

All notable releases of the Qubiticks formal corpus are documented here.
**Concept DOI:** `10.5281/zenodo.23266000`

---

## v3.0.0 — 2026-12-30 (`⟨q(u(b(i(t|t)i)c)k)s⟩`)

### Ontological & Structural Upgrade
- **Core Ontological Premise:** *"Reality is the interaction of Boolean-complexified spacetime quanta over unitary information channels."*
- **Title Semantic Key:** Upgraded from `v1`/`v2`'s asymmetric `⟨qu(b(i(t|t)ick))⟩` (*it ← bit ← qubit | time → tick*) to `v3.0.0`'s symmetric nested pairing **`⟨q(u(b(i(t|t)i)c)k)s⟩`**:
  - `⟨ ... ⟩` — The universe is complete.
  - `q` — What reality resolves to is a quantum.
  - `(u` — The laws are universal.
  - `(b` — Information is a bit (`0` or `1`).
  - `(i` — Real content in the universe: the "it".
  - `(t|t)` — Now: the Present cut (`Λ_t | Υ_t`) at dead center, joining the "it" and the tick at time `t`.
  - `i)` — Time carries an imaginary component (paired with real "it").
  - `c)` — Causal transport has a finite Capacity (paired with "bit").
  - `k)` — The tick completes at the unbounded top `K` (paired with "universal").
  - `s` — Multiple valid solutions and multiple registered ticks (paired with "quantum").
- **Pure 1-Bit Capacity in `A.2` (Zero Calibration):** Removed qubit-level assumptions from Stratum 0. `A.1`–`A.6` (`Axioms_Spec.lean`) carry zero measured floats and zero references to `qubit`, `Complex`, `Real`, `pi`, or `16`. The bridge from pure 1-bit capacity to the continuous/qubit tier proceeds through the constructive `log₂(m) ↔ trig(nπ)` incommensurability and projection-to-uncertainty bridge.
- **Explicit Separation of `h_Q = 2 ln 3`:** `h_Q = 2 ln 3` enters strictly at **Stratum 1 (`D/T.QB.1.1`)**, cleanly separated from the zero-calibration Stratum-0 axioms `A.1`–`A.6`.
- **Global Namespace Rename:** Renamed root Lean library and package identifiers from `Qubitick` to `Qubiticks` across the corpus, build configuration, verifiers, monograph, and tooling.

### Verification & Coverage
- **533 blocks / 3,628 exported declarations / 94 SHA-256 locked specs** across all 8 strata (`BT → QB → BO → LP → HD → AT → IT → MO`).
- **Init-only Lean 4.36 kernel** (zero Mathlib, zero `Classical.choice`, zero `sorryAx`, zero `ofReduceBool`, zero `trustCompiler`).
- **18/18 exact Nemo/FLINT Julia verifiers** (`compute/src/VerifyAll.jl`).
- **QB16:** 15-digit Dedekind-cut precision closure linking `BT3a` constructive cuts to `QB14`.
- **BO18:** Complete `52×52` rank-2 filtration universality `F_full` (`L_16 → L_17 → L_25 → L_26`) and Rung-3 top-mass projection.
- **Monograph:** 628-page compiled PDF (`dist/qubiticks_v3.0.0.pdf`), 0 math-source leaks, 0 stale badges.
- **Percolation DAG:** 0 upward stratum edges, 0 unknown IDs, 0 citation cycles (`533/533` visited).
- **Portable Public Export:** Added `./run.sh` one-stop runner with full environment-variable overrides.

---

## v2.0.0 — DOI `10.5281/zenodo.24990933`
- Title: `⟨qu(b(i(t|t)ick))⟩` (*it ← bit ← qubit | time → tick*).
- 6 axioms with qubit capacity placed directly in `A.2`.
- 481 blocks across Strata 0–6 with Python verifier suite.

---

## v1.0.0 — DOI `10.5281/zenodo.23266001`
- Initial public release: 9 axioms starting from Hilbert spaces.
- 80 Python verification checkers.
