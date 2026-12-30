# Qubiticks Corpus v3.0.0

**Title:** `⟨q(u(b(i(t|t)i)c)k)s⟩`
**Author:** Spandan Roy
**Version:** `3.0.0` (2026-12-30) · **Concept DOI:** `10.5281/zenodo.23266000`
**Toolchain:** Lean 4.36 (`Init`-only, zero Mathlib) · Julia 1.13 (Nemo/FLINT) · Typst 0.15
**Dual License:** `CC-BY-4.0` (corpus & monograph, [LICENSE.CORPUS](LICENSE.CORPUS)) · `BSD-2-Clause` (code & verifiers, [LICENSE.CODE](LICENSE.CODE))

---

## Corpus Census (v3.0.0)

| Metric | Value |
|---|---|
| Formal blocks | **533** (across 8 strata: `BT → QB → BO → LP → HD → AT → IT → MO`) |
| Exported Lean declarations | **3,628** |
| SHA-256 locked specs (`spec.sha256`) | **94 / 94** |
| Exact Nemo/FLINT Julia verifiers | **18 / 18** (`VerifyAll.jl`) |
| Compiled monograph (`dist/qubiticks_v3.0.0.pdf`) | **628 pages** (0 errors, 0 warnings, 0 source leaks) |
| Upward stratum edges / citation cycles | **0 / 0** ([docs/PERCOLATION_DAG.md](docs/PERCOLATION_DAG.md)) |
| Banned axioms (`sorryAx`, `Classical.choice`, `ofReduceBool`, `trustCompiler`) | **0** |

| Era | Stratum | Blocks | Declarations |
|---|---|---:|---:|
| Era 0 — Informational | 0 `BT` (Bitic) | 29 | 391 |
| Era 0 — Informational | 1 `QB` (Qubitic) | 131 | 970 |
| Era 1 — Subatomic | 2 `BO` (Bosonic) | 117 | 798 |
| Era 1 — Subatomic | 3 `LP` (Leptonic) | 82 | 426 |
| Era 1 — Subatomic | 4 `HD` (Hadronic) | 32 | 165 |
| Era 2 — Chemical | 5 `AT` (Atomic) | 43 | 286 |
| Era 2 — Chemical | 6 `IT` (Isotopic) | 75 | 400 |
| Era 2 — Chemical | 7 `MO` (Molecular) | 24 | 192 |

---

## Core Ontological Premise & Title Semantic Key

> **Core Ontological Premise:** *"Reality is the interaction of Boolean-complexified spacetime quanta over unitary information channels."*

The corpus title **`⟨q(u(b(i(t|t)i)c)k)s⟩`** is the exact nested bracket grammar of the v3.0.0 ontology:

| Delimiter | Meaning |
|---|---|
| `⟨ ... ⟩` | The universe is complete. |
| `q` | What reality resolves to is a quantum. |
| `(u` | The laws are universal. |
| `(b` | Information is a bit (`0` or `1`). |
| `(i` | Real content in the universe: the "it". |
| `(t\|t)` | Now: the Present cut (`Λ_t \| Υ_t`) at dead center, joining the "it" and the tick at time `t`. |
| `i)` | Time carries an imaginary component (paired with real "it"). |
| `c)` | Causal transport has a finite Capacity (paired with "bit"). |
| `k)` | The tick completes at the unbounded top `K` (paired with "universal"). |
| `s` | Multiple valid solutions and multiple registered ticks (paired with "quantum"). |

**Ontological upgrade from v1/v2 to v3.0.0:**
- **v1.0.0 / v2.0.0:** `⟨qu(b(i(t|t)ick))⟩` — asymmetric linear reading (*it ← bit ← qubit | time → tick*), taking Hilbert-space or qubit capacity directly as an axiom.
- **v3.0.0:** `⟨q(u(b(i(t|t)i)c)k)s⟩` — symmetric nested pairing where every layer closes back onto its dual conjugate, and where **pure 1-bit capacity** sits strictly in Stratum 0 `A.2` (zero calibration, zero qubits, zero `π`, zero floats).

**Strict Axiom vs. Stratum-1 Separation:**
- **Stratum 0 (`A.1`–`A.6`, `BT.*`):** Zero calibration, zero measured physical floats, zero `qubit`/`Complex`/`Real`/`pi`/`16` in `Axioms_Spec.lean`. Only the six canonical axioms (`A.1 Realm`, `A.2 Capacity`, `A.3 Registration`, `A.4 Counting`, `A.5 Completion`, `A.6 Realisation`).
- **Stratum 1 (`QB.1`, `D/T.QB.1.1`):** The single dimensionless action calibration `h_Q = 2 ln 3` enters **explicitly at Stratum 1** (`D/T.QB.1.1`), never in `A.1`–`A.6`, through the constructive `log₂(m) ↔ trig(nπ)` incommensurability and projection-to-uncertainty bridge.

---

## Assumed Surface (4 Items)

1. **Axioms & single calibration:** `A.1–A.6` (`Axioms_Spec.lean`, Stratum 0, zero calibration) + the single dimensionless action calibration `h_Q = 2 ln 3` introduced at Stratum 1 (`D/T.QB.1.1`).
2. **Pure naming** of derived mathematical structures.
3. **Standard mathematics** cited by author, journal, year, and DOI in [docs/STANDARD_MATH_REFS.md](docs/STANDARD_MATH_REFS.md).
4. **External empirical benchmarks** (CODATA, PDG, NuFIT, AME, NIST) tagged strictly for comparison, never imported as proof premises.

### Verification Trust Surface
- Lean 4.36 kernel (`Init` only; zero Mathlib, zero `Classical.choice`, zero `sorryAx`).
- `{propext, Quot.sound}` footprint ceiling on approved arithmetic/decision tiers (Stratum-0 `A.1`–`T.BT.1.2` carry empty `[]` footprints).
- Independent exact integer/rational verification via Julia 1.13 / Nemo / FLINT (`compute/src/VerifyAll.jl`).

---

## Quickstart (`./run.sh`)

All commands run from the root of this directory through the portable one-stop runner `./run.sh`:

```bash
./run.sh help                                   # usage and environment overrides
./run.sh lock                                   # verify 94/94 SHA-256 spec locks
./run.sh julia                                  # run all 18 exact Nemo/FLINT verifiers
./run.sh book                                   # compile book/corpus.typ -> build/qubiticks_v3.0.0.pdf
./run.sh card Qubiticks/Era1/Strata2_Bosonic/BO18_FullCarrierFiltrationAndProjectionMass_Spec.lean
./run.sh find "BO18"                            # search declarations/blocks by name or id
./run.sh lean                                   # lake build + leanchecker --fresh Qubiticks
./run.sh all                                    # full 10-check verification gate
./run.sh paranoid                               # six-kernel checkpoint (Stratum 0)
```

### Environment Overrides

| Variable | Default | Purpose |
|---|---|---|
| `ELAN_HOME` | `$HOME/.elan` | Elan / Lean 4.36 toolchain root |
| `LAKE_BIN` | `lake` | Path to `lake` executable |
| `LEAN_NUM_THREADS` | `4` | Lean worker thread count |
| `CPU_AFFINITY` | *(unset)* | Optional `taskset -c` list (e.g. `"0-2"`) |
| `JULIA_BIN` | `julia` | Path to `julia` executable |
| `JULIA_DEPOT_PATH` | `$HOME/.julia` | Julia depot (auto-links `build/jlenv` if needed) |
| `JULIA_LOAD_PATH` | *(auto)* | Explicit Julia load path override |
| `TYPST_BIN` | `typst` | Path to `typst` executable |

If `Nemo`, `JSON3`, and `AbstractAlgebra` are installed in `$JULIA_DEPOT_PATH/packages` rather than an active environment, `./run.sh` automatically creates a symlink package-directory environment under `build/jlenv`.

---

## Directory Layout

- `Qubiticks/`, `Qubiticks.lean` — Complete Lean 4.36 formal corpus (`Init`-only)
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `comparator.json`, `spec.sha256` — Build config & SHA-256 locks
- `checkpoints/` — Stratum-0 six-kernel certificate (`era0_bitic.cert.json`) & generated `Challenge_Era0`
- `compute/` — `Project.toml` and 18 exact Nemo/FLINT Julia verifiers (`compute/src/*.jl`)
- `book/` — Monograph renderer (`build_book.jl`, `mathparse.jl`, `symbols.json`, `template.typ`, `typography.jl`, `corpus.typ`)
- `dist/` — Prebuilt `qubiticks_v3.0.0.pdf` (628 pp.) and `verified_blocks.json`
- `docs/` — [AXIOM_SPEC.md](docs/AXIOM_SPEC.md), [PERCOLATION_DAG.md](docs/PERCOLATION_DAG.md), [STANDARD_MATH_REFS.md](docs/STANDARD_MATH_REFS.md), [CALIBRATION_AND_FRONTIER.md](docs/CALIBRATION_AND_FRONTIER.md)
- `tools/` — Public verification, card-checking, search, and spec-locking utilities
- `SEALING_REPORT.md` — Verification & sealing summary
- `CHANGELOG.md`, `CITATION.cff` — Release lineage and citation metadata

### Publication Details

Avaialable as a public dataset on Zenodo with DOI: 10.5281/zenodo.25805356

