# Calibration & Frontier — quarantine register

This file is the **only** place where external measured numbers are allowed to
be recorded for the v3 corpus. Nothing in this file may leak into
`Qubiticks/**/*.lean`; `tools/check_all.sh` enforces the sentinel quarantine
(measured floats rejected inside `Qubiticks/`).

## 1. Sentinel quarantine (measured floats)

| Relic | Value | Banned inside Qubiticks/ | Notes |
|-------|-------|------------------------|-------|
| — | — | (empty in Era 0) | no measured number is used anywhere in Era 0 |

## 2. Calibration anchors (external)

| Anchor | Value | Source | Status |
|--------|-------|--------|--------|
| — | — | — | no calibration opened yet; see AXIOM_SPEC.md §3 for the h₀ / l₀ separation |

## 3. Open frontier targets (Era 1+)

- [ ] BT.2 — ledger restricted to the pair channel (formalise next)
- [ ] Tick field: introduce dimensionless h_0 = 2 ln 3 within a tick stratum
- [ ] QB.0..QB.1 — quantum strata (requires an approved Real/Mathlib import path)
- [ ] BO.0..BO.3 — bound-state strata
- [ ] FR.0..FR.3 — frontier strata
- [ ] Calibration stratum: wire external rulers (l_0, …) through the quarantine register
