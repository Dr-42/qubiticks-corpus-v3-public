# Percolation DAG — Strata Audit (full corpus, Qubiticks rename refresh)

**Repo state:** `dev` (post-rename `Qubiticks` v3.0.0) · **533 blocks** · **3,628 declarations** ·
94 `spec.sha256`-locked specs.  Read-only audit over the complete corpus; nothing here moves, renames,
deletes or relocks anything.

## 0. Method

Three independent dependency channels over the 533-block corpus, computed from `build/verified_blocks.json`
and the Lean sources:

1. **Card channel — `@basis`.** Parsed from every `@block` card (the `-` no-basis placeholder on `A.1`/`D.BT.1.1` is the historical marker, not an edge).
2. **Symbol channel — `declarations[].deps`.** The kernel-level citation set of DumpBlocks, deduplicated to unique block pairs.
3. **Module channel — transitive Lean `import` graph** over all `Qubiticks/*.lean`.

An upward edge is a citation from a block to a strictly higher stratum; a cycle is a directed cycle in the
union of channels 1 and 2.

## 1. Verdicts

| channel | edges | upward stratum edges | unknown ids |
|---|---|---|---|
| `@basis` (card) | 1827 | **0** | 0 |
| `declarations[].deps` (symbol) | 1224 | **0** | 0 |
| transitive `import` (module) | — | **0** | 0 |

**0 upward stratum edges, 0 drift candidates, 0 citation cycles** (Kahn’s algorithm visits 533 of 533 blocks).

## 2. Stratum census (533 blocks, 3628 declarations)

| stratum | blocks | declarations |
|---|---|---|
| 0 BT | 29 | 391 |
| 1 QB | 131 | 970 |
| 2 BO | 117 | 798 |
| 3 LP | 82 | 426 |
| 4 HD | 32 | 165 |
| 5 AT | 43 | 286 |
| 6 IT | 75 | 400 |
| 7 MO | 24 | 192 |

## 3. Notes

- Wave 29 adds `BO18_FullCarrierFiltrationAndProjectionMass` (6 blocks: `D.BO.18.1`–`D.BO.18.3`, `T.BO.18.1`–`T.BO.18.3`, 47 exported declarations) in Stratum 2 (`BO`), proving complete `52x52` rank-2 universality of `Delta G_1(e)`, the 4-rung nested filtration `L_16 -> L_17 -> L_25 -> L_26` with fractional-rung seats `(W, H, t, v)`, and Rung-3 up-quark lapse projection / top-quark mass contraction grounded in `QB16.piCut`.
- Refreshed programmatically after the global `Qubitick -> Qubiticks` rename.
