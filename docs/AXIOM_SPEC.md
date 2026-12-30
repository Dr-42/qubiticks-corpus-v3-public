# Qubiticks v3 — Axiom Specification & Deductive Spine

Status: **Era 0 (Bitic) formalised** — A.1..A.6 and T.BT.0.1..T.BT.1.2 are
kernel-verified in Init-only Lean 4.36, with zero `sorry` and only standard
kernel axioms. BT.1b and BT.2 are **drafted at specification level in this turn:
unproved, unlocked and not counted as formalised** (step 9 of §1). Era 1 – Era 5
are **not opened**.

The corpus is partitioned into **sixteen strata over six eras** — Era 0
(BT, QB) · Era 1 (BO, FR, HD) · Era 2 (AT, IT, MO) · Era 3 (AR, ST, HZ) ·
Era 4 (GL, SY, SG) · Era 5 (CR, U). The locked stratum index is §5; the
Init-only policy that governs `Qubiticks/Era0/**` is §6.

## 1. The ten-step deductive spine

The v3 corpus proceeds in ten steps. Each step is a stratum of formal blocks
(ids follow `<STRATA>.<tier>.<n>`): axioms A.*, theorems T.*, definitions D.*.

| Step | Blocks | Content | Status |
|------|--------|---------|--------|
| 1 | A.1 | Universe: Boolean ring over atomic spacetime quanta `Ω`, atomic whole K | formalised |
| 2 | A.2 | Binary capacity: Bit := Bool, the 1-bit bridge σ on distinct pairs (Z₂) | formalised |
| 3 | A.3 | Registration & Present: Peano ticks, cumulative ledger L, Future t = K Δ L t | formalised |
| 4 | A.4 | Unique first registration per quantum | formalised |
| 5 | A.5 | Open Top: future at tick 0 is nonempty; K atomically whole | formalised |
| 6 | A.6 | Existence of models: two distinct Fin-witnesses certify consistency | formalised |
| 7 | BT.0 | Ledger: ring laws, monotone growth, Present partition, degree census | formalised (T.BT.0.1, T.BT.0.2) |
| 8 | BT.1 | Capacity: C_q = 2^(2^2) = 16, rung bound D_tau n ≤ 16 ↔ n ≤ 3, overflow O | formalised (T.BT.1.1, T.BT.1.2) |
| 9 | BT.1b, BT.2 | Rational shares and flows (BT.1b); bounded events, Stone points, Dedekind cuts, chiral ℂ (BT.2) | **drafted (specification only) — unproved, unlocked** |
| 10 | QB.0 .. FR.3 | *Planned:* quantum strata of Era 0 (QB.0..QB.1) and the opening strata of Era 1 (BO.0..BO.3, FR.0..FR.3) | requires Mathlib/Real — see §2 hygiene |

Era 0 is Init-only by design: no Mathlib import, no `Classical.choice`, no
floats, no transcendental constants (§6). Step 9 stays inside Era 0 and is bound
by that policy, but it is **not** formalised: a draft is a set of statements, not
a result — it carries no proof, no witness bundle, and no `spec.sha256` entry.
Step 10 and every stratum of Eras 1–5 need Mathlib/Real and enter the corpus only
together with the calibration quarantine of §2.

## 2. Strict symbol hygiene

1. **Pure symbolic formal blocks.** Every formal block in `Qubiticks/**/*.lean`
   carries a structured header comment:
   `@block` (id | title | kind | card), `@stmt` (symbolic statement),
   `@math` / `@phys` (English cards). English prose lives exclusively in the
   block title and the `@math` / `@phys` cards; declarations and proofs are
   strictly formal, with zero `sorry` and zero `axiom` declarations outside
   parametric structures/typeclasses. `#print axioms` on every T.* theorem
   returns only standard kernel axioms — ideally `[]`.
2. **Sentinel quarantine.** Zero measured physical floats (`939.565`,
   `137.036`, `0.510998`, `1776.86`, `2.6705`, …) may ever appear inside
   `Qubiticks/`. All external measured numbers live in
   `docs/CALIBRATION_AND_FRONTIER.md` (§2 quarantine) until a calibration
   stratum is opened.
3. **No premature imports in A.1–A.6.** `Axioms_Spec.lean` contains zero
   occurrences of `qubit`, `Complex`, `Real`, `pi`, `16` (the gate matches
   `\bReal\b`, so the block titles `Realm` and `Realisation` are not the type
   `Real`). The Init-only axioms neither mention the complex/Real fields of
   later eras nor the first capacity beyond the bit.

Enforced by `tools/check_all.sh` step 3/8 (keyword ban + metaprogramming
quarantine) and step 5/8 (sentinel & purity gate).

## 3. The h₀ / l₀ separation

- `h_0 = 2 ln 3` is a **dimensionless internal tick-field constant** of the
  corpus (a pure number of the axiom spine; it may be introduced only in the
  strata that define the tick field, never in Era 0).
- `l_0` is an **external ruler**: a measured calibration length. External
  rulers enter the corpus exclusively through the calibration interface
  (`docs/CALIBRATION_AND_FRONTIER.md`), never as raw floats in `Qubiticks/`.

The hygiene rule is: the corpus states *relations*; measured *values* are
quarantined calibration data.

## 4. Kernel discipline (audit)

`tools/check_axioms.lean` runs `#print axioms` on every theorem; the gate
accepts only the standard Lean kernel axioms `propext`, `Quot.sound`,
`Classical.choice` and rejects `sorryAx` outright.

## 5. The locked stratum index — sixteen strata, Era 0 – Era 5

**This is the locked stratum index of the corpus.** The corpus is partitioned
into exactly sixteen strata over six eras: two strata in Era 0, three in each of
Eras 1–4, two in Era 5 (2 + 3 + 3 + 3 + 3 + 2 = 16). The index is normative for
stratum *codes* only.

| Era | Strata | Count | Content / status |
|-----|--------|-------|------------------|
| Era 0 | BT, QB | 2 | **BT (Bitic)** — formalised: A.1–A.6, T.BT.0.1–T.BT.1.2 locked and proved; BT.1b and BT.2 drafted, unproved, unlocked. **QB (quantum)** — not opened; needs the approved Real/Mathlib path and the calibration quarantine of §2. |
| Era 1 | BO, FR, HD | 3 | Not opened: no spec, no witness, no block ids. BO (bound-state) and FR (frontier) are listed as frontier targets in `docs/CALIBRATION_AND_FRONTIER.md` §3. |
| Era 2 | AT, IT, MO | 3 | Not opened: no spec, no witness, no block ids. |
| Era 3 | AR, ST, HZ | 3 | Not opened: no spec, no witness, no block ids. |
| Era 4 | GL, SY, SG | 3 | Not opened: no spec, no witness, no block ids. |
| Era 5 | CR, U | 2 | Not opened: no spec, no witness, no block ids. |
| **Total** | **16 strata** | **16** | two strata in Era 0, three in each of Eras 1–4, two in Era 5 — exactly sixteen |

Reading the table.

- A stratum code listed above is fixed: no stratum outside this table may be
  introduced, renamed or merged without revising this document.
- The index reserves stratum codes only. It reserves no blocks, no tiers and no
  theorem ids — a stratum's block ids come into existence when its Spec is
  drafted, and they are fixed when its Spec is locked.
- **"Formalised" means exactly**: Spec present and locked by `spec.sha256`,
  Witness bundle present, proofs pass the audit of §4, and `tools/check_all.sh`
  exits 0. Nothing weaker may be described as formalised anywhere in this
  corpus; in particular "drafted", "planned" and "spec compiled" are not
  formalised.
- Era 0 is self-contained (Init-only, §6); the strata of Eras 1–5 inherit the
  calibration quarantine of §2.

## 6. Init-only policy for Era 0

`Qubiticks/Era0/**` is written in **Lean 4.36 against `Init` only**. This is a
mechanical policy, not a stylistic preference: `tools/check_all.sh` fails the
turn on any violation, and a turn is valid only when that gate exits 0.

| # | Rule | What it requires / forbids |
|---|------|----------------------------|
| 1 | Lean 4.36, no Mathlib | `import` lines may reach `Init`/core and sibling Era 0 modules only — no `Mathlib`, no analysis or algebra library, no `Real`, no `Complex`. |
| 2 | Zero `Classical.choice` | No `Classical.*` anywhere in Era 0 and no proof that would need choice: the witnesses are computable `Nat`/`Bool` models, and every case is settled by `rfl`, `decide` or structural induction. |
| 3 | Zero `sorry` in witnesses | `*_Witness.lean` files are executable finite models and ∃-consistency theorems (`A.6`: two distinct models), not proof stubs; a `sorry` there would silently void the consistency claim rather than fail loudly. |
| 4 | Definitions free of proofs of the mathematical content | `*_Spec.lean` holds `abbrev`, `def`, `structure` and **named predicates** — `def T_..._stmt : Prop := ...`. The mathematical condition is a statement to be proved later, never a proof term baked into a definition; combinatorial objects are recursive / `match`-based, and a closed form is a *theorem*, not a definition. |
| 5 | Pointwise statements | Every statement meant to be proved under the `[]` whitelist is pointwise (`∀ x, ...`), never a bare function equality, so no proof ever needs function extensionality. |
| 6 | Metaprogramming quarantine | `Qubiticks/Tools/DumpBlocks.lean` is the **only** file allowed to import `Lean`/`Lean.Elab`; it is the kernel extractor that writes `build/verified_blocks.json`. `Qubiticks/Era0/` contains no metaprogramming at all. |
| 7 | Ban list | Under `Qubiticks/`: zero `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern` (gate step 3/8a). Metaprogramming — `partial`, `run_cmd`, `modifyEnv`, `addDecl`, `local notation`, `macro`, `syntax`, `elab` — is confined to the quarantine file (step 3/8b) and banned outright inside `Qubiticks/Era0/` (step 3/8c). |

Why these rules and what they buy.

- Rules 4–5 are what make an **empty axiom footprint `[]`** reachable at all:
  with the statements pointwise and the content carried by named predicates,
  proofs are `rfl`/`rw`/`decide`/cases/structural induction — no `simp`, no
  `funext`, no choice. Every `T.*` theorem is meant to report `[]`; that is the
  audit of §4. The one recorded helper is `enum_nodup` (pairwise distinctness of
  the sixteen pair channels), whose statement mentions `List.get` at a `Fin`
  index and therefore carries `{propext, Quot.sound}` in this toolchain; it is
  recorded as a helper, not as a `T.*` theorem.
- The ban list is load-bearing in the same way: `Classical.choice`, classical
  `propext` reasoning, `native_decide` (leaving `Lean.ofReduceBool`) and
  `sorry` (leaving `sorryAx`) would each surface in the audit and fail the gate.
- Era 0 therefore carries no measured number, no float and no transcendental
  constant; the h₀/l₀ separation of §3 and the quarantine of
  `docs/CALIBRATION_AND_FRONTIER.md` stay in force, and the empty footprint is
  a property of the era, not an accident of the proofs.
- Audit of this revision (read-only greps; no build run while editing this
  document): `Qubiticks/Era0/**` contains no `Classical`, no `import` outside
  `Init`/core and its sibling Era 0 modules, and none of the banned keywords
  above. The locked Era 0 Specs are `Axioms_Spec.lean`,
  `BT0_Ledger_Spec.lean` and `BT1_Capacity_Spec.lean` (three entries in
  `spec.sha256`).
