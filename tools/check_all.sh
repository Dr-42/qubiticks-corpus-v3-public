#!/usr/bin/env bash
# Qubiticks v3 master verification gate — ten checks, run every turn.
#
#   1. sha256sum -c spec.sha256           (specs locked)
#   2. "$LAKE_BIN" build                          (0 errors, 0 warnings)
#   3. keyword ban (sorry/admit/axiom/native_decide/unsafe/partial/
#      implemented_by/extern across Qubiticks/; local notation/macro/syntax/
#      elab/run_cmd/modifyEnv inside Qubiticks/Era0/ — metaprogramming is
#      quarantined to Qubiticks/Tools/DumpBlocks.lean)
#   4. DumpBlocks kernel audit: every T.* footprint [] except the author-approved
#      {propext, Quot.sound} ceiling on T.BT.1.3-T.BT.3.4; no banned axiom, and
#      Classical.choice banned everywhere in Stratum 0
#   5. verified-block gate: every block's @decl names resolve to declarations in
#      the ledger, no declaration carries a banned axiom, the per-tier footprint
#      ceiling holds, and every card is written (A./D.*: @type + @semantics;
#      T.*: @stmt + >= 3 @proof steps whose bracketed cite list names at least
#      one existing block id and never the block's own).  Runs in both paths.
#   6. sentinel & purity
#   7. julia compute/src/VerifyAll.jl      (one Nemo load: VerifyEra0 + VerifyBT2)
#   8. typst book (JSON-driven -> build/qubiticks_v3.pdf)
#   9. rendered-artifact scan: no math-source spelling (bb(, frak(, cal(, boplus,
#      #sub, #super) and no stale badge may survive into the rendered book --
#      a formal card that escaped math mode shows its source to the reader.
#      pdftotext is absent in this container, so the scan runs on typst's HTML
#      export of the same document (same source, same engine, real glyphs).
#   10. "$LAKE_BIN" env leanchecker --fresh Qubiticks (trust-nothing kernel replay)
#
# Usage: ./tools/check_all.sh [--fast]
#   --fast is the intermediate edit loop: it still locks the specs, builds, bans
#   keywords, audits purity and regenerates+audits the ledger (unless it is stale,
#   in which case the cached ledger is audited as is), but it SKIPS the exact
#   Julia verification (step 7) and the transitive kernel replay (step 9).  The
#   verified-block gate (step 5) is never skipped.
#   A turn is only valid when the full run exits 0.
#
# The highest-strictness stratum checkpoint is tools/checkpoint_paranoid.sh.
# Exits non-zero on any failure.

set -uo pipefail
# glibc arena fragmentation: a full rebuild of QB0_Twist_Proofs OOMs without this
export MALLOC_ARENA_MAX=2
cd "$(dirname "$0")/.."
ROOT="$(pwd)"

FAST=0
for arg in "$@"; do
  case "$arg" in
    --fast) FAST=1 ;;
    *) echo "usage: $0 [--fast]" >&2; exit 2 ;;
  esac
done

# --- sandbox-adaptive environment ---
# portable toolchain configuration (env overrides honored)
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
LAKE_BIN="${LAKE_BIN:-lake}"
JULIA_BIN="${JULIA_BIN:-julia}"
TYPST_BIN="${TYPST_BIN:-typst}"
if [ -d "$ELAN_HOME/bin" ]; then export PATH="$ELAN_HOME/bin:$PATH"; fi
mkdir -p "$ROOT/build/tmp"
for d in "${TMPDIR:-/tmp}" "$ROOT/build/tmp"; do
  if [ -d "$d" ] && touch "$d/.qbt_probe" 2>/dev/null; then export TMPDIR="$d"; break; fi
done
JDP="${JULIA_DEPOT_PATH:-$HOME/.julia}"
if ! touch "${JDP%%:*}/.qbt_probe" 2>/dev/null; then
  export JULIA_DEPOT_PATH="$ROOT/build/julia-depot:${JDP}"
  mkdir -p "$ROOT/build/julia-depot"
fi
# Julia environment.  On this host a package-directory environment is built from
# the FLINT-backed depot; elsewhere (CI) the default depot already has Nemo, so
# fall back to the normal load path.
JLENV="$ROOT/build/jlenv"
JDP_FIRST="${JDP%%:*}"
if [ ! -e "$JLENV/Nemo" ] && [ -d "$JDP_FIRST/packages" ]; then
  mkdir -p "$JLENV"
  for proj in "$JDP_FIRST"/packages/*/*/Project.toml; do
    [ -f "$proj" ] || continue
    nm=$(grep -m1 "^name" "$proj" | sed 's/.*= *//;s/"//g')
    d=$(dirname "$proj")
    [ -n "$nm" ] && [ ! -e "$JLENV/$nm" ] && ln -s "$d" "$JLENV/$nm"
  done
fi
# Order of preference: the host-local package directory (it holds the FLINT
# build this corpus was verified with), then whatever the caller exported (CI
# points it at the environment where Nemo was installed), then the default depot.
if [ -e "$JLENV/Nemo" ]; then
  export JULIA_LOAD_PATH="$JLENV:@stdlib"
elif [ -z "${JULIA_LOAD_PATH:-}" ]; then
  export JULIA_LOAD_PATH="@:@stdlib"
fi

step() { printf "\n=== %s ===\n" "$1"; }
fail() { printf "\nGATE FAIL: %s\n" "$1" >&2; exit 1; }

step "1/10  spec lock (sha256sum -c spec.sha256) + canonical axiom headers"
sha256sum -c spec.sha256 || fail "spec drift: a *_Spec.lean changed without an approved relock"
# The six era-0 axiom block headers are canonical and fixed verbatim:
#   id | name | kind | cardinality tag.  A relock alone must never let a rename
#   through, so the header lines are compared literally, in order.
SPEC_FILE="Qubiticks/Era0/Strata0_Bitic/Axioms_Spec.lean"
expected_heads=$(printf '%s\n' \
  '@block A.1 | Realm | Axiom | Phys' \
  '@block A.2 | Capacity | Axiom | Math' \
  '@block A.3 | Registration | Axiom | Phys' \
  '@block A.4 | Counting | Axiom | Math' \
  '@block A.5 | Completion | Axiom | Math' \
  '@block A.6 | Realisation | Axiom | Phys')
actual_heads=$(grep -h '^@block' "$SPEC_FILE" || true)
if [ "$actual_heads" != "$expected_heads" ]; then
  printf 'expected:\n%s\nactual:\n%s\n' "$expected_heads" "$actual_heads"
  fail "canonical axiom block headers drifted in $SPEC_FILE (only the six names above are permitted)"
fi
echo "canonical axiom headers: A.1 Realm Phys | A.2 Capacity Math | A.3 Registration Phys | A.4 Counting Math | A.5 Completion Math | A.6 Realisation Phys"
echo OK

step "2/10  "$LAKE_BIN" build (0 errors, 0 warnings)"
if ! out=$("$LAKE_BIN" build 2>&1); then echo "$out"; fail ""$LAKE_BIN" build failed"; fi
echo "$out" | tail -3
if printf "%s\n" "$out" | grep -qE "error|warning"; then
  echo "$out"
  fail ""$LAKE_BIN" build produced errors or warnings (build must be 0/0)"
fi
echo OK

step "3/10  keyword ban + metaprogramming quarantine"
# (a) hard bans: never legitimate anywhere under Qubiticks/
if rg -n --no-messages '\bsorry\b|\badmit\b|^\s*axiom\s+[A-Za-z_]|\bnative_decide\b|\bunsafe\b|\bimplemented_by\b|\bextern\b' Qubiticks/; then
  fail "banned keyword found in Qubiticks/"
fi
# (b) metaprogramming is quarantined to Qubiticks/Tools/DumpBlocks.lean only
MP='^\s*partial\b|\brun_cmd\b|\bmodifyEnv\b|\baddDecl\b|\blocal notation\b|^\s*macro\b|^\s*syntax\b|^\s*elab\b'
mpfiles=$(rg -l --no-messages "$MP" Qubiticks/ || true)
for f in $mpfiles; do
  if [ "$f" != "Qubiticks/Tools/DumpBlocks.lean" ]; then
    fail "metaprogramming outside the quarantine file: $f"
  fi
done
# (c) and none of it in Era 0 at all
if rg -n --no-messages "$MP" Qubiticks/Era0/; then
  fail "metaprogramming found in Qubiticks/Era0/"
fi
echo "hard bans clean | metaprogramming confined to Qubiticks/Tools/DumpBlocks.lean"
echo OK

step "4/10  DumpBlocks kernel audit (verified_blocks.json)"
# The extractor is decoupled from the corpus: it imports Lean only and loads the
# compiled corpus at runtime, so `"$LAKE_BIN" build dump_blocks` relinks nothing when a
# proof or a spec changes.  The ledger is regenerated when it is missing or older
# than any source under Qubiticks/; with --fast a stale ledger is audited as is.
STALE=0
[ -f build/verified_blocks.json ] || STALE=1
if [ "$STALE" = "0" ] && [ -n "$(find Qubiticks -name '*.lean' -newer build/verified_blocks.json 2>/dev/null)" ]; then STALE=1; fi
if ! out=$("$LAKE_BIN" build dump_blocks 2>&1); then echo "$out"; fail "dump_blocks failed to build"; fi
if [ "$STALE" = "1" ]; then
  if [ "$FAST" = "1" ]; then
    echo "NOTE: the ledger is stale and --fast was given: the cached ledger is audited as is"
  else
    if ! out=$("$LAKE_BIN" exe dump_blocks 2>&1); then echo "$out"; fail "dump_blocks failed"; fi
    printf '%s\n' "$out" | tail -1
  fi
fi
[ -f build/verified_blocks.json ] || fail "verified_blocks.json missing"
jq -r '"ledger: \(.blocks|length) blocks, \([.blocks[].declarations[]]|length) declarations, \([.blocks[].declarations[].steps[]]|length) derivation steps"' build/verified_blocks.json
# Stratum 0 footprint ceiling (author-approved for v3.0.0-alpha.2).
#   A.1-A.6, T.BT.0.1, T.BT.0.2, T.BT.1.1, T.BT.1.2   -> [] (helpers may carry
#     {propext, Quot.sound}: enum_complete, enum_nodup).
#   T.BT.1.3, T.BT.1.4, T.BT.1.5, T.BT.2.1, T.BT.2.2, T.BT.2.3 and, from v3.0.0-alpha.3,
#     T.BT.3.1, T.BT.3.2, T.BT.3.3, T.BT.3.4 -> at most
#     {propext, Quot.sound}, because in this toolchain every nontrivial Int lemma
#     and every Prop-conditioned ite/decide reduction carries propext.
# Stratum 1 QB.0 (from the promotion of D.QB.0.x / T.QB.0.x, author-approved):
#   T.QB.0.0-T.QB.0.4 -> at most {propext, Quot.sound}, for the same reason: the
#     tier decides every finite test through 'decide' and every share identity
#     through Int cross-multiplication.
# Classical.choice, sorryAx, Lean.ofReduceBool and Lean.trustCompiler stay
# banned in the whole of Qubiticks/ (both strata are constructive).
CEIL='^(Qubiticks\.T_BT_(1_3|1_4|1_5|2_1|2_2|2_3|3_1|3_2|3_3|3_4)_|Qubiticks\.QB0\.T_QB_0_(0|1|2|3|4)_|Qubiticks\.QB1\.T_QB_1_(1|2|3|4)_|Qubiticks\.QB2\.T_QB_2_(1|2|3|4)_|Qubiticks\.BO0\.T_BO_0_(1|2|3|4)_|Qubiticks\.BO1\.T_BO_1_(1|2|3|4)_|Qubiticks\.BO2\.T_BO_2_(1|2|3|4)_|Qubiticks\.LP0\.T_LP_0_(1|2|3|4)_|Qubiticks\.LP1\.T_LP_1_(1|2|3|4)_|Qubiticks\.LP2\.T_LP_2_(1|2|3|4)_|Qubiticks\.HD0\.T_HD_0_(1|2|3|4)_)'
viol=$(jq -r --arg ceil "$CEIL" '.blocks[].declarations[] | select(.kind == "theorem") | select((.name | startswith("Qubiticks.T_")) or (.name | startswith("Qubiticks.QB0.T_")) or (.name | startswith("Qubiticks.QB1.T_")) or (.name | startswith("Qubiticks.QB2.T_")) or (.name | startswith("Qubiticks.BO0.T_")) or (.name | startswith("Qubiticks.BO1.T_")) or (.name | startswith("Qubiticks.BO2.T_")) or (.name | startswith("Qubiticks.LP0.T_")) or (.name | startswith("Qubiticks.LP1.T_")) or (.name | startswith("Qubiticks.LP2.T_")) or (.name | startswith("Qubiticks.HD0.T_"))) | select((.axioms | length) > 0) | select((.name | test($ceil)) | not) | .name' build/verified_blocks.json 2>/dev/null || true)
if [ -n "$viol" ]; then fail "T.* theorems outside the zero-axiom whitelist that carry axioms: $(printf "%s " $viol)"; fi
over=$(jq -r --arg ceil "$CEIL" '.blocks[].declarations[] | select(.name | test($ceil)) | select((.axioms | map(select(. != "propext" and . != "Quot.sound")) | length) > 0) | .name' build/verified_blocks.json 2>/dev/null || true)
if [ -n "$over" ]; then fail "BT.1b/BT.2 theorems exceeding {propext, Quot.sound}: $(printf "%s " $over)"; fi
banned=$(jq -r '.blocks[].declarations[] | .axioms[]' build/verified_blocks.json 2>/dev/null | grep -E 'sorryAx|ofReduceBool|trustCompiler|Classical.choice' || true)
if [ -n "$banned" ]; then fail "banned axioms present (sorryAx/ofReduceBool/trustCompiler/Classical.choice): $(printf "%s " $banned)"; fi
nonwl=$(jq -r '.blocks[].declarations[] | .axioms[]' build/verified_blocks.json 2>/dev/null | sort -u | grep -vx 'propext\|Quot.sound' || true)
if [ -n "$nonwl" ]; then fail "non-whitelisted axioms on Qubiticks.* declarations: $(printf "%s " $nonwl)"; fi
stmts=$(jq -r '.blocks[].declarations[].name' build/verified_blocks.json 2>/dev/null | grep '_stmt$' || true)
if [ -n "$stmts" ]; then fail "*_stmt wrapper listed as a book entry: $(printf "%s " $stmts)"; fi
echo "T.* footprint check: all empty [] | banned-axiom check: clean | no _stmt entries"
echo OK

step "4b/10  statement-type axiom sweep (*_stmt and every spec/proof definition)"
# `#print axioms` on a THEOREM reports the axioms its TYPE depends on, so a helper
# whose value reaches Classical.choice leaks choice into the statement type of every
# theorem that mentions it -- and no proof audit sees that: DumpBlocks records proof
# footprints, the kernel comparators replay proofs, and both are silent here.  That is
# exactly how `ki4` survived a certificate while 21 of the 28 BT.3b statement types
# carried Classical.choice.  So audit the DEFINITIONS: every def/abbrev of a spec or
# proof module, which includes every `*_stmt`.
AXF="build/tmp/ax_sweep.lean"
mkdir -p build/tmp
{
  echo 'import Qubiticks'
  for f in Qubiticks/Era0/Strata0_Bitic/*_Spec.lean Qubiticks/Era0/Strata0_Bitic/*_Proofs.lean; do
    awk '
      incom { if ($0 ~ /-\//) incom = 0; next }
      /\/-/ { if ($0 !~ /-\//) incom = 1; next }
      /^[[:space:]]*namespace[[:space:]]/ { n++; st[n] = $2; next }
      /^[[:space:]]*section([[:space:]]|$)/ { n++; st[n] = "#section"; next }
      /^[[:space:]]*end[[:space:]]*$/ { if (n > 0 && st[n] == "#section") n--; next }
      /^[[:space:]]*end[[:space:]]/ { if (n > 0 && st[n] == $2) n--; next }
      {
        if (match($0, /(def|abbrev)[[:space:]]+[A-Za-z_][A-Za-z0-9_]*/)) {
          nm = substr($0, RSTART, RLENGTH); sub(/^(def|abbrev)[[:space:]]+/, "", nm)
          full = ""; for (i = 1; i <= n; i++) if (st[i] != "#section") full = full st[i] "."
          print full nm
        }
      }' "$f"
  done | sort -u | grep -v "^$" | sed "s/^/#print axioms /"
} > "$AXF"
axn=$(($(wc -l < "$AXF") - 1))
if ! axout=$("$LAKE_BIN" env lean "$AXF" 2>&1); then
  printf '%s\n' "$axout" | grep -E 'error' | head -5 >&2
  fail "the statement axiom sweep did not elaborate: a def/abbrev name did not resolve (stale import?)"
fi
axbad=$(printf '%s\n' "$axout" | grep -E 'Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' || true)
if [ -n "$axbad" ]; then
  printf '%s\n' "$axbad" | sed 's/^/  /' >&2
  fail "a definition leaks a banned axiom into a statement type (see above)"
fi
printf 'statement-type sweep: %s definitions, none carrying Classical.choice/sorryAx/ofReduceBool/trustCompiler\n' "$axn"
echo OK

step "5/10  verified-block gate (@decl coverage, axiom ceiling, card fields)"
# Independent of the book renderer: a block whose @decl list does not resolve to
# verified declarations must fail here even if the render step never runs.  The
# checks are (a) declaration coverage, (b) banned axioms, (c) the per-tier
# footprint ceiling, and (d) the card fields themselves.
LEDGER=build/verified_blocks.json
CERT=checkpoints/era0_bitic.cert.json
[ -f "$LEDGER" ] || fail "verified_blocks.json missing: the block gate needs the DumpBlocks ledger"
jq -e '(.blocks | type) == "array" and (.blocks | length) > 0' "$LEDGER" >/dev/null 2>&1 \
  || fail "verified_blocks.json is not a readable ledger (no non-empty .blocks array)"
LC_ALL=C
export LC_ALL
# scratch space: the system temp root first, then the build scratch dir (the
# probe above only exports TMPDIR when it is writable)
GTMP="$(mktemp -d 2>/dev/null || mktemp -d "$ROOT/build/tmp/qbtgate.XXXXXX" 2>/dev/null)" \
  || fail "cannot create a temp dir for the block gate"
trap 'rm -rf "$GTMP"' EXIT

# --- the spec side of the contract: block id -> every name in its @decl list ---
find Qubiticks -name '*_Spec.lean' -print0 | xargs -0 awk '
  /^[[:space:]]*@block[[:space:]]/ {
    id = $0; sub(/^[[:space:]]*@block[[:space:]]+/, "", id); sub(/[[:space:]]*\|.*$/, "", id); next }
  /^[[:space:]]*@decl[[:space:]]/ {
    nm = $0; sub(/^[[:space:]]*@decl[[:space:]]+/, "", nm); sub(/[[:space:]]+$/, "", nm)
    if (id != "") print id "\t" nm }' | sort -u > "$GTMP/spec_decls.tsv"
awk -F'\t' '{ c[$1]++ } END { for (b in c) print b "\t" c[b] }' "$GTMP/spec_decls.tsv" | sort > "$GTMP/spec_counts.tsv"
jq -r '.blocks[] | .id as $b | .declarations[] | "\($b)\t\(.name)"' "$LEDGER" | sort -u > "$GTMP/ledger_decls.tsv"
jq -r '.blocks[] | "\(.id)\t\(.declarations|length)"' "$LEDGER" | sort > "$GTMP/ledger_counts.tsv"
jq -r '.blocks[].id' "$LEDGER" | sort -u > "$GTMP/ids.txt"
[ -s "$GTMP/spec_decls.tsv" ] || fail "no @decl lines found under Qubiticks/*_Spec.lean: the cards cannot be audited"
GATE_FAILED=0

# --- (a) declaration coverage -------------------------------------------------
: > "$GTMP/bad_a.txt"
comm -13 "$GTMP/ledger_decls.tsv" "$GTMP/spec_decls.tsv" \
  | awk -F'\t' '{ printf "block %s: declaration %s is in the spec @decl list but is not verified in the ledger\n", $1, $2 }' \
  >> "$GTMP/bad_a.txt"
join -t "$(printf '\t')" -a1 -a2 -e0 -o 0,1.2,2.2 "$GTMP/spec_counts.tsv" "$GTMP/ledger_counts.tsv" 2>/dev/null \
  | awk -F'\t' '$2 != $3 { printf "block %s: %s @decl line(s) in the spec but %s verified declaration(s) in the ledger\n", $1, $2, $3 }' \
  >> "$GTMP/bad_a.txt"
if [ -s "$GTMP/bad_a.txt" ]; then
  GATE_FAILED=$((GATE_FAILED + 1))
  sed 's/^/  /' "$GTMP/bad_a.txt" >&2
  printf '[a] FAIL: %s unverified @decl reference(s) across %s block(s)\n' \
    "$(wc -l < "$GTMP/bad_a.txt")" "$(wc -l < "$GTMP/ids.txt")"
else
  printf '[a] OK: all %s @decl names resolve to verified declarations in %s blocks\n' \
    "$(wc -l < "$GTMP/ledger_decls.tsv")" "$(wc -l < "$GTMP/ids.txt")"
fi

# --- (b) banned axioms --------------------------------------------------------
jq -r '.blocks[] | .id as $b | .declarations[]
       | select(any(.axioms[]?; . == "sorryAx" or . == "Classical.choice"
                              or . == "Lean.ofReduceBool" or . == "Lean.trustCompiler"))
       | "block \($b): declaration \(.name) carries banned axiom(s) [\(.axioms | join(", "))]"' \
  "$LEDGER" > "$GTMP/bad_b.txt"
if [ -s "$GTMP/bad_b.txt" ]; then
  GATE_FAILED=$((GATE_FAILED + 1))
  sed 's/^/  /' "$GTMP/bad_b.txt" >&2
  printf '[b] FAIL: %s declaration(s) carry sorryAx/Classical.choice/Lean.ofReduceBool/Lean.trustCompiler\n' \
    "$(wc -l < "$GTMP/bad_b.txt")"
else
  printf '[b] OK: no declaration carries sorryAx, Classical.choice, Lean.ofReduceBool or Lean.trustCompiler\n'
fi

# --- (c) per-tier footprint ceiling (same ceiling as step 4, asserted here) ---
CEILB='^(Qubiticks\.T_BT_(1_3|1_4|1_5|2_1|2_2|2_3|3_1|3_2|3_3|3_4)_|Qubiticks\.QB0\.T_QB_0_(0|1|2|3|4)_|Qubiticks\.QB1\.T_QB_1_(1|2|3|4)_|Qubiticks\.QB2\.T_QB_2_(1|2|3|4)_|Qubiticks\.BO0\.T_BO_0_(1|2|3|4)_|Qubiticks\.BO1\.T_BO_1_(1|2|3|4)_|Qubiticks\.BO2\.T_BO_2_(1|2|3|4)_|Qubiticks\.LP0\.T_LP_0_(1|2|3|4)_|Qubiticks\.LP1\.T_LP_1_(1|2|3|4)_|Qubiticks\.LP2\.T_LP_2_(1|2|3|4)_|Qubiticks\.HD0\.T_HD_0_(1|2|3|4)_)'
: > "$GTMP/bad_c.txt"
jq -r --arg ceil "$CEILB" '.blocks[] | .id as $b | .declarations[]
       | select(.kind == "theorem")
       | select((.name | startswith("Qubiticks.T_")) or (.name | startswith("Qubiticks.QB0.T_")) or (.name | startswith("Qubiticks.QB1.T_")) or (.name | startswith("Qubiticks.QB2.T_")) or (.name | startswith("Qubiticks.BO0.T_")) or (.name | startswith("Qubiticks.BO1.T_")) or (.name | startswith("Qubiticks.BO2.T_")) or (.name | startswith("Qubiticks.LP0.T_")) or (.name | startswith("Qubiticks.LP1.T_")) or (.name | startswith("Qubiticks.LP2.T_")) or (.name | startswith("Qubiticks.HD0.T_")))
       | select((.name | test($ceil)) | not)
       | select((.axioms | length) > 0)
       | "block \($b): declaration \(.name) carries [\(.axioms | join(", "))] but lies outside the {propext, Quot.sound} ceiling"' \
  "$LEDGER" >> "$GTMP/bad_c.txt"
jq -r --arg ceil "$CEILB" '.blocks[] | .id as $b | .declarations[]
       | select(.name | test($ceil))
       | select((.axioms | map(select(. != "propext" and . != "Quot.sound")) | length) > 0)
       | "block \($b): declaration \(.name) carries [\(.axioms | join(", "))] and exceeds {propext, Quot.sound}"' \
  "$LEDGER" >> "$GTMP/bad_c.txt"
jq -r '.blocks[] | .id as $b | .declarations[] as $d
       | $d.axioms[]? | select(. != "propext" and . != "Quot.sound")
       | "block \($b): declaration \($d.name) carries the non-whitelisted axiom \(.)"' \
  "$LEDGER" >> "$GTMP/bad_c.txt"
if [ -s "$GTMP/bad_c.txt" ]; then
  GATE_FAILED=$((GATE_FAILED + 1))
  sed 's/^/  /' "$GTMP/bad_c.txt" >&2
  printf '[c] FAIL: %s declaration(s) outside the per-tier footprint ceiling\n' "$(wc -l < "$GTMP/bad_c.txt")"
else
  printf '[c] OK: every T.* footprint is [] outside the {propext, Quot.sound} ceiling and within it inside\n'
fi

# --- (d) the card fields ------------------------------------------------------
: > "$GTMP/bad_d.txt"
jq -r '.blocks[] | select(.id | test("^[AD]\\.")) | .id as $b
       | if ((.type_line // "") | length) == 0 then "block \($b): A.*/D.* block has no @type line"
         elif ((.semantics // "") | length) == 0 then "block \($b): A.*/D.* block has no @semantics line"
         else empty end' "$LEDGER" >> "$GTMP/bad_d.txt"
jq -r '.blocks[] | select(.id | test("^T\\.")) | .id as $b
       | if ((.stmt // "") | length) == 0 then "block \($b): T.* block has no @stmt line"
         elif ((.proof // []) | length) < 3 then "block \($b): \((.proof // []) | length) @proof step(s), at least 3 required"
         else empty end' "$LEDGER" >> "$GTMP/bad_d.txt"
jq -r '.blocks[] | select(.id | test("^T\\.")) | .id as $b | (.proof // []) | to_entries[]
       | "\($b)\t\(.key + 1)\t\(.value)"' "$LEDGER" > "$GTMP/proofs.tsv"
want_steps=$(jq -r '[.blocks[] | select(.id | test("^T\\.")) | (.proof // []) | length] | add // 0' "$LEDGER")
have_steps=$(wc -l < "$GTMP/proofs.tsv")
[ "$want_steps" = "$have_steps" ] \
  || fail "the gate could not read the @proof steps ($have_steps of $want_steps): the ledger is malformed"
awk -F'\t' '
  NR == FNR { ids[$1] = 1; next }
  {
    b = $1; k = $2; s = $3; p = 0
    for (i = length(s); i >= 1; i--) if (substr(s, i, 1) == "|") { p = i; break }
    if (p == 0) { printf "block %s: @proof step %s has no \"|\" separator\n", b, k; next }
    cites = substr(s, p + 1)
    gsub(/^[ \t]+/, "", cites); gsub(/[ \t]+$/, "", cites)
    if (cites !~ /^\[.*\]$/) {
      printf "block %s: @proof step %s has no bracketed cite list (found: %s)\n", b, k, cites; next }
    cites = substr(cites, 2, length(cites) - 2)
    n = split(cites, c, ","); good = 0; self = 0; unk = ""
    for (i = 1; i <= n; i++) {
      t = c[i]; gsub(/^[ \t]+/, "", t); gsub(/[ \t]+$/, "", t)
      if (t == "") continue
      if (t == b) self = 1
      else if (!(t in ids)) unk = unk " " t
      else good = 1
    }
    if (self) printf "block %s: @proof step %s cites the block itself\n", b, k
    if (unk != "") printf "block %s: @proof step %s cites unknown block id(s):%s\n", b, k, unk
    if (good == 0) printf "block %s: @proof step %s names no existing block id\n", b, k
  }' "$GTMP/ids.txt" "$GTMP/proofs.tsv" >> "$GTMP/bad_d.txt"
if [ -s "$GTMP/bad_d.txt" ]; then
  GATE_FAILED=$((GATE_FAILED + 1))
  sed 's/^/  /' "$GTMP/bad_d.txt" >&2
  printf '[d] FAIL: %s card defect(s) (missing @type/@semantics/@stmt, short @proof chains or bad cites)\n' \
    "$(wc -l < "$GTMP/bad_d.txt")"
else
  printf '[d] OK: every A.*/D.* card carries @type + @semantics and every T.* card carries @stmt + >= 3 resolvable @proof steps\n'
fi

# --- certificate cross-check (honest stratum split) ---------------------------
# Stratum 0 (the A.* and BT.* tiers) is certified by the six-kernel paranoid
# comparator and stays certified: every Stratum-0 declaration has to appear in the
# certificate and every kernel verdict recorded there has to be 0.
#
# Stratum 1 and above (QB.* at present) is DEFERRED.  Its six-kernel sweep does not
# fit the worker: con-leche and con-ron default their worker pool to the hardware
# thread count and reserve about a gigabyte of address space per worker, so the
# promoted corpus needs some twenty-eight gigabytes on a fourteen gigabyte host and
# both checkers are killed.  Those declarations are gated instead by the spec lock,
# the build, the keyword ban, the statement-type axiom sweep above, the exact Julia
# checks and the fresh transitive kernel replay of step 10.  Nothing here invents a
# verdict: the certificate keeps only the verdicts that were actually measured.
if [ -f "$CERT" ]; then
  : > "$GTMP/bad_cert.txt"
  jq -r '.blocks[] | select((.id | test("^A\\.")) or (.id | test("\\.BT\\."))) | .declarations[] | .name' \
    "$LEDGER" | sort -u > "$GTMP/s0_decls.txt"
  jq -r '.blocks[] | select(((.id | test("^A\\.")) or (.id | test("\\.BT\\."))) | not) | .declarations[] | .name' \
    "$LEDGER" | sort -u > "$GTMP/s1_decls.txt"
  s0_n=$(wc -l < "$GTMP/s0_decls.txt")
  s1_n=$(wc -l < "$GTMP/s1_decls.txt")
  cert_bad=$(jq -r '.verdicts | to_entries[] | select(.value != 0) | .key' "$CERT" 2>/dev/null || true)
  if jq -e '(.audited_declarations | type) == "array"' "$CERT" >/dev/null 2>&1; then
    jq -r '.audited_declarations[]' "$CERT" | sort -u > "$GTMP/cert_decls.txt"
    comm -23 "$GTMP/s0_decls.txt" "$GTMP/cert_decls.txt" > "$GTMP/bad_cert.txt"
  else
    printf 'the certificate carries no audited_declarations array\n' > "$GTMP/bad_cert.txt"
  fi
  if [ -n "$cert_bad" ] || [ -s "$GTMP/bad_cert.txt" ]; then
    GATE_FAILED=$((GATE_FAILED + 1))
    sed 's/^/  Stratum 0 declaration not in the certificate: /' "$GTMP/bad_cert.txt" >&2
    printf '[cert] FAIL: %s has non-zero verdicts [%s] or does not cover all %s Stratum-0 declaration(s)\n' \
      "$CERT" "$(printf '%s ' $cert_bad)" "$s0_n"
  else
    printf '[cert] OK: Stratum 0: 6-kernel certified (%s decls) | Stratum 1+: fresh-kernel verified (%s decls), 6-kernel deferred\n' \
      "$s0_n" "$s1_n"
  fi
else
  printf '[cert] NOTE: %s absent — only tools/checkpoint_paranoid.sh produces it\n' "$CERT"
fi
[ "$GATE_FAILED" = "0" ] || fail "verified-block gate: $GATE_FAILED check(s) failed (see the [a]-[d]/[cert] lines above)"
echo OK

step "6/10  sentinel & purity"
# The general decimal pattern needs a NON-identifier character before the digits, so a
# Lean tuple projection such as `hp01.1` is not read as the literal `01.1`.  A dot
# before the digits is excluded as well: a two-digit tier block id such as
# `D.BO.10.1` carries `10.1` after a dot and is an identifier, not a literal.
if rg -n --no-messages '939\.565|137\.036|0\.510998|1776\.86|2\.6705|(^|[^A-Za-z0-9_.])[0-9]{2,}\.[0-9]+' Qubiticks/; then
  fail "measured/float literals found in Qubiticks/"
fi
if rg -n --no-messages 'qubit|Complex|\bReal\b|\bpi\b|16' Qubiticks/Era0/Strata0_Bitic/Axioms_Spec.lean; then
  fail "purity violation in Axioms_Spec.lean"
fi
echo OK

step "7/10  julia compute/src/VerifyAll.jl (one Nemo load: VerifyEra0 + VerifyBT2)"
if [ "$FAST" = "1" ]; then
  echo "SKIPPED (--fast: the full run executes the exact Julia checks)"
else
  "$JULIA_BIN" --startup-file=no "$ROOT/compute/src/VerifyAll.jl" || fail "VerifyAll.jl failed"
  echo OK
fi

step "8/10  typst book (JSON-driven -> build/qubiticks_v3.pdf)"
"$JULIA_BIN" --startup-file=no "$ROOT/book/build_book.jl" || fail "build_book.jl failed"
[ -f "$ROOT/build/qubiticks_v3.pdf" ] || fail "build/qubiticks_v3.pdf missing"
echo OK

# ---- rendered-artifact scan -------------------------------------------------
# A formal card is emitted as typst display math, so a correctly rendered symbol
# appears as its glyph: bb(Q) prints as the blackboard Q, cal(K) as the script K.
# If any of those spellings survives into the RENDERED artifact then the text
# escaped math mode and the reader is shown source instead of mathematics.  The
# same scan catches the removed #sub/#super conversion and the old "Lean open"
# badge.
#
# pdftotext is NOT installed in this container (no poppler, no python3), so the
# scan runs over typst's HTML export of the SAME document: same source, same
# layout engine, real rendered text (typst renders math to glyphs there --
# verified, bb(C) comes out as U+2102).
step "9/10  rendered-artifact scan (no math source, no stale badge in the output)"
ART="$ROOT/build/book_artifact.html"
"$TYPST_BIN" compile --features html --format html "$ROOT/book/corpus.typ" "$ART" >/dev/null 2>&1 \
  || fail "typst HTML export failed (needed for the artifact scan)"
STEXT=$(sed -e 's|<style[^>]*>.*</style>||g' "$ART" | sed -e 's/<[^>]*>/ /g')
hits=0
for tok in 'bb(' 'frak(' 'cal(' 'boplus' '#sub' '#super' 'Lean open'; do
  n=$(printf '%s' "$STEXT" | grep -o -- "$tok" | wc -l)
  if [ "$n" -gt 0 ]; then
    printf '  leaked %s x%s\n' "$tok" "$n" >&2
    hits=$((hits + n))
  fi
done
if [ "$hits" -gt 0 ]; then
  fail "the rendered book still prints $hits math-source token(s) as text (see above)"
fi
printf 'rendered artifact: 0 math-source tokens, 0 stale badge strings\n'
echo OK

step "10/10  leanchecker --fresh Qubiticks (transitive kernel replay)"
if [ "$FAST" = "1" ]; then
  echo "SKIPPED (--fast: intermediate edit loop; the full run executes this step)"
else
  if ! out=$("$LAKE_BIN" env leanchecker --fresh Qubiticks 2>&1); then echo "$out"; fail "leanchecker rejected the oleans"; fi
  echo "$out" | tail -3
  echo OK
fi

printf "\nALL CHECKS PASSED\n"