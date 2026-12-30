#!/usr/bin/env bash
# gen_challenge.sh — regenerate checkpoints/Challenge_Era0.lean (and the
# "theorem_names" array of comparator.json) from the SHA-locked *_Spec.lean
# files plus sorry-stubbed target theorem statements.
#
# DATA-DRIVEN: there is no hardcoded theorem allowlist anywhere in this script.
#
#   1. SPECS   := awk '{print $2}' spec.sha256        (topological order; a new
#                 locked spec is picked up automatically, nothing to edit)
#   2. DECLS   := every 'Qubiticks.<name>' appearing on a '^@decl ' line of those
#                 specs — the authoritative declaration inventory of the corpus
#   3. TARGETS := the subset of DECLS that is actually a THEOREM somewhere under
#                 Qubiticks/**/*.lean ('^theorem <short>').  These are the
#                 statements the six-kernel comparator must judge.
#
# The challenge carries the spec definitions/structures VERBATIM (each spec
# opens its own 'namespace Qubiticks ... end Qubiticks', so stripping the '^import '
# lines and concatenating the specs in spec.sha256 order yields a self-contained
# module) and every target theorem statement with a 'sorry' body.  No open
# definition holes: every name the statements mention is defined in the module.
#
# The last line of stdout is machine-greppable:
#   gen_challenge: wrote checkpoints/Challenge_Era0.lean (NNN target statements, MMM specs)
# A pruned challenge shows up as a wrong NNN.
set -euo pipefail
cd "$(dirname "$0")/.."

OUT=checkpoints/Challenge_Era0.lean
CMP=comparator.json
mkdir -p checkpoints

# scratch space: stay inside the repo (TMPDIR may be unwritable in a sandbox)
mkdir -p build/tmp
WORK=$(mktemp -d build/tmp/gen_challenge.XXXXXX)
trap 'rm -rf "$WORK"' EXIT

# ---------------------------------------------------------------------------
# 1. the locked specs, in spec.sha256 order (topological: each imports only
#    Axioms_Spec, and BT2_Continuum_Spec also imports BT1b_Flows_Spec)
# ---------------------------------------------------------------------------
mapfile -t SPECS < <(awk '{print $2}' spec.sha256)
NSPECS=${#SPECS[@]}
if [ "$NSPECS" -eq 0 ]; then
  echo "gen_challenge: FATAL: spec.sha256 lists no specs" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# 2. declaration inventory: every @decl annotation across the locked specs
# ---------------------------------------------------------------------------
: > "$WORK/decls"
for f in "${SPECS[@]}"; do
  if [ ! -f "$f" ]; then
    echo "gen_challenge: FATAL: spec.sha256 names a missing file: $f" >&2
    exit 1
  fi
  grep '^@decl ' "$f" >> "$WORK/decls" || true
done
sed 's/^@decl[[:space:]]*//; s/[[:space:]]*$//' "$WORK/decls" \
  | grep -v '^$' | LC_ALL=C sort -u > "$WORK/decls.sorted"
NDECLS=$(wc -l < "$WORK/decls.sorted")

# ---------------------------------------------------------------------------
# 3. every theorem short name declared under Qubiticks/ , with the first
#    file:line where it occurs.  Files are walked in a fixed (C-sorted) order
#    and the first occurrence per name wins — a name declared twice can never
#    produce two stubs.
# ---------------------------------------------------------------------------
: > "$WORK/thm_index"
while IFS= read -r f; do
  awk -v F="$f" '/^theorem[ \t]/{ print $2 "\t" F "\t" NR }' "$f" >> "$WORK/thm_index"
done < <(find Qubiticks -name '*.lean' -type f | LC_ALL=C sort)
# keep the first occurrence of each name (index is in file order, lines ascend)
awk -F'\t' '!seen[$1]++' "$WORK/thm_index" > "$WORK/thm_first"
awk -F'\t' '{print $1}' "$WORK/thm_first" | LC_ALL=C sort -u > "$WORK/thm_names"

# ---------------------------------------------------------------------------
# 4. TARGETS := DECLS whose short name matches a theorem declaration
# ---------------------------------------------------------------------------
: > "$WORK/targets"        # full names, one per line
while IFS= read -r full; do
  short=${full##*.}
  if grep -qxF "$short" "$WORK/thm_names"; then
    # A theorem whose FIRST declaration already sits inside a *_Spec.lean is
    # carried into the Challenge verbatim with the spec (section 5 concatenates
    # the specs as-is), so stubbing it would declare the same name twice.
    origin=$(awk -F'\t' -v s="$short" '$1 == s { print $2; exit }' "$WORK/thm_first")
    case "$origin" in
      *_Spec.lean) : ;;
      *) printf '%s\n' "$full" >> "$WORK/targets" ;;
    esac
  fi
done < "$WORK/decls.sorted"

: > "$WORK/emitted_short"
: > "$WORK/emitted_full"
: > "$WORK/excluded"

# print the verbatim signature of 'theorem <short>' starting at line <start>,
# cut at the proof, with a sorry body.
emit_stub() {
  awk -v short="$3" -v start="$2" '
    NR < start { next }
    state == 0 {
      if ($1 != "theorem" || $2 != short) next
      state = 1
    }
    state == 1 {
      if ($0 ~ /:= by[[:space:]]*$/) { print; print "  sorry"; state = 2; next }
      p = index($0, ":=")
      if (p > 0) { print substr($0, 1, p-1) ":= by sorry"; state = 2; next }
      print
      next
    }
  ' "$1"
}

# ---------------------------------------------------------------------------
# 5. emit the module
#                                                                             
# ONE MODULE PER SPEC.  Concatenating every spec into a single module is not
# equivalent to the solution: Lean shares structurally identical auxiliary
# declarations (the `_proof_1` terms that `by decide` produces for a structure
# field) only within a module, so in a merged module `qThree` borrows
# `qZero._proof_1` while in the solution -- where qZero lives in BT1b_Flows_Spec --
# it gets its own.  The comparator then reports "Const does not match between
# challenge and target 'Qubiticks.qThree'".  Emitting each spec as its own module,
# importing the previous one exactly as spec.sha256 orders them, reproduces the
# solution's module boundaries and the auxiliary naming with them.
# ---------------------------------------------------------------------------
CHSUB="checkpoints/Challenge_Era0"
rm -rf "$CHSUB"
mkdir -p "$CHSUB"
SPEC_I=0
PREV=""
for f in "${SPECS[@]}"; do
  SPEC_I=$((SPEC_I + 1))
  MOD=$(printf "S%02d" "$SPEC_I")
  {
    if [ -n "$PREV" ]; then echo "import Challenge_Era0.$PREV"; echo ""; fi
    echo "/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part $SPEC_I, generated from $f."
    echo ""
    echo "    Definitions and structures copied verbatim (import lines stripped)."
    echo "    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/"
    echo ""
    grep -v '^import ' "$f"
  } > "$CHSUB/$MOD.lean"
  PREV="$MOD"
done

{
  echo "import Challenge_Era0.$PREV"
  echo ""
  echo "/-!"
  echo "Era 0 • Strata 0 (Bitic) — CHALLENGE module (generated)."
  echo ""
  echo "The locked specs are carried by the part modules Challenge_Era0.S01 .."
  echo "S$SPEC_I, one per spec, each importing the previous one in spec.sha256 order;"
  echo "this module adds every target theorem statement verbatim with a sorry body."
  echo "Regenerate with tools/gen_challenge.sh; do not edit by hand."
  echo ""
  echo "Generated from spec.sha256 ($NSPECS specs) and the @decl annotations:"
  echo "one stub per @decl'd name that is a theorem under Qubiticks/."
  echo "-/"
  echo ""
  echo "/-! target theorem statements (verbatim signature, sorry body) -/"
  echo ""
  echo "namespace Qubiticks"
  nstub=0
  while IFS= read -r full; do
    short=${full##*.}
    if grep -qxF "$short" "$WORK/emitted_short"; then
      printf '%s\n' "$full: short name '$short' already emitted (duplicate declaration) — EXCLUDED" >> "$WORK/excluded"
      continue
    fi
    hit=$(awk -F'\t' -v s="$short" '$1 == s { print $2 " " $3; exit }' "$WORK/thm_first")
    if [ -z "$hit" ]; then
      printf '%s\n' "$full: no '^theorem $short' under Qubiticks/ — EXCLUDED" >> "$WORK/excluded"
      continue
    fi
    file=${hit% *}
    line=${hit##* }
    body=$(emit_stub "$file" "$line" "$short")
    if [ -z "$body" ]; then
      printf '%s\n' "$full: signature extraction at $file:$line produced nothing — EXCLUDED" >> "$WORK/excluded"
      continue
    fi
    # namespace wrapper: everything below Qubiticks.<sub> in the decl name needs
    # an explicit 'namespace <sub> ... end <sub>' here (only A2 exists today).
    rest=${full#Qubiticks.}
    sub=""
    if [[ "$rest" == *.* ]]; then sub=${rest%.*}; fi
    if [ -n "$sub" ]; then
      echo "namespace $sub"
    fi
    printf '%s\n' "$body"
    if [ -n "$sub" ]; then
      echo "end $sub"
    fi
    echo ""
    printf '%s\n' "$short" >> "$WORK/emitted_short"
    printf '%s\n' "$full" >> "$WORK/emitted_full"
    nstub=$((nstub + 1))
  done < "$WORK/targets"
  echo "end Qubiticks"
} > "$OUT.tmp"
mv "$OUT.tmp" "$OUT"

# ---------------------------------------------------------------------------
# 6. comparator.json — same data-driven list, other keys preserved verbatim.
# ---------------------------------------------------------------------------
if command -v jq > /dev/null 2>&1; then
  NAMES_JSON=$(jq -R -s 'split("\n") | map(select(length > 0))' "$WORK/emitted_full")
  jq --argjson names "$NAMES_JSON" '.theorem_names = $names' "$CMP" > "$CMP.tmp.$$"
  mv "$CMP.tmp.$$" "$CMP"
else
  echo "gen_challenge: WARNING: jq not found — $CMP left untouched" >&2
fi

# ---------------------------------------------------------------------------
# 7. report.  Nothing is dropped silently: exclusions go to stderr, and the
#    last stdout line is the greppable count.
# ---------------------------------------------------------------------------
if [ -s "$WORK/excluded" ]; then
  echo "gen_challenge: EXCLUDED targets (not emitted as stubs):" >&2
  sed 's/^/  /' "$WORK/excluded" >&2
fi
echo "gen_challenge: DECLS=$NDECLS TARGETS=$nstub EXCLUDED=$(wc -l < "$WORK/excluded")" >&2
echo "gen_challenge: wrote $OUT ($nstub target statements, $NSPECS specs)"
