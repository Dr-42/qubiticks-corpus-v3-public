#!/usr/bin/env bash
# checkpoint_paranoid.sh — highest-strictness stratum checkpoint.
#
# Runs the trust-nothing stack before advancing strata or tagging:
#   1. regenerate the Challenge module from the SHA-locked *_Spec.lean files
#   2. sha256sum -c spec.sha256 (spec lock intact)
#   3. "$LAKE_BIN" build (solution + challenge)
#   4. "$LAKE_BIN" comparator --paranoid  (statement equality + permitted axioms, judged
#      by Lean's kernel plus leanchecker-paranoid, lean4lean, nanoda, con-leche
#      and con-ron, ON BOTH Challenge and Solution, with transitive definition
#      equality)
#   5. "$LAKE_BIN" env leanchecker --fresh Qubiticks (direct transitive kernel replay)
#   6. write checkpoints/era0_bitic.cert.json with every verdict
#
# "lake check --paranoid" was removed: it replayed the whole project through the
# same six kernels that step 4 already runs on Challenge and Solution, which
# doubled the wall clock without adding a checker.
#
# bwrap: lake's checker sandboxes the untrusted project with bubblewrap. In
# containers whose nested user namespaces are blocked bwrap cannot set up a uid
# map; the script detects that and uses the documented --inadvisably-no-sandbox
# fallback, never silently skipping a checker.
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd)"

# portable toolchain configuration (env overrides honored)
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
LAKE_BIN="${LAKE_BIN:-lake}"
JULIA_BIN="${JULIA_BIN:-julia}"
TYPST_BIN="${TYPST_BIN:-typst}"
if [ -d "$ELAN_HOME/bin" ]; then export PATH="$ELAN_HOME/bin:$PATH"; fi
mkdir -p build/tmp
for d in "${TMPDIR:-/tmp}" "$ROOT/build/tmp"; do
  if [ -d "$d" ] && touch "$d/.qbt_probe" 2>/dev/null; then export TMPDIR="$d"; break; fi
done

CERT=checkpoints/era0_bitic.cert.json
LOGDIR=build/checkpoint
mkdir -p "$LOGDIR"

echo "=== 0/6  bwrap sandbox probe ==="
if bwrap --ro-bind / / --dev /dev --proc /proc true 2>/dev/null; then
  SANDBOX=""
  SANDBOX_NOTE="bwrap sandbox active"
  echo "bwrap: usable (checker sandbox active)"
else
  SANDBOX="--inadvisably-no-sandbox"
  SANDBOX_NOTE="bwrap unusable in this container (unprivileged uid map denied); ran with --inadvisably-no-sandbox"
  echo "bwrap: NOT usable in this container (setting up uid map: permission denied)."
  echo "       Running the documented fallback: --inadvisably-no-sandbox (reported in the certificate)."
fi

echo
echo "=== 1/6  regenerate Challenge module from the locked specs ==="
./tools/gen_challenge.sh || { echo "FAILED: challenge generation"; exit 1; }
# gen_challenge.sh already prints its target count on the last stdout line; show
# the comparator's own view of the same set next to it, so a pruned challenge
# (a comparator.json or module that covers only part of the corpus) is visible
# in the log and gets carried into the certificate run. Print-only.
TARGETS=$(jq -r '.theorem_names | length' comparator.json)
STUBS=$(grep -c '^theorem' checkpoints/Challenge_Era0.lean || true)
echo "target count: $TARGETS theorem_names in comparator.json | $STUBS '^theorem' stubs in checkpoints/Challenge_Era0.lean"
if [ "$TARGETS" != "$STUBS" ]; then
  echo "WARNING: comparator.json and the Challenge module disagree on the target count"
fi

echo
echo "=== 2/6  spec lock ==="
sha256sum -c spec.sha256 || { echo "FAILED: spec drift"; exit 1; }

echo
echo "=== 3/6  "$LAKE_BIN" build (solution + challenge) ==="
"$LAKE_BIN" build 2>&1 | tail -3
"$LAKE_BIN" build Challenge_Era0 2>&1 | tail -3

echo
echo "=== 4/6  "$LAKE_BIN" comparator --paranoid ==="
"$LAKE_BIN" comparator --config comparator.json --paranoid $SANDBOX > "$LOGDIR/comparator.log" 2>&1
COMP_RC=$?
cat "$LOGDIR/comparator.log"
echo "comparator exit: $COMP_RC"

echo
echo "=== 5/6  "$LAKE_BIN" env leanchecker --fresh Qubiticks ==="
"$LAKE_BIN" env leanchecker --fresh Qubiticks > "$LOGDIR/leanchecker.log" 2>&1
LC_RC=$?
tail -5 "$LOGDIR/leanchecker.log"
echo "leanchecker exit: $LC_RC"

echo
echo "=== 6/6  write $CERT ==="
HEAD_SHA=$(git rev-parse HEAD 2>/dev/null || echo "uncommitted")
SPEC_SHA=$(sha256sum spec.sha256 | cut -d' ' -f1)
AUDITED=$(jq -r '[.blocks[].declarations[].name] | join(",")' build/verified_blocks.json)
KERNELS=$(grep -oE '^[A-Za-z0-9_ -]+kernel accepts the solution' "$LOGDIR/comparator.log" 2>/dev/null \
            | sed 's/ kernel accepts the solution//' | sed 's/^ *//;s/ *$//' | paste -sd, - || true)
jq -n \
  --arg head "$HEAD_SHA" \
  --arg spec "$SPEC_SHA" \
  --arg sandbox "$SANDBOX_NOTE" \
  --argjson comparator "$COMP_RC" \
  --argjson leanchecker "$LC_RC" \
  --arg kernels "$KERNELS" \
  --arg audited "$AUDITED" \
  --rawfile comp "$LOGDIR/comparator.log" \
  '{
     stratum: "Era0/Strata0_Bitic",
     git_head: $head,
     spec_sha256: $spec,
     sandbox: $sandbox,
     verdicts: {
       comparator_paranoid_exit: $comparator,
       leanchecker_fresh_exit: $leanchecker
     },
     note: "lake check --paranoid was removed: comparator --paranoid already runs all six kernels on Challenge and Solution, with transitive definition equality.",
     kernels_accepting_the_solution: (if $kernels == "" then [] else ($kernels | split(",")) end),
     audited_declarations: ($audited | split(",")),
     comparator_log: $comp
   }' > "$CERT"
jq -r '.verdicts' "$CERT"
echo "certificate: $CERT"

if [ "$COMP_RC" -ne 0 ] || [ "$LC_RC" -ne 0 ]; then
  echo "CHECKPOINT FAILED (see logs under $LOGDIR)"
  exit 1
fi
echo "CHECKPOINT PASSED"
