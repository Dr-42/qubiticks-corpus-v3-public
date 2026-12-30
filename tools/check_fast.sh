#!/usr/bin/env bash
# check_fast.sh — fast single-module dev gate.
#
# Usage: tools/check_fast.sh <Module> [JuliaVerifier]
#   <Module>        module below Qubiticks, e.g.
#                     Era0.Strata1_Qubitic.QB1_Alg_Proofs
#                   (the leading "Qubiticks." is optional)
#   [JuliaVerifier] optional single verifier, e.g. VerifyQB1, VerifyQB1.jl
#                   or compute/src/VerifyQB1.jl
#
# What it runs:
#   0. import-isolation guard: QB1_Seal_Proofs is imported only by the umbrella
#      Qubiticks.lean, and QB1_Seal_Spec only by the umbrella and its proof
#      module; no leaf module imports the umbrella.  This is what guarantees
#      that editing BO/LP/HD never drags the 16 gauge-jet reflection proofs in.
#   1. "$LAKE_BIN" build Qubiticks.<Module> (cached oleans; 0 errors, 0 warnings).
#   2. hard keyword ban on the module's own source file.
#   3. targeted kernel axiom sweep over exactly the declarations owned by that
#      module: no sorryAx, Lean.ofReduceBool, Lean.trustCompiler or
#      Classical.choice, and every footprint ≤ {propext, Quot.sound}.
#   4. optionally that one Julia verifier (VerifyAll is refused; it runs all).
#
# What it does NOT run: spec.sha256, the DumpBlocks ledger and verified-block
# gate, the other Julia verifiers, leanchecker --fresh, the typst book and the
# rendered-artifact scan.  tools/check_all.sh is unchanged and remains the
# stratum-milestone / dev→master gate.

set -uo pipefail
# glibc arena fragmentation: a token rebuild of a proof module OOMs without it
export MALLOC_ARENA_MAX=2
cd "$(dirname "$0")/.."
ROOT="$(pwd)"

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "usage: $0 <Module> [JuliaVerifier]" >&2
  echo "  e.g. $0 Era0.Strata1_Qubitic.QB1_Alg_Proofs VerifyQB1" >&2
  exit 2
fi

MOD="${1#Qubiticks.}"
if [[ ! "$MOD" =~ ^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*$ ]]; then
  echo "check_fast: not a module name: $1" >&2
  exit 2
fi
FULL="Qubiticks.$MOD"
SRC="Qubiticks/${MOD//./\/}.lean"
if [ ! -f "$SRC" ]; then
  echo "check_fast: no such module source: $SRC" >&2
  exit 2
fi

VER="${2:-}"
if [ -n "$VER" ]; then
  case "$VER" in
    */*)  VPATH="$VER" ;;
    Verify*.jl) VPATH="compute/src/$VER" ;;
    Verify*)    VPATH="compute/src/$VER.jl" ;;
    *.jl)       VPATH="compute/src/$VER" ;;
    *)          VPATH="compute/src/Verify$VER.jl" ;;
  esac
  case "$VPATH" in
    compute/src/Verify*.jl) ;;
    *) echo "check_fast: not a corpus verifier: $VPATH (expected compute/src/VerifyXXX.jl)" >&2; exit 2 ;;
  esac
  if [ ! -f "$VPATH" ]; then
    echo "check_fast: no such Julia verifier: $VPATH" >&2
    exit 2
  fi
  if [ "$(basename "$VPATH")" = "VerifyAll.jl" ]; then
    echo "check_fast: VerifyAll.jl runs every verifier; pass the single requested one" >&2
    exit 2
  fi
fi

# --- sandbox-adaptive environment (same conventions as check_all.sh) ---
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
if [ -e "$JLENV/Nemo" ]; then
  export JULIA_LOAD_PATH="$JLENV:@stdlib"
elif [ -z "${JULIA_LOAD_PATH:-}" ]; then
  export JULIA_LOAD_PATH="@:@stdlib"
fi

fail() { printf "\nFAST GATE FAIL: %s\n" "$1" >&2; exit 1; }
step() { printf "\n=== %s ===\n" "$1"; }

now_ms() {
  if [ -n "${EPOCHREALTIME:-}" ]; then
    local t="$EPOCHREALTIME"
    local s="${t%%[.,]*}"
    local frac="${t#*[.,]}"
    printf '%d' "$(( 10#$s * 1000 + 10#${frac:0:3} ))"
  else
    printf '%d' "$(( SECONDS * 1000 ))"
  fi
}
T0=$(now_ms)

# --- 0. import isolation ------------------------------------------------------
step "0/4  import isolation (QB1_Seal stays out of BO/LP/HD edit paths)"
importers() {
  local mod="$1"
  grep -rlE --include='*.lean' "^[[:space:]]*import[[:space:]]+${mod//./\\.}([[:space:]]|\$)" Qubiticks Qubiticks.lean 2>/dev/null | sort -u || true
}
PROOF_MOD="Qubiticks.Era0.Strata1_Qubitic.QB1_Seal_Proofs"
SPEC_MOD="Qubiticks.Era0.Strata1_Qubitic.QB1_Seal_Spec"
proof_imp=$(importers "$PROOF_MOD")
if [ "$proof_imp" != "Qubiticks.lean" ]; then
  printf 'expected QB1_Seal_Proofs to be imported only by Qubiticks.lean, got:\n%s\n' "$proof_imp" >&2
  fail "QB1_Seal_Proofs import isolation broken"
fi
spec_imp=$(importers "$SPEC_MOD")
expected_spec=$(printf '%s\n' 'Qubiticks.lean' 'Qubiticks/Era0/Strata1_Qubitic/QB1_Seal_Proofs.lean' | sort -u)
if [ "$spec_imp" != "$expected_spec" ]; then
  printf 'expected QB1_Seal_Spec to be imported only by Qubiticks.lean and QB1_Seal_Proofs.lean, got:\n%s\n' "$spec_imp" >&2
  fail "QB1_Seal_Spec import isolation broken"
fi
umbrella_imp=$(importers "Qubiticks" | grep -v '^Qubiticks.lean$' || true)
if [ -n "$umbrella_imp" ]; then
  printf 'leaf modules importing the umbrella Qubiticks:\n%s\n' "$umbrella_imp" >&2
  fail "a leaf module imports the umbrella; transitive isolation cannot hold"
fi
echo "QB1_Seal_Proofs: only Qubiticks.lean | QB1_Seal_Spec: only Qubiticks.lean + QB1_Seal_Proofs.lean"
echo "no leaf module imports Qubiticks, so BO/LP/HD cannot reach either Seal module"
echo OK

# --- 1. module build ----------------------------------------------------------
step "1/4  "$LAKE_BIN" build $FULL (cached oleans; 0 errors, 0 warnings)"
if ! out=$("$LAKE_BIN" build "$FULL" 2>&1); then
  echo "$out"
  fail ""$LAKE_BIN" build $FULL failed"
fi
if printf '%s\n' "$out" | grep -qE "error|warning"; then
  echo "$out"
  fail ""$LAKE_BIN" build $FULL produced errors or warnings"
fi
printf '%s\n' "$out" | tail -2
echo OK

# --- 2. hard keyword ban on this source only ---------------------------------
step "2/4  hard keyword ban ($SRC)"
if rg -n --no-messages '\bsorry\b|\badmit\b|^\s*axiom\s+[A-Za-z_]|\bnative_decide\b|\bunsafe\b|\bimplemented_by\b|\bextern\b' "$SRC"; then
  fail "banned keyword found in $SRC"
fi
echo "hard keyword ban clean"
echo OK

# --- 3. targeted kernel axiom sweep over exactly this module's declarations --
step "3/4  targeted kernel axiom sweep ($FULL only)"
SWEEP="build/tmp/fast_axioms_$$.lean"
trap 'rm -f "$SWEEP"' EXIT
cat > "$SWEEP" <<EOF
import Lean
import $FULL

open Lean

run_cmd do
  let env ← getEnv
  let target : Name := \`$FULL
  let some idx := env.header.moduleNames.findIdx? (fun n => n == target)
    | throwError "fast gate: module {target} is not in the imported environment"
  let md := env.header.moduleData[idx]!
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for n in md.constNames do
    let axs ← Lean.collectAxioms n
    count := count + 1
    for a in axs do
      let s := a.toString
      if s != "propext" && s != "Quot.sound" then
        bad := bad.push s!"{n} [{s}]"
  IO.println s!"FAST_AXIOM_COUNT {count}"
  for b in bad do
    IO.println s!"FAST_AXIOM_BAD {b}"
EOF
if ! axout=$("$LAKE_BIN" env lean "$SWEEP" 2>&1); then
  printf '%s\n' "$axout" | head -20
  fail "the targeted axiom sweep did not elaborate for $FULL"
fi
axcount=$(printf '%s\n' "$axout" | sed -n 's/^FAST_AXIOM_COUNT //p' | tail -1)
if [ -z "$axcount" ]; then
  printf '%s\n' "$axout" | head -20
  fail "the targeted axiom sweep printed no declaration count for $FULL"
fi
axbad=$(printf '%s\n' "$axout" | grep '^FAST_AXIOM_BAD ' || true)
if [ -n "$axbad" ]; then
  printf '%s\n' "$axbad" | sed 's/^FAST_AXIOM_BAD /  /' >&2
  fail "a declaration in $FULL carries an axiom outside {propext, Quot.sound} (or a banned one)"
fi
printf 'module axiom sweep: %s declaration(s) owned by %s, footprints within {propext, Quot.sound}\n' "$axcount" "$FULL"
printf 'zero sorryAx / Classical.choice / Lean.ofReduceBool / Lean.trustCompiler\n'
echo OK

# --- 4. optional single Julia verifier ---------------------------------------
if [ -n "$VER" ]; then
  step "4/4  Julia verifier ($VPATH only)"
  if ! jout=$("$JULIA_BIN" --startup-file=no "$VPATH" 2>&1); then
    printf '%s\n' "$jout" | tail -30
    fail "$VPATH failed"
  fi
  printf '%s\n' "$jout" | tail -3
  echo OK
else
  step "4/4  Julia verifier (none requested; skipped)"
  echo "SKIPPED (pass a verifier name, e.g. VerifyQB1, to run exactly one)"
fi

T1=$(now_ms)
printf "\nFAST GATE PASSED: %s" "$FULL"
[ -n "$VER" ] && printf " + %s" "$(basename "$VPATH")"
printf "\nelapsed: %d ms\n" "$(( T1 - T0 ))"
