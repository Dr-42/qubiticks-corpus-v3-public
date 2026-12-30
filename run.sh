#!/usr/bin/env bash
# run.sh — One-stop portable runner for Qubiticks Corpus v3.0.0
#
# Environment overrides (all optional):
#   ELAN_HOME         Path to elan root (default: $HOME/.elan)
#   LAKE_BIN          Path to lake executable (default: lake)
#   LEAN_NUM_THREADS  Lean worker threads (default: 4)
#   CPU_AFFINITY      Optional taskset CPU list, e.g. "0-2" (default: unset)
#   JULIA_BIN         Path to julia executable (default: julia)
#   JULIA_DEPOT_PATH  Julia depot path (default: $HOME/.julia)
#   JULIA_LOAD_PATH   Explicit Julia load path (auto-built via build/jlenv if unset)
#   TYPST_BIN         Path to typst executable (default: typst)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export LAKE_BIN="${LAKE_BIN:-lake}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export JULIA_BIN="${JULIA_BIN:-julia}"
export JULIA_DEPOT_PATH="${JULIA_DEPOT_PATH:-$HOME/.julia}"
export TYPST_BIN="${TYPST_BIN:-typst}"
if [ -d "$ELAN_HOME/bin" ]; then
  export PATH="$ELAN_HOME/bin:$PATH"
fi

run_pinned() {
  if [ -n "${CPU_AFFINITY:-}" ] && command -v taskset >/dev/null 2>&1; then
    taskset -c "$CPU_AFFINITY" "$@"
  else
    "$@"
  fi
}

ensure_julia_env() {
  if [ -n "${JULIA_LOAD_PATH:-}" ]; then
    export JULIA_LOAD_PATH
    return 0
  fi
  # Check if default Julia environment already has Nemo, JSON3, AbstractAlgebra
  if "$JULIA_BIN" --startup-file=no -e 'using Nemo, JSON3, AbstractAlgebra' >/dev/null 2>&1; then
    return 0
  fi
  local jdp_first="${JULIA_DEPOT_PATH%%:*}"
  local jlenv="$ROOT/build/jlenv"
  if [ -d "$jdp_first/packages" ]; then
    mkdir -p "$jlenv"
    for proj in "$jdp_first"/packages/*/*/Project.toml; do
      [ -f "$proj" ] || continue
      local nm d
      nm=$(grep -m1 "^name" "$proj" | sed 's/.*= *//;s/"//g')
      d=$(dirname "$proj")
      if [ -n "$nm" ] && [ ! -e "$jlenv/$nm" ]; then
        ln -s "$d" "$jlenv/$nm"
      fi
    done
    if [ -e "$jlenv/Nemo" ] && [ -e "$jlenv/JSON3" ] && [ -e "$jlenv/AbstractAlgebra" ]; then
      export JULIA_LOAD_PATH="$jlenv:@stdlib"
      return 0
    fi
  fi
  export JULIA_LOAD_PATH="@:@stdlib"
}

usage() {
  cat <<EOF
Qubiticks Corpus v3.0.0 — Portable Verification Runner

Usage:
  ./run.sh <command> [args]

Commands:
  help              Show this help message and environment overrides
  lock              Verify spec.sha256 checksums (94/94 locked specs)
  lean              Build Lean 4.36 corpus and run leanchecker --fresh Qubiticks
  julia             Run all 18 exact Nemo/FLINT Julia verifiers (VerifyAll.jl)
  book              Compile book/corpus.typ -> build/qubiticks_v3.0.0.pdf
                    (rebuilds corpus.typ from dist/verified_blocks.json if missing)
  card <SpecFile>   Validate a single *_Spec.lean card file (tools/check_card.jl)
  find <query>      Search theorems/definitions by name or id (tools/find_thm.py)
  all               Run the full 10-check verification gate (tools/check_all.sh)
  paranoid          Run six-kernel checkpoint on Stratum 0 (tools/checkpoint_paranoid.sh)

Environment Overrides:
  ELAN_HOME         (${ELAN_HOME})
  LAKE_BIN          (${LAKE_BIN})
  LEAN_NUM_THREADS  (${LEAN_NUM_THREADS})
  CPU_AFFINITY      (${CPU_AFFINITY:-unset})
  JULIA_BIN         (${JULIA_BIN})
  JULIA_DEPOT_PATH  (${JULIA_DEPOT_PATH})
  JULIA_LOAD_PATH   (${JULIA_LOAD_PATH:-auto})
  TYPST_BIN         (${TYPST_BIN})
EOF
}

cmd="${1:-help}"
shift || true

case "$cmd" in
  help|-h|--help)
    usage
    ;;
  lock)
    sha256sum -c spec.sha256
    ;;
  lean)
    export MALLOC_ARENA_MAX=2
    run_pinned "$LAKE_BIN" build
    run_pinned "$LAKE_BIN" env leanchecker --fresh Qubiticks
    ;;
  julia)
    ensure_julia_env
    "$JULIA_BIN" --startup-file=no compute/src/VerifyAll.jl
    ;;
  book)
    mkdir -p "$ROOT/build"
    if [ ! -f "$ROOT/book/corpus.typ" ]; then
      ensure_julia_env
      mkdir -p "$ROOT/build"
      if [ ! -f "$ROOT/build/verified_blocks.json" ] && [ -f "$ROOT/dist/verified_blocks.json" ]; then
        cp "$ROOT/dist/verified_blocks.json" "$ROOT/build/verified_blocks.json"
      fi
      "$JULIA_BIN" --startup-file=no book/build_book.jl
    else
      "$TYPST_BIN" compile --root "$ROOT" "$ROOT/book/corpus.typ" "$ROOT/build/qubiticks_v3.0.0.pdf"
    fi
    echo "Compiled: $ROOT/build/qubiticks_v3.0.0.pdf"
    ;;
  card)
    if [ "$#" -lt 1 ]; then
      echo "usage: ./run.sh card <SpecFile>" >&2
      exit 2
    fi
    ensure_julia_env
    "$JULIA_BIN" --startup-file=no tools/check_card.jl "$@"
    ;;
  find)
    if [ "$#" -lt 1 ]; then
      echo "usage: ./run.sh find <query>" >&2
      exit 2
    fi
    python3 tools/find_thm.py "$@"
    ;;
  all)
    ensure_julia_env
    export MALLOC_ARENA_MAX=2
    run_pinned ./tools/check_all.sh "$@"
    ;;
  paranoid)
    export MALLOC_ARENA_MAX=2
    run_pinned ./tools/checkpoint_paranoid.sh "$@"
    ;;
  *)
    echo "Unknown command: $cmd" >&2
    usage >&2
    exit 2
    ;;
esac
