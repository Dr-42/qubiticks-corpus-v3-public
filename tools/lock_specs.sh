#!/usr/bin/env bash
# lock_specs.sh — write spec.sha256 covering every Qubiticks/**/*_Spec.lean.
# Run only after explicit human approval of the spec changes.
set -euo pipefail
cd "$(dirname "$0")/.."
find Qubiticks -name '*_Spec.lean' | sort | xargs sha256sum > spec.sha256
echo "spec.sha256 locked ($(wc -l < spec.sha256) file(s)):"
cat spec.sha256
