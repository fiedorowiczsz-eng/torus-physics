#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== 1. Lean 4 Axiom, 0-sorry, Graph & Hygiene Audit ==="
python3 "$ROOT/scripts/audit_ssot.py"

echo "=== 2. Executable NumPy Engine Tests (silnik_modulo) ==="
PYTHONPATH="$ROOT" python3 -m pytest -q "$ROOT/silnik_modulo/tests"

if [[ "${1:-}" != "--fast" ]]; then
  echo "=== 3. Full Lean 4 Compilation (lake build) ==="
  (cd "$ROOT/LekcjaModulo" && lake build)
else
  echo "=== 3. Skipped 'lake build' (--fast mode) ==="
fi

echo "=== ALL CHECKS PASSED (0 sorry, 0 custom axioms, 100% PASS) ==="
