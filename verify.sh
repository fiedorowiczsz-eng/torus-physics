#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== 1. Lean 4 Axiom, 0-sorry, Graph & Link Audit ==="
python3 "$ROOT/scripts/audit_ssot.py"

echo "=== 2. Executable NumPy Engine Tests (torus_engine) ==="
PYTHONPATH="$ROOT" python3 -m pytest -q "$ROOT/torus_engine/tests"

if [[ "${1:-}" != "--fast" ]]; then
  echo "=== 3. Full Lean 4 Compilation + SafeVerify Kernel Replay ==="
  (cd "$ROOT/lean4" && lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify && lake env .lake/build/bin/safeverify)
else
  echo "=== 3. Skipped 'lake build' + 'safeverify' (--fast mode) ==="
fi

echo "=== ALL CHECKS PASSED (0 sorry, 0 custom axioms, 100% PASS) ==="
