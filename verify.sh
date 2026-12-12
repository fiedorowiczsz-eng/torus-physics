#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== 1. Lean 4 Axiom, 0-sorry, Graph & Link Audit ==="
python3 "$ROOT/scripts/audit_ssot.py"

echo "=== 2. Executable NumPy Engine Tests (torus_engine) ==="
TMP_REPORT="$(mktemp -d)"
trap 'rm -f "$TMP_REPORT/engine.xml" && rmdir "$TMP_REPORT"' EXIT
PYTHONPATH="$ROOT" python3 -m pytest -q -p no:cacheprovider --junitxml="$TMP_REPORT/engine.xml" "$ROOT/torus_engine/tests"

echo "=== 3. Check release metadata, proof sources, publications and MCP ==="
python3 "$ROOT/scripts/verify_release.py" --junit "$TMP_REPORT/engine.xml"
python3 "$ROOT/scripts/test_release.py"
python3 "$ROOT/scripts/test_mcp.py"
node "$ROOT/scripts/test_mcp.mjs"
node "$ROOT/cloudflare_mcp/test_worker.mjs"
python3 "$ROOT/research/pcu-ii/check_examples.py"
python3 "$ROOT/research/pcu-ii/two_axis_control.py"
python3 "$ROOT/research/paper2/check_examples.py"

if [[ "${1:-}" != "--fast" ]]; then
  echo "=== 4. Full Lean 4 Compilation + SafeVerify Kernel Replay ==="
  (cd "$ROOT/lean4" && lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify && lake env .lake/build/bin/safeverify)
else
  echo "=== 4. Skipped 'lake build' + 'safeverify' (--fast mode) ==="
fi

echo "=== ALL CHECKS PASSED (0 sorry, 0 custom axioms, 100% PASS) ==="
