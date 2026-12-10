#!/usr/bin/env python3
"""Self-contained Zero-Trust & SSOT integrity audit for `torus-physics`."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GRAF_LEAN_JSON = ROOT / "lean4" / "narzedzia" / "graf-aktualny-lean.json"
GRAF_SSOT_JSON = ROOT / "proof_graph" / "proof_graph_ssot.json"
PROOF_MD = ROOT / "proof_graph" / "PROOF_GRAPH.md"
SPEC_FILE = ROOT / "lean4" / "TorusPhysics" / "Spec.lean"
SPEC_SHA_FILE = ROOT / "lean4" / "TorusPhysics" / "Spec.lean.sha256"
DOCS_SPEC_FILE = ROOT / "docs" / "Spec.lean"
DOCS_PROTOCOL_FILE = ROOT / "docs" / "PROOF_PROTOCOL.md"
CNAME_FILE = ROOT / "docs" / "CNAME"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(txt: str) -> str:
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    return txt


def strip_lean_strings(txt: str) -> str:
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', txt)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    errors: list[str] = []

    if not GRAF_LEAN_JSON.exists():
        print(f"ERROR: Missing {GRAF_LEAN_JSON}", file=sys.stderr)
        return 1

    lean_dump = json.loads(GRAF_LEAN_JSON.read_text(encoding="utf-8"))
    entries = lean_dump.get("twierdzenia", []) + lean_dump.get("zewnetrzne_twierdzenia", [])
    by_name: dict[str, dict] = {}
    for e in entries:
        name = e.get("nazwa", "")
        kind = e.get("rodzaj", "")
        by_name[name] = e
        if kind in {"aksjomat", "opaque"}:
            errors.append(f"Disallowed declaration kind {kind}: {name}")
        ax = set(e.get("axioms", []))
        if "sorryAx" in ax:
            errors.append(f"sorryAx detected in {name}")
        extra = ax - ALLOWED_AXIOMS
        if extra:
            errors.append(f"Custom/disallowed axioms {sorted(extra)} in {name}")

    lean_dirs = [
        ROOT / "lean4" / "LekcjaModulo",
        ROOT / "lean4" / "LanglandsFirstMainLemma",
        ROOT / "lean4" / "TorusPhysics",
    ]
    for d in lean_dirs:
        if not d.exists():
            continue
        for f in sorted(d.rglob("*.lean")):
            raw = f.read_text(encoding="utf-8")
            code = strip_lean_strings(strip_lean_comments(raw))
            for tok_name, pat in (
                ("sorry", r"\bsorry\b"),
                ("native_decide", r"\bnative_decide\b"),
                ("ofReduceBool", r"\bofReduceBool\b"),
                ("trustCompiler", r"\btrustCompiler\b"),
                ("@[extern", r"@\[extern\b"),
                ("implemented_by", r"\bimplemented_by\b"),
                ("axiom decl", r"^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b"),
                ("opaque decl", r"^\s*(?:(?:private|protected|noncomputable)\s+)*opaque\b"),
                ("unsafe decl", r"^\s*(?:(?:private|protected|noncomputable)\s+)*unsafe\b"),
                ("partial decl", r"^\s*(?:(?:private|protected|noncomputable)\s+)*partial\b"),
            ):
                if re.search(pat, code, flags=re.M):
                    errors.append(f"Forbidden token/declaration {tok_name!r} in {f.relative_to(ROOT)}")
            if d.name in {"LekcjaModulo", "TorusPhysics"} and re.search(
                r"^\s*import\s+(?:LekcjaModulo|TorusPhysics)\s*$", code, flags=re.M
            ):
                errors.append(
                    f"Safeguard C violation: leaf/sub-module {f.relative_to(ROOT)} imports umbrella module"
                )

    safeverify_f = ROOT / "lean4" / "narzedzia" / "SafeVerify.lean"
    if not safeverify_f.exists():
        errors.append("Missing lean4/narzedzia/SafeVerify.lean")
    else:
        sv_code = strip_lean_strings(strip_lean_comments(safeverify_f.read_text(encoding="utf-8")))
        for tok_name, pat in (
            ("sorry", r"\bsorry\b"),
            ("native_decide", r"\bnative_decide\b"),
            ("axiom decl", r"^\s*(?:(?:private|protected)\s+)*axiom\b"),
            ("opaque decl", r"^\s*(?:(?:private|protected)\s+)*opaque\b"),
            ("@[extern", r"@\[extern\b"),
            ("implemented_by", r"\bimplemented_by\b"),
        ):
            if re.search(pat, sv_code, flags=re.M):
                errors.append(f"Forbidden token {tok_name!r} in lean4/narzedzia/SafeVerify.lean")

    # Zero-Trust Frozen Spec.lean checks (SHA-256 baseline, pure Lean/Mathlib imports, docs mirror)
    if not SPEC_FILE.exists() or not SPEC_SHA_FILE.exists():
        errors.append("Missing Spec.lean or Spec.lean.sha256 under lean4/TorusPhysics/")
    else:
        expected_sha = SPEC_SHA_FILE.read_text(encoding="utf-8").strip().split()[0]
        actual_sha = sha256_file(SPEC_FILE)
        if actual_sha != expected_sha:
            errors.append(f"Spec.lean SHA-256 mismatch: expected {expected_sha}, got {actual_sha}")
        spec_cleaned = strip_lean_comments(SPEC_FILE.read_text(encoding="utf-8"))
        imports = re.findall(r"^\s*import\s+([^\s]+)", spec_cleaned, flags=re.M)
        if not imports:
            errors.append("Spec.lean has no import statements")
        for imp in imports:
            if not (imp == "Lean" or imp.startswith("Lean.") or imp == "Mathlib" or imp.startswith("Mathlib.")):
                errors.append(f"Spec.lean imports disallowed non-Mathlib module: {imp}")
        # Safeguard B: verify >= 9 calibrations, >= 28 Goal_* anchors, and Conjecture_* prefix separation
        cal_count = len(re.findall(r"^\s*theorem\s+", spec_cleaned, flags=re.M))
        goal_count = len(re.findall(r"^\s*def\s+Goal_", spec_cleaned, flags=re.M))
        conj_count = len(re.findall(r"^\s*def\s+Conjecture_", spec_cleaned, flags=re.M))
        if cal_count < 9:
            errors.append(f"Safeguard B: expected >= 9 Spec.lean calibration theorems, found {cal_count}")
        if goal_count < 28:
            errors.append(f"Safeguard B: expected >= 28 Spec.lean Goal_* targets, found {goal_count}")
        if conj_count < 7:
            errors.append(f"Safeguard B: expected >= 7 explicit Conjecture_* defs in Spec.lean, found {conj_count}")
        part7 = ROOT / "lean4" / "TorusPhysics" / "Part7_MillenniumAndEmergentConstants.lean"
        if not part7.exists():
            errors.append("Missing lean4/TorusPhysics/Part7_MillenniumAndEmergentConstants.lean")
        if not DOCS_SPEC_FILE.exists() or sha256_file(DOCS_SPEC_FILE) != actual_sha:
            errors.append("docs/Spec.lean missing or out of sync with lean4/TorusPhysics/Spec.lean")

    if not DOCS_PROTOCOL_FILE.exists():
        errors.append("Missing docs/PROOF_PROTOCOL.md mirror")

    graph = json.loads(GRAF_SSOT_JSON.read_text(encoding="utf-8"))
    edges = graph.get("krawedzie", [])
    nodes = graph.get("wezly", [])
    for k in edges:
        if k.get("typ") not in {"bezwarunkowe", "domino", "bridge"}:
            errors.append(f"Edge {k.get('id')} has invalid epistemic type: {k.get('typ')!r}")
        th = k.get("twierdzenie", "")
        e = by_name.get(th)
        if not e:
            errors.append(f"Edge {k.get('id')} references missing constant: {th}")
        elif e.get("rodzaj") != "twierdzenie":
            errors.append(f"Edge {k.get('id')} references non-theorem {th} ({e.get('rodzaj')})")
        rel_f = ROOT / k.get("plik", "")
        if not rel_f.exists():
            errors.append(f"Edge {k.get('id')} references missing file: {k.get('plik')}")
    for w in nodes:
        for th in w.get("twierdzenia", []):
            if th not in by_name:
                errors.append(f"Node {w.get('id')} references missing theorem: {th}")

    if not CNAME_FILE.exists() or CNAME_FILE.read_text(encoding="utf-8").strip() != "torusphysics.com":
        errors.append("docs/CNAME must equal 'torusphysics.com'")

    # Check relative links across all public Markdown files
    md_files = [
        ROOT / "README.md",
        ROOT / "TRANSITIONS.md",
        ROOT / "LEAN_MODULES.md",
        ROOT / "PROOF_PROTOCOL.md",
        ROOT / "CLAUDE.md",
        PROOF_MD,
        ROOT / "lean4" / "README.md",
        ROOT / "torus_engine" / "README.md",
    ]
    for mf in md_files:
        if not mf.exists():
            errors.append(f"Missing markdown file: {mf.relative_to(ROOT)}")
            continue
        txt = mf.read_text(encoding="utf-8")
        for m in re.finditer(r"\]\(([^)]+)\)", txt):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "#")):
                continue
            path_part = target.split("#")[0]
            resolved = (mf.parent / path_part).resolve()
            if not resolved.exists():
                errors.append(f"Broken relative link in {mf.relative_to(ROOT)}: {target}")

    # Zero /Users/ path leaks anywhere in tracked text files
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if any(part in {".git", ".lake", "__pycache__", ".pytest_cache"} for part in p.parts):
            continue
        if p.suffix.lower() in {".png", ".jpg", ".ico"} or p.name == "audit_ssot.py":
            continue
        try:
            content = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        if "/Users/" in content:
            errors.append(f"Local path leak '/Users/' found in {p.relative_to(ROOT)}")

    print(
        f"[SSOT Audit] Modules: {len(lean_dump.get('moduly', []))} (+{len(lean_dump.get('moduly_zewnetrzne', []))} ext), "
        f"Constants: {len(by_name)}, Nodes: {len(nodes)}, Edges: {len(edges)}/{len(edges)}, Errors: {len(errors)}"
    )
    if errors:
        for err in errors[:25]:
            print(f"  FAIL: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
