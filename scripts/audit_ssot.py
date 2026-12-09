#!/usr/bin/env python3
"""Self-contained SSOT integrity audit for `torus-physics`."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GRAF_LEAN_JSON = ROOT / "lean4" / "narzedzia" / "graf-aktualny-lean.json"
GRAF_SSOT_JSON = ROOT / "proof_graph" / "proof_graph_ssot.json"
PROOF_MD = ROOT / "proof_graph" / "PROOF_GRAPH.md"
CNAME_FILE = ROOT / "docs" / "CNAME"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(txt: str) -> str:
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    return txt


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
            for bad in ("@[extern", "implemented_by", "unsafe "):
                if bad in raw:
                    errors.append(f"Forbidden token {bad!r} in {f.relative_to(ROOT)}")
            cleaned = strip_lean_comments(raw)
            if re.search(r"\bsorry\b", cleaned):
                errors.append(f"Unclean `sorry` token in {f.relative_to(ROOT)}")

    graph = json.loads(GRAF_SSOT_JSON.read_text(encoding="utf-8"))
    edges = graph.get("krawedzie", [])
    nodes = graph.get("wezly", [])
    for k in edges:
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
