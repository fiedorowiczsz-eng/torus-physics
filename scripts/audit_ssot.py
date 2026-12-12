#!/usr/bin/env python3
"""Self-contained Zero-Trust & SSOT integrity audit for `torus-physics`."""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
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
ALLOWED_EDGE_RELATIONS = {
    "dedukcja",
    "warunkowa",
    "most_strukturalny",
    "model_fizyczny",
    "kalibracja_kontrprzyklad",
}


def _parse_num_token(raw: str) -> Fraction | None:
    s = raw.strip().replace(",", ".").replace("−", "-")
    if not s:
        return None
    try:
        if "/" in s:
            parts = [p.strip() for p in s.split("/", 1)]
            num = Fraction(parts[0])
            den = Fraction(parts[1])
            if den == 0:
                return None
            return num / den
        return Fraction(s)
    except (ValueError, ZeroDivisionError):
        return None


def _safeguard_f_edge_errors(k: dict, e: dict, by_name: dict[str, dict]) -> list[str]:
    errs: list[str] = []
    eid = k.get("id", "?")
    rel = k.get("relacja")
    if rel not in ALLOWED_EDGE_RELATIONS:
        errs.append(f"Safeguard F: edge {eid} has missing/invalid relacja {rel!r}")
    wyp_lean = k.get("wypowiedz_lean")
    wyp_json = e.get("wypowiedz", "")
    if not wyp_lean or wyp_lean != wyp_json:
        errs.append(f"Safeguard F: edge {eid} has missing or drifted wypowiedz_lean vs graf-aktualny-lean.json")

    chunks = [wyp_json, e.get("wartosc") or ""]
    for u in e.get("stale_dowodu", []):
        ue = by_name.get(u)
        if ue:
            chunks.append(ue.get("wypowiedz", ""))
            if ue.get("wartosc"):
                chunks.append(ue["wartosc"])
    lean_corpus = "\n".join(chunks)
    lean_clean = re.sub(r"\(\s*(\d+)\s*:\s*[^)]+\)", r"\1", lean_corpus)

    lean_rationals: set[Fraction] = set()
    for m in re.finditer(r"(?<![A-Za-z0-9_])(-?\d+)\s*/\s*(\d+)(?![A-Za-z0-9_])", lean_clean):
        d = int(m.group(2))
        if d != 0:
            f = Fraction(int(m.group(1)), d)
            lean_rationals.add(f)
            lean_rationals.add(abs(f))
    for m in re.finditer(r"(?<![A-Za-z0-9_.])(-?\d+)(?![A-Za-z0-9_.])", lean_clean):
        f = Fraction(int(m.group(1)), 1)
        lean_rationals.add(f)
        lean_rationals.add(abs(f))
    for m in re.finditer(r"\b(\d+)\s+(\d+)\b", lean_clean):
        d = int(m.group(2))
        if d != 0:
            lean_rationals.add(Fraction(int(m.group(1)), d))

    fn_eval_by_arg: dict[Fraction, set[Fraction]] = {}
    for m in re.finditer(r"\(\s*(\d+\s*/\s*\d+)\s*\)\s*=\s*(-?\d+(?:\s*/\s*\d+)?)", lean_clean):
        arg_f = _parse_num_token(m.group(1))
        rhs_f = _parse_num_token(m.group(2))
        if arg_f is not None and rhs_f is not None:
            fn_eval_by_arg.setdefault(arg_f, set()).add(rhs_f)

    for field in ("etykieta_pl", "etykieta_en", "opis_pl", "opis_en"):
        raw_txt = str(k.get(field, ""))
        txt = re.split(r"(?:Kategoria|Category)\s+B\s*\(", raw_txt, maxsplit=1)[0]
        txt = re.sub(r"[≈~]\s*[-+]?\d+(?:[.,]\d+)?(?:/\d+)?", " ", txt)
        txt = re.sub(r"[-+]?\d+(?:[.,]\d+)?\s*%", " ", txt)
        txt = re.sub(r"(?:w|in)\s+E\d+\b", " ", txt)

        for m in re.finditer(
            r"\b([A-Za-z_][A-Za-z0-9_]*)\(\s*(\d+\s*/\s*\d+)\s*\)\s*=\s*(-?\d+(?:[.,]\d+)?(?:\s*/\s*\d+)?)",
            txt,
        ):
            arg_f = _parse_num_token(m.group(2))
            rhs_f = _parse_num_token(m.group(3))
            if arg_f is not None and rhs_f is not None:
                if rhs_f not in lean_rationals or (arg_f in fn_eval_by_arg and rhs_f not in fn_eval_by_arg[arg_f]):
                    errs.append(f"Safeguard F: edge {eid} ({field}) claims `{m.group(0)}`, ungrounded in Lean (`{e.get('nazwa')}`)")

        for m in re.finditer(r"=\s*(\d+\s*/\s*\d+)", txt):
            val_f = _parse_num_token(m.group(1))
            if val_f is not None and val_f not in lean_rationals:
                if re.search(r"j\(\s*1\s*/\s*5\s*\)", txt) or val_f not in {Fraction(1, 8)}:
                    errs.append(f"Safeguard F: edge {eid} ({field}) asserts `= {m.group(1)}`, ungrounded in Lean (`{e.get('nazwa')}`)")

        txt_no_tuples = re.sub(
            r"\(\s*-?\d+(?:\s*,\s*-?\d+)+\s*\)|\[\s*-?\d+(?:\s*,\s*-?\d+)+\s*\]|\{\s*-?\d+(?:\s*,\s*-?\d+)+\s*\}|\d+(?:,\d+){2,}[A-Za-z]*",
            " ",
            txt,
        )
        for m in re.finditer(r"(?<![A-Za-z0-9_.,])(\d+[.,]\d+)(?![A-Za-z0-9_]|[.,]\d)", txt_no_tuples):
            dec_f = _parse_num_token(m.group(1))
            if dec_f is not None and dec_f not in lean_rationals:
                errs.append(f"Safeguard F: edge {eid} ({field}) contains decimal `{m.group(1)}` ungrounded in Lean (`{e.get('nazwa')}`)")
    return errs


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
        if e and e.get("rodzaj") == "twierdzenie":
            errors.extend(_safeguard_f_edge_errors(k, e, by_name))
    for w in nodes:
        for th in w.get("twierdzenia", []):
            if th not in by_name:
                errors.append(f"Node {w.get('id')} references missing theorem: {th}")

    if not CNAME_FILE.exists() or CNAME_FILE.read_text(encoding="utf-8").strip() != "torusphysics.com":
        errors.append("docs/CNAME must equal 'torusphysics.com'")

    # Check relative links across all public Markdown files
    md_files = [
        ROOT / "README.md",
        ROOT / "DISCOVERY_THESIS.md",
        ROOT / "TORUS_PHYSICS_AI_BRIEFING.md",
        ROOT / "TRANSITIONS.md",
        ROOT / "LEAN_MODULES.md",
        ROOT / "PROOF_PROTOCOL.md",
        ROOT / "CLAUDE.md",
        ROOT / "AGENTS.md",
        PROOF_MD,
        ROOT / "lean4" / "README.md",
        ROOT / "torus_engine" / "README.md",
        ROOT / "papers" / "PAPER0_PRIMORDIAL_CREATION_UNIT.md",
        ROOT / "papers" / "PAPER1_UNIMODULAR_SKOLEM.md",
        ROOT / "papers" / "PAPER2_ABC_LOCAL_VS_PASTEN_WEDGE.md",
        ROOT / "papers" / "PAPER3_QUANTUM_GRAVITY_UNIFIED_ACTION.md",
        ROOT / "research" / "quantum-gravity" / "README.md",
        ROOT / "research" / "quantum-gravity" / "KRYTERIA.md",
        ROOT / "research" / "quantum-gravity" / "OSOBLIWOSCI.md",
        ROOT / "research" / "quantum-gravity" / "POMIARY.md",
        ROOT / "cloudflare_mcp" / "README.md",
        ROOT / "docs" / "QUANTUM_GRAVITY.md",
    ]
    for mf in md_files:
        if not mf.exists():
            errors.append(f"Missing markdown file: {mf.relative_to(ROOT)}")
            continue
        txt = mf.read_text(encoding="utf-8")
        for m in re.finditer(r"\]\(([^)]+)\)", txt):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path_part = target.split("#")[0]
            resolved = (mf.parent / path_part).resolve()
            if not resolved.exists():
                errors.append(f"Broken relative link in {mf.relative_to(ROOT)}: {target}")

    # Prune dependencies before walking a checkout and its build cache.
    excluded = {".git", ".lake", "__pycache__", ".pytest_cache", "node_modules", ".wrangler"}
    for folder, dirs, names in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in excluded]
        for name in names:
            p = Path(folder) / name
            if p.suffix.lower() in {".png", ".jpg", ".ico", ".pdf"} or p.name == "audit_ssot.py":
                continue
            if p.is_symlink():
                errors.append(f"Unexpected symlink in {p.relative_to(ROOT)}")
                continue
            try:
                content = p.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            if "/Users/" in content:
                errors.append(f"Local path leak '/Users/' found in {p.relative_to(ROOT)}")

    # Verify official A4 PDF publications (Papers 0-3) in both papers/ and docs/papers/
    pdf_names = (
        "paper0_primordial_creation_unit.pdf",
        "paper1_unimodular_skolem_lean4.pdf",
        "paper2_local_lifts_vs_pasten_derivatives_lean4.pdf",
        "paper3_quantum_gravity_unified_action_lean4.pdf",
    )
    for base_dir in ("papers", "docs/papers"):
        for pname in pdf_names:
            pfile = ROOT / base_dir / pname
            if not pfile.exists():
                errors.append(f"Missing official PDF: {base_dir}/{pname}")
                continue
            raw_pdf = pfile.read_bytes()
            if not raw_pdf.startswith(b"%PDF-"):
                errors.append(f"Invalid %PDF- header in {base_dir}/{pname}")
            if len(raw_pdf) <= 20000:
                errors.append(f"Suspiciously small PDF ({len(raw_pdf)} B): {base_dir}/{pname}")
            if b"/Users/" in raw_pdf:
                errors.append(f"Local /Users/ URI leak in binary PDF {base_dir}/{pname}")

    # Verify executable inline JS syntax & embedded JSON payloads on HTML docs
    node_bin = shutil.which("node")
    for h_rel in (
        "docs/index.html",
        "docs/paper.html",
        "docs/papers/paper1.html",
        "docs/papers/paper2.html",
        "docs/papers/paper3.html",
    ):
        hp = ROOT / h_rel
        if not hp.exists():
            errors.append(f"Missing HTML doc: {h_rel}")
            continue
        htxt = hp.read_text(encoding="utf-8")
        if h_rel == "docs/index.html":
            jm = re.search(
                r'<script[^>]*id="torusDataJson"[^>]*>(.*?)</script>',
                htxt,
                flags=re.S,
            )
            if not jm:
                errors.append("Missing torusDataJson script in docs/index.html")
            else:
                try:
                    dj = json.loads(jm.group(1))
                    if len(dj.get("wezly", [])) != len(nodes) or len(dj.get("krawedzie", [])) != len(edges):
                        errors.append("torusDataJson node/edge count mismatch")
                except Exception as exc:
                    errors.append(f"Invalid torusDataJson in docs/index.html: {exc}")
        if node_bin:
            for si, (attrs, body) in enumerate(
                re.findall(r"<script([^>]*)>(.*?)</script>", htxt, flags=re.S)
            ):
                if "application/json" in attrs:
                    continue
                with tempfile.NamedTemporaryFile(
                    "w", suffix=".js", encoding="utf-8", delete=True
                ) as tf:
                    tf.write(body)
                    tf.flush()
                    chk = subprocess.run(
                        [node_bin, "--check", tf.name],
                        capture_output=True,
                        text=True,
                    )
                    if chk.returncode != 0:
                        msg = (chk.stderr or "").strip().splitlines()[:3]
                        errors.append(f"JS syntax error in {h_rel} script#{si}: {msg}")
        worker_test = ROOT / "cloudflare_mcp" / "test_worker.mjs"
        if worker_test.exists():
            wt = subprocess.run(
                [node_bin, str(worker_test)],
                capture_output=True,
                text=True,
            )
            if wt.returncode != 0:
                msg = (wt.stderr or wt.stdout or "").strip().splitlines()[:3]
                errors.append(f"Cloudflare MCP Worker self-test failed: {msg}")
    deploy_test = ROOT / "cloudflare_mcp" / "deploy_cloudflare.py"
    if deploy_test.exists():
        dt = subprocess.run(
            [sys.executable, str(deploy_test), "--self-test"],
            capture_output=True,
            text=True,
        )
        if dt.returncode != 0:
            msg = (dt.stderr or dt.stdout or "").strip().splitlines()[:3]
            errors.append(f"Cloudflare deployer self-test failed: {msg}")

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
