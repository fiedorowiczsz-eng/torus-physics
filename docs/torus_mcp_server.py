#!/usr/bin/env python3
"""Zero-dependency Graph MCP Server for Torus Physics (Lekcja modulo).

Exposes the Lean 4 proof graph and declaration catalog over stdio MCP
(JSON-RPC 2.0, auto-detecting newline-delimited and Content-Length framing).
"""
from __future__ import annotations

from collections import defaultdict, deque
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time
import urllib.request
from typing import Any

LEGACY_VERSION = "2.5.0"
REMOTE_GRAPH_URL = "https://torusphysics.com/proof_graph_ssot.json"
REMOTE_BRIEFING_URL = "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md"
CACHE_TTL_SECONDS = 300
GITHUB_BLOB_BASE = "https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/"
ALLOWED_CLASSES = ("I", "II", "III", "IV")
LEAN_KINDS = {
    "twierdzenie": "theorem", "definicja": "definition", "typ": "type",
    "konstruktor": "constructor", "rekursor": "recursor",
}

# The published 2.5.0 graph predates the release block. Only that graph uses this snapshot.
LEGACY_VERIFICATION = {
    "lean_version": "v4.37.0-rc1 + Mathlib",
    "safeverify_theorems": 5012,
    "safeverify_modules": 99,
    "safeverify_replayed_constants": 2033,
    "safeguard_a_theorems": 344,
    "nanoda_checked_declarations": {
        "quantum_gravity_14_modules": 45455,
        "four_space_diversity_and_clock": 27310,
        "primordial_oscillator_self_sim": 17647,
        "chemistry_mappings_and_fine_structure": 29152,
        "koide_and_boyle_turok_zero_higgs": 28981,
        "weak_pmns_and_neutrinos": 20578,
        "nuclear_baryons_deuteron_and_dark_sector": 21676,
    },
    "sorry_ax": 0,
    "custom_axioms": 0,
    "authored_custom_structures": 0,
    "frozen_spec_sha256": "80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f",
    "numpy_tests": "54/54 PASS",
}

E140_STATEMENT = (
    "A complex-linear map on ℂ² belongs to SU(2) if and only if it preserves the norm and "
    "the full complex wedge Ω(u,v) for all pairs. The scalar interval 4|Ω|² loses the "
    "determinant phase. The map iI preserves the norm and interval but has determinant −1."
)

LEGACY_E140 = {
    "etykieta_en": "SU(2) code reconstruction from the norm and full complex wedge Ω",
    "etykieta_pl": "Rekonstrukcja SU(2) z normy i pełnej wartości zespolonej Ω",
    "opis_en": E140_STATEMENT,
    "opis_pl": (
        "Odwzorowanie zespolono-liniowe na ℂ² należy do SU(2) wtedy i tylko wtedy, gdy "
        "zachowuje normę i pełną zespoloną wartość klina Ω(u,v) dla każdej pary. Interwał "
        "4|Ω|² gubi fazę wyznacznika. Przekształcenie iI zachowuje normę i interwał, a ma "
        "wyznacznik −1."
    ),
    "intuicja_en": "Preserving Ω fixes the determinant to one. Preserving its magnitude leaves the phase free.",
    "intuicja_pl": "Zachowanie Ω wymusza wyznacznik równy jeden. Zachowanie modułu Ω pozostawia fazę dowolną.",
    "mech_en": (
        "Evaluate the full wedge on the standard basis to recover the determinant. Use "
        "the norm identities to recover the SU(2) coefficients."
    ),
}

LEGACY_E141_MECHANISM = (
    "E141 proves a resource bound for nested applications of Q. E140 separately "
    "characterizes SU(2) by preservation of the norm and full complex wedge Ω."
)

POSTULATE_SUMMARY = {
    "postulate_title": "Fundamental Postulate — The Primordial Creation Unit",
    "author": "Szymon Fiedorowicz",
    "statement_en": (
        "The Primordial Creation Unit postulates two complex amplitudes in ℂ² evolving by "
        "a reversible quadrature rule Q. The project studies which mathematical and "
        "physical models can be built from this rule and the canonical wedge Ω(u,v) = "
        "u₁v₂ − u₂v₁."
    ),
    "epistemic_boundaries": (
        "Lean checks the stated implications under their hypotheses. The abc conjecture, "
        "GRH and P vs NP remain open. Deriving physical 3+1D spacetime remains a research "
        "programme. The lattice is a postulate. Spatial coupling is not derived from the "
        "single-site rule. OpenWave admitted Torus Physics for testing as TorPhy (M12) on 13 December 2026. OpenWave closed M12.1 on 15 December 2026 after two implementations reproduced one longitudinal frequency on the specified initial state. All 31 criteria were still untested in-platform on 15 December 2026. The author’s "
        "criteria mapping carries no platform score or external endorsement."
    ),
    "mathematics_and_complexity_highlights": [
        "E140. " + E140_STATEMENT,
        "E67 gives a finite single-pass zero test for the specified unimodular recurrence.",
        "E130 separates local and global determinant images on 3 + 13 = 16.",
        (
            "E127–E131 study determinant representations and arithmetic examples. They "
            "leave the general complexity questions open."
        ),
    ],
    "physics_and_spacetime_highlights": [
        "The interval 4|Ω|² is positive exactly when Ω ≠ 0.",
        "E137 studies a tetrahedron and a Schur signature criterion under specified couplings.",
        (
            "E138 uses an internal reference to detect a common phase shift invisible to "
            "a single Bloch readout."
        ),
        "E141 relates nested executions of Q to the number of host ticks.",
        "E150–E158 describe weak, nuclear and dark-sector models in the author’s OpenWave mapping.",
    ],
    "quantum_gravity_spotlight": {
        "paper": "Paper 3 — Quantum Gravity",
        "summary": (
            "The model relates the weak-field detector and two-mass clock couplings "
            "through one stiffness parameter."
        ),
        "highlights": [
            "E132–E133 treat two-pulse detectors and two-mass entanglement.",
            "E134–E135 compare singular and regularized tidal behaviour.",
            "E136 connects the detector and clock couplings in the chosen action.",
        ],
        "scope_note": (
            "The calculation uses linearized modes and a prescribed core profile. "
            "Nonlinear backreaction remains open."
        ),
    },
    "next_steps_trajectory": (
        "Test physical predictions and investigate which additional assumptions are "
        "needed to obtain spatial dynamics."
    ),
}

BASE_LINKS = {
    "website": "https://torusphysics.com/",
    "openwave_criteria_mapping": "https://torusphysics.com/#openwave",
    "remote_mcp": "https://torusphysics.com/mcp",
    "openapi_spec": "https://torusphysics.com/openapi.json",
    "paper0_pdf": "https://torusphysics.com/papers/paper0_primordial_creation_unit.pdf",
    "paper0_web": "https://torusphysics.com/paper.html",
    "paper1_pdf": "https://torusphysics.com/papers/paper1_unimodular_skolem_lean4.pdf",
    "paper2_pdf": "https://torusphysics.com/papers/paper2_local_lifts_vs_pasten_derivatives_lean4.pdf",
    "paper3_pdf": "https://torusphysics.com/papers/paper3_quantum_gravity_unified_action_lean4.pdf",
    "ai_briefing": "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md",
    "github": "https://github.com/fiedorowiczsz-eng/torus-physics",
    "email": "torusphysics@gmail.com",
    "x_twitter": "https://x.com/TorusPhysics",
}

CATALOG_LINKS = {
    "pcu_ii": "https://torusphysics.com/papers/pcu-ii.html",
    "paper2_supplement": "https://torusphysics.com/papers/paper2-supplement.html",
    "comparisons": "https://torusphysics.com/papers/comparisons.html",
    "proof_catalog": "https://torusphysics.com/proof-catalog.html",
    "ring": "https://torusphysics.com/ring.html",
}

CATALOG_MATHEMATICS = [
    (
        "The Paper 2 supplement treats 32 + 49 = 81. Both determinant images are 3024ℤ, "
        "yet a particular lift extends exactly when 20 divides its parameter."
    ),
    (
        "The comparison results keep Conjecture_SourceBound, Conjecture_SourceGRH, lower "
        "and compile as hypotheses where required."
    ),
]

PCU_II_SCOPE = (
    "PCU II keeps Q as the Paper 0 rule. Exact preservation of Ω forces complex "
    "linearity. Adding norm preservation and exchange symmetry selects the quadrature "
    "family Q with a free angle. A different hypothesis preserves the norm and all "
    "pairwise intervals and fixes the relative phase advance. It permits two actions on "
    "Bloch readouts, represented by Q and antiunitary F. F conjugates Ω, so E140 excludes "
    "it. F cannot act as a universal deterministic gate on an unknown qubit. The "
    "tetrahedron is a geometry of readouts. The counter uses a supplied register and "
    "increment operation."
)


def _candidate_graph_paths() -> list[Path]:
    here = Path(__file__).resolve().parent
    cands: list[Path] = []
    env_p = os.environ.get("TORUS_GRAPH_JSON", "").strip()
    if env_p:
        cands.append(Path(env_p))
    cands.extend([
        here / "../proof_graph/proof_graph_ssot.json",
        here / "./proof_graph_ssot.json",
        here / "../docs/proof_graph_ssot.json",
        here / "../wydanie-przyczynowe/GRAF_POKRYC_I_WYNIKAN_LEAN.json",
    ])
    return [p.resolve() for p in cands]


def _release_version(graph: dict[str, Any]) -> str:
    return graph.get("release", {}).get("version", LEGACY_VERSION)


def _proof_search_rows(rows: list[dict[str, Any]]) -> list[tuple]:
    # Folding the full Lean signatures and bilingual text on each query is
    # much costlier than scanning the compact declaration names.
    fields = ("id", "opis_en", "opis_pl", "modul", "plik", "group", "wypowiedz")
    return [
        (row, row.get("id", "").lower(), row["twierdzenie"].lower(),
         row.get("etykieta_en", "").lower(), row.get("etykieta_pl", "").lower(),
         " ".join(row.get(field, "") for field in fields).lower(),
         tuple(dep.lower() for dep in row.get("dependencies", [])))
        for row in rows
    ]


class _Graph(dict):
    """Keep the lookup tables on this snapshot, outside its JSON payload."""

    def __init__(self, raw: dict[str, Any]):
        super().__init__(raw)
        self.by_id = defaultdict(list)
        self.by_name = defaultdict(list)
        self.declarations = []
        self.edge_search = _proof_search_rows(raw.get("krawedzie", []))
        self.catalog_search = _proof_search_rows(raw.get("proof_catalog", []))
        self.node_search = [
            (w, " ".join([
                w["id"], w.get("tytul_en", ""), w.get("tytul_pl", ""),
                w.get("podtytul_en", ""), w.get("podtytul_pl", ""),
                " ".join(w.get("twierdzenia", [])),
            ]).lower())
            for w in raw.get("wezly", [])
        ]
        inline = set()
        for row in raw.get("krawedzie", []) + raw.get("proof_catalog", []):
            name = row["twierdzenie"]
            inline.add(name)
            self.by_name[name.lower()].append(row)
            if "id" in row:
                self.by_id[row["id"].lower()].append(row)

        # Index rows are [name, module, line, kind, type, axioms]. They all
        # participate in search. An existing edge or catalog entry owns its
        # exact name for proof lookup, including its original source range.
        index = raw.get("declaration_index", [])
        if len(index) != raw.get("release", {}).get("declarations", len(index)):
            raise ValueError("Declaration index does not match the graph release")
        for row in index:
            name, module = row[:2]
            lower_name = name.lower()
            self.declarations.append((lower_name, module.lower(), row, name in inline))
            if name not in inline:
                self.by_name[lower_name].append({"twierdzenie": name, "index_row": row})

    def proof_matches(self, key: str) -> list[dict[str, Any]]:
        q = key.lower()
        if q in self.by_id:
            return self.by_id[q]
        if q in self.by_name:
            hits = self.by_name[q]
            return [r for r in hits if r["twierdzenie"] == key] or hits
        return [
            row for name, rows in self.by_name.items() for row in rows
            if q in name or q in row.get("etykieta_en", "").lower()
            or q in row.get("etykieta_pl", "").lower()
        ]

    def search_declarations(self, key: str, limit: int) -> list[dict[str, Any]]:
        q = key.lower()
        exact, folded, partial, modules = [], [], [], []
        for name, module, row, inline in self.declarations:
            if row[0] == key:
                group = exact
            elif name == q:
                group = folded
            elif q in name:
                group = partial
            elif q in module:
                group = modules
            else:
                continue
            if len(group) < limit:
                group.append((row, inline))
            if len(exact) >= limit:
                break
        hits = (exact + folded + partial + modules)[:limit]
        return [_declaration_brief(row, inline) for row, inline in hits]


def _normalize_graph(raw: dict[str, Any]) -> dict[str, Any]:
    legacy = _release_version(raw) == LEGACY_VERSION
    for w in raw.get("wezly", []):
        w.setdefault("tytul_en", w.get("tytul") or w.get("tytul_pl") or w["id"])
        w.setdefault("podtytul_en", w.get("podtytul") or w.get("podtytul_pl") or "")
        w.setdefault("autorska_klasa", "")
    for k in raw.get("krawedzie", []):
        plik = k.get("plik", "")
        if plik.startswith("LekcjaModulo/"):
            plik = "lean4/" + plik[len("LekcjaModulo/"):]
        k["plik"] = plik
        k.setdefault("etykieta_en", k.get("etykieta") or k.get("etykieta_pl") or "")
        k.setdefault("opis_en", k.get("opis") or k.get("opis_pl") or "")
        k.setdefault("mech_en", k.get("mech_pl") or "")
        k.setdefault("autorska_klasa", "")
        # Correct the legacy presentation without changing any Lean payload.
        if k["id"] == "E140" and (legacy or "4D & τ²" in k["etykieta_en"]):
            k.update(LEGACY_E140)
        if k["id"] == "E141" and legacy:
            k["mech_en"] = LEGACY_E141_MECHANISM
    return _Graph(raw)


def load_graph() -> dict[str, Any]:
    for path in _candidate_graph_paths():
        if path.is_file():
            data = json.loads(path.read_text(encoding="utf-8"))
            return _normalize_graph(data)
    # Only the standalone download expires. Explicit paths and bundled graphs
    # remain pinned and fully offline, including older releases.
    cache_path = Path.home() / ".cache" / "torus-physics" / "proof_graph_ssot.json"
    if cache_path.is_file() and 0 <= time.time() - cache_path.stat().st_mtime < CACHE_TTL_SECONDS:
        return _normalize_graph(json.loads(cache_path.read_bytes()))
    try:
        with urllib.request.urlopen(REMOTE_GRAPH_URL, timeout=20) as resp:
            raw_bytes = resp.read()
    except OSError:
        if not cache_path.is_file():
            raise
        graph = _normalize_graph(json.loads(cache_path.read_bytes()))
        print(f"Offline: using expired graph cache for release {_release_version(graph)}", file=sys.stderr)
        return graph
    graph = _normalize_graph(json.loads(raw_bytes))
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache_path.parent) as tmp:
        staged = Path(tmp) / cache_path.name
        staged.write_bytes(raw_bytes)
        staged.replace(cache_path)
    return graph


def _briefing_text(graph: dict[str, Any], text: str = "") -> str:
    # Pages and the graph can switch versions at different times. The old
    # briefing also contained the scalar-only reading of E140.
    version = _release_version(graph)
    has_catalog_link = any(url.rsplit("/", 1)[1] in text for url in CATALOG_LINKS.values())
    tag = re.search(r"\b(?:release|torus physics)\s+v?(\d+\.\d+\.\d+)\b", text, re.I)
    matches = tag[1] == version if tag else version in re.findall(r"\b\d+\.\d+\.\d+\b", text)
    if matches and (version != LEGACY_VERSION or not has_catalog_link):
        return text
    return json.dumps(
        {
            "postulate": tool_postulate_and_overview(graph, {}),
            "stats": graph.get("statystyki", {}),
        },
        ensure_ascii=False,
        indent=2,
    )


def _load_briefing_text(graph: dict[str, Any]) -> str:
    here = Path(__file__).resolve().parent
    cands = [
        here / "../TORUS_PHYSICS_AI_BRIEFING.md",
        here / "./TORUS_PHYSICS_AI_BRIEFING.md",
        here / "../docs/TORUS_PHYSICS_AI_BRIEFING.md",
        here / "../publikacja/TORUS_PHYSICS_AI_BRIEFING.md",
    ]
    for p in cands:
        rp = p.resolve()
        if rp.is_file():
            return _briefing_text(graph, rp.read_text(encoding="utf-8"))
    try:
        with urllib.request.urlopen(REMOTE_BRIEFING_URL, timeout=15) as resp:
            return _briefing_text(graph, resp.read().decode("utf-8"))
    except Exception:
        return _briefing_text(graph)


def _node_brief(w: dict[str, Any]) -> dict[str, Any]:
    return {
        "id": w["id"],
        "band": w.get("pas"),
        "status": w.get("status"),
        "original_class": w.get("autorska_klasa", ""),
        "title_en": w.get("tytul_en"),
        "title_pl": w.get("tytul_pl"),
        "subtitle_en": w.get("podtytul_en"),
        "causal_intuition_en": w.get("intuicja_en", ""),
        "causal_intuition_pl": w.get("intuicja_pl", ""),
        "theorems": w.get("twierdzenia", []),
    }


def _source_url(file: str, line: int | None) -> str:
    return GITHUB_BLOB_BASE + file + (f"#L{line}" if line else "")


def _edge_brief(k: dict[str, Any], nodes_by_id: dict[str, dict[str, Any]]) -> dict[str, Any]:
    lin = k.get("linia") or None
    z_node = nodes_by_id.get(k["z"], {})
    do_node = nodes_by_id.get(k["do"], {})
    return {
        "id": k["id"],
        "from": k["z"],
        "from_title": z_node.get("tytul_en", k["z"]),
        "to": k["do"],
        "to_title": do_node.get("tytul_en", k["do"]),
        "bidirectional": bool(k.get("bidirectional")),
        "type": k.get("typ"),
        "relation": k.get("relacja"),
        "original_class": k.get("autorska_klasa", ""),
        "label_en": k.get("etykieta_en"),
        "label_pl": k.get("etykieta_pl"),
        "theorem": k.get("twierdzenie"),
        "file": k.get("plik"),
        "line": lin,
        "github_url": _source_url(k.get("plik", ""), lin),
    }


def _catalog_brief(k: dict[str, Any]) -> dict[str, Any]:
    # A catalog declaration has a Lean name, never a synthetic graph edge.
    return {
        "id": k["twierdzenie"],
        "theorem": k["twierdzenie"],
        "kind": LEAN_KINDS.get(k["rodzaj"], k["rodzaj"]),
        "module": k["modul"],
        "file": k["plik"],
        "line": k["linia"],
        "github_url": _source_url(k["plik"], k["linia"]),
        "label_en": k["etykieta_en"],
        "label_pl": k["etykieta_pl"],
        "description_en": k["opis_en"],
        "description_pl": k["opis_pl"],
        "publication": k["publication"],
        "group": k["group"],
        "dependencies": k["dependencies"],
    }


def _declaration_brief(row: list[Any], inline: bool) -> dict[str, Any]:
    name, module, line, kind, _, _ = row
    file = "lean4/" + module.replace(".", "/") + ".lean"
    return {
        "id": name, "theorem": name, "module": module, "kind": LEAN_KINDS.get(kind, kind),
        "file": file, "line": line, "github_url": _source_url(file, line),
        "has_inline_source": inline,
    }


def tool_postulate_and_overview(
    graph: dict[str, Any], _args: dict[str, Any]
) -> dict[str, Any]:
    stats = graph.get("statystyki", {})
    release = graph.get("release")
    catalog = graph.get("proof_catalog", [])
    overview = {
        **POSTULATE_SUMMARY,
        "release_version": _release_version(graph),
        "verification": release["verification"] if release else LEGACY_VERIFICATION,
        "links": BASE_LINKS,
        "graph_statistics": {
            "bands": len(graph.get("pasy", [])),
            "nodes": stats.get("liczba_wezlow", len(graph.get("wezly", []))),
            "proved_edges": stats.get("liczba_krawedzi", len(graph.get("krawedzie", []))),
            "original_nodes": stats.get("liczba_autorskich_wezlow"),
            "original_edges": stats.get("liczba_autorskich_krawedzi"),
            "lean_modules": stats.get("liczba_modulow_lean"),
            "relation_counts": stats.get("rozklad_relacji", {}),
        },
    }
    if catalog and overview["release_version"] != LEGACY_VERSION:
        overview["links"] = {**BASE_LINKS, **CATALOG_LINKS}
        if release.get("index_url"):
            overview["links"]["declaration_index"] = release["index_url"]
        overview["pcu_ii_scope"] = PCU_II_SCOPE
        overview["mathematics_and_complexity_highlights"] = (
            POSTULATE_SUMMARY["mathematics_and_complexity_highlights"] + CATALOG_MATHEMATICS
        )
        overview["graph_statistics"].update({
            "catalog_declarations": len(catalog),
            "catalog_theorems": sum(k["rodzaj"] == "twierdzenie" for k in catalog),
            "catalog_definitions": sum(k["rodzaj"] == "definicja" for k in catalog),
        })
    if "declaration_index" in graph:
        overview["graph_statistics"]["indexed_declarations"] = len(graph["declaration_index"])
    return overview


def tool_list_original_discoveries(
    graph: dict[str, Any], args: dict[str, Any]
) -> dict[str, Any]:
    cls_filter = str(args.get("class_filter", "all")).strip().upper()
    if cls_filter == "ALL":
        cls_filter = ""
    if cls_filter and cls_filter not in ALLOWED_CLASSES:
        raise ValueError(
            f"Invalid class_filter {cls_filter!r}; expected 'all' or I/II/III/IV"
        )
    nodes_by_id = {w["id"]: w for w in graph.get("wezly", [])}
    orig_nodes = [
        _node_brief(w)
        for w in graph.get("wezly", [])
        if w.get("autorska_klasa")
        and (not cls_filter or w.get("autorska_klasa") == cls_filter)
    ]
    orig_edges = []
    for k in graph.get("krawedzie", []):
        kcls = k.get("autorska_klasa", "")
        if kcls and (not cls_filter or kcls == cls_filter):
            eb = _edge_brief(k, nodes_by_id)
            eb["description_en"] = k.get("opis_en", "")
            orig_edges.append(eb)
    return {
        "class_filter": cls_filter or "all",
        "original_nodes_count": len(orig_nodes),
        "original_edges_count": len(orig_edges),
        "original_nodes": orig_nodes,
        "original_edges": orig_edges,
    }


def tool_trace_causal_path(
    graph: dict[str, Any], args: dict[str, Any]
) -> dict[str, Any]:
    node_id = str(args.get("node_id", "")).strip()
    from_root = str(args.get("from_root", "akt_modulo")).strip() or "akt_modulo"
    nodes = graph.get("wezly", [])
    edges = graph.get("krawedzie", [])
    nodes_by_id = {w["id"]: w for w in nodes}

    if node_id not in nodes_by_id:
        q = node_id.lower()
        suggestions = [
            w["id"]
            for w in nodes
            if q in w["id"].lower()
            or q in w.get("tytul_en", "").lower()
            or q in w.get("tytul_pl", "").lower()
        ][:8]
        return {
            "error": f"Unknown node_id {node_id!r}.",
            "suggested_node_ids": suggestions or [w["id"] for w in nodes[:10]],
        }
    if from_root not in nodes_by_id:
        from_root = "akt_modulo"

    adj_out: dict[str, list[dict[str, Any]]] = {w["id"]: [] for w in nodes}
    adj_in: dict[str, list[dict[str, Any]]] = {w["id"]: [] for w in nodes}
    for k in edges:
        adj_out[k["z"]].append(k)
        adj_in[k["do"]].append(k)

    def _bfs(start: str, adj: dict[str, list[dict[str, Any]]], rev: bool) -> dict[str, tuple[str, dict[str, Any]] | None]:
        parent: dict[str, tuple[str, dict[str, Any]] | None] = {start: None}
        q: deque[str] = deque([start])
        while q:
            cur = q.popleft()
            for edge in adj.get(cur, []):
                nxt = edge["z"] if rev else edge["do"]
                if nxt not in parent:
                    parent[nxt] = (cur, edge)
                    q.append(nxt)
        return parent

    parent_fwd = _bfs(from_root, adj_out, rev=False)
    path_edges: list[dict[str, Any]] = []
    reachable = node_id in parent_fwd
    if reachable:
        cur = node_id
        rev_chain: list[dict[str, Any]] = []
        while parent_fwd[cur] is not None:
            prev, edge = parent_fwd[cur]  # type: ignore[misc]
            rev_chain.append(_edge_brief(edge, nodes_by_id))
            cur = prev
        path_edges = list(reversed(rev_chain))

    anc = _bfs(node_id, adj_in, rev=True)
    desc = _bfs(node_id, adj_out, rev=False)
    return {
        "target_node": _node_brief(nodes_by_id[node_id]),
        "from_root": from_root,
        "reachable_from_root": reachable,
        "shortest_path_length": len(path_edges),
        "shortest_path": path_edges,
        "ancestor_count": len(anc) - 1,
        "descendant_count": len(desc) - 1,
        "incoming_edges": [_edge_brief(k, nodes_by_id) for k in adj_in[node_id]],
        "outgoing_edges": [_edge_brief(k, nodes_by_id) for k in adj_out[node_id]],
    }


def _search_proofs(rows: list[tuple], key: str) -> list[dict[str, Any]]:
    """Search the richer fields available on graph edges and catalog entries."""
    q = key.lower()
    by_id, exact, folded, partial, other = [], [], [], [], []
    for row, edge_id, lower_name, en, pl, text, deps in rows:
        if q == edge_id:
            by_id.append(row)
        elif key == row["twierdzenie"]:
            exact.append(row)
        elif q == lower_name:
            folded.append(row)
        elif q in lower_name or q in en or q in pl:
            partial.append(row)
        elif q in text or any(q in dep for dep in deps):
            other.append(row)
    return by_id + exact + folded + partial + other


def tool_get_lean_proof(
    graph: dict[str, Any], args: dict[str, Any]
) -> dict[str, Any]:
    key = args.get("edge_or_theorem", "")
    if not isinstance(key, str) or not key.strip():
        raise ValueError("edge_or_theorem is required")
    key = key.strip()
    if not isinstance(graph, _Graph):
        graph = _Graph(graph)
    matches = graph.proof_matches(key)
    if len(matches) != 1:
        return {
            "error": (f"Ambiguous Lean declaration '{key}'" if matches
                      else f"No edge or Lean declaration matching '{key}'"),
            "error_code": "ambiguous" if matches else "not_found",
            "match_count": len(matches),
            "matches": [
                {"id": m.get("id", m["twierdzenie"]), "theorem": m["twierdzenie"]}
                for m in matches[:15]
            ],
            "hint": "Use an edge ID or a fully qualified Lean name. Use torus_search_graph to narrow the results.",
        }
    (k,) = matches
    if "index_row" in k:
        row = k["index_row"]
        return {
            **_declaration_brief(row, False),
            "lean_signature": row[4],
            "axioms": row[5],
            "lean_source_proof": None,
            "additional_matches": [],
        }
    if "rodzaj" in k:
        info = _catalog_brief(k)
    else:
        nodes_by_id = {w["id"]: w for w in graph.get("wezly", [])}
        info = _edge_brief(k, nodes_by_id)
        info.update({
            "description_en": k.get("opis_en", ""),
            "description_pl": k.get("opis_pl", ""),
            "causal_intuition_en": k.get("intuicja_en", ""),
            "causal_intuition_pl": k.get("intuicja_pl", ""),
            "mechanism_en": k.get("mech_en", ""),
        })
    info.update({
        "axioms": k.get("axioms", []),
        "lean_signature": k.get("wypowiedz", ""),
        "lean_source_proof": k.get("kod_dowodu", ""),
        "additional_matches": [],
    })
    return info


def tool_search_graph(
    graph: dict[str, Any], args: dict[str, Any]
) -> dict[str, Any]:
    key = args.get("query", "")
    if not isinstance(key, str) or not key.strip():
        raise ValueError("query is required")
    key = key.strip()
    q = key.lower()
    limit = max(1, min(50, int(args.get("limit", 15))))
    if not isinstance(graph, _Graph):
        graph = _Graph(graph)
    nodes_by_id = {w["id"]: w for w in graph.get("wezly", [])}

    hit_nodes = []
    for w, hay in graph.node_search:
        if q in hay:
            hit_nodes.append(_node_brief(w))
            if len(hit_nodes) >= limit:
                break

    edges = _search_proofs(graph.edge_search, key)
    catalog = _search_proofs(graph.catalog_search, key)

    return {
        "query": q,
        "matching_nodes": hit_nodes,
        "matching_edges": [
            {**_edge_brief(k, nodes_by_id), "description_en": k.get("opis_en", "")}
            for k in edges[:limit]
        ],
        "matching_catalog": [_catalog_brief(k) for k in catalog[:limit]],
        "matching_declarations": graph.search_declarations(key, limit),
    }


TOOL_SPECS = [
    {
        "name": "torus_postulate_and_overview",
        "description": (
            "Return the loaded release, postulate, verification results, "
            "claim boundaries, research programme and available publications."
        ),
        "inputSchema": {"type": "object", "properties": {}},
    },
    {
        "name": "torus_list_original_discoveries",
        "description": (
            "List all authorial original contributions (Classes I-IV) across "
            "nodes and edges, separated from classical literature foundations."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "class_filter": {
                    "type": "string",
                    "description": "Filter by 'all', 'I', 'II', 'III', or 'IV'.",
                }
            },
        },
    },
    {
        "name": "torus_trace_causal_path",
        "description": (
            "Trace the shortest graph path from the primordial "
            "seed (`akt_modulo` or `klin_kompaktyzacja_dwukierunkowa`) to any "
            "target node ID, plus incoming/outgoing theorem links."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "node_id": {
                    "type": "string",
                    "description": "Target node ID (e.g. 'ppn_sfera_fotonowa').",
                },
                "from_root": {
                    "type": "string",
                    "description": "Optional start root (default 'akt_modulo').",
                },
            },
            "required": ["node_id"],
        },
    },
    {
        "name": "torus_get_lean_proof",
        "description": (
            "Fetch the Lean type, axioms and GitHub location of an edge or indexed declaration. "
            "Edges and catalog entries include source. Other declarations have null "
            "lean_source_proof. Ambiguous queries return candidates."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "edge_or_theorem": {
                    "type": "string",
                    "description": "Edge ID (e.g. E140), fully qualified Lean name or unique substring.",
                }
            },
            "required": ["edge_or_theorem"],
        },
    },
    {
        "name": "torus_search_graph",
        "description": (
            "Search all indexed Lean declarations by name or module. Also search nodes, "
            "edges and catalog entries by type, description or file. Exact names come first."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "description": "Search keyword."},
                "limit": {"type": "integer", "minimum": 1, "maximum": 50,
                          "description": "Max items per section (default 15)."},
            },
            "required": ["query"],
        },
    },
]

TOOL_HANDLERS = {
    "torus_postulate_and_overview": tool_postulate_and_overview,
    "torus_list_original_discoveries": tool_list_original_discoveries,
    "torus_trace_causal_path": tool_trace_causal_path,
    "torus_get_lean_proof": tool_get_lean_proof,
    "torus_search_graph": tool_search_graph,
}


def handle_rpc(msg: dict[str, Any], graph: dict[str, Any]) -> dict[str, Any] | None:
    req_id = msg.get("id")
    method = msg.get("method", "")
    params = msg.get("params") or {}

    if req_id is None or method.startswith("notifications/"):
        return None

    try:
        if method == "initialize":
            ver = params.get("protocolVersion") or "2024-11-05"
            res = {
                "protocolVersion": ver,
                "capabilities": {"tools": {}, "resources": {}},
                "serverInfo": {"name": "torus-physics-mcp", "version": _release_version(graph)},
            }
        elif method == "ping":
            res = {}
        elif method == "tools/list":
            res = {"tools": TOOL_SPECS}
        elif method == "tools/call":
            name = params.get("name", "")
            if name not in TOOL_HANDLERS:
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": {"code": -32601, "message": f"Unknown tool: {name}"},
                }
            args = params.get("arguments") or {}
            out = TOOL_HANDLERS[name](graph, args)
            res = {
                "content": [
                    {"type": "text", "text": json.dumps(out, ensure_ascii=False, indent=2)}
                ],
                "isError": "error_code" in out,
            }
        elif method == "resources/list":
            res = {
                "resources": [
                    {
                        "uri": "torus://briefing",
                        "name": "Torus Physics AI Briefing",
                        "mimeType": "text/markdown",
                    },
                    {
                        "uri": "torus://bands",
                        "name": "Knowledge Graph Band Index",
                        "mimeType": "application/json",
                    },
                ]
            }
        elif method == "resources/read":
            uri = params.get("uri", "")
            if uri == "torus://briefing":
                text = _load_briefing_text(graph)
                res = {"contents": [{"uri": uri, "mimeType": "text/markdown", "text": text}]}
            elif uri == "torus://bands":
                by_row: dict[int, list[str]] = {}
                for w in graph.get("wezly", []):
                    by_row.setdefault(w["row"], []).append(w["id"])
                bands = [
                    {**b, "node_ids": by_row.get(b["row"], [])}
                    for b in graph.get("pasy", [])
                ]
                res = {
                    "contents": [
                        {
                            "uri": uri,
                            "mimeType": "application/json",
                            "text": json.dumps(bands, ensure_ascii=False, indent=2),
                        }
                    ]
                }
            else:
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": {"code": -32602, "message": f"Unknown resource: {uri}"},
                }
        else:
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "error": {"code": -32601, "message": f"Method not found: {method}"},
            }
        return {"jsonrpc": "2.0", "id": req_id, "result": res}
    except Exception as exc:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32603, "message": str(exc)},
        }


def _read_framed_message(stream: Any) -> tuple[dict[str, Any] | None, str]:
    while True:
        line = stream.readline()
        if not line:
            return None, "eof"
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.lower().startswith(b"content-length:"):
            length = int(stripped.split(b":", 1)[1].strip())
            while True:
                hdr = stream.readline()
                if not hdr or hdr.strip() == b"":
                    break
            body = stream.read(length)
            if not body:
                return None, "eof"
            return json.loads(body.decode("utf-8")), "lsp"
        return json.loads(stripped.decode("utf-8")), "line"


def _write_framed_message(stream: Any, payload: dict[str, Any], mode: str) -> None:
    raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    if mode == "lsp":
        header = f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii")
        stream.write(header + raw)
    else:
        stream.write(raw + b"\n")
    stream.flush()


def run_self_test() -> int:
    graph = load_graph()
    calls = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}},
        {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
        {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "torus_postulate_and_overview", "arguments": {}}},
        {
            "jsonrpc": "2.0", "id": 4, "method": "tools/call",
            "params": {"name": "torus_list_original_discoveries", "arguments": {"class_filter": "all"}},
        },
        {
            "jsonrpc": "2.0", "id": 5, "method": "tools/call",
            "params": {"name": "torus_trace_causal_path", "arguments": {"node_id": "ppn_sfera_fotonowa"}},
        },
        {
            "jsonrpc": "2.0", "id": 6, "method": "tools/call",
            "params": {"name": "torus_get_lean_proof", "arguments": {"edge_or_theorem": "E140"}},
        },
        {
            "jsonrpc": "2.0", "id": 7, "method": "tools/call",
            "params": {"name": "torus_search_graph", "arguments": {"query": "tetrahedron"}},
        },
        {"jsonrpc": "2.0", "id": 8, "method": "resources/read", "params": {"uri": "torus://bands"}},
    ]
    for req in calls:
        resp = handle_rpc(req, graph)
        assert resp is not None and "result" in resp, f"RPC failed: {req['method']} -> {resp}"
        if req["method"] == "tools/call":
            assert not resp["result"].get("isError"), f"Tool error: {resp}"
            if req["id"] == 5:
                trace = json.loads(resp["result"]["content"][0]["text"])
                assert trace.get("reachable_from_root") is True and trace.get("shortest_path_length", 0) > 0, trace
    n_nodes = len(graph.get("wezly", []))
    n_edges = len(graph.get("krawedzie", []))
    print(f"[MCP SELF-TEST PASS] tools={len(TOOL_SPECS)}, nodes={n_nodes}, edges={n_edges}")
    return 0


def main() -> int:
    if "--self-test" in sys.argv[1:]:
        return run_self_test()
    graph = load_graph()
    in_stream = sys.stdin.buffer
    out_stream = sys.stdout.buffer
    while True:
        msg, mode = _read_framed_message(in_stream)
        if msg is None:
            return 0
        resp = handle_rpc(msg, graph)
        if resp is not None:
            _write_framed_message(out_stream, resp, mode)


if __name__ == "__main__":
    raise SystemExit(main())
