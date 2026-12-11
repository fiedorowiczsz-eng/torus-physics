#!/usr/bin/env python3
"""Zero-dependency Graph MCP Server for Torus Physics (Lekcja modulo).

Exposes the 79-node, 158-edge Lean 4 Proof & Transition Graph over stdio MCP
(JSON-RPC 2.0, auto-detecting newline-delimited and Content-Length framing).
"""
from __future__ import annotations

from collections import deque
import json
import os
from pathlib import Path
import sys
import urllib.request
from typing import Any

SERVER_INFO = {"name": "torus-physics-mcp", "version": "2.5.0"}
REMOTE_GRAPH_URL = "https://torusphysics.com/proof_graph_ssot.json"
REMOTE_BRIEFING_URL = "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md"
GITHUB_BLOB_BASE = "https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/"
ALLOWED_CLASSES = ("I", "II", "III", "IV")

POSTULATE_SUMMARY = {
    "postulate_title": "Fundamental Postulate — The Primordial Creation Unit",
    "author": "Szymon Fiedorowicz",
    "statement_en": (
        "At the very foundation exists one primordial object: a pair of mutually "
        "quadrature-coupled complex phase oscillations (z1, z2) in C^2 ~= R^4 "
        "governed by one reversible 4-line Cayley/quadrature rule (x = nT + r, "
        "canonical wedge Omega(u,v) = u1*v2 - u2*v1). Every field of mathematics "
        "and every law of physics emerge from this object — hence all reality "
        "originates from it, and the goal of this work is to prove this theorem "
        "by theorem."
    ),
    "verification": {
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
        "frozen_spec_sha256": (
            "80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f"
        ),
        "numpy_tests": "54/54 PASS",
    },
    "epistemic_boundaries": (
        "Open Clay problems (EffectiveAbc, DirichletGRH, ValiantPermanentGap) "
        "are explicitly typed as unassumed `Conjecture_* : Prop` definitions in "
        "Spec.lean, never axioms or sorry. Classical literature pillars "
        "(Fermat 3,4, Weil RH over F_p, Polya 1913, Grenet 2011, Strassen 1988, "
        "Koide 1982/1983, Boyle-Turok 2021, Fock 1935, Yilmaz 1958, "
        "Makukov-Mychelkin 2018) are cleanly "
        "separated from Author's Original Contributions (Classes I-V)."
    ),
    "mathematics_and_complexity_highlights": [
        "E140-E141 (Seed): SU(2) code reconstruction iff (S^3 norm + 3+1D tau^2) & K-level nested self-simulation",
        "E112-E114/E139: Bilinear wedge rigidity, flat Z collapse & CharP 2 perm=det collapse in every dim",
        "E67 (Paper 1 PDF): Constructive cutoff B & O(B) single-pass GL(2,Z) Skolem zero scanner",
        "E130 (Paper 2 PDF): Pasten-Leibniz 8Z != 16Z local radical vs global ideal gap on 3+13=16",
        "E127-E131 (Goal_28): Polya 2x2 vs 3x3 no-go (0/512), Grenet 7x7 lift & 2^k CRT bisection",
        "Goal_27 / E01-E05: Unconditional F_p Weil RH, Catalan, AKS, sharp sqrt(5) Hurwitz, cardioid 1/5",
    ],
    "physics_and_spacetime_highlights": [
        "E137: 3+1=4 regular tetrahedron (3a/pi)arccos(-1/3), K_{1,3} ratio 9/4 & Schur signature (3,1)",
        "E138: Internal reference clock odplywDarkPortProb resolves S^3 metric 2|sin(delta/2)| over Bloch S^2",
        "E80 / E98: SU(2) equator chi=1/8 (Open Problem 43), N=3 Koide generation lock & 118 Fock elements",
        "E142-E146: Two-sided Fock R^3 <-> S^3 & Hopf-KS Coulomb, O(4) sp^3 -1/3, S^3 Madelung Z=2..168, Z/N Z Huckel 4m+2 & AGM invAlphaGeom(1/5) in (137.049, 137.051) with alpha = Z_0/(2 R_K)",
        "E147-E149: First-principles Z_3 equipartition Q=2/3 (no Brannen assumed), theta_0=2/9 & 6*pi^5 brackets, and Boyle-Turok (arXiv:2110.06258) Weyl zero-Higgs (0,12,36,48) via composite SU(2) wedge Omega(u,v)",
        "E150-E158 (external 31-criteria mapping, M12 applicant): Neutrino neutrality Y_L=-1/2 & chiral parity (E150), uTBM PMNS + tetrahedral -1/3 + holonomy sin^2(theta_13) in (0.024,0.025) (E151), G_F/sqrt(2)=1/(2v^2) Michel 1/2 (E152), Sargent Delta^5/30 beta decay (E153), neutron negative <r^2>_n (E154), deuteron Q_d>0 (E155), Mayer-Jensen magic [2,8,20,28,50,82,126] (E156), Goldstone pion S^3 & GMO 4m_K^2=3m_eta8^2+m_pi^2 (E157), and dark hopfion H!=0 + a_0=cH_0/(2*pi) (E158)",
        "E86-E87/E103: Unique ! PPN=(1,1,1), throat b/R=2 & falsifiable +4.63% EHT shadow (b_crit=2eM)",
    ],
    "quantum_gravity_spotlight": {
        "paper": "Paper 3 (14 Lean 4 modules, 131 public QG theorems, 45,455 nanoda-checked declarations, 0 sorryAx)",
        "summary": (
            "A single quadratic Torus phase-strain stiffness K > 0 locks both Newton's G = c^4/(64*pi*K) "
            "and GW modal mass mu_TT = c^2*V/(16*pi*G) with zero free relative couplings, while Skyrme core "
            "regularization s_ell(r) = sqrt(r^2 + ell^2) gives global radial null completeness on (-inf, +inf) "
            "and preserves the testable +4.63% EHT black-hole shadow b_crit = 2eM."
        ),
        "highlights": [
            "E132 (TidalDetector): Two-pulse TT Fock vacuum weights (0, 4*kappa^2) vs classical (2*kappa^2, 2*kappa^2)",
            "E133 (SupportedMasses): Non-separable BMV two-mass clock entanglement inside (0, 2*pi)",
            "E136 (UnifiedActionBridge): Same stiffness K locks kappa^2 = 2*pi*G*hbar*omega^3/(c^2*V) to BMV G",
            "E134-E135 (CoreRegularization): Cures -M^2*E^2/r^4 via throat E^2*(M-ell)/ell^3 & keeps 2eM",
        ],
        "scope_note": "Linearized weak-field TT quantization + prescribed Skyrme core ansatz; nonlinear backreaction open.",
    },
    "next_steps_trajectory": (
        "Extending Lean 4 formalization of emergent gauge/matter dynamics, "
        "interactive 3D/4D S^3 and nested simulation visuals, high-precision "
        "torus_engine benchmarks, dual-kernel tooling, and experimental tests "
        "(EHT +4.63% shadow, BMV clock entanglement, two-pulse TT detectors)."
    ),
    "links": {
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
    },
}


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
        Path.home() / ".cache" / "torus-physics" / "proof_graph_ssot.json",
    ])
    return [p.resolve() for p in cands]


def _normalize_graph(raw: dict[str, Any]) -> dict[str, Any]:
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
    return raw


def load_graph() -> dict[str, Any]:
    for path in _candidate_graph_paths():
        if path.is_file():
            data = json.loads(path.read_text(encoding="utf-8"))
            return _normalize_graph(data)
    cache_path = (
        Path.home() / ".cache" / "torus-physics" / "proof_graph_ssot.json"
    )
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    with urllib.request.urlopen(REMOTE_GRAPH_URL, timeout=20) as resp:
        raw_bytes = resp.read()
    cache_path.write_bytes(raw_bytes)
    return _normalize_graph(json.loads(raw_bytes.decode("utf-8")))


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
            return rp.read_text(encoding="utf-8")
    try:
        with urllib.request.urlopen(REMOTE_BRIEFING_URL, timeout=15) as resp:
            return resp.read().decode("utf-8")
    except Exception:
        stats = graph.get("statystyki", {})
        return json.dumps({"postulate": POSTULATE_SUMMARY, "stats": stats}, indent=2)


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


def _edge_brief(k: dict[str, Any], nodes_by_id: dict[str, dict[str, Any]]) -> dict[str, Any]:
    lin = k.get("linia") or 1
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
        "github_url": f"{GITHUB_BLOB_BASE}{k.get('plik', '')}#L{lin}",
    }


def tool_postulate_and_overview(
    graph: dict[str, Any], _args: dict[str, Any]
) -> dict[str, Any]:
    stats = graph.get("statystyki", {})
    return {
        **POSTULATE_SUMMARY,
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


def tool_get_lean_proof(
    graph: dict[str, Any], args: dict[str, Any]
) -> dict[str, Any]:
    key = str(args.get("edge_or_theorem", "")).strip()
    if not key:
        raise ValueError("edge_or_theorem is required")
    nodes_by_id = {w["id"]: w for w in graph.get("wezly", [])}
    edges = graph.get("krawedzie", [])
    matches = [k for k in edges if k["id"].lower() == key.lower()]
    if not matches:
        kl = key.lower()
        matches = [
            k
            for k in edges
            if kl in k.get("twierdzenie", "").lower()
            or kl in k.get("etykieta_en", "").lower()
        ]
    if not matches:
        return {
            "error": f"No edge or theorem matching {key!r}",
            "hint": "Pass an edge ID E01..E158 or theorem name substring.",
        }
    k = matches[0]
    info = _edge_brief(k, nodes_by_id)
    info.update({
        "description_en": k.get("opis_en", ""),
        "description_pl": k.get("opis_pl", ""),
        "causal_intuition_en": k.get("intuicja_en", ""),
        "causal_intuition_pl": k.get("intuicja_pl", ""),
        "mechanism_en": k.get("mech_en", ""),
        "axioms": k.get("axioms", []),
        "lean_signature": k.get("wypowiedz", ""),
        "lean_source_proof": k.get("kod_dowodu", ""),
        "additional_matches": [m["id"] for m in matches[1:6]],
    })
    return info


def tool_search_graph(
    graph: dict[str, Any], args: dict[str, Any]
) -> dict[str, Any]:
    q = str(args.get("query", "")).strip().lower()
    if not q:
        raise ValueError("query is required")
    limit = max(1, min(50, int(args.get("limit", 15))))
    nodes_by_id = {w["id"]: w for w in graph.get("wezly", [])}

    hit_nodes = []
    for w in graph.get("wezly", []):
        hay = " ".join([
            w["id"],
            w.get("tytul_en", ""),
            w.get("tytul_pl", ""),
            w.get("podtytul_en", ""),
            w.get("podtytul_pl", ""),
            " ".join(w.get("twierdzenia", [])),
        ]).lower()
        if q in hay:
            hit_nodes.append(_node_brief(w))
            if len(hit_nodes) >= limit:
                break

    hit_edges = []
    for k in graph.get("krawedzie", []):
        hay = " ".join([
            k["id"],
            k.get("etykieta_en", ""),
            k.get("etykieta_pl", ""),
            k.get("opis_en", ""),
            k.get("twierdzenie", ""),
            k.get("plik", ""),
        ]).lower()
        if q in hay:
            eb = _edge_brief(k, nodes_by_id)
            eb["description_en"] = k.get("opis_en", "")
            hit_edges.append(eb)
            if len(hit_edges) >= limit:
                break

    return {
        "query": q,
        "matching_nodes": hit_nodes,
        "matching_edges": hit_edges,
    }


TOOL_SPECS = [
    {
        "name": "torus_postulate_and_overview",
        "description": (
            "Return the Fundamental Postulate (all mathematics and physics "
            "emerge from the quadrature-coupled Primordial Creation Unit), "
            "dual-kernel SafeVerify + Rust nanoda metrics, epistemic rules, "
            "flagship original discoveries, and project roadmap."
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
            "Trace the shortest proved Lean 4 causal chain from the primordial "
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
            "Fetch the verified Lean 4 type signature, source proof code, "
            "kernel axioms, and GitHub line link for any edge E01..E158 or theorem."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "edge_or_theorem": {
                    "type": "string",
                    "description": "Edge ID (e.g. 'E140') or Lean theorem substring.",
                }
            },
            "required": ["edge_or_theorem"],
        },
    },
    {
        "name": "torus_search_graph",
        "description": (
            "Search the 79-node, 158-edge proof graph across titles, Lean 4 "
            "theorem names, mathematical statements, and descriptions."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "description": "Search keyword."},
                "limit": {"type": "integer", "description": "Max items per section."},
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
                "serverInfo": SERVER_INFO,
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
                "isError": False,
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
                        "name": "14-Band Knowledge Graph Index",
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
