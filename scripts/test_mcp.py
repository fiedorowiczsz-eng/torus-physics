#!/usr/bin/env python3
"""Offline release checks for the stdio MCP interface. Run from the public tree."""
from collections import Counter
from contextlib import redirect_stderr
import copy
from io import BytesIO, StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import torus_mcp_server as server

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "proof_graph/proof_graph_ssot.json"
SITE = "https://torusphysics.com/"
PAGES = {
    SITE + path for path in (
        "papers/pcu-ii.html", "papers/paper2-supplement.html",
        "papers/comparisons.html", "proof-catalog.html", "ring.html",
    )
}
BLOB = "https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/"
KINDS = {
    "twierdzenie": "theorem", "definicja": "definition", "typ": "type",
    "konstruktor": "constructor", "rekursor": "recursor",
}


class MCPRelease(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # A missing release artifact must fail here, before any cache or URL fallback.
        cls.raw = json.loads(GRAPH.read_text(encoding="utf-8"))
        with patch.dict(os.environ, {"TORUS_GRAPH_JSON": str(GRAPH)}):
            cls.graph = server.load_graph()

    def rpc(self, method, params, graph=None):
        msg = {"jsonrpc": "2.0", "id": 7, "method": method, "params": params}
        response = server.handle_rpc(msg, self.graph if graph is None else graph)
        self.assertEqual(response["id"], 7)
        self.assertNotIn("error", response)
        return response["result"]

    def tool(self, name, args=None, *, graph=None, error=False):
        result = self.rpc("tools/call", {"name": "torus_" + name, "arguments": args or {}}, graph)
        self.assertIs(result["isError"], error)
        return json.loads(result["content"][0]["text"])

    def proof(self, key, **kwargs):
        return self.tool("get_lean_proof", {"edge_or_theorem": key}, **kwargs)

    def search(self, query, limit=1, **kwargs):
        return self.tool("search_graph", {"query": query, "limit": limit}, **kwargs)

    def test_artifacts_and_overview(self):
        self.assertTrue(GRAPH.read_bytes() == (ROOT / "docs/proof_graph_ssot.json").read_bytes())
        self.assertTrue(Path(server.__file__).read_bytes() == (ROOT / "docs/torus_mcp_server.py").read_bytes())
        self.assertEqual(self.raw["release"]["version"], "2.6.0")
        self.assertEqual(self.rpc("initialize", {})["serverInfo"]["version"], "2.6.0")
        self.assertEqual(len(self.rpc("tools/list", {})["tools"]), 5)
        self.assertEqual(len(self.raw["wezly"]), 79)
        edges, catalog = self.raw["krawedzie"], self.raw["proof_catalog"]
        self.assertCountEqual([e["id"] for e in edges], [f"E{i:02}" for i in range(1, 159)])
        self.assertEqual(Counter(k["rodzaj"] for k in catalog), {"twierdzenie": 79, "definicja": 30})
        self.assertEqual(len({k["twierdzenie"] for k in edges + catalog}), 158 + 109)
        overview = self.tool("postulate_and_overview")
        self.assertEqual(overview["release_version"], "2.6.0")
        self.assertEqual(overview["verification"], self.raw["release"]["verification"])
        verification = overview["verification"]
        for field in ("safeverify_theorems", "safeverify_modules", "safeverify_replayed_constants",
                      "safeguard_a_theorems"):
            self.assertGreater(verification[field], 0)
        self.assertTrue(verification["nanoda_checked_declarations"])
        self.assertRegex(verification["numpy_tests"], r"^([1-9]\d*)/\1 PASS$")
        for field in ("sorry_ax", "custom_axioms", "authored_custom_structures"):
            self.assertEqual(verification[field], 0)
        self.assertTrue(PAGES.issubset(overview["links"].values()))
        self.assertEqual(self.raw["release"]["index_url"], SITE + "declaration-index.json")
        self.assertEqual(overview["links"]["declaration_index"], self.raw["release"]["index_url"])
        stats = overview["graph_statistics"]
        self.assertEqual((stats["nodes"], stats["proved_edges"]), (79, 158))
        self.assertEqual((stats["catalog_declarations"], stats["catalog_theorems"],
                          stats["catalog_definitions"]), (109, 79, 30))
        self.assertEqual(stats["lean_modules"], self.raw["statystyki"]["liczba_modulow_lean"])
        self.assertEqual(stats["indexed_declarations"], self.raw["release"]["declarations"])
        self.assertEqual(stats["indexed_declarations"], 3049)
        published = json.loads((ROOT / "docs/declaration-index.json").read_bytes())
        self.assertEqual(published["version"], overview["release_version"])
        columns = ("name", "module", "line", "kind", "type", "axioms")
        rows = [[d[k] for k in columns] for d in published["declarations"]]
        self.assertTrue(self.raw["declaration_index"] == rows)
        self.assertEqual([r[0] for r in rows], sorted({r[0] for r in rows}))
        self.assertTrue({r["twierdzenie"] for r in edges + catalog} <= {r[0] for r in rows})
        self.assertNotIn("M12 applicant", overview["epistemic_boundaries"])
        for phrase in ("3+1D", "programme", "lattice is a postulate", "Spatial coupling is not derived",
                       "TorPhy (M12) on 13 December 2026", "closed M12.1 on 15 December 2026", "one longitudinal frequency", "31 criteria were still untested", "no platform score or external endorsement", "remain open"):
            self.assertIn(phrase, overview["epistemic_boundaries"])
        for phrase in ("Q", "antiunitary F", "conjugates Ω", "Bloch", "E140 excludes"):
            self.assertIn(phrase, overview["pcu_ii_scope"])
        self.assertIn("full complex wedge Ω", " ".join(overview["mathematics_and_complexity_highlights"]))

    def test_lookup_and_search_every_declaration(self):
        for row in self.raw["krawedzie"] + self.raw["proof_catalog"]:
            name = row["twierdzenie"]
            with self.subTest(declaration=name):
                result = self.proof(name)
                self.assertEqual(result["id"], row.get("id", name))
                self.assertEqual(result["theorem"], name)
                self.assertEqual(result["additional_matches"], [])
                self.assertTrue(row["wypowiedz"].strip())
                self.assertEqual(result["lean_signature"], row["wypowiedz"])
                self.assertEqual(result["lean_source_proof"], row["kod_dowodu"])
                self.assertEqual(result["axioms"], row["axioms"])
                self.assertEqual(result["file"], row["plik"])
                self.assertEqual(result["line"], row["linia"])
                self.assertEqual(result["github_url"], f"{BLOB}{row['plik']}#L{row['linia']}")
                self.assertTrue(row["plik"].startswith("lean4/"))
                source = (ROOT / row["plik"]).read_text(encoding="utf-8").splitlines()
                self.assertGreater(row["linia"], 0)
                short = name.rsplit(".", 1)[-1]
                self.assertIn(short, row["kod_dowodu"])
                # Older edges often link to the documentation above a declaration.
                self.assertIn(short, "\n".join(source[row["linia"] - 1:row["linia"] + 30]))
                hits = self.search(name)
                indexed, = hits["matching_declarations"]
                self.assertEqual(indexed["theorem"], name)
                self.assertTrue(indexed["has_inline_source"])
                if "id" in row:
                    self.assertEqual(self.proof(row["id"]), result)
                    self.assertEqual(result["type"], row["typ"])
                    self.assertEqual((result["from"], result["to"]), (row["z"], row["do"]))
                    self.assertEqual(hits["matching_edges"][0]["id"], row["id"])
                else:
                    start = row["linia"] - 1
                    body = "\n".join(source[start:start + len(row["kod_dowodu"].splitlines())])
                    self.assertEqual(body.rstrip(), row["kod_dowodu"].rstrip())
                    self.assertEqual(result["kind"], {"twierdzenie": "theorem",
                                                      "definicja": "definition"}[row["rodzaj"]])
                    self.assertEqual(result["module"], row["modul"])
                    self.assertIn(row["publication"].split("#")[0], PAGES)
                    self.assertIsInstance(row["dependencies"], list)
                    for field in ("publication", "group", "dependencies"):
                        self.assertEqual(result[field], row[field])
                    brief, = hits["matching_catalog"]
                    for field, value in brief.items():
                        self.assertEqual(result[field], value)
                    self.assertEqual(brief["theorem"], name)
                    self.assertNotIn("from", result)
                for lang in ("en", "pl"):
                    self.assertEqual(result["label_" + lang], row["etykieta_" + lang])
                    self.assertEqual(result["description_" + lang], row["opis_" + lang])

    def test_lookup_and_search_every_index_only_declaration(self):
        inline = {k["twierdzenie"] for k in self.raw["krawedzie"] + self.raw["proof_catalog"]}
        missing_lines = 0
        for name, module, line, kind, signature, axioms in self.raw["declaration_index"]:
            if name in inline:
                continue
            with self.subTest(declaration=name):
                file = "lean4/" + module.replace(".", "/") + ".lean"
                self.assertTrue((ROOT / file).is_file())
                missing_lines += line is None
                expected = {
                    "id": name, "theorem": name, "kind": KINDS[kind], "module": module,
                    "file": file, "line": line, "has_inline_source": False,
                    "github_url": BLOB + file + (f"#L{line}" if line else ""),
                }
                brief, = self.search(name)["matching_declarations"]
                self.assertEqual(brief, expected)
                result = self.proof(name)
                self.assertEqual(result, {
                    **expected, "lean_signature": signature, "axioms": axioms,
                    "lean_source_proof": None, "additional_matches": [],
                })
        self.assertGreater(missing_lines, 0)

    def test_module_search_case_and_limits(self):
        module = "TorusPhysics.Branch1_CarryFree.SkolemSL2Z"
        expected = [n for n, m, *_ in self.raw["declaration_index"] if m == module]
        self.assertTrue(expected)
        hits = self.search(" " + module.lower() + " ", 50)["matching_declarations"]
        self.assertEqual([h["theorem"] for h in hits], expected)
        self.assertEqual(self.proof("  09_33_NAPRAWA_PETLA "), self.proof("III_09_33_naprawa_petla"))
        for limit, count in [(0, 1), (3, 3), (500, 50)]:
            results = self.search("LanglandsFirstMainLemma.", limit)
            self.assertEqual(len(results["matching_declarations"]), count)
            for key, rows in results.items():
                if key.startswith("matching_"):
                    self.assertLessEqual(len(rows), count)
        results = self.tool("search_graph", {"query": "LanglandsFirstMainLemma."})
        self.assertEqual(len(results["matching_declarations"]), 15)
        self.assertEqual(self.search("TorusPhysics.Missing.no_decl")["matching_declarations"], [])

    def test_e140_and_legacy_queries(self):
        proof = self.proof(" e140 ")
        self.assertEqual(proof["id"], "E140")
        self.assertEqual(proof, self.proof("primordial_su2_code_reconstruction_iff"))
        self.assertIn("canonicalWedge", proof["lean_signature"])
        self.assertIn("Ω", proof["description_en"])
        self.assertIn("Ω", proof["description_pl"])
        self.assertEqual(self.proof("E25")["id"], "E25")
        self.assertEqual(self.proof("TorusPhysics.AbcBridge.from_bound_E25")["kind"], "theorem")
        self.assertEqual(self.proof("TorusPhysics.PCU.Generation.F")["kind"], "definition")
        self.assertTrue(self.tool("search_graph", {"query": "tetrahedron"})["matching_edges"])
        label = self.raw["proof_catalog"][0]["etykieta_pl"]
        self.assertTrue(self.tool("search_graph", {"query": label})["matching_catalog"])
        self.assertTrue(self.tool("trace_causal_path", {"node_id": "ppn_sfera_fotonowa"})["reachable_from_root"])
        self.assertGreater(self.tool("list_original_discoveries", {"class_filter": "IV"})["original_edges_count"], 0)
        for mode in ("line", "lsp"):
            buf = BytesIO()
            server._write_framed_message(buf, proof, mode)
            buf.seek(0)
            self.assertEqual(server._read_framed_message(buf), (proof, mode))

    def test_missing_and_ambiguous(self):
        for key, count in (("TorusPhysics.Missing.no_decl", 0),
                           ("TorusPhysics.PCU.Generation.F_", 10),
                           ("TorusPhysics.PrimordialOscillatorSelfSimulation.", 11),
                           ("SIGMASTAR_PRIME", 2),
                           ("LEKCJAMODULO.CZESC2.P61", 2),
                           ("LanglandsFirstMainLemma.", 159)):
            out = self.proof(key, error=True)
            self.assertEqual(out["error_code"], "ambiguous" if count else "not_found")
            self.assertTrue(out["hint"])
            self.assertEqual(out["match_count"], count)
            self.assertEqual(len(out["matches"]), min(15, count))
            self.assertEqual(len({m["theorem"] for m in out["matches"]}), min(15, count))
            self.assertNotIn("lean_source_proof", out)
        # Exact-name duplicates must also be reported instead of picking the first.
        item = self.raw["proof_catalog"][0]
        duplicate = {**self.graph, "proof_catalog": [item, item]}
        self.assertEqual(self.proof(item["twierdzenie"], graph=duplicate, error=True)["match_count"], 2)

    def test_graph_and_briefing_snapshot(self):
        text = self.rpc("resources/read", {"uri": "torus://briefing"})["contents"][0]["text"]
        self.assertEqual(text, (ROOT / "TORUS_PHYSICS_AI_BRIEFING.md").read_text(encoding="utf-8"))
        stale = "Torus Physics 2.5.0 /proof-catalog.html. Next release 2.6.0."
        fallback = json.loads(server._briefing_text(self.graph, stale))
        self.assertEqual(fallback["postulate"], self.tool("postulate_and_overview"))
        with self.assertRaisesRegex(ValueError, "Declaration index"):
            server._normalize_graph({**self.raw, "declaration_index": self.raw["declaration_index"][:-1]})

    def test_standalone_cache_refresh(self):
        with TemporaryDirectory() as home, patch.object(Path, "home", return_value=Path(home)), \
                patch.object(server, "_candidate_graph_paths", return_value=[]):
            cache = Path(home) / ".cache/torus-physics/proof_graph_ssot.json"
            cache.parent.mkdir(parents=True)
            cache.write_text('{"krawedzie":[]}', encoding="utf-8")
            os.utime(cache, (1, 1))
            with patch("urllib.request.urlopen", return_value=BytesIO(GRAPH.read_bytes())) as fetch:
                for _ in range(2):
                    fresh = server.load_graph()
                    self.assertEqual(self.proof("hello", graph=fresh)["lean_signature"], "String")
                fetch.assert_called_once_with(server.REMOTE_GRAPH_URL, timeout=20)
            os.utime(cache, (1, 1))
            truncated = b'{"release":{"declarations":1},"declaration_index":[]}'
            with patch("urllib.request.urlopen", return_value=BytesIO(truncated)):
                with self.assertRaisesRegex(ValueError, "Declaration index"):
                    server.load_graph()
            self.assertTrue(cache.read_bytes() == GRAPH.read_bytes())
            with patch("urllib.request.urlopen", side_effect=OSError("offline")), redirect_stderr(StringIO()) as err:
                self.assertEqual(server.load_graph()["release"]["version"], "2.6.0")
            self.assertIn("expired graph cache", err.getvalue())

    def test_legacy_schema(self):
        legacy = copy.deepcopy(self.raw)
        del legacy["release"], legacy["proof_catalog"], legacy["declaration_index"]
        next(k for k in legacy["krawedzie"] if k["id"] == "E140")["opis_en"] = "old scalar wording"
        legacy = server._normalize_graph(legacy)
        self.assertEqual(self.rpc("initialize", {}, legacy)["serverInfo"]["version"], "2.5.0")
        old = self.tool("postulate_and_overview", graph=legacy)
        self.assertEqual(old["release_version"], "2.5.0")
        self.assertEqual(old["verification"]["safeverify_theorems"], 5012)
        self.assertTrue(PAGES.isdisjoint(old["links"].values()))
        self.assertNotIn("pcu_ii_scope", old)
        self.assertNotIn("indexed_declarations", old["graph_statistics"])
        self.assertNotIn("declaration_index", old["links"])
        self.assertIn("full complex wedge Ω", self.proof("E140", graph=legacy)["description_en"])
        new_name = self.raw["proof_catalog"][0]["twierdzenie"]
        self.assertEqual(self.proof(new_name, graph=legacy, error=True)["error_code"], "not_found")
        self.assertEqual(self.search(new_name, graph=legacy)["matching_catalog"], [])
        self.assertEqual(self.search("P2.sigmaStar_prime", graph=legacy)["matching_declarations"], [])
        self.assertEqual(self.proof("P2.sigmaStar_prime", graph=legacy, error=True)["error_code"], "not_found")
        self.assertNotIn("pcu-ii.html", server._briefing_text(legacy, "2.6.0 /papers/pcu-ii.html"))


if __name__ == "__main__":
    with patch("urllib.request.urlopen", side_effect=AssertionError("network disabled")):
        unittest.main(verbosity=2)
