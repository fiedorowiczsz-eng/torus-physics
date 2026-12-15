#!/usr/bin/env node
// Offline checks for the public Worker over both MCP and the existing REST routes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const root = new URL("../", import.meta.url);
const read = (file) => readFileSync(new URL(file, root), "utf8");
const graphText = read("docs/proof_graph_ssot.json");
assert.ok(graphText === read("proof_graph/proof_graph_ssot.json"), "Published graph copies differ");
const graph = JSON.parse(graphText);
assert.equal(graph.release.version, "2.6.0");
assert.equal(graph.wezly.length, 79);
assert.deepEqual(
  new Set(graph.krawedzie.map((k) => k.id)),
  new Set(Array.from({ length: 158 }, (_, i) => "E" + String(i + 1).padStart(2, "0")))
);
assert.equal(graph.krawedzie.length, 158);
assert.equal(graph.proof_catalog.length, 109);
for (const [kind, count] of [["twierdzenie", 79], ["definicja", 30]]) {
  assert.equal(graph.proof_catalog.filter((k) => k.rodzaj === kind).length, count);
}
const records = [...graph.krawedzie, ...graph.proof_catalog];
const inlineNames = new Set(records.map((k) => k.twierdzenie));
assert.equal(inlineNames.size, records.length);
const index = graph.declaration_index;
const published = JSON.parse(read("docs/declaration-index.json"));
assert.equal(published.version, graph.release.version);
assert.equal(index.length, graph.release.declarations);
assert.equal(index.length, 3049);
const columns = ["name", "module", "line", "kind", "type", "axioms"];
for (const [i, row] of published.declarations.entries()) {
  assert.deepEqual(index[i], columns.map((field) => row[field]), row.name);
}
assert.equal(published.declarations.length, index.length);
assert.equal(new Set(index.map(([name]) => name)).size, index.length);
const kinds = {
  twierdzenie: "theorem", definicja: "definition", typ: "type",
  konstruktor: "constructor", rekursor: "recursor",
};

const site = "https://torusphysics.com";
const blob = "https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/";
const pages = [
  "/papers/pcu-ii.html", "/papers/paper2-supplement.html", "/papers/comparisons.html",
  "/proof-catalog.html", "/ring.html",
].map((path) => site + path);

// Use the legacy shape first, then switch the origin while the old graph is cached.
const legacy = structuredClone(graph);
delete legacy.proof_catalog;
delete legacy.declaration_index;
delete legacy.release;
legacy.krawedzie.find((k) => k.id === "E140").opis_en = "old scalar wording";
let upstream = legacy;
let briefing = "Torus Physics 2.5.0 — Quantum Gravity";
let now = 1_000_000;
let graphRequests = 0;
let briefRequests = 0;
let pendingGraph;
const unexpected = [];
Date.now = () => now;
globalThis.fetch = async (input, init) => {
  const url = typeof input === "string" ? input : input.url;
  if (init?.cf?.cacheTtl !== 300 || init?.cf?.cacheEverything !== true) unexpected.push(init);
  if (url === site + "/proof_graph_ssot.json") {
    graphRequests++;
    if (pendingGraph) {
      const request = pendingGraph;
      pendingGraph = undefined;
      return request;
    }
    return Response.json(upstream);
  }
  if (url === site + "/TORUS_PHYSICS_AI_BRIEFING.md") {
    briefRequests++;
    return new Response(briefing);
  }
  unexpected.push(url);
  throw new Error("Unexpected request " + url);
};
const { default: worker } = await import("../cloudflare_mcp/src/worker.mjs");

async function get(path, args = {}) {
  const url = new URL(path, site);
  url.search = new URLSearchParams(args);
  const response = await worker.fetch(new Request(url), {});
  assert.equal(response.status, 200, path);
  return response.json();
}
async function rpc(method, params = {}) {
  const response = await worker.fetch(new Request(site + "/mcp", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 7, method, params }),
  }), {});
  assert.equal(response.status, 200);
  const payload = await response.json();
  assert.equal(payload.id, 7);
  assert.equal(payload.error, undefined);
  return payload.result;
}
async function tool(name, args = {}, error = false) {
  const result = await rpc("tools/call", { name: "torus_" + name, arguments: args });
  assert.equal(result.isError, error, JSON.stringify(args));
  return JSON.parse(result.content[0].text);
}
async function proof(key, error = false) {
  const args = { edge_or_theorem: key };
  const out = await tool("get_lean_proof", args, error);
  assert.deepEqual(await get("/api/proof", args), out, key);
  return out;
}
async function search(query, limit = 1) {
  const args = { query, limit };
  const out = await tool("search_graph", args);
  assert.deepEqual(await get("/api/search", args), out, query);
  return out;
}
async function versions(version) {
  assert.equal((await get("/mcp")).version, version);
  assert.equal((await get("/openapi.json")).info.version, version);
  assert.equal((await rpc("initialize")).serverInfo.version, version);
  assert.equal((await rpc("tools/list")).tools.length, 5);
  const overview = await tool("postulate_and_overview");
  assert.deepEqual(await get("/api/overview"), overview);
  assert.equal(overview.release_version, version);
  return overview;
}
async function readBriefing() {
  const result = await rpc("resources/read", { uri: "torus://briefing" });
  return result.contents[0].text;
}

for (const path of ["/.env", "/.git/config", "/wp-login.php"]) {
  assert.equal((await worker.fetch(new Request(site + path), {})).status, 403);
}
assert.equal(graphRequests, 0);
const old = await versions("2.5.0");
assert.equal(old.verification.safeverify_theorems, 5012);
assert.ok(pages.every((url) => !Object.values(old.links).includes(url)));
assert.ok(!("pcu_ii_scope" in old));
assert.ok(!("indexed_declarations" in old.graph_statistics));
assert.ok(!("declaration_index" in old.links));
assert.match((await proof("E140")).description_en, /full complex wedge Ω/);
const newName = graph.proof_catalog[0].twierdzenie;
assert.equal((await proof(newName, true)).error_code, "not_found");
assert.deepEqual((await search(newName)).matching_catalog, []);
assert.deepEqual((await search("P2.sigmaStar_prime")).matching_declarations, []);
assert.equal((await proof("P2.sigmaStar_prime", true)).error_code, "not_found");
upstream = graph;
now += 299_999;
assert.deepEqual(await versions("2.5.0"), old);
assert.equal(await readBriefing(), briefing);
assert.equal(graphRequests, 1);
now++;
const current = await versions("2.6.0");
assert.equal(graphRequests, 2);
assert.deepEqual(current.verification, graph.release.verification);
for (const field of ["safeverify_theorems", "safeverify_modules", "safeverify_replayed_constants",
                     "safeguard_a_theorems"]) {
  assert.ok(current.verification[field] > 0);
}
assert.ok(Object.keys(current.verification.nanoda_checked_declarations).length);
assert.match(current.verification.numpy_tests, /^([1-9]\d*)\/\1 PASS$/);
for (const field of ["sorry_ax", "custom_axioms", "authored_custom_structures"]) {
  assert.equal(current.verification[field], 0);
}
assert.ok(pages.every((url) => Object.values(current.links).includes(url)));
assert.equal(graph.release.index_url, site + "/declaration-index.json");
assert.equal(current.links.declaration_index, graph.release.index_url);
const spec = await get("/openapi.json");
assert.match(spec.paths["/api/search"].get.responses[200].description, /matching_declarations/);
assert.match(current.pcu_ii_scope, /Q and antiunitary F/);
assert.match(current.pcu_ii_scope, /F conjugates Ω/);
assert.match(current.mathematics_and_complexity_highlights.join(" "), /full complex wedge Ω/);
assert.doesNotMatch(current.epistemic_boundaries, /M12 applicant/);
for (const term of ["3+1D", "programme", "lattice is a postulate", "Spatial coupling is not derived",
                    "TorPhy (M12) on 13 December 2026", "closed M12.1 on 15 December 2026", "one longitudinal frequency", "31 criteria were still untested", "no platform score or external endorsement", "remain open"]) {
  assert.ok(current.epistemic_boundaries.includes(term), term);
}
const stats = current.graph_statistics;
assert.deepEqual([stats.nodes, stats.proved_edges], [79, 158]);
assert.deepEqual([stats.catalog_declarations, stats.catalog_theorems, stats.catalog_definitions],
                 [109, 79, 30]);
assert.equal(stats.lean_modules, graph.statystyki.liczba_modulow_lean);
assert.equal(stats.indexed_declarations, index.length);
now += 299_999;
briefing = read("TORUS_PHYSICS_AI_BRIEFING.md");
assert.equal(await readBriefing(), briefing);
assert.equal(await readBriefing(), briefing);
assert.equal(briefRequests, 2, "Briefing cache must follow the graph version");

for (const row of records) {
  const name = row.twierdzenie;
  const result = await proof(name);
  assert.equal(result.id, row.id ?? name);
  assert.equal(result.theorem, name);
  assert.deepEqual(result.additional_matches, []);
  assert.ok(row.wypowiedz.trim());
  assert.equal(result.lean_signature, row.wypowiedz);
  assert.equal(result.lean_source_proof, row.kod_dowodu);
  assert.deepEqual(result.axioms, row.axioms);
  assert.equal(result.file, row.plik);
  assert.equal(result.line, row.linia);
  assert.equal(result.github_url, blob + row.plik + "#L" + row.linia);
  assert.ok(row.plik.startsWith("lean4/") && row.linia > 0);
  const short = name.split(".").at(-1);
  assert.ok(row.kod_dowodu.includes(short), name);
  const source = read(row.plik).split("\n");
  assert.ok(source.slice(row.linia - 1, row.linia + 30).join("\n").includes(short), name);
  const hits = await search(name);
  assert.equal(hits.matching_declarations.length, 1);
  assert.equal(hits.matching_declarations[0].theorem, name);
  assert.equal(hits.matching_declarations[0].has_inline_source, true);
  if (row.id) {
    assert.deepEqual(await proof(row.id), result);
    assert.deepEqual([result.type, result.from, result.to], [row.typ, row.z, row.do]);
    assert.equal(hits.matching_edges[0].id, row.id);
  } else {
    const start = row.linia - 1;
    const body = source.slice(start, start + row.kod_dowodu.split("\n").length).join("\n");
    assert.equal(body.trimEnd(), row.kod_dowodu.trimEnd());
    assert.equal(result.kind, row.rodzaj === "twierdzenie" ? "theorem" : "definition");
    assert.equal(result.module, row.modul);
    assert.ok(["https:", "http:"].includes(new URL(row.publication).protocol));
    assert.ok(Array.isArray(row.dependencies));
    for (const field of ["publication", "group", "dependencies"]) assert.deepEqual(result[field], row[field]);
    assert.equal(hits.matching_catalog.length, 1);
    const [brief] = hits.matching_catalog;
    assert.equal(brief.theorem, name);
    for (const [field, value] of Object.entries(brief)) assert.deepEqual(result[field], value);
    assert.ok(!("from" in result));
  }
  for (const lang of ["en", "pl"]) {
    assert.equal(result["label_" + lang], row["etykieta_" + lang]);
    assert.equal(result["description_" + lang], row["opis_" + lang]);
  }
}
let missingLines = 0;
for (const [name, module, line, kind, signature, axioms] of index) {
  if (inlineNames.has(name)) continue;
  const file = "lean4/" + module.replaceAll(".", "/") + ".lean";
  if (line === null) missingLines++;
  const expected = {
    id: name, theorem: name, kind: kinds[kind], module, file, line, has_inline_source: false,
    github_url: blob + file + (line ? "#L" + line : ""),
  };
  assert.deepEqual((await search(name)).matching_declarations, [expected], name);
  assert.deepEqual(await proof(name), {
    ...expected, lean_signature: signature, axioms, lean_source_proof: null, additional_matches: [],
  }, name);
}
assert.ok(missingLines > 0);
const module = "TorusPhysics.Branch1_CarryFree.SkolemSL2Z";
const names = index.filter(([, mod]) => mod === module).map(([name]) => name);
assert.ok(names.length);
const moduleHits = await search(" " + module.toLowerCase() + " ", 50);
assert.deepEqual(moduleHits.matching_declarations.map((hit) => hit.theorem), names);
assert.deepEqual(await proof("  09_33_NAPRAWA_PETLA "), await proof("III_09_33_naprawa_petla"));
for (const [limit, count] of [[0, 1], [3, 3], [500, 50]]) {
  const hits = await search("LanglandsFirstMainLemma.", limit);
  assert.equal(hits.matching_declarations.length, count);
  for (const [key, rows] of Object.entries(hits)) {
    if (key.startsWith("matching_")) assert.ok(rows.length <= count, key);
  }
}
const broad = await tool("search_graph", { query: "LanglandsFirstMainLemma." });
assert.equal(broad.matching_declarations.length, 15);
assert.deepEqual((await search("TorusPhysics.Missing.no_decl")).matching_declarations, []);
const e140 = await proof(" e140 ");
assert.equal(e140.id, "E140");
assert.deepEqual(await proof("primordial_su2_code_reconstruction_iff"), e140);
assert.match(e140.lean_signature, /canonicalWedge/);
assert.match(e140.description_en, /Ω/);
assert.match(e140.description_pl, /Ω/);
assert.equal((await proof("E25")).id, "E25");
assert.equal((await proof("TorusPhysics.AbcBridge.from_bound_E25")).kind, "theorem");
assert.equal((await proof("TorusPhysics.PCU.Generation.F")).kind, "definition");
assert.ok((await search("tetrahedron")).matching_edges.length);
assert.ok((await search(graph.proof_catalog[0].etykieta_pl)).matching_catalog.length);
assert.ok((await tool("trace_causal_path", { node_id: "ppn_sfera_fotonowa" })).reachable_from_root);
assert.ok((await tool("list_original_discoveries", { class_filter: "IV" })).original_edges_count > 0);
for (const [key, count] of [
  ["TorusPhysics.Missing.no_decl", 0],
  ["TorusPhysics.PCU.Generation.F_", 10],
  ["TorusPhysics.PrimordialOscillatorSelfSimulation.", 11],
  ["SIGMASTAR_PRIME", 2],
  ["LEKCJAMODULO.CZESC2.P61", 2],
  ["LanglandsFirstMainLemma.", 159],
]) {
  const out = await proof(key, true);
  assert.equal(out.error_code, count ? "ambiguous" : "not_found");
  assert.ok(out.hint);
  assert.equal(out.match_count, count);
  assert.equal(out.matches.length, Math.min(15, count));
  assert.equal(new Set(out.matches.map((m) => m.theorem)).size, out.matches.length);
  assert.ok(!("lean_source_proof" in out));
}
assert.equal(graphRequests, 2);
const first = graph.proof_catalog[0];
upstream = { ...graph, proof_catalog: [first, first] };
briefing = "Torus Physics 2.5.0 /proof-catalog.html. Next release 2.6.0.";
now++;
assert.equal((await proof(first.twierdzenie, true)).match_count, 2);
assert.deepEqual(JSON.parse(await readBriefing()).postulate, await get("/api/overview"));
assert.equal(briefRequests, 3, "The same version can be republished with different graph contents");
upstream = { ...graph, declaration_index: index.slice(1) };
now += 300_000;
const badGraph = await worker.fetch(new Request(site + "/mcp"), {});
assert.equal(badGraph.status, 502);
assert.match((await badGraph.json()).error, /Declaration index/);
// A rejected refresh must neither keep serving old proofs nor poison the next load.
upstream = legacy;
assert.deepEqual(await versions("2.5.0"), old);
assert.equal((await proof("P2.sigmaStar_prime", true)).error_code, "not_found");
assert.deepEqual((await search(newName)).matching_declarations, []);
assert.equal(graphRequests, 5);
// A late response from an earlier request must not overwrite the refreshed snapshot.
now += 300_000;
let finishOld;
pendingGraph = new Promise((resolve) => { finishOld = resolve; });
const inFlight = get("/mcp");
assert.equal(graphRequests, 6);
upstream = graph;
assert.deepEqual(await versions("2.6.0"), current);
finishOld(Response.json(legacy));
assert.equal((await inFlight).version, "2.5.0");
assert.equal((await proof("P2.sigmaStar_prime")).theorem, "P2.sigmaStar_prime");
assert.equal(graphRequests, 7);
assert.deepEqual(unexpected, []);
console.log("MCP and REST passed offline for 158 edges, 109 catalog entries, 3049 indexed declarations and legacy cache transitions.");
