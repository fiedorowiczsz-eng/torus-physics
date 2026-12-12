#!/usr/bin/env node
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const graphCands = [
  path.resolve(here, "../proof_graph/proof_graph_ssot.json"),
  path.resolve(
    here,
    "../../wydanie-przyczynowe/GRAF_POKRYC_I_WYNIKAN_LEAN.json"
  ),
];
const briefCands = [
  path.resolve(here, "../TORUS_PHYSICS_AI_BRIEFING.md"),
  path.resolve(here, "../../publikacja/TORUS_PHYSICS_AI_BRIEFING.md"),
];

const graphPath = graphCands.find((p) => fs.existsSync(p));
const briefPath = briefCands.find((p) => fs.existsSync(p));
assert(graphPath, "Missing SSOT graph JSON for Worker test");
assert(briefPath, "Missing TORUS_PHYSICS_AI_BRIEFING.md for Worker test");

const graphRaw = fs.readFileSync(graphPath, "utf8");
const briefRaw = fs.readFileSync(briefPath, "utf8");

globalThis.fetch = async (input) => {
  const s = typeof input === "string" ? input : String(input?.url || input);
  if (s.includes("proof_graph_ssot.json")) {
    return new Response(graphRaw, {
      status: 200,
      headers: { "Content-Type": "application/json" },
    });
  }
  if (s.includes("TORUS_PHYSICS_AI_BRIEFING.md")) {
    return new Response(briefRaw, {
      status: 200,
      headers: { "Content-Type": "text/markdown" },
    });
  }
  if (s.endsWith("/AGENTS.md")) {
    return new Response("# AI Agent Discovery & Verification Guide\n", {
      status: 200,
      headers: { "Content-Type": "text/markdown; charset=utf-8" },
    });
  }
  if (s.endsWith("/favicon.ico")) {
    return new Response("ICO", {
      status: 200,
      headers: { "Content-Type": "image/x-icon" },
    });
  }
  return new Response("Not Found", { status: 404 });
};

const { default: worker } = await import("./src/worker.mjs");
const env = {};

async function callWorker(pathAndQuery, init = {}) {
  const req = new Request(`https://torusphysics.com${pathAndQuery}`, init);
  return worker.fetch(req, env);
}

async function rpc(method, params = {}, id = 1, extraHeaders = {}) {
  const resp = await callWorker("/mcp", {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      ...extraHeaders,
    },
    body: JSON.stringify({ jsonrpc: "2.0", id, method, params }),
  });
  return resp;
}

// 1. CORS preflight
const opt = await callWorker("/mcp", { method: "OPTIONS" });
assert.equal(opt.status, 204);
assert.equal(opt.headers.get("Access-Control-Allow-Origin"), "*");

// 2. GET /mcp info vs GET SSE (405)
const getInfo = await callWorker("/mcp", { method: "GET" });
assert.equal(getInfo.status, 200);
const infoJson = await getInfo.json();
assert.equal(infoJson.tools.length, 5);

const getSse = await callWorker("/mcp", {
  method: "GET",
  headers: { Accept: "text/event-stream" },
});
assert.equal(getSse.status, 405);

// 3. initialize & notifications/initialized
const initResp = await rpc(
  "initialize",
  { protocolVersion: "2025-03-26" },
  1
);
assert.equal(initResp.status, 200);
const initBody = await initResp.json();
assert.equal(initBody.result.protocolVersion, "2025-03-26");
assert.equal(initBody.result.serverInfo.name, "torus-physics-mcp");

const notifResp = await callWorker("/mcp", {
  method: "POST",
  headers: { "Content-Type": "application/json" },
  body: JSON.stringify({
    jsonrpc: "2.0",
    method: "notifications/initialized",
  }),
});
assert.equal(notifResp.status, 202);

// 4. tools/list
const listResp = await (await rpc("tools/list", {}, 2)).json();
assert.equal(listResp.result.tools.length, 5);

// 5. All 5 tools/call
const t1 = await (
  await rpc(
    "tools/call",
    { name: "torus_postulate_and_overview", arguments: {} },
    3
  )
).json();
const ov = JSON.parse(t1.result.content[0].text);
assert.equal(ov.graph_statistics.nodes, 79);
assert.equal(ov.graph_statistics.proved_edges, 158);
assert.ok(ov.quantum_gravity_spotlight.paper.includes("Paper 3"));

const t2 = await (
  await rpc(
    "tools/call",
    {
      name: "torus_list_original_discoveries",
      arguments: { class_filter: "IV" },
    },
    4
  )
).json();
const d4 = JSON.parse(t2.result.content[0].text);
assert.ok(d4.original_edges_count >= 5);

const t3 = await (
  await rpc(
    "tools/call",
    {
      name: "torus_trace_causal_path",
      arguments: { node_id: "ppn_sfera_fotonowa" },
    },
    5
  )
).json();
const tr = JSON.parse(t3.result.content[0].text);
assert.equal(tr.reachable_from_root, true);
assert.ok(tr.shortest_path_length > 0);

const t4 = await (
  await rpc(
    "tools/call",
    { name: "torus_get_lean_proof", arguments: { edge_or_theorem: "E140" } },
    6
  )
).json();
const pr = JSON.parse(t4.result.content[0].text);
assert.equal(pr.id, "E140");
assert.ok(pr.lean_signature.length > 10);

const t4ow = await (
  await rpc(
    "tools/call",
    { name: "torus_get_lean_proof", arguments: { edge_or_theorem: "E151" } },
    60
  )
).json();
const prow = JSON.parse(t4ow.result.content[0].text);
assert.equal(prow.id, "E151");
assert.ok(prow.lean_signature.length > 10);

const t5 = await (
  await rpc(
    "tools/call",
    { name: "torus_search_graph", arguments: { query: "tetrahedron" } },
    7
  )
).json();
const sr = JSON.parse(t5.result.content[0].text);
assert.ok(sr.matching_edges.length >= 1);

// 6. SSE framing & resources/read
const ssePost = await rpc("tools/list", {}, 8, {
  Accept: "text/event-stream",
});
assert.ok(ssePost.headers.get("Content-Type").includes("text/event-stream"));
const sseTxt = await ssePost.text();
assert.ok(sseTxt.startsWith("event: message\ndata: "));

const rb = await (
  await rpc("resources/read", { uri: "torus://briefing" }, 9)
).json();
assert.ok(rb.result.contents[0].text.includes("Quantum Gravity"));

const bands = await (
  await rpc("resources/read", { uri: "torus://bands" }, 10)
).json();
assert.equal(JSON.parse(bands.result.contents[0].text).length, 14);

// 7. OpenAPI & REST /api/search
const oa = await (await callWorker("/openapi.json")).json();
assert.equal(oa.openapi, "3.1.0");
assert.ok(oa.paths["/api/search"]);

const apiSr = await (await callWorker("/api/search?query=Skyrme")).json();
assert.ok(apiSr.matching_edges.length >= 1 || apiSr.matching_nodes.length >= 1);

// 8. Edge scanner shield (403), copilot-instructions rewrite (200), passthrough, and /api/* 404
for (const probe of [
  "/.env",
  "/database/.env",
  "/wp-login.php",
  "//website/wp-includes/wlwmanifest.xml",
  "/test.php",
  "/.git/config",
  "/litellm_config.yml",
]) {
  const r = await callWorker(probe);
  assert.equal(r.status, 403, `Expected 403 for scanner probe ${probe}`);
}

const copilotResp = await callWorker("/.github/copilot-instructions.md");
assert.equal(copilotResp.status, 200);
assert.ok((await copilotResp.text()).includes("AI Agent Discovery"));

const favResp = await callWorker("/favicon.ico");
assert.equal(favResp.status, 200);

const api404 = await callWorker("/api/unknown");
assert.equal(api404.status, 404);

console.log(
  `[CLOUDFLARE MCP WORKER SELF-TEST PASS] tools=${listResp.result.tools.length}, ` +
    `nodes=${ov.graph_statistics.nodes}, edges=${ov.graph_statistics.proved_edges}`
);
