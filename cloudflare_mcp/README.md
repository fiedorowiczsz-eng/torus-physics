# Torus Physics — Remote Cloudflare MCP Server & Full-Site Analytics Setup

This folder deploys a zero-dependency **Cloudflare Worker** exposing the complete 79-node, 158-edge Lean 4 Proof & Transition Graph (`0 sorryAx`) over:
- **Remote MCP Streamable HTTP:** `POST/GET/DELETE /mcp` (for **Claude.ai Web**, **ChatGPT Connectors**, **Cursor**, **Codex**, and **Claude Code**)
- **OpenAPI 3.1.0 REST API:** `/openapi.json` & `/api/{overview,discoveries,trace,proof,search}` (for **ChatGPT Custom GPT Actions** & direct browser queries)

## What a proof lookup returns

The deployment reads [the current graph](https://torusphysics.com/proof_graph_ssot.json) and [the briefing](https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md) with a five-minute in-process cache. Static files arrive through GitHub Pages. Changes to the Worker itself require a separate deployment. The version and audit counts come from the loaded release. A separate fallback supports the 2.5.0 graph during a transition.

- [Search for a theorem](https://torusphysics.com/api/search?query=memory_bound). `torus_search_graph` returns nodes and edges, `matching_catalog` for publication groups and `matching_declarations` for the full index. Each section has its own result limit.
- [Retrieve E140](https://torusphysics.com/api/proof?edge_or_theorem=E140) or supply a qualified Lean name to `torus_get_lean_proof`. The endpoint accepts a unique substring and reports candidates if the match is ambiguous.
- Edges and publication entries carry source snippets. Other declarations have a statement, axiom report and source URL with `lean_source_proof: null`. When the export has no line number, the URL leads to the file. The [web catalogue](https://torusphysics.com/proof-catalog.html) also searches every indexed name and module.

## Offline verification

Run the following commands at the repository root with Node 22 and Python 3.11. The tests use local data and exercise both transports, REST and the graph cache.

```sh
python3 scripts/test_mcp.py
node scripts/test_mcp.mjs
node cloudflare_mcp/test_worker.mjs
python3 cloudflare_mcp/deploy_cloudflare.py --self-test
```

## Update an existing deployment

Record the current Worker version, routes, bindings, compatibility date and the static release before uploading a new module. Keep credentials outside the repository. Validate a version against both data formats before switching traffic. Keep existing routes, DNS, authentication and TLS settings intact. The optional route examples in the configuration file describe a new installation.

When Pages has published the static site, compare the live graph, briefing and index to their release hashes. Check the version on `/openapi.json`, run a proof and a catalogue query over MCP and REST, and allow for the cache lifetime. Restore the previous versions if static content and proof responses disagree after refresh.

## Connect MCP clients

**Cursor / Codex / MCP clients supporting HTTP URLs:**

```json
{
  "mcpServers": {
    "torus-physics": {
      "url": "https://torusphysics.com/mcp"
    }
  }
}
```

**Claude.ai (Web) / ChatGPT:**
- **Claude.ai Settings → Connectors / Integrations:** paste `https://torusphysics.com/mcp`.
- **ChatGPT Custom GPT → Actions → Import from URL:** paste `https://torusphysics.com/openapi.json`.
