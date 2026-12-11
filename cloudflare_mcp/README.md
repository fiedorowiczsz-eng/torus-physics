# Torus Physics — Remote Cloudflare MCP Server & Full-Site Analytics Setup

This folder deploys a zero-dependency **Cloudflare Worker** exposing the complete 79-node, 158-edge Lean 4 Proof & Transition Graph (`0 sorryAx`) over:
- **Remote MCP Streamable HTTP:** `POST/GET/DELETE /mcp` (for **Claude.ai Web**, **ChatGPT Connectors**, **Cursor**, **Codex**, and **Claude Code**)
- **OpenAPI 3.1.0 REST API:** `/openapi.json` & `/api/{overview,discoveries,trace,proof,search}` (for **ChatGPT Custom GPT Actions** & direct browser queries)

The Worker automatically fetches and caches `https://torusphysics.com/proof_graph_ssot.json` and `https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md`, so every push to `main` keeps the remote MCP server synchronized automatically.

---

## 1. Put `torusphysics.com` Behind Cloudflare (Full-Site Analytics + Root `/mcp` Routing)

Routing the entire `torusphysics.com` domain through Cloudflare gives you:
1. **Zero-cookie Web Analytics** plus **Edge Traffic Metrics** showing **every PDF download (`Paper 0–3`)** and **every AI bot crawl** (`GPTBot`, `OAI-SearchBot`, `ClaudeBot`, `PerplexityBot`) that JavaScript analytics cannot track.
2. Clean root-domain Worker mounting (`https://torusphysics.com/mcp` and `https://torusphysics.com/openapi.json`) while GitHub Pages continues serving static HTML, PDFs, and Lean docs.

Checklist after logging into Cloudflare (`dash.cloudflare.com`):
1. **Add site:** `torusphysics.com` -> Free plan -> verify DNS imports the four GitHub Pages `A` records (`185.199.108.153`, `185.199.109.153`, `185.199.110.153`, `185.199.111.153`) and `www` `CNAME` (`fiedorowiczsz-eng.github.io`), all **Proxied** (orange cloud).
2. **CRITICAL — Set `SSL/TLS` → `Overview` → `Full`** *(never `Flexible`, otherwise GitHub Pages enforces HTTPS redirects in an infinite loop)*. Keep **Always Use HTTPS** enabled.
3. **Update nameservers at GoDaddy** (`ns01.domaincontrol.com` / `ns02.domaincontrol.com`) to the two Cloudflare nameservers shown in your dashboard.
4. **Enable Analytics:** turn on **Analytics & Logs → Web Analytics** (Automatic setup injects Cloudflare's lightweight, privacy-first beacon without cookie banners), and view **Analytics → Traffic** for PDF & AI crawler counts.

---

## 2. Deploy the Remote MCP Worker (`0 USD / 100k req/day Free Tier`)

Test locally first (Node 22+):

```bash
node cloudflare_mcp/test_worker.mjs
```

Deploy to Cloudflare (`workers.dev` immediately, then custom routes on `torusphysics.com`):

```bash
# Option A (Zero-dependency Python API v4 deployer, works with any Node/Python):
python3 cloudflare_mcp/deploy_cloudflare.py --self-test
python3 cloudflare_mcp/deploy_cloudflare.py --email-file /path/to/email --key-file /path/to/api_key

# Option B (Wrangler CLI, requires Node >= 22.19):
cd cloudflare_mcp
npx wrangler login
npx wrangler deploy
```

Once `torusphysics.com` nameservers are active in Cloudflare, uncomment `routes` inside [`wrangler.toml`](wrangler.toml) and run `npx wrangler deploy` again so both URLs work cleanly:
- Remote MCP endpoint: `https://torusphysics.com/mcp`
- Custom GPT OpenAPI schema: `https://torusphysics.com/openapi.json`

---

## 3. Connect AI Clients Remotely (Zero Python Required)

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
