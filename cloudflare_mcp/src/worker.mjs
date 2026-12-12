/**
 * Zero-dependency Cloudflare Worker exposing the Torus Physics Lean 4
 * Proof & Transition Graph (79 nodes, 158 proved edges) over:
 *   1. Remote MCP Streamable HTTP (/mcp, plus / on *.workers.dev & mcp.*)
 *   2. OpenAPI 3.1.0 REST endpoints (/openapi.json, /api/*) for Custom GPTs
 */

const SERVER_INFO = { name: "torus-physics-mcp", version: "2.5.0" };
const DEFAULT_GRAPH_URL = "https://torusphysics.com/proof_graph_ssot.json";
const DEFAULT_BRIEFING_URL =
  "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md";
const GITHUB_BLOB_BASE =
  "https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/";
const ALLOWED_CLASSES = new Set(["I", "II", "III", "IV"]);
const SUPPORTED_VERSIONS = new Set(["2025-06-18", "2025-03-26", "2024-11-05"]);
const CACHE_TTL_MS = 300_000;

const POSTULATE_SUMMARY = {
  postulate_title: "Fundamental Postulate — The Primordial Creation Unit",
  author: "Szymon Fiedorowicz",
  statement_en:
    "At the very foundation exists one primordial object: a pair of " +
    "mutually quadrature-coupled complex phase oscillations (z1, z2) in " +
    "C^2 ~= R^4 governed by one reversible 4-line Cayley/quadrature rule " +
    "(x = nT + r, canonical wedge Omega(u,v) = u1*v2 - u2*v1). Every field " +
    "of mathematics and every law of physics emerge from this object — " +
    "hence all reality originates from it, and the goal of this work is " +
    "to prove this theorem by theorem.",
  verification: {
    lean_version: "v4.37.0-rc1 + Mathlib",
    safeverify_theorems: 5012,
    safeverify_modules: 99,
    safeverify_replayed_constants: 2033,
    safeguard_a_theorems: 344,
    nanoda_checked_declarations: {
      quantum_gravity_14_modules: 45455,
      four_space_diversity_and_clock: 27310,
      primordial_oscillator_self_sim: 17647,
      chemistry_mappings_and_fine_structure: 29152,
      koide_and_boyle_turok_zero_higgs: 28981,
      weak_pmns_and_neutrinos: 20578,
      nuclear_baryons_deuteron_and_dark_sector: 21676,
    },
    sorry_ax: 0,
    custom_axioms: 0,
    authored_custom_structures: 0,
    frozen_spec_sha256:
      "80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f",
    numpy_tests: "54/54 PASS",
  },
  epistemic_boundaries:
    "Open Clay problems (EffectiveAbc, DirichletGRH, ValiantPermanentGap) " +
    "are explicitly typed as unassumed `Conjecture_* : Prop` definitions in " +
    "Spec.lean, never axioms or sorry. Classical literature pillars " +
    "(Fermat 3,4, Weil RH over F_p, Polya 1913, Grenet 2011, Strassen " +
    "1988, Koide 1982/1983, Boyle-Turok 2021, Fock 1935, Yilmaz 1958, " +
    "Makukov-Mychelkin 2018) " +
    "are cleanly separated from Author's Original Contributions " +
    "(Classes I-V).",
  mathematics_and_complexity_highlights: [
    "E140-E141 (Seed): SU(2) code reconstruction iff (S^3 norm + 3+1D " +
      "tau^2) & K-level nested self-simulation",
    "E112-E114/E139: Bilinear wedge rigidity, flat Z collapse & CharP 2 " +
      "perm=det collapse in every dim",
    "E67 (Paper 1 PDF): Constructive cutoff B & O(B) single-pass " +
      "GL(2,Z) Skolem zero scanner",
    "E130 (Paper 2 PDF): Pasten-Leibniz 8Z != 16Z local radical vs " +
      "global ideal gap on 3+13=16",
    "E127-E131 (Goal_28): Polya 2x2 vs 3x3 no-go (0/512), Grenet 7x7 " +
      "lift & 2^k CRT bisection",
    "Goal_27 / E01-E05: Unconditional F_p Weil RH, Catalan, AKS, sharp " +
      "sqrt(5) Hurwitz, cardioid 1/5",
  ],
  physics_and_spacetime_highlights: [
    "E137: 3+1=4 regular tetrahedron (3a/pi)arccos(-1/3), K_{1,3} ratio " +
      "9/4 & Schur signature (3,1)",
    "E138: Internal reference clock odplywDarkPortProb resolves S^3 " +
      "metric 2|sin(delta/2)| over Bloch S^2",
    "E80 / E98: SU(2) equator chi=1/8 (Open Problem 43), N=3 Koide " +
      "generation lock & 118 Fock elements",
    "E142-E146: Two-sided Fock R^3 <-> S^3 & Hopf-KS Coulomb, O(4) sp^3 " +
      "-1/3, S^3 Madelung Z=2..168, Z/N Z Huckel 4m+2 & AGM " +
      "invAlphaGeom(1/5) in (137.049, 137.051) with alpha = Z_0/(2 R_K)",
    "E147-E149: First-principles Z_3 equipartition Q=2/3 (no Brannen), " +
      "theta_0=2/9 & 6*pi^5 brackets, and Boyle-Turok (arXiv:2110.06258) " +
      "Weyl zero-Higgs (0,12,36,48) via composite SU(2) wedge Omega(u,v)",
    "E150-E158 (external 31-criteria mapping, M12 applicant): Neutrino neutrality Y_L=-1/2 & chiral " +
      "parity (E150), uTBM PMNS + tetrahedral -1/3 + holonomy " +
      "sin^2(theta_13) in (0.024,0.025) (E151), G_F/sqrt(2)=1/(2v^2) " +
      "Michel 1/2 (E152), Sargent Delta^5/30 beta decay (E153), neutron " +
      "negative <r^2>_n (E154), deuteron Q_d>0 (E155), Mayer-Jensen " +
      "magic [2,8,20,28,50,82,126] (E156), Goldstone pion S^3 & GMO " +
      "(E157), and dark hopfion H!=0 + a_0=cH_0/(2*pi) (E158)",
    "E86-E87/E103: Unique ! PPN=(1,1,1), throat b/R=2 & falsifiable " +
      "+4.63% EHT shadow (b_crit=2eM)",
  ],
  quantum_gravity_spotlight: {
    paper:
      "Paper 3 (14 Lean 4 modules, 131 public QG theorems, 45,455 " +
      "nanoda-checked declarations, 0 sorryAx)",
    summary:
      "A single quadratic Torus phase-strain stiffness K > 0 locks both " +
      "Newton's G = c^4/(64*pi*K) and GW modal mass mu_TT = c^2*V/" +
      "(16*pi*G) with zero free relative couplings, while Skyrme core " +
      "regularization s_ell(r) = sqrt(r^2 + ell^2) gives global radial " +
      "null completeness on (-inf, +inf) and preserves the testable +4.63% " +
      "EHT black-hole shadow b_crit = 2eM.",
    highlights: [
      "E132 (TidalDetector): Two-pulse TT Fock vacuum weights " +
        "(0, 4*kappa^2) vs classical (2*kappa^2, 2*kappa^2)",
      "E133 (SupportedMasses): Non-separable BMV two-mass clock " +
        "entanglement inside (0, 2*pi)",
      "E136 (UnifiedActionBridge): Same stiffness K locks kappa^2 = " +
        "2*pi*G*hbar*omega^3/(c^2*V) to BMV G",
      "E134-E135 (CoreRegularization): Cures -M^2*E^2/r^4 via throat " +
        "E^2*(M-ell)/ell^3 & keeps 2eM",
    ],
    scope_note:
      "Linearized weak-field TT quantization + prescribed Skyrme core " +
      "ansatz; nonlinear backreaction open.",
  },
  next_steps_trajectory:
    "Extending Lean 4 formalization of emergent gauge/matter dynamics, " +
    "interactive 3D/4D S^3 and nested simulation visuals, high-precision " +
    "torus_engine benchmarks, dual-kernel tooling, and experimental tests " +
    "(EHT +4.63% shadow, BMV clock entanglement, two-pulse TT detectors).",
  links: {
    website: "https://torusphysics.com/",
    openwave_criteria_mapping: "https://torusphysics.com/#openwave",
    remote_mcp: "https://torusphysics.com/mcp",
    openapi_spec: "https://torusphysics.com/openapi.json",
    paper0_pdf:
      "https://torusphysics.com/papers/paper0_primordial_creation_unit.pdf",
    paper0_web: "https://torusphysics.com/paper.html",
    paper1_pdf:
      "https://torusphysics.com/papers/paper1_unimodular_skolem_lean4.pdf",
    paper2_pdf:
      "https://torusphysics.com/papers/" +
      "paper2_local_lifts_vs_pasten_derivatives_lean4.pdf",
    paper3_pdf:
      "https://torusphysics.com/papers/" +
      "paper3_quantum_gravity_unified_action_lean4.pdf",
    ai_briefing: "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md",
    github: "https://github.com/fiedorowiczsz-eng/torus-physics",
    email: "torusphysics@gmail.com",
    x_twitter: "https://x.com/TorusPhysics",
  },
};

const TOOL_SPECS = [
  {
    name: "torus_postulate_and_overview",
    description:
      "Return the Fundamental Postulate (all mathematics and physics " +
      "emerge from the quadrature-coupled Primordial Creation Unit), " +
      "dual-kernel SafeVerify + Rust nanoda metrics, epistemic rules, " +
      "flagship original discoveries, and project roadmap.",
    inputSchema: { type: "object", properties: {} },
  },
  {
    name: "torus_list_original_discoveries",
    description:
      "List all authorial original contributions (Classes I-IV) across " +
      "nodes and edges, separated from classical literature foundations.",
    inputSchema: {
      type: "object",
      properties: {
        class_filter: {
          type: "string",
          description: "Filter by 'all', 'I', 'II', 'III', or 'IV'.",
        },
      },
    },
  },
  {
    name: "torus_trace_causal_path",
    description:
      "Trace the shortest proved Lean 4 causal chain from the primordial " +
      "seed (`akt_modulo` or `klin_kompaktyzacja_dwukierunkowa`) to any " +
      "target node ID, plus incoming/outgoing theorem links.",
    inputSchema: {
      type: "object",
      properties: {
        node_id: {
          type: "string",
          description: "Target node ID (e.g. 'ppn_sfera_fotonowa').",
        },
        from_root: {
          type: "string",
          description: "Optional start root (default 'akt_modulo').",
        },
      },
      required: ["node_id"],
    },
  },
  {
    name: "torus_get_lean_proof",
    description:
      "Fetch the verified Lean 4 type signature, source proof code, " +
      "kernel axioms, and GitHub line link for any edge E01..E158 or " +
      "theorem.",
    inputSchema: {
      type: "object",
      properties: {
        edge_or_theorem: {
          type: "string",
          description:
            "Edge ID (e.g. 'E140') or Lean theorem substring.",
        },
      },
      required: ["edge_or_theorem"],
    },
  },
  {
    name: "torus_search_graph",
    description:
      "Search the 79-node, 158-edge proof graph across titles, Lean 4 " +
      "theorem names, mathematical statements, and descriptions.",
    inputSchema: {
      type: "object",
      properties: {
        query: { type: "string", description: "Search keyword." },
        limit: {
          type: "integer",
          description: "Max items per section (1..50, default 15).",
        },
      },
      required: ["query"],
    },
  },
];

const CORS_HEADERS = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, POST, DELETE, OPTIONS",
  "Access-Control-Allow-Headers":
    "Content-Type, Accept, Authorization, MCP-Protocol-Version, " +
    "Mcp-Session-Id, Last-Event-ID",
  "Access-Control-Expose-Headers": "MCP-Protocol-Version, Mcp-Session-Id",
};

const memCache = {
  graph: null,
  graphUrl: "",
  graphTs: 0,
  briefing: null,
  briefingUrl: "",
  briefingTs: 0,
};

function normalizeGraph(raw) {
  const nodes = raw.wezly || [];
  const edges = raw.krawedzie || [];
  const nodesById = new Map();
  const adjOut = new Map();
  const adjIn = new Map();

  for (const w of nodes) {
    if (!w.tytul_en) w.tytul_en = w.tytul || w.tytul_pl || w.id;
    if (w.podtytul_en == null) {
      w.podtytul_en = w.podtytul || w.podtytul_pl || "";
    }
    if (w.autorska_klasa == null) w.autorska_klasa = "";
    nodesById.set(w.id, w);
    adjOut.set(w.id, []);
    adjIn.set(w.id, []);
  }

  for (const k of edges) {
    let plik = k.plik || "";
    if (plik.startsWith("LekcjaModulo/")) {
      plik = "lean4/" + plik.slice("LekcjaModulo/".length);
    }
    k.plik = plik;
    if (k.etykieta_en == null) {
      k.etykieta_en = k.etykieta || k.etykieta_pl || "";
    }
    if (k.opis_en == null) k.opis_en = k.opis || k.opis_pl || "";
    if (k.mech_en == null) k.mech_en = k.mech_pl || "";
    if (k.autorska_klasa == null) k.autorska_klasa = "";
    if (adjOut.has(k.z)) adjOut.get(k.z).push(k);
    if (adjIn.has(k.do)) adjIn.get(k.do).push(k);
  }

  return { raw, nodes, edges, nodesById, adjOut, adjIn };
}

async function loadState(env) {
  const graphUrl = env?.GRAPH_URL || DEFAULT_GRAPH_URL;
  const now = Date.now();
  if (
    memCache.graph &&
    memCache.graphUrl === graphUrl &&
    now - memCache.graphTs < CACHE_TTL_MS
  ) {
    return memCache.graph;
  }
  const resp = await fetch(graphUrl, {
    cf: { cacheTtl: 300, cacheEverything: true },
  });
  if (!resp.ok) {
    throw new Error(`Failed to load SSOT graph: HTTP ${resp.status}`);
  }
  const raw = await resp.json();
  const state = normalizeGraph(raw);
  memCache.graph = state;
  memCache.graphUrl = graphUrl;
  memCache.graphTs = now;
  return state;
}

async function loadBriefingText(env, state) {
  const briefUrl = env?.BRIEFING_URL || DEFAULT_BRIEFING_URL;
  const now = Date.now();
  if (
    memCache.briefing &&
    memCache.briefingUrl === briefUrl &&
    now - memCache.briefingTs < CACHE_TTL_MS
  ) {
    return memCache.briefing;
  }
  try {
    const resp = await fetch(briefUrl, {
      cf: { cacheTtl: 300, cacheEverything: true },
    });
    if (resp.ok) {
      const txt = await resp.text();
      memCache.briefing = txt;
      memCache.briefingUrl = briefUrl;
      memCache.briefingTs = now;
      return txt;
    }
  } catch (_) {
    // Fallback below if upstream briefing fetch is unreachable.
  }
  return JSON.stringify(
    { postulate: POSTULATE_SUMMARY, stats: state.raw.statystyki || {} },
    null,
    2
  );
}

function nodeBrief(w) {
  return {
    id: w.id,
    band: w.pas,
    status: w.status,
    original_class: w.autorska_klasa || "",
    title_en: w.tytul_en,
    title_pl: w.tytul_pl,
    subtitle_en: w.podtytul_en,
    causal_intuition_en: w.intuicja_en || "",
    causal_intuition_pl: w.intuicja_pl || "",
    theorems: w.twierdzenia || [],
  };
}

function edgeBrief(k, nodesById) {
  const lin = k.linia || 1;
  const zNode = nodesById.get(k.z) || {};
  const doNode = nodesById.get(k.do) || {};
  return {
    id: k.id,
    from: k.z,
    from_title: zNode.tytul_en || k.z,
    to: k.do,
    to_title: doNode.tytul_en || k.do,
    bidirectional: Boolean(k.bidirectional),
    type: k.typ,
    relation: k.relacja,
    original_class: k.autorska_klasa || "",
    label_en: k.etykieta_en,
    label_pl: k.etykieta_pl,
    theorem: k.twierdzenie,
    file: k.plik,
    line: lin,
    github_url: `${GITHUB_BLOB_BASE}${k.plik || ""}#L${lin}`,
  };
}

function toolPostulateAndOverview(state) {
  const stats = state.raw.statystyki || {};
  return {
    ...POSTULATE_SUMMARY,
    graph_statistics: {
      bands: (state.raw.pasy || []).length,
      nodes: stats.liczba_wezlow ?? state.nodes.length,
      proved_edges: stats.liczba_krawedzi ?? state.edges.length,
      original_nodes: stats.liczba_autorskich_wezlow,
      original_edges: stats.liczba_autorskich_krawedzi,
      lean_modules: stats.liczba_modulow_lean,
      relation_counts: stats.rozklad_relacji || {},
    },
  };
}

function toolListOriginalDiscoveries(state, args) {
  let clsFilter = String(args?.class_filter ?? "all").trim().toUpperCase();
  if (clsFilter === "ALL") clsFilter = "";
  if (clsFilter && !ALLOWED_CLASSES.has(clsFilter)) {
    throw new Error(
      `Invalid class_filter '${clsFilter}'; expected 'all' or I/II/III/IV`
    );
  }
  const origNodes = [];
  for (const w of state.nodes) {
    if (w.autorska_klasa && (!clsFilter || w.autorska_klasa === clsFilter)) {
      origNodes.push(nodeBrief(w));
    }
  }
  const origEdges = [];
  for (const k of state.edges) {
    const kcls = k.autorska_klasa || "";
    if (kcls && (!clsFilter || kcls === clsFilter)) {
      const eb = edgeBrief(k, state.nodesById);
      eb.description_en = k.opis_en || "";
      origEdges.push(eb);
    }
  }
  return {
    class_filter: clsFilter || "all",
    original_nodes_count: origNodes.length,
    original_edges_count: origEdges.length,
    original_nodes: origNodes,
    original_edges: origEdges,
  };
}

function bfsGraph(start, adj, rev) {
  const parent = new Map([[start, null]]);
  const queue = [start];
  let head = 0;
  while (head < queue.length) {
    const cur = queue[head++];
    for (const edge of adj.get(cur) || []) {
      const nxt = rev ? edge.z : edge.do;
      if (!parent.has(nxt)) {
        parent.set(nxt, [cur, edge]);
        queue.push(nxt);
      }
    }
  }
  return parent;
}

function toolTraceCausalPath(state, args) {
  const nodeId = String(args?.node_id ?? "").trim();
  let fromRoot = String(args?.from_root ?? "akt_modulo").trim();
  if (!fromRoot) fromRoot = "akt_modulo";

  if (!state.nodesById.has(nodeId)) {
    const q = nodeId.toLowerCase();
    const suggestions = state.nodes
      .filter(
        (w) =>
          w.id.toLowerCase().includes(q) ||
          (w.tytul_en || "").toLowerCase().includes(q) ||
          (w.tytul_pl || "").toLowerCase().includes(q)
      )
      .slice(0, 8)
      .map((w) => w.id);
    return {
      error: `Unknown node_id '${nodeId}'.`,
      suggested_node_ids:
        suggestions.length > 0
          ? suggestions
          : state.nodes.slice(0, 10).map((w) => w.id),
    };
  }
  if (!state.nodesById.has(fromRoot)) fromRoot = "akt_modulo";

  const parentFwd = bfsGraph(fromRoot, state.adjOut, false);
  const reachable = parentFwd.has(nodeId);
  let pathEdges = [];
  if (reachable) {
    let cur = nodeId;
    const revChain = [];
    while (parentFwd.get(cur) !== null) {
      const [prev, edge] = parentFwd.get(cur);
      revChain.push(edgeBrief(edge, state.nodesById));
      cur = prev;
    }
    pathEdges = revChain.reverse();
  }

  const anc = bfsGraph(nodeId, state.adjIn, true);
  const desc = bfsGraph(nodeId, state.adjOut, false);
  return {
    target_node: nodeBrief(state.nodesById.get(nodeId)),
    from_root: fromRoot,
    reachable_from_root: reachable,
    shortest_path_length: pathEdges.length,
    shortest_path: pathEdges,
    ancestor_count: anc.size - 1,
    descendant_count: desc.size - 1,
    incoming_edges: (state.adjIn.get(nodeId) || []).map((k) =>
      edgeBrief(k, state.nodesById)
    ),
    outgoing_edges: (state.adjOut.get(nodeId) || []).map((k) =>
      edgeBrief(k, state.nodesById)
    ),
  };
}

function toolGetLeanProof(state, args) {
  const key = String(args?.edge_or_theorem ?? "").trim();
  if (!key) throw new Error("edge_or_theorem is required");
  const kl = key.toLowerCase();
  let matches = state.edges.filter((k) => k.id.toLowerCase() === kl);
  if (matches.length === 0) {
    matches = state.edges.filter(
      (k) =>
        (k.twierdzenie || "").toLowerCase().includes(kl) ||
        (k.etykieta_en || "").toLowerCase().includes(kl)
    );
  }
  if (matches.length === 0) {
    return {
      error: `No edge or theorem matching '${key}'`,
      hint: "Pass an edge ID E01..E158 or theorem name substring.",
    };
  }
  const k = matches[0];
  return {
    ...edgeBrief(k, state.nodesById),
    description_en: k.opis_en || "",
    description_pl: k.opis_pl || "",
    causal_intuition_en: k.intuicja_en || "",
    causal_intuition_pl: k.intuicja_pl || "",
    mechanism_en: k.mech_en || "",
    axioms: k.axioms || [],
    lean_signature: k.wypowiedz || "",
    lean_source_proof: k.kod_dowodu || "",
    additional_matches: matches.slice(1, 6).map((m) => m.id),
  };
}

function toolSearchGraph(state, args) {
  const q = String(args?.query ?? "").trim().toLowerCase();
  if (!q) throw new Error("query is required");
  const rawLim = Number.parseInt(args?.limit ?? 15, 10);
  const limit = Math.max(1, Math.min(50, Number.isNaN(rawLim) ? 15 : rawLim));

  const hitNodes = [];
  for (const w of state.nodes) {
    const hay = [
      w.id,
      w.tytul_en || "",
      w.tytul_pl || "",
      w.podtytul_en || "",
      w.podtytul_pl || "",
      (w.twierdzenia || []).join(" "),
    ]
      .join(" ")
      .toLowerCase();
    if (hay.includes(q)) {
      hitNodes.push(nodeBrief(w));
      if (hitNodes.length >= limit) break;
    }
  }

  const hitEdges = [];
  for (const k of state.edges) {
    const hay = [
      k.id,
      k.etykieta_en || "",
      k.etykieta_pl || "",
      k.opis_en || "",
      k.twierdzenie || "",
      k.plik || "",
    ]
      .join(" ")
      .toLowerCase();
    if (hay.includes(q)) {
      const eb = edgeBrief(k, state.nodesById);
      eb.description_en = k.opis_en || "";
      hitEdges.push(eb);
      if (hitEdges.length >= limit) break;
    }
  }

  return {
    query: q,
    matching_nodes: hitNodes,
    matching_edges: hitEdges,
  };
}

const TOOL_HANDLERS = {
  torus_postulate_and_overview: toolPostulateAndOverview,
  torus_list_original_discoveries: toolListOriginalDiscoveries,
  torus_trace_causal_path: toolTraceCausalPath,
  torus_get_lean_proof: toolGetLeanProof,
  torus_search_graph: toolSearchGraph,
};

async function handleRpc(msg, state, env) {
  const reqId = msg?.id;
  const method = String(msg?.method ?? "");
  const params = msg?.params || {};

  if (reqId === undefined || reqId === null || method.startsWith("notifications/")) {
    return null;
  }

  try {
    let res;
    if (method === "initialize") {
      const clientVer = String(params.protocolVersion || "");
      const ver = SUPPORTED_VERSIONS.has(clientVer) ? clientVer : "2025-03-26";
      res = {
        protocolVersion: ver,
        capabilities: { tools: {}, resources: {}, prompts: {} },
        serverInfo: SERVER_INFO,
      };
    } else if (method === "ping") {
      res = {};
    } else if (method === "tools/list") {
      res = { tools: TOOL_SPECS };
    } else if (method === "prompts/list") {
      res = { prompts: [] };
    } else if (method === "tools/call") {
      const name = String(params.name || "");
      const handler = TOOL_HANDLERS[name];
      if (!handler) {
        return {
          jsonrpc: "2.0",
          id: reqId,
          error: { code: -32601, message: `Unknown tool: ${name}` },
        };
      }
      const out = handler(state, params.arguments || {});
      res = {
        content: [{ type: "text", text: JSON.stringify(out, null, 2) }],
        isError: false,
      };
    } else if (method === "resources/list") {
      res = {
        resources: [
          {
            uri: "torus://briefing",
            name: "Torus Physics AI Briefing",
            mimeType: "text/markdown",
          },
          {
            uri: "torus://bands",
            name: "14-Band Knowledge Graph Index",
            mimeType: "application/json",
          },
        ],
      };
    } else if (method === "resources/read") {
      const uri = String(params.uri || "");
      if (uri === "torus://briefing") {
        const text = await loadBriefingText(env, state);
        res = {
          contents: [{ uri, mimeType: "text/markdown", text }],
        };
      } else if (uri === "torus://bands") {
        const byRow = new Map();
        for (const w of state.nodes) {
          if (!byRow.has(w.row)) byRow.set(w.row, []);
          byRow.get(w.row).push(w.id);
        }
        const bands = (state.raw.pasy || []).map((b) => ({
          ...b,
          node_ids: byRow.get(b.row) || [],
        }));
        res = {
          contents: [
            {
              uri,
              mimeType: "application/json",
              text: JSON.stringify(bands, null, 2),
            },
          ],
        };
      } else {
        return {
          jsonrpc: "2.0",
          id: reqId,
          error: { code: -32602, message: `Unknown resource: ${uri}` },
        };
      }
    } else {
      return {
        jsonrpc: "2.0",
        id: reqId,
        error: { code: -32601, message: `Method not found: ${method}` },
      };
    }
    return { jsonrpc: "2.0", id: reqId, result: res };
  } catch (err) {
    return {
      jsonrpc: "2.0",
      id: reqId,
      error: { code: -32603, message: String(err?.message || err) },
    };
  }
}

function buildOpenApiSpec(origin) {
  return {
    openapi: "3.1.0",
    info: {
      title: "Torus Physics Formal Proof Graph API",
      version: SERVER_INFO.version,
      description:
        "Query the 79-node, 158-edge machine-verified Lean 4 (0 sorryAx) " +
        "causal graph connecting the Primordial Creation Unit (z1, z2) to " +
        "pure mathematics, complexity, 3+1D spacetime, and Paper 3 Quantum " +
        "Gravity (kappa <-> G and r -> 0+ Skyrme core regularity).",
    },
    servers: [{ url: origin }],
    paths: {
      "/api/overview": {
        get: {
          operationId: "torusPostulateAndOverview",
          summary:
            "Fundamental Postulate, Dual-Kernel Stats & Quantum Gravity Spotlight",
          responses: {
            200: { description: "Overview JSON payload" },
          },
        },
      },
      "/api/discoveries": {
        get: {
          operationId: "torusListOriginalDiscoveries",
          summary: "List Author's Original Discoveries (Classes I-IV)",
          parameters: [
            {
              name: "class_filter",
              in: "query",
              schema: {
                type: "string",
                enum: ["all", "I", "II", "III", "IV"],
              },
              description: "Filter by class I..IV or 'all'.",
            },
          ],
          responses: { 200: { description: "Original nodes and edges" } },
        },
      },
      "/api/trace": {
        get: {
          operationId: "torusTraceCausalPath",
          summary: "Trace shortest Lean 4 causal chain to a node",
          parameters: [
            {
              name: "node_id",
              in: "query",
              required: true,
              schema: { type: "string" },
              description: "Target node ID (e.g. ppn_sfera_fotonowa).",
            },
            {
              name: "from_root",
              in: "query",
              schema: { type: "string" },
              description: "Optional start root (default akt_modulo).",
            },
          ],
          responses: { 200: { description: "Causal trace JSON" } },
        },
      },
      "/api/proof": {
        get: {
          operationId: "torusGetLeanProof",
          summary: "Get verified Lean 4 signature & proof code",
          parameters: [
            {
              name: "edge_or_theorem",
              in: "query",
              required: true,
              schema: { type: "string" },
              description: "Edge ID (E01..E158) or theorem substring.",
            },
          ],
          responses: { 200: { description: "Lean 4 proof details" } },
        },
      },
      "/api/search": {
        get: {
          operationId: "torusSearchGraph",
          summary: "Search nodes, edges, theorems & descriptions",
          parameters: [
            {
              name: "query",
              in: "query",
              required: true,
              schema: { type: "string" },
            },
            {
              name: "limit",
              in: "query",
              schema: { type: "integer", minimum: 1, maximum: 50 },
            },
          ],
          responses: { 200: { description: "Matching nodes and edges" } },
        },
      },
    },
  };
}

function jsonResponse(data, status = 200, extraHeaders = {}) {
  return new Response(JSON.stringify(data, null, 2), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      ...CORS_HEADERS,
      ...extraHeaders,
    },
  });
}

function sseResponse(payload, status = 200) {
  const body = `event: message\ndata: ${JSON.stringify(payload)}\n\n`;
  return new Response(body, {
    status,
    headers: {
      "Content-Type": "text/event-stream; charset=utf-8",
      "Cache-Control": "no-cache",
      ...CORS_HEADERS,
    },
  });
}

function isScannerProbe(pathname) {
  const lp = String(pathname || "").toLowerCase();
  return (
    lp.includes("/.env") ||
    lp === "/.git" ||
    lp.startsWith("/.git/") ||
    lp.startsWith("/wp-admin") ||
    lp.startsWith("/wp-login") ||
    lp.startsWith("/wp-json") ||
    lp.startsWith("/wordpress") ||
    lp.includes("/wp-includes/") ||
    lp.endsWith(".php") ||
    lp === "/litellm_config.yml" ||
    lp === "/litellm.yaml" ||
    lp === "/openai-proxy.yml"
  );
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    const path = url.pathname;

    if (isScannerProbe(path)) {
      return new Response("Forbidden\n", {
        status: 403,
        headers: {
          "Content-Type": "text/plain; charset=utf-8",
          "Cache-Control": "public, max-age=3600",
        },
      });
    }

    if (request.method === "OPTIONS") {
      return new Response(null, { status: 204, headers: CORS_HEADERS });
    }

    const isDedicatedHost =
      url.hostname.startsWith("mcp.") || url.hostname.endsWith(".workers.dev");
    const isMcpPath =
      path === "/mcp" || path === "/mcp/" || (isDedicatedHost && path === "/");

    if (isMcpPath) {
      if (request.method === "GET") {
        const accept = request.headers.get("Accept") || "";
        if (
          accept.includes("text/event-stream") &&
          !accept.includes("text/html")
        ) {
          return new Response("Method Not Allowed", {
            status: 405,
            headers: {
              Allow: "POST, OPTIONS, DELETE",
              ...CORS_HEADERS,
            },
          });
        }
        const mcpUrl = `${url.origin}${isDedicatedHost ? "" : "/mcp"}`;
        return jsonResponse({
          service: SERVER_INFO.name,
          version: SERVER_INFO.version,
          transport: "MCP Streamable HTTP (JSON-RPC 2.0, stateless)",
          mcp_endpoint: mcpUrl,
          openapi_url: `${url.origin}/openapi.json`,
          tools: TOOL_SPECS.map((t) => t.name),
          resources: ["torus://briefing", "torus://bands"],
          client_config: {
            mcpServers: {
              "torus-physics": { url: `${url.origin}/mcp` },
            },
          },
        });
      }

      if (request.method === "DELETE") {
        return jsonResponse({ ok: true });
      }

      if (request.method !== "POST") {
        return new Response("Method Not Allowed", {
          status: 405,
          headers: { Allow: "GET, POST, DELETE, OPTIONS", ...CORS_HEADERS },
        });
      }

      let payload;
      try {
        payload = await request.json();
      } catch (_) {
        return jsonResponse(
          {
            jsonrpc: "2.0",
            id: null,
            error: { code: -32700, message: "Parse error: invalid JSON" },
          },
          400
        );
      }

      let state;
      try {
        state = await loadState(env);
      } catch (err) {
        return jsonResponse(
          {
            jsonrpc: "2.0",
            id: null,
            error: { code: -32603, message: String(err?.message || err) },
          },
          502
        );
      }

      const items = Array.isArray(payload) ? payload : [payload];
      const replies = [];
      for (const item of items) {
        const out = await handleRpc(item, state, env);
        if (out !== null) replies.push(out);
      }
      if (replies.length === 0) {
        return new Response(null, { status: 202, headers: CORS_HEADERS });
      }
      const bodyObj = Array.isArray(payload) ? replies : replies[0];
      const accept = request.headers.get("Accept") || "";
      if (
        accept.includes("text/event-stream") &&
        !accept.includes("application/json")
      ) {
        return sseResponse(bodyObj, 200);
      }
      return jsonResponse(bodyObj, 200);
    }

    if (path === "/openapi.json" && request.method === "GET") {
      return jsonResponse(buildOpenApiSpec(url.origin));
    }

    if (path.startsWith("/api/") && request.method === "GET") {
      try {
        const state = await loadState(env);
        if (path === "/api/overview") {
          return jsonResponse(toolPostulateAndOverview(state));
        }
        if (path === "/api/discoveries") {
          const cf = url.searchParams.get("class_filter") || "all";
          return jsonResponse(
            toolListOriginalDiscoveries(state, { class_filter: cf })
          );
        }
        if (path === "/api/trace") {
          const nodeId = url.searchParams.get("node_id") || "";
          const fromRoot = url.searchParams.get("from_root") || "akt_modulo";
          return jsonResponse(
            toolTraceCausalPath(state, {
              node_id: nodeId,
              from_root: fromRoot,
            })
          );
        }
        if (path === "/api/proof") {
          const key = url.searchParams.get("edge_or_theorem") || "";
          return jsonResponse(
            toolGetLeanProof(state, { edge_or_theorem: key })
          );
        }
        if (path === "/api/search") {
          const query = url.searchParams.get("query") || "";
          const limit = url.searchParams.get("limit") || "15";
          return jsonResponse(toolSearchGraph(state, { query, limit }));
        }
      } catch (err) {
        return jsonResponse({ error: String(err?.message || err) }, 400);
      }
    }

    if (
      !isDedicatedHost &&
      path === "/.github/copilot-instructions.md" &&
      (request.method === "GET" || request.method === "HEAD")
    ) {
      const agentsUrl = new URL("/AGENTS.md", url.origin);
      return fetch(
        new Request(agentsUrl.toString(), {
          method: request.method,
          headers: request.headers,
        })
      );
    }

    if (!isDedicatedHost && !path.startsWith("/api/")) {
      return fetch(request);
    }

    return jsonResponse(
      {
        error: "Not found",
        endpoints: [
          "/mcp",
          "/openapi.json",
          "/api/overview",
          "/api/discoveries",
          "/api/trace",
          "/api/proof",
          "/api/search",
        ],
      },
      404
    );
  },
};
