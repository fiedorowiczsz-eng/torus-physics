/**
 * Zero-dependency Cloudflare Worker exposing the Torus Physics Lean 4
 * proof graph and declaration catalog over:
 *   1. Remote MCP Streamable HTTP (/mcp, plus / on *.workers.dev & mcp.*)
 *   2. OpenAPI 3.1.0 REST endpoints (/openapi.json, /api/*) for Custom GPTs
 */

const LEGACY_VERSION = "2.5.0";
const DEFAULT_GRAPH_URL = "https://torusphysics.com/proof_graph_ssot.json";
const DEFAULT_BRIEFING_URL =
  "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md";
const GITHUB_BLOB_BASE =
  "https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/";
const ALLOWED_CLASSES = new Set(["I", "II", "III", "IV"]);
const LEAN_KINDS = new Map([
  ["twierdzenie", "theorem"], ["definicja", "definition"], ["typ", "type"],
  ["konstruktor", "constructor"], ["rekursor", "recursor"],
]);
const SUPPORTED_VERSIONS = new Set(["2025-06-18", "2025-03-26", "2024-11-05"]);
const CACHE_TTL_MS = 300_000;

// The published 2.5.0 graph predates the release block. Only that graph uses this snapshot.
const LEGACY_VERIFICATION = {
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
  frozen_spec_sha256: "80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f",
  numpy_tests: "54/54 PASS",
};

const E140_STATEMENT =
  "A complex-linear map on ℂ² belongs to SU(2) if and only if it preserves the norm and " +
  "the full complex wedge Ω(u,v) for all pairs. The scalar interval 4|Ω|² loses the " +
  "determinant phase. The map iI preserves the norm and interval but has determinant −1.";

const LEGACY_E140 = {
  etykieta_en: "SU(2) code reconstruction from the norm and full complex wedge Ω",
  etykieta_pl: "Rekonstrukcja SU(2) z normy i pełnej wartości zespolonej Ω",
  opis_en: E140_STATEMENT,
  opis_pl:
    "Odwzorowanie zespolono-liniowe na ℂ² należy do SU(2) wtedy i tylko wtedy, gdy " +
    "zachowuje normę i pełną zespoloną wartość klina Ω(u,v) dla każdej pary. Interwał " +
    "4|Ω|² gubi fazę wyznacznika. Przekształcenie iI zachowuje normę i interwał, a ma " +
    "wyznacznik −1.",
  intuicja_en: "Preserving Ω fixes the determinant to one. Preserving its magnitude leaves the phase free.",
  intuicja_pl: "Zachowanie Ω wymusza wyznacznik równy jeden. Zachowanie modułu Ω pozostawia fazę dowolną.",
  mech_en:
    "Evaluate the full wedge on the standard basis to recover the determinant. Use the " +
    "norm identities to recover the SU(2) coefficients.",
};

const LEGACY_E141_MECHANISM =
  "E141 proves a resource bound for nested applications of Q. E140 separately " +
  "characterizes SU(2) by preservation of the norm and full complex wedge Ω.";

const POSTULATE_SUMMARY = {
  postulate_title: "Fundamental Postulate — The Primordial Creation Unit",
  author: "Szymon Fiedorowicz",
  statement_en:
    "The Primordial Creation Unit postulates two complex amplitudes in ℂ² evolving by a " +
    "reversible quadrature rule Q. The project studies which mathematical and physical " +
    "models can be built from this rule and the canonical wedge Ω(u,v) = u₁v₂ − u₂v₁.",
  epistemic_boundaries:
    "Lean checks the stated implications under their hypotheses. The abc conjecture, GRH " +
    "and P vs NP remain open. Deriving physical 3+1D spacetime remains a research " +
    "programme. The lattice is a postulate. Spatial coupling is not derived from the " +
    "single-site rule. OpenWave admitted Torus Physics for testing as TorPhy (M12) on 13 December 2026. OpenWave closed M12.1 on 15 December 2026 after two implementations reproduced one longitudinal frequency on the specified initial state. All 31 criteria were still untested in-platform on 15 December 2026. The author’s " +
    "criteria mapping carries no platform score or external endorsement.",
  mathematics_and_complexity_highlights: [
    "E140. " + E140_STATEMENT,
    "E67 gives a finite single-pass zero test for the specified unimodular recurrence.",
    "E130 separates local and global determinant images on 3 + 13 = 16.",
    "E127–E131 study determinant representations and arithmetic examples. They leave " +
      "the general complexity questions open.",
  ],
  physics_and_spacetime_highlights: [
    "The interval 4|Ω|² is positive exactly when Ω ≠ 0.",
    "E137 studies a tetrahedron and a Schur signature criterion under specified couplings.",
    "E138 uses an internal reference to detect a common phase shift invisible to a " +
      "single Bloch readout.",
    "E141 relates nested executions of Q to the number of host ticks.",
    "E150–E158 describe weak, nuclear and dark-sector models in the author’s OpenWave mapping.",
  ],
  quantum_gravity_spotlight: {
    paper: "Paper 3 — Quantum Gravity",
    summary:
      "The model relates the weak-field detector and two-mass clock couplings through one " +
      "stiffness parameter.",
    highlights: [
      "E132–E133 treat two-pulse detectors and two-mass entanglement.",
      "E134–E135 compare singular and regularized tidal behaviour.",
      "E136 connects the detector and clock couplings in the chosen action.",
    ],
    scope_note:
      "The calculation uses linearized modes and a prescribed core profile. Nonlinear " +
      "backreaction remains open.",
  },
  next_steps_trajectory:
    "Test physical predictions and investigate which additional assumptions are needed to " +
    "obtain spatial dynamics.",
};

const BASE_LINKS = {
  website: "https://torusphysics.com/",
  openwave_criteria_mapping: "https://torusphysics.com/#openwave",
  remote_mcp: "https://torusphysics.com/mcp",
  openapi_spec: "https://torusphysics.com/openapi.json",
  paper0_pdf: "https://torusphysics.com/papers/paper0_primordial_creation_unit.pdf",
  paper0_web: "https://torusphysics.com/paper.html",
  paper1_pdf: "https://torusphysics.com/papers/paper1_unimodular_skolem_lean4.pdf",
  paper2_pdf: "https://torusphysics.com/papers/paper2_local_lifts_vs_pasten_derivatives_lean4.pdf",
  paper3_pdf: "https://torusphysics.com/papers/paper3_quantum_gravity_unified_action_lean4.pdf",
  ai_briefing: "https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md",
  github: "https://github.com/fiedorowiczsz-eng/torus-physics",
  email: "torusphysics@gmail.com",
  x_twitter: "https://x.com/TorusPhysics",
};

const CATALOG_LINKS = {
  pcu_ii: "https://torusphysics.com/papers/pcu-ii.html",
  paper2_supplement: "https://torusphysics.com/papers/paper2-supplement.html",
  comparisons: "https://torusphysics.com/papers/comparisons.html",
  proof_catalog: "https://torusphysics.com/proof-catalog.html",
  ring: "https://torusphysics.com/ring.html",
};

const CATALOG_MATHEMATICS = [
  "The Paper 2 supplement treats 32 + 49 = 81. Both determinant images are 3024ℤ, yet a " +
    "particular lift extends exactly when 20 divides its parameter.",
  "The comparison results keep Conjecture_SourceBound, Conjecture_SourceGRH, lower and " +
    "compile as hypotheses where required.",
];

const PCU_II_SCOPE =
  "PCU II keeps Q as the Paper 0 rule. Exact preservation of Ω forces complex linearity. " +
  "Adding norm preservation and exchange symmetry selects the quadrature family Q with a " +
  "free angle. A different hypothesis preserves the norm and all pairwise intervals and " +
  "fixes the relative phase advance. It permits two actions on Bloch readouts, " +
  "represented by Q and antiunitary F. F conjugates Ω, so E140 excludes it. F cannot act " +
  "as a universal deterministic gate on an unknown qubit. The tetrahedron is a geometry " +
  "of readouts. The counter uses a supplied register and increment operation.";

const TOOL_SPECS = [
  {
    name: "torus_postulate_and_overview",
    description:
      "Return the loaded release, postulate, verification results, " +
      "claim boundaries, research programme and available publications.",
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
      "Trace the shortest graph path from the primordial " +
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
      "Fetch the Lean type, axioms and GitHub location of an edge or indexed declaration. " +
      "Edges and catalog entries include source. Other declarations have null " +
      "lean_source_proof. Ambiguous queries return candidates.",
    inputSchema: {
      type: "object",
      properties: {
        edge_or_theorem: {
          type: "string",
          description:
            "Edge ID (e.g. E140), fully qualified Lean name or unique substring.",
        },
      },
      required: ["edge_or_theorem"],
    },
  },
  {
    name: "torus_search_graph",
    description:
      "Search all indexed Lean declarations by name or module. Also search nodes, " +
      "edges and catalog entries by type, description or file. Exact names come first.",
    inputSchema: {
      type: "object",
      properties: {
        query: { type: "string", description: "Search keyword." },
        limit: {
          type: "integer",
          minimum: 1,
          maximum: 50,
          description: "Max items per section (default 15).",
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
  generation: 0,
};

// Build once for this graph snapshot. Reuse the compact tuples and keep
// the lookup tables out of the graph itself.
function proofIndex(state) {
  if (state.proofs) return state.proofs;
  const byId = new Map();
  const byName = new Map();
  const inline = new Set();
  const declarations = [];
  function add(map, key, row) {
    if (!map.has(key)) map.set(key, []);
    map.get(key).push(row);
  }
  for (const row of [...state.edges, ...state.catalog]) {
    const name = row.twierdzenie;
    inline.add(name);
    add(byName, name.toLowerCase(), row);
    if (row.id) add(byId, row.id.toLowerCase(), row);
  }
  // [name, module, line, kind, type, axioms]. All names participate in
  // search. For proof lookup keep the richer entry at the same exact name.
  for (const row of state.raw.declaration_index || []) {
    const [name, module] = row;
    const lowerName = name.toLowerCase();
    const hasInline = inline.has(name);
    declarations.push({ lowerName, lowerModule: module.toLowerCase(), row, hasInline });
    if (!hasInline) add(byName, lowerName, { twierdzenie: name, indexRow: row });
  }
  state.proofs = { byId, byName, declarations };
  return state.proofs;
}

function normalizeGraph(raw) {
  const nodes = raw.wezly || [];
  const edges = raw.krawedzie || [];
  const catalog = raw.proof_catalog || [];
  const index = raw.declaration_index || [];
  if (index.length !== (raw.release?.declarations ?? index.length)) {
    throw new Error("Declaration index does not match the graph release");
  }
  const version = raw.release?.version ?? LEGACY_VERSION;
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
    // Correct the legacy presentation without changing any Lean payload.
    if (k.id === "E140" && (version === LEGACY_VERSION || k.etykieta_en.includes("4D & τ²"))) {
      Object.assign(k, LEGACY_E140);
    }
    if (k.id === "E141" && version === LEGACY_VERSION) k.mech_en = LEGACY_E141_MECHANISM;
    if (adjOut.has(k.z)) adjOut.get(k.z).push(k);
    if (adjIn.has(k.do)) adjIn.get(k.do).push(k);
  }

  const serverInfo = { name: "torus-physics-mcp", version };
  return { raw, nodes, edges, catalog, nodesById, adjOut, adjIn, serverInfo };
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
  const generation = ++memCache.generation;
  const resp = await fetch(graphUrl, {
    cf: { cacheTtl: 300, cacheEverything: true },
  });
  if (!resp.ok) {
    throw new Error(`Failed to load SSOT graph: HTTP ${resp.status}`);
  }
  const raw = await resp.json();
  const state = normalizeGraph(raw);
  // An older request may finish after a newer graph refresh.
  if (generation === memCache.generation) {
    memCache.graph = state;
    memCache.graphUrl = graphUrl;
    memCache.graphTs = now;
  }
  return state;
}

function briefingText(state, text = "") {
  // The unversioned legacy briefing misstates E140. Pages and the graph can
  // also switch versions at different times during a rollout.
  const { version } = state.serverInfo;
  const hasCatalogLink = Object.values(CATALOG_LINKS).some((url) => text.includes(url.split("/").pop()));
  const tag = text.match(/\b(?:release|torus physics)\s+v?(\d+\.\d+\.\d+)\b/i);
  const matches = tag ? tag[1] === version : text.match(/\b\d+\.\d+\.\d+\b/g)?.includes(version);
  if (matches && (version !== LEGACY_VERSION || !hasCatalogLink)) return text;
  return JSON.stringify(
    { postulate: toolPostulateAndOverview(state), stats: state.raw.statystyki || {} },
    null,
    2
  );
}

async function loadBriefingText(env, state) {
  const briefUrl = env?.BRIEFING_URL || DEFAULT_BRIEFING_URL;
  const now = Date.now();
  if (
    state.briefing &&
    state.briefing.url === briefUrl &&
    now - state.briefing.ts < CACHE_TTL_MS
  ) {
    return state.briefing.text;
  }
  try {
    const resp = await fetch(briefUrl, {
      cf: { cacheTtl: 300, cacheEverything: true },
    });
    if (resp.ok) {
      const txt = briefingText(state, await resp.text());
      state.briefing = { url: briefUrl, ts: now, text: txt };
      return txt;
    }
  } catch (_) {
    // Fallback below if upstream briefing fetch is unreachable.
  }
  return briefingText(state);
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

function sourceUrl(file, line) {
  return GITHUB_BLOB_BASE + file + (line ? "#L" + line : "");
}

function edgeBrief(k, nodesById) {
  const lin = k.linia || null;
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
    github_url: sourceUrl(k.plik || "", lin),
  };
}

function catalogBrief(k) {
  // A catalog declaration has a Lean name, never a synthetic graph edge.
  return {
    id: k.twierdzenie,
    theorem: k.twierdzenie,
    kind: LEAN_KINDS.get(k.rodzaj) ?? k.rodzaj,
    module: k.modul,
    file: k.plik,
    line: k.linia,
    github_url: sourceUrl(k.plik, k.linia),
    label_en: k.etykieta_en,
    label_pl: k.etykieta_pl,
    description_en: k.opis_en,
    description_pl: k.opis_pl,
    publication: k.publication,
    group: k.group,
    dependencies: k.dependencies,
  };
}

function declarationBrief(row, hasInline) {
  const [name, module, line, kind] = row;
  const file = "lean4/" + module.replaceAll(".", "/") + ".lean";
  return {
    id: name, theorem: name, module, kind: LEAN_KINDS.get(kind) ?? kind,
    file, line, github_url: sourceUrl(file, line),
    has_inline_source: hasInline,
  };
}

function toolPostulateAndOverview(state) {
  const stats = state.raw.statystyki || {};
  const { release } = state.raw;
  const { catalog } = state;
  const overview = {
    ...POSTULATE_SUMMARY,
    release_version: state.serverInfo.version,
    verification: release ? release.verification : LEGACY_VERIFICATION,
    links: BASE_LINKS,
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
  if (catalog.length && overview.release_version !== LEGACY_VERSION) {
    overview.links = { ...BASE_LINKS, ...CATALOG_LINKS };
    if (release.index_url) overview.links.declaration_index = release.index_url;
    overview.pcu_ii_scope = PCU_II_SCOPE;
    overview.mathematics_and_complexity_highlights = [
      ...POSTULATE_SUMMARY.mathematics_and_complexity_highlights,
      ...CATALOG_MATHEMATICS,
    ];
    Object.assign(overview.graph_statistics, {
      catalog_declarations: catalog.length,
      catalog_theorems: catalog.filter((k) => k.rodzaj === "twierdzenie").length,
      catalog_definitions: catalog.filter((k) => k.rodzaj === "definicja").length,
    });
  }
  if (state.raw.declaration_index) {
    overview.graph_statistics.indexed_declarations = state.raw.declaration_index.length;
  }
  return overview;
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

function proofMatches({ byId, byName }, key) {
  const q = key.toLowerCase();
  if (byId.has(q)) return byId.get(q);
  if (byName.has(q)) {
    const hits = byName.get(q);
    const exact = hits.filter((row) => row.twierdzenie === key);
    return exact.length ? exact : hits;
  }
  const partial = [];
  for (const [name, rows] of byName) {
    for (const row of rows) {
      if (name.includes(q) || row.etykieta_en?.toLowerCase().includes(q) ||
          row.etykieta_pl?.toLowerCase().includes(q)) {
        partial.push(row);
      }
    }
  }
  return partial;
}

function searchDeclarations(declarations, key, limit) {
  const q = key.toLowerCase();
  const exact = [], folded = [], partial = [], modules = [];
  for (const entry of declarations) {
    const { lowerName, lowerModule, row } = entry;
    let group;
    if (row[0] === key) group = exact;
    else if (lowerName === q) group = folded;
    else if (lowerName.includes(q)) group = partial;
    else if (lowerModule.includes(q)) group = modules;
    else continue;
    if (group.length < limit) group.push(entry);
    if (exact.length >= limit) break;
  }
  return [...exact, ...folded, ...partial, ...modules].slice(0, limit)
    .map(({ row, hasInline }) => declarationBrief(row, hasInline));
}

// Fold the long Lean signatures and bilingual text once per snapshot.
function proofSearchRows(rows) {
  return rows.map((row) => ({
    row,
    id: row.id?.toLowerCase(),
    name: row.twierdzenie.toLowerCase(),
    en: row.etykieta_en?.toLowerCase(),
    pl: row.etykieta_pl?.toLowerCase(),
    text: [row.id, row.opis_en, row.opis_pl, row.modul, row.plik, row.group, row.wypowiedz]
      .join(" ").toLowerCase(),
    deps: row.dependencies?.map((dep) => dep.toLowerCase()),
  }));
}

function searchProofs(rows, key) {
  const q = key.toLowerCase();
  const byId = [], exact = [], folded = [], partial = [], other = [];
  for (const { row, id, name, en, pl, text, deps } of rows) {
    if (q === id) {
      byId.push(row);
    } else if (key === row.twierdzenie) {
      exact.push(row);
    } else if (q === name) {
      folded.push(row);
    } else if (name.includes(q) || en?.includes(q) || pl?.includes(q)) {
      partial.push(row);
    } else if (text.includes(q) || deps?.some((dep) => dep.includes(q))) {
      other.push(row);
    }
  }
  return [...byId, ...exact, ...folded, ...partial, ...other];
}

function toolGetLeanProof(state, args) {
  if (typeof args?.edge_or_theorem !== "string" || !args.edge_or_theorem.trim()) {
    throw new Error("edge_or_theorem is required");
  }
  const key = args.edge_or_theorem.trim();
  const matches = proofMatches(proofIndex(state), key);
  if (matches.length !== 1) {
    return {
      error: matches.length
        ? `Ambiguous Lean declaration '${key}'`
        : `No edge or Lean declaration matching '${key}'`,
      error_code: matches.length ? "ambiguous" : "not_found",
      match_count: matches.length,
      matches: matches.slice(0, 15).map((m) => ({
        id: m.id ?? m.twierdzenie,
        theorem: m.twierdzenie,
      })),
      hint: "Use an edge ID or a fully qualified Lean name. Use torus_search_graph to narrow the results.",
    };
  }
  const [k] = matches;
  if (k.indexRow) {
    return {
      ...declarationBrief(k.indexRow, false),
      lean_signature: k.indexRow[4],
      axioms: k.indexRow[5],
      lean_source_proof: null,
      additional_matches: [],
    };
  }
  const info = k.rodzaj ? catalogBrief(k) : {
    ...edgeBrief(k, state.nodesById),
    description_en: k.opis_en || "",
    description_pl: k.opis_pl || "",
    causal_intuition_en: k.intuicja_en || "",
    causal_intuition_pl: k.intuicja_pl || "",
    mechanism_en: k.mech_en || "",
  };
  return {
    ...info,
    axioms: k.axioms || [],
    lean_signature: k.wypowiedz || "",
    lean_source_proof: k.kod_dowodu || "",
    additional_matches: [],
  };
}

function toolSearchGraph(state, args) {
  if (typeof args?.query !== "string" || !args.query.trim()) {
    throw new Error("query is required");
  }
  const key = args.query.trim();
  const q = key.toLowerCase();
  const rawLim = Number.parseInt(args?.limit ?? 15, 10);
  const limit = Math.max(1, Math.min(50, Number.isNaN(rawLim) ? 15 : rawLim));

  state.search ??= {
    edges: proofSearchRows(state.edges),
    catalog: proofSearchRows(state.catalog),
    nodes: state.nodes.map((w) => ({
      w,
      hay: [w.id, w.tytul_en, w.tytul_pl, w.podtytul_en, w.podtytul_pl,
        (w.twierdzenia || []).join(" ")].join(" ").toLowerCase(),
    })),
  };
  const hitNodes = [];
  for (const { w, hay } of state.search.nodes) {
    if (hay.includes(q)) {
      hitNodes.push(nodeBrief(w));
      if (hitNodes.length >= limit) break;
    }
  }

  const edges = searchProofs(state.search.edges, key);
  const catalog = searchProofs(state.search.catalog, key);
  return {
    query: q,
    matching_nodes: hitNodes,
    matching_edges: edges.slice(0, limit).map((k) => ({
      ...edgeBrief(k, state.nodesById),
      description_en: k.opis_en || "",
    })),
    matching_catalog: catalog.slice(0, limit).map(catalogBrief),
    matching_declarations: searchDeclarations(proofIndex(state).declarations, key, limit),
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
        serverInfo: state.serverInfo,
      };
    } else if (method === "ping") {
      res = {};
    } else if (method === "tools/list") {
      res = { tools: TOOL_SPECS };
    } else if (method === "prompts/list") {
      res = { prompts: [] };
    } else if (method === "tools/call") {
      const name = String(params.name || "");
      const handler = Object.hasOwn(TOOL_HANDLERS, name) && TOOL_HANDLERS[name];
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
        isError: Boolean(out.error_code),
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
            name: "Knowledge Graph Band Index",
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

function buildOpenApiSpec(origin, version) {
  return {
    openapi: "3.1.0",
    info: {
      title: "Torus Physics Formal Proof Graph API",
      version,
      description:
        "Query the loaded Lean 4 graph, proof catalog and full declaration index. " +
        "Read the overview for verification results, physical assumptions and open questions.",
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
          summary: "Trace the shortest graph path to a node",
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
          summary: "Get a Lean type, axioms, GitHub location and source where available",
          parameters: [
            {
              name: "edge_or_theorem",
              in: "query",
              required: true,
              schema: { type: "string" },
              description: "Edge ID, fully qualified Lean name or unique substring.",
            },
          ],
          responses: {
            200: { description: "Lean details with null lean_source_proof for index-only records, or an error_code of ambiguous or not_found with candidates" },
            400: { description: "Missing edge_or_theorem" },
          },
        },
      },
      "/api/search": {
        get: {
          operationId: "torusSearchGraph",
          summary: "Search the graph and catalog, plus all indexed declarations by name or module",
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
          responses: { 200: { description: "matching_nodes, matching_edges, matching_catalog and matching_declarations (limit applies per section)" } },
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

// GET discovery, OpenAPI and initialize must all describe the same cached graph.
async function describeService(env, describe) {
  try {
    const { serverInfo } = await loadState(env);
    return jsonResponse(describe(serverInfo));
  } catch (err) {
    return jsonResponse({ error: String(err?.message || err) }, 502);
  }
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
        return describeService(env, ({ name, version }) => ({
          service: name,
          version,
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
        }));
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
      return describeService(env, ({ version }) => buildOpenApiSpec(url.origin, version));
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
