# AI Agent Discovery & Verification Guide — Torus Physics (`https://torusphysics.com`)

## Live AI Agent & Remote MCP Endpoints (`https://torusphysics.com`)

1. **Remote Streamable-HTTP MCP Server (zero install):** `https://torusphysics.com/mcp`
   - Tools: `torus_postulate_and_overview`, `torus_list_original_discoveries`, `torus_trace_causal_path`, `torus_get_lean_proof`, `torus_search_graph`
   - OpenAPI 3.1 schema (Custom GPT Actions / HTTP clients): `https://torusphysics.com/openapi.json`
2. **Recommended Plain-Text / JSON Reading Order (`HTTP 200`, no JS needed):**
   - Onboarding & claim boundaries: [TORUS_PHYSICS_AI_BRIEFING.md](https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md) (`https://torusphysics.com/TORUS_PHYSICS_AI_BRIEFING.md`)
   - Concise index & complete digest: `https://torusphysics.com/llms.txt` · `https://torusphysics.com/llms-full.txt`
   - Machine-readable 79-node / 158-edge Lean 4 graph: [proof_graph_ssot.json](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/proof_graph_ssot.json) (`https://torusphysics.com/proof_graph_ssot.json`)
   - Frozen pure-Mathlib specification & protocol: [Spec.lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) (`https://torusphysics.com/Spec.lean`) · [PROOF_PROTOCOL.md](https://torusphysics.com/PROOF_PROTOCOL.md) (`https://torusphysics.com/PROOF_PROTOCOL.md`)
   - Monograph overview & discovery thesis: [README.md](https://torusphysics.com/README.md) · [DISCOVERY_THESIS.md](https://torusphysics.com/DISCOVERY_THESIS.md) · [TRANSITIONS.md](https://torusphysics.com/TRANSITIONS.md) · [LEAN_MODULES.md](https://torusphysics.com/LEAN_MODULES.md)
   - Peer-readable papers (Web + A4 PDF): [Paper 0 (`paper.html`)](https://torusphysics.com/paper.html) · [Paper 0 PDF](https://torusphysics.com/papers/paper0_primordial_creation_unit.pdf) · [Paper 1](https://torusphysics.com/papers/paper1.html) · [Paper 2](https://torusphysics.com/papers/paper2.html) · [Paper 3](https://torusphysics.com/papers/paper3.html)

3. **Release resources** · [Proof catalogue](https://torusphysics.com/proof-catalog.html) · [Complete index](https://torusphysics.com/declaration-index.json) · [Revision notes](https://torusphysics.com/RELEASE.md)
4. **Assumptions** · E140 requires the norm and full complex wedge Ω for complex-linear maps. The alternative F in PCU II conjugates Ω. The 1D ring assumes spatial coupling.

---

# Contributor & AI Agent Verification Rules

This repository uses a strict Zero-Trust Lean 4 architecture with Six Architectural Safeguards ([`PROOF_PROTOCOL.md`](https://torusphysics.com/PROOF_PROTOCOL.md)). Any human contributor or automated agent modifying this codebase MUST obey all rules below:

1. **NEVER modify [`lean4/TorusPhysics/Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) or [`lean4/TorusPhysics/Spec.lean.sha256`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean.sha256)** unless performing an explicitly authorized specification release. Keep phenomenological constant fits (Category B) strictly out of `Spec.lean`.
2. **Safeguard A (No Fake `True → True` Transitions):** Never leave unused non-dependent explicit `Prop` hypothesis binders in public theorems of `TorusPhysics.Main`, `CompactionCore`, or the Safeguard-A-audited `TorusPhysics/Branch1..3/*` corridor/lab/physics modules (`MilenijneMosty`, `KorytarzPvsNP`, `FizykaStaleZjawiska`, `LabAbcGRH` splits) — `SafeVerify` rejects them automatically.
3. **Safeguard B (Zero Custom Structures + Zulip-Grade Honest Naming):** Define `0` custom `structure`/`class`/`inductive` types in authored `LekcjaModulo.*`/`TorusPhysics.*` modules, keep open hypotheses prefixed `Conjecture_*` (never axioms, never `sorry`), and name partial Millennium results accurately as `*Corridor*`.
4. **Safeguard C (One-Way Umbrella Imports & Strict Edge Types):** Leaf modules inside `lean4/LekcjaModulo/` and `lean4/TorusPhysics/` MUST NEVER `import LekcjaModulo` or `import TorusPhysics`, and every graph edge must carry a valid `typ ∈ {"bezwarunkowe", "domino", "bridge"}`.
5. **Safeguards D–F (Frozen Spec Pin, C++ Kernel Replay & Semantic Label Grounding):** NEVER add `sorry`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `@[extern]`, or `implemented_by`; keep all `9` calibration/anti-tautology theorems compiling; keep graph edge labels/decimals consistent with Lean `wypowiedz`; verify before pushing:
   - `./verify.sh --fast` (`0 sorry`, SHA-256, Safeguards B/C/D/F, relative links, zero local home-path leaks, and `67/67` `pytest`)
   - `cd lean4 && lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify && lake env .lake/build/bin/safeverify`
