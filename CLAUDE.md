# Contributor & AI Agent Verification Rules

This repository uses a strict Zero-Trust Lean 4 architecture with Six Architectural Safeguards ([`PROOF_PROTOCOL.md`](PROOF_PROTOCOL.md)). Any human contributor or automated agent modifying this codebase MUST obey all rules below:

1. **NEVER modify [`lean4/TorusPhysics/Spec.lean`](lean4/TorusPhysics/Spec.lean) or [`lean4/TorusPhysics/Spec.lean.sha256`](lean4/TorusPhysics/Spec.lean.sha256)** unless performing an explicitly authorized specification release. Keep phenomenological constant fits (Category B) strictly out of `Spec.lean`.
2. **Safeguard A (No Fake `True → True` Transitions):** Never leave unused non-dependent explicit `Prop` hypothesis binders in public theorems of `TorusPhysics.Main`, `CompactionCore`, or the Safeguard-A-audited `TorusPhysics/Branch1..3/*` corridor/lab/physics modules (`MilenijneMosty`, `KorytarzPvsNP`, `FizykaStaleZjawiska`, `LabAbcGRH` splits) — `SafeVerify` rejects them automatically.
3. **Safeguard B (Zero Custom Structures + Zulip-Grade Honest Naming):** Define `0` custom `structure`/`class`/`inductive` types in authored `LekcjaModulo.*`/`TorusPhysics.*` modules, keep open hypotheses prefixed `Conjecture_*` (never axioms, never `sorry`), and name partial Millennium results accurately as `*Corridor*`.
4. **Safeguard C (One-Way Umbrella Imports & Strict Edge Types):** Leaf modules inside `lean4/LekcjaModulo/` and `lean4/TorusPhysics/` MUST NEVER `import LekcjaModulo` or `import TorusPhysics`, and every graph edge must carry a valid `typ ∈ {"bezwarunkowe", "domino", "bridge"}`.
5. **Safeguards D–F (Frozen Spec Pin, C++ Kernel Replay & Semantic Label Grounding):** NEVER add `sorry`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `@[extern]`, or `implemented_by`; keep all `9` calibration/anti-tautology theorems compiling; keep graph edge labels/decimals consistent with Lean `wypowiedz`; verify before pushing:
   - `./verify.sh --fast` (`0 sorry`, SHA-256, Safeguards B/C/D/F, relative links, zero local home-path leaks, and `54/54` `pytest`)
   - `cd lean4 && lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify && lake env .lake/build/bin/safeverify`
