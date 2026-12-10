# Contributor & AI Agent Verification Rules

This repository uses a strict Zero-Trust Lean 4 architecture with Four Architectural Safeguards ([`PROOF_PROTOCOL.md`](PROOF_PROTOCOL.md)). Any human contributor or automated agent modifying this codebase MUST obey all rules below:

1. **NEVER modify [`lean4/TorusPhysics/Spec.lean`](lean4/TorusPhysics/Spec.lean) or [`lean4/TorusPhysics/Spec.lean.sha256`](lean4/TorusPhysics/Spec.lean.sha256)** unless performing an explicitly authorized specification release. Keep phenomenological constant fits (Category B) strictly out of `Spec.lean`.
2. **Safeguard A (No Fake `True → True` Transitions):** Never leave unused non-dependent explicit `Prop` hypothesis binders in public theorems of `TorusPhysics.Main`, `CompactionCore`, `MilenijneMosty`, `FizykaStaleZjawiska`, or `LabAbcGRH` — `SafeVerify` rejects them automatically.
3. **Safeguard B (Zulip-Grade Honest Naming):** Keep open hypotheses explicitly prefixed `Conjecture_*` (never axioms, never `sorry`) and name partial Millennium results accurately as `*Corridor*` matching their exact Mathlib types.
4. **Safeguard C (One-Way Umbrella Imports):** Leaf modules inside `lean4/LekcjaModulo/` and `lean4/TorusPhysics/` MUST NEVER `import LekcjaModulo` or `import TorusPhysics`.
5. **Safeguard D & Vacuum/Axiom Hygiene:** NEVER add `sorry`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `@[extern]`, or `implemented_by`; keep all `7` calibration/anti-tautology theorems compiling; verify before pushing:
   - `./verify.sh --fast` (`0 sorry`, SHA-256, Safeguards B/C, relative links, zero local home-path leaks, and `40/40` `pytest`)
   - `cd lean4 && lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify && lake env .lake/build/bin/safeverify`
