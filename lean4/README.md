# `lean4` — Formal Verification Core (`0 sorry`, `0` custom axioms)

Lean `v4.37.0-rc1` + `Mathlib` formal core of **Torus Physics** (`98` core modules + `4` external Apache-2.0 Hasse–Davenport modules + `7` English thematic entry facades `Part1..Part7` in [`TorusPhysics/`](TorusPhysics/)).

## Build & Verify

```bash
cd lean4
lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify
lake env .lake/build/bin/safeverify
lake env lean narzedzia/GrafAktualny.lean
```

From repository root:

```bash
./verify.sh          # Full Lean build + safeverify kernel replay + SSOT audit + NumPy pytest
./verify.sh --fast   # Fast SSOT audit (including Spec.lean SHA-256 & import whitelist) + pytest
```

## Links
- Zero-Trust Verification Protocol: [`../PROOF_PROTOCOL.md`](../PROOF_PROTOCOL.md)
- Frozen Pure-Mathlib Specification: [`TorusPhysics/Spec.lean`](TorusPhysics/Spec.lean) ([SHA-256](TorusPhysics/Spec.lean.sha256))
- Kernel Replay Verifier: [`narzedzia/SafeVerify.lean`](narzedzia/SafeVerify.lean)
- English Module Index: [`../LEAN_MODULES.md`](../LEAN_MODULES.md)
- Verified Transition Table: [`../proof_graph/PROOF_GRAPH.md`](../proof_graph/PROOF_GRAPH.md)
- Interactive Graph Explorer: **[https://torusphysics.com/](https://torusphysics.com/)**
