# `lean4` — Formal Verification Core (`0 sorry`, `0` custom axioms)

Lean `v4.37.0-rc1` + `Mathlib` formal core of **Torus Physics** (`43` core modules + `4` external Apache-2.0 Hasse–Davenport modules + `6` English thematic entry facades in [`TorusPhysics/`](TorusPhysics/)).

## Build & Verify

```bash
cd lean4
lake build
lake env lean narzedzia/GrafAktualny.lean
```

From repository root:

```bash
./verify.sh --fast
```

## Links
- English Module Index: [`../LEAN_MODULES.md`](../LEAN_MODULES.md)
- Verified Transition Table: [`../proof_graph/PROOF_GRAPH.md`](../proof_graph/PROOF_GRAPH.md)
- Interactive Graph Explorer: **[https://torusphysics.com/](https://torusphysics.com/)**
