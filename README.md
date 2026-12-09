# Torus Physics (*Lekcja modulo*) — Lean 4 Proof & Transition Graph (`0 sorry`)

> **Interactive Proof Graph & Inspector (EN / PL):** [**https://torusphysics.com**](https://torusphysics.com/)  
> **Official Release:** [`v1.0.0-wave1`](https://github.com/fiedorowiczsz-eng/torus-physics/releases/tag/v1.0.0-wave1)  
> **Release Scope:** Wave 1 Technical Core (Lean 4 formalization + Math $\Longrightarrow$ Physics transition graph + NumPy engine). Full 8-volume literary prose remains private for Wave 2 (cryptographic SHA-256 priority hash committed below).

[![Torus Physics — Lean 4 Math-to-Physics Proof Graph](docs/x_card.png)](https://torusphysics.com/)

---

## 1. Overview & Verification Summary

**Torus Physics** (*Causal Geometry, Modular Arithmetic & Emergent Physics*) connects three layers under a single source of truth (**SSOT**):

1. **Lean 4 Proof Core ([`lean4/`](lean4/)):** **`43`** Lean 4 modules (+ `4` Apache-2.0 Hasse–Davenport finite-field lifting modules from [`epsilon_FML`](https://github.com/fukubillueda-web/epsilon_FML), plus 6 English thematic entry modules in [`lean4/TorusPhysics/`](lean4/TorusPhysics/)), comprising **`2040`** exported kernel constants (**`1596`** proved theorems). Every constant depends **only** on standard Lean axioms `{propext, Classical.choice, Quot.sound}` with **`0 sorryAx`** and **`0` custom axioms**.
2. **Machine-Verified Proof & Transition Graph ([`proof_graph/`](proof_graph/) & [`docs/`](docs/)):** **`50`** nodes and **`65/65` (`100%`)** directed transition edges spanning **12 bands** — including explicit **Math $\Longrightarrow$ Physics Bridges (`Band P7`)**, integer filters, and machine-checked **conditional domino reductions (`abc`, `GRH`, `Hilbert–Pólya`, `Skolem`)**. Explore interactively at **[https://torusphysics.com/](https://torusphysics.com/)** or read [`PROOF_GRAPH.md`](proof_graph/PROOF_GRAPH.md) and [`TRANSITIONS.md`](TRANSITIONS.md).
3. **Executable 3-Layer NumPy Engine ([`torus_engine/`](torus_engine/)):** Pure Python + NumPy package (`25/25` passing `pytest` tests) simulating 3D solenoids & Mandelbrot cardioid geometry, carry-free CRT & Weyl operators, covariant phase dynamics & $SL(2,\mathbb{C})$ spinors, 3D Kogut–Susskind $U(1)$ Gauss law & Derrick–Skyrme knots, Fock $S^3$ orbitals & Mendeleev periodic table (`Z = 1..118`), and exponential clock gravity (`+4.63%` black-hole shadow excess).

---

## 2. Epistemic Hygiene Table (Zero Hidden Axioms)

| Badge | Category | Machine-Verified Status (`lean4/narzedzia/graf-aktualny-lean.json`) |
|---|---|---|
| ✅ | **Unconditional Lean 4 Proof** | `0 sorryAx`, standard axioms only: 3D torus/solenoid embeddings, cardioid $\frac{1}{6},\frac{1}{2} \mapsto \frac{1}{5}$, CRT & Eisenstein reciprocity, Weyl `O(1/N)` decay, **Weil RH for $y^2=x^3-x$ over $\mathbb{F}_p$ ($\operatorname{Re} s = \frac{1}{2}$)**, **Mason–Stothers polynomial `abc`**, Reyssat triple filter, Hopf $S^3\to S^2$ $4\pi$ spinors, Bell $2\sqrt{2}$, Schur $(n,1)$ Lorentz, $U(1)$ Gauss law, 3D Skyrme stabilization, Koide $\chi=\frac{1}{8}\Leftrightarrow \frac{2}{3}$, Fock $S^3\to 2n^2$ (`Z=1..118`), exponential clock shadow $+4.63\%$. |
| ⚡ | **Math $\Longrightarrow$ Physics Bridge** | **4 dedicated bridge theorems in [`GrafPokrycWynikan.lean`](lean4/LekcjaModulo/GrafPokrycWynikan.lean)** + Clifford mirror fixed points (`0 sorry`): compact $S^1$ quantization $e^{ikL}=1$, finite Weyl Fourier localization uncertainty, complex phase pairs $(z_1,z_2)\in\mathbb{C}^2$ generating a $3+1$D null light cone invariant under $U(1)$, and small-momentum dispersion $\omega^2-k^2=\mu^2 \to$ Schrödinger/GPE. |
| 🧱 | **Open Conjecture (`Prop`, NOT `axiom`)** | Open conjectures (`HipotezaAbcWykladnik`, `UogolnionaHipotezaRiemannaDirichlet`, unbounded Skolem halting, dynamical selection of $\chi=\frac{1}{8}$ in pure $SU(2)$ Manakov) are explicitly declared as **unassumed `Prop` types**, never axioms or `sorry`. |
| 🔗 | **Conditional Domino Reduction** | Unconditional Lean 4 proofs (`0 sorry`) showing `P ⇒ Q` for open targets: effective `abc` $\Rightarrow$ Fermat / Pillai–Catalan / Hall bounds; `GRH` $\Rightarrow$ Mathlib `RiemannHypothesis`; Hermitian spectrum $\Rightarrow \operatorname{Re}(\frac{1}{2}+iE)=\frac{1}{2}$; bounded Skolem $\Rightarrow$ loop decidability. |

---

## 3. Single-Command Verification

```bash
git clone https://github.com/fiedorowiczsz-eng/torus-physics.git
cd torus-physics
./verify.sh --fast   # Verifies Lean kernel JSON (0 sorryAx, 0 custom axioms), 65/65 graph links & 25/25 NumPy pytest (~2s)
./verify.sh          # Also runs full `lake build` on Lean v4.37.0-rc1 + Mathlib
```

---

## 4. Repository Structure

| Path | Description |
|---|---|
| [`docs/`](docs/) | Bilingual (`EN / PL`) interactive Proof Graph Explorer deployed at **[https://torusphysics.com/](https://torusphysics.com/)**. |
| [`lean4/`](lean4/) | Lean `v4.37.0-rc1` + Mathlib formal core: English entry modules in [`TorusPhysics/`](lean4/TorusPhysics/) + `43` underlying Polish modules in [`LekcjaModulo/`](lean4/LekcjaModulo/) + `4` Apache-2.0 Hasse–Davenport modules. |
| [`LEAN_MODULES.md`](LEAN_MODULES.md) | Complete English $\leftrightarrow$ Polish guide & clickable index of all Lean 4 modules. |
| [`torus_engine/`](torus_engine/) | Executable Python + NumPy 3-layer geometry & physics engine (`25/25` `pytest` PASS). |
| [`proof_graph/`](proof_graph/) | SSOT graph (`proof_graph_ssot.json`), full 65-edge table ([`PROOF_GRAPH.md`](proof_graph/PROOF_GRAPH.md)), and SVG poster. |
| [`TRANSITIONS.md`](TRANSITIONS.md) | Mathematical & physical equations + theorem map across all 12 bands (`P1`–`P12`). |
| [`scripts/audit_ssot.py`](scripts/audit_ssot.py) | Standalone SSOT integrity verifier (`0 sorry`, `0` custom axioms, `100%` links). |
| [`MANIFEST_SHA256.txt`](MANIFEST_SHA256.txt) | SHA-256 release digests, including the Wave-2 full 8-volume manuscript priority commitment (`a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`). |

---

## Wersja polska · Krótkie podsumowanie (Fala 1)
To repozytorium zawiera zweryfikowane w Lean 4 (`0 sorryAx`, `0` obcych aksjomatów) jądro matematyczno-fizyczne projektu *„Lekcja modulo”* (**43** moduły + **4** moduły Hassego–Davenporta, **65/65** łącz grafu z dowodem) oraz wykonywalny silnik NumPy (`25/25` testów `pytest`). Pełny interaktywny graf w języku **polskim i angielskim** działa pod adresem **[https://torusphysics.com/](https://torusphysics.com/)**.

---

## License & Provenance
- Author work (`lean4/LekcjaModulo/*`, `lean4/TorusPhysics/*`, `torus_engine/*`, `proof_graph/*`, `docs/*`): **Apache-2.0** ([`LICENSE`](LICENSE)).
- External finite-field Hasse–Davenport lift (`lean4/LanglandsFirstMainLemma/`): by Fukuhiro Ueda (`epsilon_FML`, **Apache-2.0**, provenance pinned in [`provenance.json`](lean4/LanglandsFirstMainLemma/provenance.json)).
