# Torus Physics (*Lekcja modulo*) — Lean 4 Proof & Transition Graph (`0 sorry`)

> **Interactive Proof Monograph & Graph (EN / PL):** [**https://torusphysics.com**](https://torusphysics.com/) · **AI Digest:** [`llms-full.txt`](https://torusphysics.com/llms-full.txt)  
> **Official Release:** [`v1.0.0-wave1`](https://github.com/fiedorowiczsz-eng/torus-physics/releases/tag/v1.0.0-wave1) (Wave 1.5 Formal Expansion Live)  
> **Release Scope:** Technical Formal Monograph (Lean 4 formalization + Math $\Longrightarrow$ Physics transition graph + NumPy engine). Full 8-volume literary prose remains private for Wave 2 (cryptographic SHA-256 priority hash committed below).

[![Torus Physics — Lean 4 Math-to-Physics Proof Graph](https://torusphysics.com/x_card.png)](https://torusphysics.com/)

---

## 1. Overview & Verification Summary

**Torus Physics** (*Causal Geometry, Modular Arithmetic & Emergent Physics*) connects three layers under a single source of truth (**SSOT**):

1. **Lean 4 Proof Core ([`lean4/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/)):** **`45`** Lean 4 modules (+ `4` Apache-2.0 Hasse–Davenport finite-field lifting modules from [`epsilon_FML`](https://github.com/fukubillueda-web/epsilon_FML), plus 6 English thematic entry modules in [`lean4/TorusPhysics/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/)), comprising **`2097`** exported kernel constants (**`1622`** proved theorems). Every constant depends **only** on standard Lean axioms `{propext, Classical.choice, Quot.sound}` with **`0 sorryAx`** and **`0` custom axioms**.
2. **Machine-Verified Proof & Transition Graph ([`proof_graph/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/) & [`docs/`](https://torusphysics.com/)):** **`62`** nodes and **`87/87` (`100%`)** directed transition edges spanning **12 bands** — including explicit **Math $\Longrightarrow$ Physics Bridges (`Band P7`)**, unconditional `SL(2,ℤ)` Skolem, Weil–Li unit circle $S^1$, operator Tsirelson $2\sqrt{2}$, **solved Open Problem 43 ($SU(2)$-invariant $\chi=1/8$)**, Penrose twistors, non-abelian $SU(N)$ Wilson loops, Runge–Lenz $SO(4)$ Hydrogen spectrum, 2nd-order PPN $\gamma=\beta=1$, and **conditional domino reductions (`abc`, `GRH`, `Szpiro`, `Hilbert–Pólya`)**. Explore interactively at **[https://torusphysics.com/](https://torusphysics.com/)** or read [`PROOF_GRAPH.md`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/PROOF_GRAPH.md) and [`TRANSITIONS.md`](https://torusphysics.com/TRANSITIONS.md).
3. **Executable 3-Layer NumPy Engine ([`torus_engine/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/torus_engine/)):** Pure Python + NumPy package (`31/31` passing `pytest` tests) simulating 3D solenoids & Mandelbrot cardioid geometry, carry-free CRT & Weyl operators, $SL(2,\mathbb{Z})$ Skolem bounds, CHSH Tsirelson SOS & $SU(2)$ Problem 43, covariant phase dynamics, $SL(2,\mathbb{C})$ spinors & Penrose twistors, 3D Kogut–Susskind $U(1)$ & non-abelian $SU(2)/SU(3)$ Wilson plaquettes, Runge–Lenz $SO(4)$ orbits, Fock $S^3$ orbitals & Mendeleev table (`Z = 1..118`), and PPN exponential clock gravity (`+4.63%` BH shadow bracket).

---

## 2. Epistemic Hygiene Table (Zero Hidden Axioms)

| Badge | Category | Machine-Verified Status (`lean4/narzedzia/graf-aktualny-lean.json`) |
|---|---|---|
| ✅ | **Unconditional Math Theorem** | `0 sorryAx`, standard axioms only: 3D torus/solenoid embeddings, cardioid $\frac{1}{6},\frac{1}{2} \mapsto \frac{1}{5}$, CRT & Eisenstein reciprocity, Weyl `O(1/N)` decay, **Weil RH for $y^2=x^3-x$ over $\mathbb{F}_p$ ($\operatorname{Re} s = \frac{1}{2}$)**, **Mason–Stothers polynomial `abc`**, **unconditional order-2 & full $SL(2,\mathbb{Z})$ Skolem**, **Liouville Diophantine bound**, **infinite empty Mordell cubics**, **Weil–Li unit circle $S^1$ criterion**, and **$\ge 50\%$ subgroup primality witness density**. |
| ⚡ | **Math $\Longrightarrow$ Physics Bridge** | **4 dedicated bridge theorems in [`GrafPokrycWynikan.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean)** + Clifford mirror fixed points (`0 sorry`): compact $S^1$ quantization $e^{ikL}=1$, finite Weyl Fourier localization uncertainty, complex phase pairs $(z_1,z_2)\in\mathbb{C}^2$ generating a $3+1$D null light cone invariant under $U(1)$, and small-momentum dispersion $\omega^2-k^2=\mu^2 \to$ Schrödinger/GPE. |
| 🧱 | **Open Conjecture (`Prop`, NOT `axiom`)** | Open number-theoretic conjectures (`HipotezaAbcWykladnik`, `UogolnionaHipotezaRiemannaDirichlet`, general order-$d\ge 3$ Skolem) are explicitly declared as **unassumed `Prop` types**, never axioms or `sorry`. *(Note: Open Problem 43 $\chi=1/8$ without breaking $SU(2)$ was solved unconditionally in `FizykaNoweMosty.lean`.)* |
| 🔗 | **Conditional Domino Reduction** | Unconditional Lean 4 proofs (`0 sorry`) showing `P ⇒ Q` for open targets: effective `abc` $\Rightarrow$ Fermat / Pillai–Catalan / Hall / **Silverman $\infty$ non-Wieferich primes** / **power Thue–Roth**; **Frey–Hellegouarch Szpiro $\Rightarrow$ weak `abc`**; `GRH` $\Rightarrow$ Mathlib `RiemannHypothesis` & **Ankeny–Miller–Bach $2(\log n)^2$ deterministic witnesses**; Hermitian spectrum $\Rightarrow \operatorname{Re}(\frac{1}{2}+iE)=\frac{1}{2}$. |
| 🔬 | **Verified Physical-Model Theorem** | Machine-checked inside Lean 4 (`0 sorry`) for the torus model (falsifiable against experiment): **finite-dim operator Tsirelson SOS $\|S\|\le 2\sqrt{2}$**, **$SU(2)$-invariant Prob 43 wedge ($\chi=1/8$)**, **$SL(2,\mathbb{C})$ Sky=Qubit & Penrose twistor null rays**, **$U(1)$ Gauss law & non-abelian $SU(2)/SU(3)$ Wilson plaquettes**, **Runge–Lenz $SO(4)$ Hydrogen spectrum $-1/(2n^2)$**, **Fock $S^3\to 2n^2$ (`Z=1..118`)**, and **2nd-order PPN $\gamma=\beta=1$ + horizon-free photon sphere + `(0.0462, 0.0464)` EHT shadow bracket**. |

---

## 3. Single-Command Verification

```bash
git clone https://github.com/fiedorowiczsz-eng/torus-physics.git
cd torus-physics
./verify.sh --fast   # Verifies Lean kernel JSON (0 sorryAx, 0 custom axioms), 87/87 graph links & 31/31 NumPy pytest (~2s)
./verify.sh          # Also runs full `lake build` on Lean v4.37.0-rc1 + Mathlib
```

### AI & Automated Crawler Endpoints (Zero Login / No `robots.txt` Blocks)
If external AI assistants cannot browse `github.com` HTML/raw paths directly due to search-index lag or `github.com/robots.txt`, point them to the open plain-text mirror hosted on Cloudflare/GitHub Pages:
- **Complete Single-File Markdown Digest:** [`https://torusphysics.com/llms-full.txt`](https://torusphysics.com/llms-full.txt)
- **LLM Directory Index (`llms.txt`):** [`https://torusphysics.com/llms.txt`](https://torusphysics.com/llms.txt)
- **Interactive Bilingual Monograph:** [`https://torusphysics.com/`](https://torusphysics.com/)

---

## 4. Repository Structure

| Path | Description |
|---|---|
| [`docs/`](https://torusphysics.com/) | Bilingual (`EN / PL`) Interactive Proof Monograph & crawler mirrors (`llms.txt`, `llms-full.txt`, `robots.txt`, `sitemap.xml`) deployed at **[https://torusphysics.com/](https://torusphysics.com/)**. |
| [`lean4/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/) | Lean `v4.37.0-rc1` + Mathlib formal core: English entry modules in [`TorusPhysics/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/) + `45` underlying core modules in [`LekcjaModulo/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/) + `4` Apache-2.0 Hasse–Davenport modules. |
| [`LEAN_MODULES.md`](https://torusphysics.com/LEAN_MODULES.md) | Complete English $\leftrightarrow$ Polish guide & clickable index of all Lean 4 modules. |
| [`torus_engine/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/torus_engine/) | Executable Python + NumPy 3-layer geometry & physics engine (`31/31` `pytest` PASS). |
| [`proof_graph/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/) | SSOT graph (`proof_graph_ssot.json`), full `87`-edge table ([`PROOF_GRAPH.md`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/PROOF_GRAPH.md)), and SVG poster. |
| [`TRANSITIONS.md`](https://torusphysics.com/TRANSITIONS.md) | Mathematical & physical equations + theorem map across all 12 bands (`P1`–`P12`). |
| [`scripts/audit_ssot.py`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/scripts/audit_ssot.py) | Standalone SSOT integrity verifier (`0 sorry`, `0` custom axioms, `100%` links). |
| [`MANIFEST_SHA256.txt`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/MANIFEST_SHA256.txt) | SHA-256 release digests, including the Wave-2 full 8-volume manuscript priority commitment (`a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`). |

---

## Wersja polska · Krótkie podsumowanie (Fala 1.5)
To repozytorium zawiera zweryfikowane w Lean 4 (`0 sorryAx`, `0` obcych aksjomatów) jądro matematyczno-fizyczne projektu *„Lekcja modulo”* (**45** modułów + **4** zewnętrzne moduły Hassego–Davenporta, **62** węzłów i **87/87** łącz grafu z dowodem maszynowym) oraz wykonywalny silnik NumPy (`31/31` testów `pytest`). Pełna interaktywna monografia naukowa w języku **polskim i angielskim** działa pod adresem **[https://torusphysics.com/](https://torusphysics.com/)**, a pełny tekst dla narzędzi AI znajduje się pod **[https://torusphysics.com/llms-full.txt](https://torusphysics.com/llms-full.txt)**.

---

## License & Provenance
- Author work (`lean4/LekcjaModulo/*`, `lean4/TorusPhysics/*`, `torus_engine/*`, `proof_graph/*`, `docs/*`): **Apache-2.0** ([`LICENSE`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/LICENSE)).
- External finite-field Hasse–Davenport lift (`lean4/LanglandsFirstMainLemma/`): by Fukuhiro Ueda (`epsilon_FML`, **Apache-2.0**, provenance pinned in [`provenance.json`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LanglandsFirstMainLemma/provenance.json)).
