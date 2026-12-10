# Torus Physics (*Lekcja modulo*) — Lean 4 Proof & Transition Graph (`0 sorry`)

> **Interactive Proof Monograph & Graph (EN / PL):** [**https://torusphysics.com**](https://torusphysics.com/) · **AI Digest:** [`llms-full.txt`](https://torusphysics.com/llms-full.txt)  
> **Official Release:** [`v1.0.0-wave1`](https://github.com/fiedorowiczsz-eng/torus-physics/releases/tag/v1.0.0-wave1) (Wave 1.9 Mumford–Noether `SL₂(ℂ)` Wedge, Direct `abc`/`GRH` Collider & Oscillator Manifesto Live)  
> **Release Scope:** Technical Formal Monograph (Lean 4 formalization + Math $\Longrightarrow$ Physics transition graph + NumPy engine). Full 8-volume literary prose remains private for Wave 2 (cryptographic SHA-256 priority hash committed below).

> **Manifesto — The Pre-Arithmetic Oscillation:** *What exists before arithmetic—and before physics?* A single self-closing oscillation: one phase turn splitting into discrete winding count and continuous residual angle ($x = nT + r$). Tracing that single invariant inside Lean 4's C++ kernel (`0 sorryAx`, `0` custom axioms) reveals primes, carry-free CRT clocks, the $+/\times$ collision at `abc` and `GRH`, $3+1$D light cones, Hopf spinors, Tsirelson's $2\sqrt{2}$ ceiling, $N = 3$ fermion generations, $118$ atomic shells, and $+4.63\%$ exponential clock gravity as projections of one causal graph.

[![Torus Physics — Lean 4 Math-to-Physics Proof Graph](https://torusphysics.com/x_card.png)](https://torusphysics.com/)

---

## 1. Overview & Verification Summary

**Torus Physics** (*Causal Geometry, Modular Arithmetic & Emergent Physics*) connects three layers under a single source of truth (**SSOT**):

1. **Lean 4 Proof Core ([`lean4/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/)):** **`49`** Lean 4 modules (+ `4` Apache-2.0 Hasse–Davenport finite-field lifting modules from [`epsilon_FML`](https://github.com/fukubillueda-web/epsilon_FML), plus **7 English thematic entry modules** `Part1..Part7` alongside [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean), [`CompactionCore.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean), and [`Main.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Main.lean) in [`lean4/TorusPhysics/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/)), comprising **`2279`** exported kernel constants (**`1764`** core proved theorems / **4,042** audited project theorems, **26 `Goal_*` anchors & 9 anti-tautology tests**). Every constant depends **only** on standard Lean axioms `{propext, Classical.choice, Quot.sound}` with **`0 sorryAx`** and **`0` custom axioms**.
2. **Machine-Verified Proof & Transition Graph ([`proof_graph/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/) & [`docs/`](https://torusphysics.com/)):** **`77`** nodes and **`111/111` (`100%`)** directed transition edges spanning **14 bands (`P1`–`P14`)** — including explicit **Math $\Longrightarrow$ Physics Bridges (`Band P7`)**, **all 7 Clay Millennium Corridors & Domino II (`Band P13`)**, and **canonical theoretical physics & emergent structure identities (`Band P14`)**: electroweak anomaly cancellation (`sin²θ_W = 3/8 ⇔ N_c = 3`), uniform-sphere `3/5` self-energy, `N = 3` Koide generation uniqueness, no-cloning, Robertson uncertainty, S-matrix optical theorem, Kramers `T²=-I`, Pauli–Dirac `g = 2` & `H_D²`, `SU(2)` Higgs unitary gauge, Cooper `h/(2e)` & Dirac monopole `2qg/ħ ∈ ℤ`, 16D Cayley–Dickson zero divisors, `SU(3)` Casimir `4/3`, throat `b/R = 2`, 2nd-order `16/15`, and `d = 3 ⇔ 2` GW polarizations. Explore interactively at **[https://torusphysics.com/](https://torusphysics.com/)** or read [`PROOF_GRAPH.md`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/PROOF_GRAPH.md) and [`TRANSITIONS.md`](https://torusphysics.com/TRANSITIONS.md).
3. **Executable 3-Layer NumPy Engine ([`torus_engine/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/torus_engine/)):** Pure Python + NumPy package (`43/43` passing `pytest` tests) simulating 3D solenoids & Mandelbrot cardioid geometry, carry-free CRT & Weyl operators, $SL(2,\mathbb{Z})$ Skolem bounds, CHSH Tsirelson SOS & $SU(2)$ Problem 43, covariant phase dynamics, $SL(2,\mathbb{C})$ spinors & Penrose twistors, 3D Kogut–Susskind $U(1)$ & non-abelian $SU(2)/SU(3)$ Wilson plaquettes, Runge–Lenz $SO(4)$ orbits, Fock $S^3$ orbitals & Mendeleev table (`Z = 1..118`), PPN exponential clock gravity (`+4.63%` BH shadow bracket), and **Category B phenomenological constant comparisons** (`(3/5) q^24 ≈ α_G` to `-0.205%`, `6 π^5 ≈ m_p/m_e` to `-0.0019%`, Brannen Koide `δ = 2/9`, Schwinger `α/(2π)`, `3/13`, Cabibbo `1/√20`).

---

## 2. Epistemic Hygiene Table (4 Safeguards · Zero Hidden Axioms)

| Badge | Category | Machine-Verified Status (`lean4/narzedzia/graf-aktualny-lean.json`) |
|---|---|---|
| ✅ | **Unconditional Math Theorem** | `0 sorryAx`, standard axioms only: 3D torus/solenoid embeddings, cardioid $\frac{1}{6},\frac{1}{2} \mapsto \frac{1}{5}$, CRT & Eisenstein reciprocity, Weyl `O(1/N)` decay, **Weil RH for $y^2=x^3-x$ over $\mathbb{F}_p$ ($\operatorname{Re} s = \frac{1}{2}$)**, **Mason–Stothers polynomial `abc`**, **unconditional $SL(2,\mathbb{Z})$ Skolem**, **Liouville bound**, **infinite empty Mordell cubics**, **Weil–Li $S^1$ criterion**, **$\ge 50\%$ subgroup witness density**, plus **honest Mathlib corridors for Yang–Mills Wilson area law, BSD congruent bijection, $\mathbb{T}^3$ Navier–Stokes & BKM, Heegaard $S^3$, CM Hodge `(1,1)`, and CRT factoring**. |
| ⚡ | **Math $\Longrightarrow$ Physics Bridge** | **4 dedicated bridge theorems in [`GrafPokrycWynikan.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean)** + Clifford mirror fixed points (`0 sorry`): compact $S^1$ quantization $e^{ikL}=1$, finite Weyl Fourier localization uncertainty, complex phase pairs $(z_1,z_2)\in\mathbb{C}^2$ generating a $3+1$D null light cone invariant under $U(1)$, and small-momentum dispersion $\omega^2-k^2=\mu^2 \to$ Schrödinger/GPE. |
| 🧱 | **Open Conjecture (`Conjecture_*` `Prop`, NOT `axiom`)** | Open number-theoretic conjectures (`Conjecture_EffectiveAbc`, `Conjecture_FreyEllipticSzpiro`, `Conjecture_ModifiedFreySzpiro`, `Conjecture_DirichletGRH`, `Conjecture_LagariasRHCriterion`) are explicitly declared as **unassumed `Prop` types**, never axioms or `sorry`. *(Safeguard B strictly distinguishes `Conjecture_*` from proved `Goal_*` targets.)* |
| 🔗 | **Conditional Domino Reduction** | Unconditional Lean 4 proofs (`0 sorry`, Safeguard A checked) showing `P ⇒ Q`: `abc` $\Rightarrow$ Fermat / **Tijdeman–Catalan** / Pillai / Hall / Silverman $\infty$ non-Wieferich / Power Thue–Roth; Modified Frey–Szpiro $\Leftrightarrow$ `abc(1+ε)`; `GRH` & **Lagarias $\sigma(n)$** $\Rightarrow$ `Mathlib.RiemannHypothesis` & Ankeny–Miller–Bach $2(\log n)^2$ witnesses; Baker $\Rightarrow$ arbitrary-order Skolem. |
| 🔬 | **Verified Physical-Model Theorem (`Cat. A` vs `Cat. B`)** | **Category A (`0 sorry` in Lean 4):** anomaly `3/8 ⇔ N_c=3`, `3/5` sphere energy, `N=3` Koide generation lock, no-cloning, Robertson, Optical Thm, Kramers `T²=-I`, Dirac `g=2` & `H_D²`, `SU(2)` Higgs, Cooper `h/2e`, Dirac monopole, 16D zero divisors, `SU(3)` `C_F=4/3`, throat `2`, `16/15`, `d=3 ⇔ 2` TT modes, operator Tsirelson `2√2`, Prob 43, Twistors, `SO(4)` H, `118` elements, `+4.63%` PPN shadow. **Category B (strictly outside `Spec.lean`, verified numerically in `torus_engine` `pytest`):** `(3/5) q^24 ≈ α_G`, `6π⁵ ≈ m_p/m_e`, Brannen `2/9`, Schwinger, `3/13`, Cabibbo. |

---

## 3. Single-Command Verification

```bash
git clone https://github.com/fiedorowiczsz-eng/torus-physics.git
cd torus-physics
./verify.sh --fast   # Verifies Lean kernel JSON (0 sorryAx, 0 custom axioms), Spec SHA-256, Safeguards B/C, 111/111 links & 43/43 pytest (~2s)
./verify.sh          # Also runs full `lake build` (LekcjaModulo + TorusPhysics Part1..7 + Main + safeverify) & C++ kernel replay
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
| [`lean4/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/) | Lean `v4.37.0-rc1` + Mathlib formal core: **7 English entry modules (`Part1..Part7`) + `Spec` + `CompactionCore` + `Main`** in [`TorusPhysics/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/) + `49` core modules in [`LekcjaModulo/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/) + `4` Apache-2.0 Hasse–Davenport modules. |
| [`LEAN_MODULES.md`](https://torusphysics.com/LEAN_MODULES.md) | Complete English $\leftrightarrow$ Polish guide & clickable index of all Lean 4 modules. |
| [`torus_engine/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/torus_engine/) | Executable Python + NumPy 3-layer geometry & physics engine (`43/43` `pytest` PASS). |
| [`proof_graph/`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/) | SSOT graph (`proof_graph_ssot.json`), full `111`-edge table ([`PROOF_GRAPH.md`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/proof_graph/PROOF_GRAPH.md)), and SVG poster. |
| [`PROOF_PROTOCOL.md`](https://torusphysics.com/PROOF_PROTOCOL.md) | Zero-Trust Lean 4 audit protocol (frozen pure-Mathlib [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean), 4 Safeguards A–D, dynamic C++ kernel replay [`SafeVerify.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/narzedzia/SafeVerify.lean)). |
| [`CLAUDE.md`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/CLAUDE.md) | Machine-enforced contributor & AI agent hygiene rules protecting [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) and Safeguards A–D. |
| [`TRANSITIONS.md`](https://torusphysics.com/TRANSITIONS.md) | Mathematical & physical equations, Category A vs B breakdown, and theorem map across all 14 bands (`P1`–`P14`). |
| [`scripts/audit_ssot.py`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/scripts/audit_ssot.py) | Standalone SSOT integrity verifier (`0 sorry`, `0` custom axioms, Safeguards B/C, `100%` links). |
| [`MANIFEST_SHA256.txt`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/MANIFEST_SHA256.txt) | SHA-256 release digests, including the Wave-2 full 8-volume manuscript priority commitment (`a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`). |

---

## Wersja polska · Krótkie podsumowanie (Fala 1.9)
To repozytorium zawiera zweryfikowane w Lean 4 (`0 sorryAx`, `0` obcych aksjomatów) jądro matematyczno-fizyczne projektu *„Lekcja modulo”* (**49** modułów bazowych + **4** zewnętrzne moduły Hassego–Davenporta + **7 angielskich modułów tematycznych `Part1..Part7`**, **26 kotwic `Spec.Goal_*` oraz 9 testów anty-tautologicznych**, **77** węzłów i **111/111** łącz grafu z dowodem maszynowym w 14 pasach `P1..P14`) oraz wykonywalny silnik NumPy (`43/43` testów `pytest`). Pełna interaktywna monografia naukowa w języku **polskim i angielskim** działa pod adresem **[https://torusphysics.com/](https://torusphysics.com/)**, a pełny tekst dla narzędzi AI znajduje się pod **[https://torusphysics.com/llms-full.txt](https://torusphysics.com/llms-full.txt)**.

---

## License & Provenance
- Author work (`lean4/LekcjaModulo/*`, `lean4/TorusPhysics/*`, `torus_engine/*`, `proof_graph/*`, `docs/*`): **Apache-2.0** ([`LICENSE`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/LICENSE)).
- External finite-field Hasse–Davenport lift (`lean4/LanglandsFirstMainLemma/`): by Fukuhiro Ueda (`epsilon_FML`, **Apache-2.0**, provenance pinned in [`provenance.json`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LanglandsFirstMainLemma/provenance.json)).
