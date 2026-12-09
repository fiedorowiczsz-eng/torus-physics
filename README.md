# Torus Physics / *Lekcja modulo* — Lean 4 Proof & Transition Graph (`0 sorry`)

> **Interactive Proof Graph & Inspector (EN / PL):** [**https://torusphysics.com**](https://torusphysics.com/)  
> **GitHub Repository:** [fiedorowiczsz-eng/lekcja-modulo](https://github.com/fiedorowiczsz-eng/lekcja-modulo)  
> **Release Scope:** Wave 1 Technical Core (Lean 4 formalization + Math $\Longrightarrow$ Physics transition graph + NumPy engine). Full 8-volume literary prose remains private for Wave 2 (priority hash committed below).

[![Torus Physics — Lean 4 Math-to-Physics Proof Graph](docs/x_card.png)](https://torusphysics.com/)

---

## English · Technical Overview (Wave 1 Release)

### 1. What Is Verified Here?
`Lekcja modulo` (*Causal Geometry, Modular Arithmetic & Emergent Physics*) connects three layers under a single source of truth (**SSOT**):

1. **Lean 4 Proof Core (`LekcjaModulo/`):** **`43`** Lean 4 modules (+ `4` external Apache-2.0 finite-field lifting modules from [`epsilon_FML`](https://github.com/fukubillueda-web/epsilon_FML)), comprising **`2040`** exported kernel constants (**`1596`** proved theorems). Every constant uses **only** Lean's standard axioms `{propext, Classical.choice, Quot.sound}` with **`0 sorryAx`** and **`0` custom axioms**.
2. **Machine-Verified Proof & Transition Graph (`graph/` & `docs/`):** **`50`** conceptual nodes and **`65/65` (`100%`)** directed transition edges spanning **12 bands**—including explicit **Math $\Longrightarrow$ Physics Bridges (`Band P7`)**, integer filters, and machine-checked **conditional domino reductions (`abc`, `GRH`, `Hilbert–Pólya`, `Skolem`)**. Click any link in the [interactive explorer](https://torusphysics.com/) or read [PROOF_GRAPH_EN_PL.md](graph/PROOF_GRAPH_EN_PL.md) and [TRANSITIONS_EN_PL.md](TRANSITIONS_EN_PL.md).
3. **Executable 3-Layer NumPy Engine (`silnik_modulo/`):** Pure Python + NumPy package (`25/25` passing `pytest` tests) implementing 3D solenoid & Mandelbrot cardioid geometry, carry-free CRT & Weyl operators, covariant phase dynamics & $SL(2,\mathbb{C})$ spinors, 3D Kogut–Susskind $U(1)$ Gauss law & Derrick–Skyrme knots, Fock $S^3$ periodic table (`Z = 1..118`), and exponential clock gravity.

### 2. Epistemic Hygiene Table (Zero Hidden Axioms)

| Badge | Category | Verified Status in Repository (`LekcjaModulo/narzedzia/graf-aktualny-lean.json`) |
|---|---|---|
| ✅ | **Unconditional Lean 4 Proof** | Proved with `0 sorryAx`, standard axioms only: 3D torus/solenoid embeddings, cardioid $\frac{1}{6},\frac{1}{2} \mapsto \frac{1}{5}$, CRT & Eisenstein reciprocity, Weyl `O(1/N)` decay, **Weil RH for $y^2=x^3-x$ over $\mathbb{F}_p$ ($\operatorname{Re} s = \frac{1}{2}$)**, **Mason–Stothers polynomial `abc`**, Reyssat triple filter, Hopf $S^3\to S^2$ $4\pi$ spinors, Bell $2\sqrt{2}$, Schur $(n,1)$ Lorentz, $U(1)$ Gauss law, 3D Skyrme stabilization, Koide $\chi=\frac{1}{8}\Leftrightarrow \frac{2}{3}$, Fock $S^3\to 2n^2$ (`Z=1..118`), clock shadow $+4.63\%$. |
| ⚡ | **Math $\Longrightarrow$ Physics Bridge** | **4 dedicated theorems in `GrafPokrycWynikan.lean`** + Clifford mirror fixed points (`0 sorry`): compact $S^1$ quantization $e^{ikL}=1$, finite Weyl Fourier localization uncertainty, complex phase pairs $(z_1,z_2)\in\mathbb{C}^2$ inducing a null $3+1$D light cone invariant under $U(1)$, and small-momentum reduction $\omega^2-k^2=\mu^2 \to$ Schrödinger/GPE dispersion. |
| 🧱 | **Open Conjecture (`Prop`, NOT `axiom`)** | Open conjectures (`HipotezaAbcWykladnik`, `UogolnionaHipotezaRiemannaDirichlet`, unbounded Skolem halting, dynamical selection of $\chi=\frac{1}{8}$ under pure $SU(2)$ Manakov) are explicitly declared as **unassumed `Prop` types**, never as axioms or `sorry`. |
| 🔗 | **Conditional Domino Reduction** | Unconditional Lean 4 proofs (`0 sorry`) showing `P ⇒ Q` for open targets: effective `abc` $\Rightarrow$ Fermat / Pillai–Catalan / Hall bounds; `GRH` $\Rightarrow$ Mathlib `RiemannHypothesis`; Hermitian spectrum $\Rightarrow \operatorname{Re}(\frac{1}{2}+iE)=\frac{1}{2}$; bounded Skolem $\Rightarrow$ loop decidability. |

### 3. Single-Command Verification

```bash
git clone https://github.com/fiedorowiczsz-eng/lekcja-modulo.git
cd lekcja-modulo
./verify.sh --fast   # Verifies kernel dump axioms, 0 sorry, 65/65 graph links, 25/25 NumPy pytest (~2s)
./verify.sh          # Also runs full `lake build` across Lean v4.37.0-rc1 + Mathlib
```

---

## Polski · Przegląd Techniczny (Fala 1)

### 1. Co zawiera to wydanie?
Fala 1 publikuje kompletne, samowystarczalne jądro techniczne bez literatury fabularnej (która stanowi Falę 2):
- **Rdzeń Lean 4 (`LekcjaModulo/`):** **`43`** modułów matematycznych (+ `4` moduły Apache-2.0 z `epsilon_FML`), **`2040`** stałych w zrzucie jądra (**`1596`** twierdzeń), **`0 sorryAx`** i **`0` własnych aksjomatów**.
- **Graf Pokryć, Mostów i Wynikań (`graph/` i [`torusphysics.com`](https://torusphysics.com/)):** **`50`** węzłów i **`65/65` (`100%`)** krawędzi w 12 pasach — od aktu obrotu i fraktala 3D (`1/5`), przez CRT, dzetę Weila nad $\mathbb{F}_p$, filtry Reyssata/`n'` i domino `abc`/`GRH`/`Skolem`, aż po **jawny most Matematyka $\Longrightarrow$ Fizyka (`Pas P7`)**, kwantowy spinor Hopfa, czasoprzestrzeń $SL(2,\mathbb{C})$, układ Mendelejewa (`1..118`) i zegarową metrykę wykładniczą (`+4,63%` cienia czarnej dziury).
- **Wykonywalny silnik NumPy (`silnik_modulo/`):** trójwarstwowa symulacja geometryczno-fizyczna z kompletem **`25/25`** testów regresyjnych `pytest`.

### 2. Szybka weryfikacja lokalna

```bash
git clone https://github.com/fiedorowiczsz-eng/lekcja-modulo.git
cd lekcja-modulo
./verify.sh --fast   # Sprawdza aksjomaty JSON, 0 sorry, 65/65 krawędzi grafu i 25/25 pytest
./verify.sh          # Pełna rekompilacja Lean 4 (`lake build`)
```

---

## Architecture / Struktura Repozytorium

- [`LekcjaModulo/`](LekcjaModulo/) — Lean `v4.37.0-rc1` + Mathlib project (`43` modules + `4` Apache-2.0 Hasse–Davenport modules + kernel JSON snapshot).
- [`silnik_modulo/`](silnik_modulo/) — Executable 3-layer NumPy geometry, lattice gauge, Fock $S^3$ Mendeleev, and clock gravity engine (`25/25` `pytest`).
- [`graph/`](graph/) — SSOT proof graph (`proof_graph_ssot.json`), bilingual link table ([`PROOF_GRAPH_EN_PL.md`](graph/PROOF_GRAPH_EN_PL.md)), and poster SVG.
- [`docs/`](docs/) — Interactive bilingual GitHub Pages explorer served at **[https://torusphysics.com/](https://torusphysics.com/)**.
- [`TRANSITIONS_EN_PL.md`](TRANSITIONS_EN_PL.md) — Concise EN / PL reference of mathematical and physical equations across all 12 bands.
- [`scripts/audit_ssot.py`](scripts/audit_ssot.py) — Automated integrity guard (`0 sorryAx`, `0` custom axioms, `100%` link match).
- [`MANIFEST_SHA256.txt`](MANIFEST_SHA256.txt) — Release integrity manifest, including timestamp priority hash for the unpublished Wave-2 8-book manuscript (`a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`).

## License & Provenance / Licencja
- Author work (`LekcjaModulo/*`, `silnik_modulo/*`, `graph/*`, `docs/*`): **Apache-2.0** ([`LICENSE`](LICENSE)).
- External finite-field Hasse–Davenport lift (`LekcjaModulo/LanglandsFirstMainLemma/`): by Fukuhiro Ueda (`epsilon_FML`, **Apache-2.0**, provenance pinned in [`provenance.json`](LekcjaModulo/LanglandsFirstMainLemma/provenance.json)).
