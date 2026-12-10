# Torus Physics (*Lekcja modulo*) — Lean 4 Proof & Transition Graph (`0 sorry`)

> **Interactive Proof Monograph & Graph (EN / PL):** [**https://torusphysics.com**](https://torusphysics.com/) · **AI Digest:** [`llms-full.txt`](https://torusphysics.com/llms-full.txt)  
> **Official Release:** [`v1.0.0-wave1`](https://github.com/fiedorowiczsz-eng/torus-physics/releases/tag/v1.0.0-wave1) (Bidirectional Wedge Compaction `Ω(u,v)`, `SL₂(ℂ)` Variational Collider, Unified Primordial Turn Narrative & 129/129 Proved Links)  
> **Release Scope:** Technical Formal Monograph (Lean 4 formalization + Math $\Longrightarrow$ Physics transition graph + NumPy engine). Full 8-volume literary prose remains private for Wave 2 (cryptographic SHA-256 priority hash committed below).

> **Prologue — One Primordial Turn, Three Branches:** *What exists before arithmetic—and before physics?* A single self-closing oscillation: one phase turn splitting into discrete winding count and continuous residual angle ($x = nT + r$) alongside its canonical bilinear wedge $\Omega(u,v) = u_1 v_2 - u_2 v_1$. Tracing that single invariant inside Lean 4's C++ kernel (`0 sorryAx`, `0` custom axioms) reveals three coherent branches: (I) carry-free primes, CRT clocks, and Weil RH over $\mathbb{F}_p$, (II) the $+/\times$ carry collision at `abc`/`GRH`/Skolem, and (III) the self-dual mirror $\chi = 1/8$ generating $3+1$D light cones, $4\pi$ Hopf spinors, Tsirelson's $2\sqrt{2}$ ceiling, $N = 3$ generations, $118$ atomic shells, and $+4.63\%$ clock gravity.

[![Torus Physics — Lean 4 Math-to-Physics Proof Graph](docs/x_card.png)](https://torusphysics.com/)

---

## 1. Overview & Verification Summary

**Torus Physics** (*Causal Geometry, Modular Arithmetic & Emergent Physics*) connects three layers under a single source of truth (**SSOT**):

1. **Lean 4 Proof Core ([`lean4/`](lean4/)):** **`72`** Lean 4 & `TorusPhysics` modules (+ `4` Apache-2.0 Hasse–Davenport finite-field lifting modules from [`epsilon_FML`](https://github.com/fukubillueda-web/epsilon_FML), organized in **Wave 2.0 (`TorusPhysics v2`)** into **19 focused `<820`-line proof modules** across `Branch1_CarryFree/`, `Branch2_CarryCollision/`, and `Branch3_EmergentPhysics/` alongside [`Spec.lean`](lean4/TorusPhysics/Spec.lean), [`CompactionCore.lean`](lean4/TorusPhysics/CompactionCore.lean), [`Main.lean`](lean4/TorusPhysics/Main.lean), and 7 thematic facades `Part1..Part7`), comprising **`2397`** exported kernel constants (**`1830`** core proved theorems / **4,350+** SafeVerify-audited project theorems, **28 `Goal_*` anchors & 9 anti-tautology tests**). Every constant depends **only** on standard Lean axioms `{propext, Classical.choice, Quot.sound}` with **`0 sorryAx`** and **`0` custom axioms**.
2. **Machine-Verified Proof & Transition Graph ([`proof_graph/`](proof_graph/) & [`docs/`](docs/)):** **`78`** nodes and **`129/129` (`100%`)** directed transition edges spanning **14 bands (`P1`–`P14`)** — including explicit **5-Pillar Math $\Longrightarrow$ Physics Bridge & Canonical Wedge Compaction (`Band P7`)**, **all 7 Clay Millennium Corridors & Domino II (`Band P13`)**, and **canonical theoretical physics & emergent structure identities (`Band P14`)**: electroweak anomaly cancellation (`sin²θ_W = 3/8 ⇔ N_c = 3`), uniform-sphere `3/5` self-energy, `N = 3` Koide generation uniqueness, no-cloning, Robertson uncertainty, S-matrix optical theorem, Kramers `T²=-I`, Pauli–Dirac `g = 2` & `H_D²`, `SU(2)` Higgs unitary gauge, Cooper `h/(2e)` & Dirac monopole `2qg/ħ ∈ ℤ`, 16D Cayley–Dickson zero divisors, `SU(3)` Casimir `4/3`, throat `b/R = 2`, 2nd-order `16/15`, and `d = 3 ⇔ 2` matrix TT GW polarizations. Explore interactively at **[https://torusphysics.com/](https://torusphysics.com/)** or read [`PROOF_GRAPH.md`](proof_graph/PROOF_GRAPH.md) and [`TRANSITIONS.md`](TRANSITIONS.md).
3. **Executable 3-Layer NumPy Engine ([`torus_engine/`](torus_engine/)):** Pure Python + NumPy package (`45/45` passing `pytest` tests) simulating 3D solenoids & Mandelbrot cardioid geometry, carry-free CRT & Weyl operators, $SL(2,\mathbb{Z})$ Skolem bounds, CHSH Tsirelson SOS & $SU(2)$ Equator $\chi = 1/8$, covariant phase dynamics, $SL(2,\mathbb{C})$ spinors & Penrose twistors, 3D Kogut–Susskind $U(1)$ & non-abelian $SU(2)/SU(3)$ Wilson plaquettes, Runge–Lenz $SO(4)$ orbits, Fock $S^3$ orbitals & Mendeleev table (`Z = 1..118`), PPN exponential clock gravity (`+4.63%` BH shadow bracket), and **Category B phenomenological constant comparisons** (`(3/5) q^24 ≈ α_G` to `-0.205%`, `6 π^5 ≈ m_p/m_e` to `-0.0019%`, Brannen Koide `δ = 2/9`, Schwinger `α/(2π)`, `3/13`, Cabibbo `1/√20`).

---

## 2. Epistemic Hygiene Table (5 Safeguards · Zero Hidden Axioms)

| Badge | Category | Machine-Verified Status (`lean4/narzedzia/graf-aktualny-lean.json`) |
|---|---|---|
| ✅ | **Unconditional Math Theorem** | `0 sorryAx`, standard axioms only: 3D torus/solenoid embeddings, cardioid $\frac{1}{6},\frac{1}{2} \mapsto \frac{1}{5}$, CRT & Eisenstein reciprocity, **unconditional Fermat `n = 3, 4` & `3 ∣ n ∨ 4 ∣ n` + `a⁴ ± b⁴ ≠ c²` + BSD Rank-0 `n = 1, 2`**, **Catalan `{2,3}` (`3² − 2³ = 1`) & Lebesgue `x² + 1 ≠ yⁿ`**, **unconditional AKS `(X+a)^n ≡ X^n+a ⇔ Prime`**, **sharp Hurwitz `1/(√5 q²)` & `φ`**, prime-power $\sigma(p^k) < 2 p^k$, Lagarias $n = 12$ & $p^k$, **PNT $\psi(x)/x \to 1$ & Dirichlet AP**, Weyl `O(1/N)` decay, **Weil RH for $y^2=x^3-x$ over $\mathbb{F}_p$ ($\operatorname{Re} s = \frac{1}{2}$)**, **Mason–Stothers polynomial `abc`**, **bilinear wedge rigidity (`CompactionCore`)**, **unconditional $SL(2,\mathbb{Z})$ / elliptic 4-ray / dominant-root Skolem**, **Liouville bound**, **infinite empty Mordell cubics**, **Weil–Li $S^1$ criterion**, **$\ge 50\%$ subgroup witness density**, plus **honest Mathlib corridors for Yang–Mills Wilson area law, BSD congruent bijection, $\mathbb{T}^3$ Navier–Stokes & BKM, Heegaard $S^3$, CM Hodge `(1,1)`, and CRT factoring**. |
| ⚡ | **Math $\Longrightarrow$ Physics Bridge** | **5 bridge pillars in [`GrafPokrycWynikan.lean`](lean4/LekcjaModulo/GrafPokrycWynikan.lean) & [`CompactionCore.lean`](lean4/TorusPhysics/CompactionCore.lean)** + Clifford mirror fixed points (`0 sorry`): compact $S^1$ quantization $e^{ikL}=1$, finite Weyl Fourier localization uncertainty, complex phase pairs $(z_1,z_2)\in\mathbb{C}^2$ generating a $3+1$D null light cone invariant under $U(1)$, Clifford mirror equator $\chi = 1/8$, and `SU(2)` invariance of canonical wedge $\Omega(u,v) = u_1 v_2 - u_2 v_1$. |
| 🧱 | **Open Conjecture (`Conjecture_*` `Prop`, NOT `axiom`)** | Open number-theoretic/algebraic conjectures (`Conjecture_EffectiveAbc`, `Conjecture_FreyEllipticSzpiro`, `Conjecture_ModifiedFreySzpiro`, `Conjecture_DirichletGRH`, `Conjecture_LagariasRHCriterion`, `Conjecture_ArithmeticWedgePostulate`, `Conjecture_ValiantPermanentProjectionGap`) are explicitly declared as **unassumed `Prop` types**, never axioms or `sorry`. |
| 🔗 | **Conditional Domino Reduction & ⟷ Equivalence** | Unconditional Lean 4 proofs (`0 sorry`, Safeguard A checked) showing `P ⇒ Q` or `P ⇔ Q`: **`ArithmeticWedgePostulate ↔ EffectiveAbc` (`Goal_22`)**, `ModifiedFreySzpiro ↔ EffectiveAbc`, `abc` $\Rightarrow$ Fermat / **Tijdeman–Catalan** / Pillai / Hall / Silverman $\infty$ non-Wieferich / Power Thue–Roth; `GRH` & **Lagarias $\sigma(n)$** $\Rightarrow$ `Mathlib.RiemannHypothesis` & Ankeny–Miller–Bach $2(\log n)^2$ witnesses; Baker $\Rightarrow$ arbitrary-order Skolem. |
| 🔬 | **Verified Physical-Model Theorem (`Cat. A` vs `Cat. B`)** | **Category A (`0 sorry` in Lean 4):** anomaly `3/8 ⇔ N_c=3`, `3/5` sphere energy, `N=3` Koide generation lock, no-cloning, Robertson, Optical Thm, Kramers `T²=-I`, Dirac `g=2` & `H_D²`, `SU(2)` Higgs, Cooper `h/2e`, Dirac monopole, 16D zero divisors, `SU(3)` `C_F=4/3`, throat `2`, `16/15`, `d=3 ⇔ 2` TT matrix modes, operator Tsirelson `2√2`, `SU(2)` Equator $\chi = 1/8$, Twistors, 3D Runge–Lenz & `SO(4)` H, `118` elements, `+4.63%` PPN shadow. **Category B (strictly outside `Spec.lean`, verified numerically in `torus_engine` `pytest`):** `(3/5) q^24 ≈ α_G`, `6π⁵ ≈ m_p/m_e`, Brannen `2/9`, Schwinger, `3/13`, Cabibbo. |

---

## ★ Author's Original Contributions (5-Tier Taxonomy, `0 sorryAx`)

For strict peer-review clarity, **Classical Literature Foundations** newly formalized in Lean 4 (e.g. Fermat `n = 3, 4`, Weil RH over `𝔽_p`, Mason–Stothers, Tsirelson, Dirac, Fock, Catalan `(2, 3)` / Lebesgue, AKS, sharp Hurwitz, Lagarias/PNT, `D`-dim Derrick–Skyrme) are explicitly separated from **★ our original structural theorems, no-go laws, geometric selections, and testable predictions** (also spotlighted via the **`★ Our Contribution` / `★ Nasz wkład`** filter on **[https://torusphysics.com/](https://torusphysics.com/)**):

- **Class I — ★ Primordial Object Unification (`x = nT + r` & Canonical Wedge `Ω(u,v)`):** **Bilinear wedge rigidity & flat `ℤ` shadow collapse vs `K[X]` fiber** ([`CompactionCore.lean`](lean4/TorusPhysics/CompactionCore.lean)), **bidirectional equivalence `ArithmeticWedgePostulate ⇔ EffectiveAbc`** (`Goal_22`), **`SU(2)` spinor invariance of the arithmetic wedge**, **`x = nT + r` `P vs NP` synthesis linking the `2×2` wedge vs `3×3` permanent barrier (Pólya 1913, `E127`) to the `2^k` CRT threshold (`Goal_28`)** ([`PvsNPWedgeCRTBridge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean), attributing Pólya 1913 & Manders–Adleman 1978), and **5-pillar Math ⟹ Physics transition bridge** ([`GrafPokrycWynikan.lean`](lean4/LekcjaModulo/GrafPokrycWynikan.lean)).
- **Class II — ★ Arithmetic `abc`/`GRH` Collider & No-Go Laws:** **Unconditional multiplicative integer Mason–Stothers half (`ab/rad(ab) ∣ W_ab`)**, **3-way additivity-defect divisibility law `Δ_add = c'−(a'+b')` & Reyssat jump `-13·23⁴`** ([`WronskianAndPrimitiveGRH.lean`](lean4/TorusPhysics/Branch2_CarryCollision/WronskianAndPrimitiveGRH.lean), [`MumfordNoetherAndSL2CWedge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean)), **monomial unary-lift no-go vs LTE tower** ([`UnaryNoGoAndBezoutWedge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/UnaryNoGoAndBezoutWedge.lean)), **bounded unit-area Bézout triad wedge**, **metric-free `SL₂(ℂ)` Hadamard wedge infimum**, and **analytic off-line mirror counterexample `P(1−s)=P(s)` + imprimitive `mod 2` & Reyssat anti-tautologies** ([`Spec.lean`](lean4/TorusPhysics/Spec.lean)).
- **Class III — ★ 3D Torus Holonomy `1/5`, Solenoid `2¹⁷`, Equator `χ = 1/8` & `N = 3` Clock Lock:** **3D cardioid budding excess `½ sin²(πϑ)` & forced holonomy `1/6, 1/2 ↦ 1/5` (`j(1/5) = 148176/25`)** ([`TorusFraktalHolonomia.lean`](lean4/LekcjaModulo/TorusFraktalHolonomia.lean)), **bijective `2¹⁷` solenoid & `3:1` threshold `K ≥ 13`** ([`ZanurzenieFraktal3D.lean`](lean4/LekcjaModulo/ZanurzenieFraktal3D.lean)), **Open Problem 43 resolution (`SU(2)`-invariant spinor wedge selecting `χ = 1/8`)** ([`EquatorSU2CoulombAndTwistors.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/EquatorSU2CoulombAndTwistors.lean)), **16-state Appendix-B model saturating the Hall–Branciard bound `I_R(S)`** ([`JednoLustro.lean`](lean4/LekcjaModulo/JednoLustro.lean)), and **strict `N = 3` generation lock** ([`WeinbergKoideAndQuantumInfo.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/WeinbergKoideAndQuantumInfo.lean); *(attributing Koide 1981 parameterization for `N = 3`, while our theorem proves all `N ≠ 3` fail)*).
- **Class IV — ★ Falsifiable Clock-Gravity `∃!` PPN `(1,1,1)` & `+4.63%` EHT Shadow Theorems:** *(attributing isotropic `exp(±2Φ)` metric form to Yilmaz 1958 / Watt–Misner 1999)* **Non-vacuous `∃!` existence-and-uniqueness theorem forcing `α = β = γ = 1` (`C = 4`, `δ_exp = 1 ≠ 3/4` vs Schwarzschild)** from multiplicative clock composition ([`ClockGravityPPNAndShadow.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/ClockGravityPPNAndShadow.lean)), **throat `b_min / R_throat = 2`, `η_N = 0`, `16/15`** ([`HurwitzSU3GWAndDerrickSkyrme.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/HurwitzSU3GWAndDerrickSkyrme.lean)), and **rigorous EHT shadow bracket `(0.0462, 0.0464)`**.
- **Class V — ★ Authorial Category B Hypothesis (`torus_engine`, Strictly Outside `Spec.lean`):** **Gravitational coupling bridge `(3/5) · q²⁴ ≈ α_G(e,e)` (`-0.205%`)** linking Lean-proved `3/5` sphere self-energy with the modular nome at forced holonomy `λ = 1/5`, clearly separated from known literature relations (`6π⁵` Lenz 1951; `δ = 2/9` Brannen 2006).

---

## 3. Single-Command Verification

```bash
git clone https://github.com/fiedorowiczsz-eng/torus-physics.git
cd torus-physics
./verify.sh --fast   # Verifies Lean kernel JSON (0 sorryAx, 0 custom axioms), Spec SHA-256, Safeguards B/C/D, 129/129 links & 45/45 pytest (~2s)
./verify.sh          # Also runs full `lake build` (LekcjaModulo + TorusPhysics Part1..7 + CompactionCore + Main + safeverify) & C++ kernel replay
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
| [`docs/`](docs/) | Bilingual (`EN / PL`) Interactive Proof Monograph (`§1–§9` + Seed & 3 Branches Explorer + Split-View Lean Inspector + crawler mirrors) deployed at **[https://torusphysics.com/](https://torusphysics.com/)**. |
| [`lean4/`](lean4/) | Lean `v4.37.0-rc1` + Mathlib formal core: **`Spec` + `CompactionCore` + `Main` + 19 modular `Branch1..3` proof files (`<820` LOC each) + 7 entry facades (`Part1..Part7`)** in [`TorusPhysics/`](lean4/TorusPhysics/) + backwards-compat & base modules in [`LekcjaModulo/`](lean4/LekcjaModulo/) + `4` Apache-2.0 Hasse–Davenport modules. |
| [`LEAN_MODULES.md`](LEAN_MODULES.md) | Complete English $\leftrightarrow$ Polish guide & clickable index of all Lean 4 modules. |
| [`torus_engine/`](torus_engine/) | Executable Python + NumPy 3-layer geometry & physics engine (`45/45` `pytest` PASS). |
| [`proof_graph/`](proof_graph/) | SSOT graph (`proof_graph_ssot.json`), full `129`-edge table ([`PROOF_GRAPH.md`](proof_graph/PROOF_GRAPH.md)), and SVG poster. |
| [`PROOF_PROTOCOL.md`](PROOF_PROTOCOL.md) | Zero-Trust Lean 4 audit protocol (frozen pure-Mathlib [`Spec.lean`](lean4/TorusPhysics/Spec.lean), 5 Safeguards A–E, dynamic C++ kernel replay [`SafeVerify.lean`](lean4/narzedzia/SafeVerify.lean)). |
| [`CLAUDE.md`](CLAUDE.md) | Machine-enforced contributor & AI agent hygiene rules protecting [`Spec.lean`](lean4/TorusPhysics/Spec.lean) and Safeguards A–E. |
| [`TRANSITIONS.md`](TRANSITIONS.md) | Mathematical & physical equations, Category A vs B breakdown, and theorem map across all 14 bands (`P1`–`P14`). |
| [`scripts/audit_ssot.py`](scripts/audit_ssot.py) | Standalone SSOT integrity verifier (`0 sorry`, `0` custom axioms, Safeguards B/C/D, strict edge-type validation, `100%` links). |
| [`MANIFEST_SHA256.txt`](MANIFEST_SHA256.txt) | SHA-256 release digests, including the Wave-2 full 8-volume manuscript priority commitment (`a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`). |

---

## Wersja polska · Podsumowanie Monografii (Wydanie Publiczne)
To repozytorium zawiera zweryfikowane w Lean 4 (`0 sorryAx`, `0` obcych aksjomatów) jądro matematyczno-fizyczne projektu *„Lekcja modulo”* (**72** modułów `LekcjaModulo.*` i `TorusPhysics.*`, w tym **19 zrefaktoryzowanych modułów dowodowych `TorusPhysics/Branch1..3` `<820` linii każdy** + **4** zewnętrzne moduły Hassego–Davenporta + **7 fasad `Part1..Part7`**, **28 kotwic `Spec.Goal_*` oraz 9 testów anty-tautologicznych**, **78** węzłów i **129/129** łącz grafu z dowodem maszynowym w 14 pasach `P1..P14`) oraz wykonywalny silnik NumPy (`45/45` testów `pytest`), z osobnym wyróżnieniem **★ wkładu autorskiego (Klasy I–V)** względem klasycznych filarów literatury. Pełna interaktywna monografia naukowa w języku **polskim i angielskim** (układ „Ziarno i 3 Konary” + filtr **`★ Nasz wkład`** + `§1–§9` + inspektor Split-View) działa pod adresem **[https://torusphysics.com/](https://torusphysics.com/)**, a pełny tekst dla narzędzi AI znajduje się pod **[https://torusphysics.com/llms-full.txt](https://torusphysics.com/llms-full.txt)**.

---

## License & Provenance
- Author work (`lean4/LekcjaModulo/*`, `lean4/TorusPhysics/*`, `torus_engine/*`, `proof_graph/*`, `docs/*`): **Apache-2.0** ([`LICENSE`](LICENSE)).
- External finite-field Hasse–Davenport lift (`lean4/LanglandsFirstMainLemma/`): by Fukuhiro Ueda (`epsilon_FML`, **Apache-2.0**, provenance pinned in [`provenance.json`](lean4/LanglandsFirstMainLemma/provenance.json)).
