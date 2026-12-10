# The Primordial Oscillator: Reality's Pre-Spacetime Generator & 10 Main Theorems

> **Core Discovery Thesis (Wave 2.2 · [`v2.2.0-audited`](https://github.com/fiedorowiczsz-eng/torus-physics/releases/tag/v2.2.0-audited)):**  
> *We do not merely prove from arbitrary axioms that a universe can exist — we identify the single pre-spacetime generator behind both mathematical structure and physical law: a self-closing oscillation $x = nT + r$ equipped with its canonical antisymmetric wedge $\Omega(u, v) = u_1 v_2 - u_2 v_1$.*

---

## 1. What Is the Primordial Object—and What Is It Embedded In?

Whenever a theory claims spacetime is emergent, critics rightly ask: *"What is oscillating, in what time, and inside what ambient space?"*

Our answer is structural: **the Primordial Oscillator is embedded in nothing outside itself.** Time, space, integers, and matter are two projections of **self-closing return**:

1. **Discrete Winding Count $n = \lfloor x/T \rfloor \in \mathbb{Z}$ $\Longrightarrow$ Proto-Time, Causality & Arithmetic Carry (`+`):** Each completed return ticks the loop counter by $1$, creating ordering and carry coupling.
2. **Continuous Residual Phase $r = x \bmod T \in S^1$ $\Longrightarrow$ Proto-Space, Interference & Multiplication (`×`):** Within a single cycle, phases compose multiplicatively without carries (carry-free CRT torus), while two complex phases $(z_1, z_2) \in \mathbb{C}^2$ locked by the bilinear wedge $\Omega$ force an invariant $3+1$D null cone and spin-$\frac{1}{2}$ turn before any background metric exists.

From that one object split **Mathematics** (its internal grammar: carry-free `×` gives primes, CRT, $\mathbb{F}_p$ Weil RH, and determinant class $P$, whereas $+/\times$ carry coupling past Pólya's $3$-loop threshold sparks `abc`, `GRH`, and `P vs NP`) and **Physics** (its resonance and local clock gradient $e^{-\Phi}$: $3+1$D light cones, $4\pi$ Hopf spinors, Tsirelson's $2\sqrt{2}$, $N=3$ generations, `118` Fock $S^3$ elements, `∃!` PPN `(1,1,1)`, `+4.63%` EHT shadow, and unified `κ ↔ G` quantum gravity with a regular `r → 0⁺` core).

---

## 2. Ten Canonical Machine-Verified Theorems (`0 sorryAx`, Dual-Kernel Verified)

Audited across **`88` authored + `4` ext modules** (`4,809` SafeVerify theorems / `1,698` C++ replayed constants; `131` public QG theorems across `45,455` declarations checked by Rust `nanoda`; `136/136` graph edges; `48/48` NumPy tests; Wave-2 book priority SHA-256 `a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`), while keeping open Millennium conjectures strictly typed as unassumed `Conjecture_* : Prop`:

| # | Theorem & Module | What It Proves From the Primordial Turn | Attribution Tier |
|---|---|---|---|
| **I** | [`CompactionCore.lean`](lean4/TorusPhysics/CompactionCore.lean) (`Goal_22`, `E112`–`E114`) | Bilinear wedge rigidity (`SU(2)` invariant), flat `ℤ` derivation collapse vs `K[X]`, and exact equivalence `ArithmeticWedgePostulate ⇔ EffectiveAbc`. | `★ Class I` (Original unification) |
| **II** | [`PvsNPWedgeCRTBridge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean) (`Goal_28`, `E127`–`E131`) | Unconditional `2×2` `perm = det` vs `3×3` sign-flip impossibility (`0/512`) & Grenet `7×7` lift, plus `2^k` CRT square-root hypercube & `⌈log₂ N⌉` bisection (`a = 1` vs general MA `NP`-completeness). | `★ Class I` synthesis + Pólya (1913), Grenet (2011), Manders–Adleman (1978) |
| **III** | [`PastenLocalGlobalWedge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean) (`E130`, **Paper 2**) | Classifies local radical lifts `(abc/rad)ℤ` vs global Pasten–Leibniz determinant ideal `G(a,b,c)ℤ` and separates them on `3+13=16` (`8ℤ ⊋ 16ℤ`). | `★ Class II` (Original post-audit theorem; cf. Pasten 2022) |
| **IV** | [`SkolemSL2Z.lean`](lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean) (`Goal_01`, `E67`, **Paper 1**) | Explicit cutoff & `O(B)` single-pass state scanner proved equivalent to `∃ n ∈ ℕ, uₙ = 0` for all `GL(2,ℤ)` (`b = ±1`) second-order recurrences. | `★ Class II` (Original algorithm & equivalence proof) |
| **V** | [`FrobeniusAnalityka.lean`](lean4/LekcjaModulo/FrobeniusAnalityka.lean) + [`Branch1_CarryFree/`](lean4/TorusPhysics/Branch1_CarryFree/LagariasBakerSkolemAndPNT.lean) (`Goal_27`) | Unconditional Weil RH for $y^2=x^3-x$ over $\mathbb{F}_p$, Fermat `n=3,4`, Rank-0 BSD (`n=1,2`), Catalan `(2, 3)`, polynomial AKS, sharp `√5` Hurwitz, Lagarias (`n=12, p^k`), and PNT `ψ(x)/x → 1`. | Classical foundations formalized (`epsilon_FML` lift) |
| **VI** | [`GrafPokrycWynikan.lean`](lean4/LekcjaModulo/GrafPokrycWynikan.lean) + [`EquatorSU2CoulombAndTwistors.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/EquatorSU2CoulombAndTwistors.lean) (`Goal_10`) | 5-pillar Math $\Longrightarrow$ Physics bridge generating `3+1D` null cones, `4π` Hopf spinors, operator Tsirelson `2√2`, and unique `χ = 1/8` Open Problem 43 selection. | `★ Class I & III` (Original bridge & Problem 43 resolution) |
| **VII** | [`WeinbergKoideAndQuantumInfo.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/WeinbergKoideAndQuantumInfo.lean) + [`AtomyMendelejew.lean`](lean4/LekcjaModulo/AtomyMendelejew.lean) (`Goal_09`) | Anomaly lock `sin²θ_W = 3/8 ⇔ N_c = 3`, strict `N = 3` Koide generation exclusivity, and Fock $\mathbb{R}^3 \to S^3$ `2n²` Mendeleev table (`Z = 1..118`). | `★ Class III` (`N=3` lock original; Koide 1981, Fock 1935) |
| **VIII** | [`ClockGravityPPNAndShadow.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/ClockGravityPPNAndShadow.lean) + [`HurwitzSU3GWAndDerrickSkyrme.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/HurwitzSU3GWAndDerrickSkyrme.lean) (`Goal_11`) | Multiplicative clock law `∃!` PPN `α = β = γ = 1` (`δ_exp = 1`), throat `b/R = 2`, `d = 3 ⇔ 2` TT GW polarizations, and `+4.63%` EHT shadow bracket `(0.0462, 0.0464)`. | `★ Class IV` (`∃!` PPN original; Yilmaz 1958, Makukov–Mychelkin 2018) |
| **IX** | [`UnifiedActionBridge.lean`](lean4/TorusPhysics/QuantumGravity/UnifiedActionBridge.lean) (`E136`, **Paper 3**) | Single quadratic Torus stiffness $\mathcal{K} > 0$ fixes both Newton's `G = c⁴/(64πK)` (BMV entanglement) and resonant two-pulse TT vacuum weights `(0, 8πGħω³/(c²V))` vs classical `4π...` (`0` free relative couplings). | `★ Class IV` (Original Wave 2.2 closure) |
| **X** | [`CoreRegularization.lean`](lean4/TorusPhysics/QuantumGravity/CoreRegularization.lean) (`E135`, **Paper 3**) | Core scale `ℓ > 0` (`s_ℓ = √(r²+ℓ²)`, linked to 3D Skyrme equilibrium `√(E₄/E₂)`) makes radial null rays complete on `(-∞,+∞)`, yields exact closed-form center curvature `E²(M−ℓ)/ℓ³`, recovers `−M²E²/r⁴` as `ℓ → 0⁺`, and preserves `b_crit = 2eM`. | `★ Class IV` (Original Wave 2.2 closure & regression test) |

---

## 3. Standalone Preprint Trilogy ([`papers/`](papers/))

1. **Paper 1 (Decision Procedures):** [`PAPER1_UNIMODULAR_SKOLEM.md`](papers/PAPER1_UNIMODULAR_SKOLEM.md) / [`.tex`](papers/paper1_unimodular_skolem_lean4.tex) — *Single-Pass Unimodular Skolem Decidability in Lean 4.*
2. **Paper 2 (Number Theory / `abc`):** [`PAPER2_ABC_LOCAL_VS_PASTEN_WEDGE.md`](papers/PAPER2_ABC_LOCAL_VS_PASTEN_WEDGE.md) / [`.tex`](papers/paper2_local_lifts_vs_pasten_derivatives_lean4.tex) — *Local Radical Lifts (`Dℤ`) vs Global Pasten–Leibniz Derivatives (`Gℤ`, `8ℤ ⊋ 16ℤ`).*
3. **Paper 3 (Quantum Gravity):** [`PAPER3_QUANTUM_GRAVITY_UNIFIED_ACTION.md`](papers/PAPER3_QUANTUM_GRAVITY_UNIFIED_ACTION.md) / [`.tex`](papers/paper3_quantum_gravity_unified_action_lean4.tex) — *Unified Torus Action (`κ ↔ G`), Two-Pulse TT Detection, BMV Entanglement & `r → 0⁺` Core Regularization.*
