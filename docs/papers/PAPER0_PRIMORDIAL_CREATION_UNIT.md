# The Primordial Creation Unit: Emergence of Mathematical Structure, $3+1\mathrm{D}$ Spacetime, and Physical Law from a Single Quadrature-Coupled Phase Process

- **Author:** Szymon Fiedorowicz ([torusphysics.com](https://torusphysics.com) · [`torusphysics@gmail.com`](mailto:torusphysics@gmail.com) · [`@TorusPhysics`](https://x.com/TorusPhysics))
- **Date:** December 2026
- **Editions:** [Official PDF (A4)](paper0_primordial_creation_unit.pdf) · [Printable Journal Web Edition](https://torusphysics.com/paper.html) · [LaTeX Source (`paper0_primordial_creation_unit_foundational_theory.tex`)](paper0_primordial_creation_unit_foundational_theory.tex) · [Interactive Proof Graph](https://torusphysics.com/)
- **Dual-Kernel Verification:** Lean `v4.37.0-rc1` + Mathlib (`0 sorryAx`, `92` authored + `4` ext modules, `4,950` SafeVerify theorems / `1,937` replayed constants / `335` Safeguard-A theorems + Rust `nanoda`, `79` nodes, `149/149` proved edges, `52/52` NumPy)
- **Frozen Pins:** `Spec.lean` SHA-256 `80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f` · Wave-2 manuscript SHA-256 `a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`

---

## Abstract

Whenever a candidate fundamental theory claims that spacetime and quantum observables are emergent, it faces a background-regress question: *what oscillates, in what time, and inside what ambient space?* We formulate the **Primordial Creation Unit Hypothesis**, postulating that at the ontological base lies a single self-contained process: two mutually quadrature-coupled complex phase oscillations $(z_1, z_2) \in \mathbb{C}^2 \simeq \mathbb{R}^4$ governed by one reversible rational Cayley step, the return decomposition $x = nT + r$ ($r/T \in \mathbb{R}/\mathbb{Z}$, $n \in \mathbb{Z}$), and the canonical symplectic wedge $\Omega(u, v) = u_1 v_2 - u_2 v_1$. First, we prove from first principles why this law is not ad hoc: a linear evolution on $\mathbb{C}^2$ preserves both the $4\mathrm{D}$ hyperspherical norm $S^3$ and the emergent $3+1\mathrm{D}$ proper-time interval $\tau^2 = 4\|\Omega(u,v)\|^2 > 0$ *if and only if* it belongs to coupled $SU(2)$ (`E140`), while any solenoid nesting tower reproduces the identical creation rule above $\prod m_j \ge 2^K$ (`E141`). Second, we show how the same return act bifurcates into **mathematics** — carry-free multiplication ($\times$, CRT rings, $\mathbb{F}_p$ Weil RH, determinant class $P$, and unconditional $\mathrm{GL}(2,\mathbb{Z})$ Skolem decidability in Paper 1) versus $+/\times$ carry collisions past Pólya's $3$-loop threshold (`abc`, Pasten's $8\mathbb{Z} \supsetneq 16\mathbb{Z}$ separation in Paper 2, `GRH`, and `perm` vs. `det` / `CharP 2` in `P vs NP`) — and into **physics** — $3+1=4$ tetrahedral/Schur signature $(3,1)$ (`E137`), internal reference clocks resolving $S^3$ over $S^2$ (`E138`), $\chi = 1/8$ duality (`E80`), $N = 3$ generations (`E98`), $118$ Fock atoms, $\exists!\,\mathrm{PPN} = (1,1,1)$ with a falsifiable $+4.63\%$ ($2eM$) black-hole shadow excess (`E86`, `E87`), and a single Torus stiffness $\mathcal{K}$ locking $G$ and resonant gravitational-wave detector noise ($\kappa \leftrightarrow G$) alongside a regular $r \to 0^+$ core (`E132`–`E136`, Paper 3). Rather than printing thousands of boilerplate lemmas, this paper establishes the conceptual foundation and empirical predictions, delegating the complete machine-verified proof atlas to [`torusphysics.com`](https://torusphysics.com).

---

## 1. Introduction: Background Regress, Reverse Engineering, and the Two Orders

Modern foundational physics rests on two extraordinarily successful yet structurally incompatible pillars. Quantum mechanics evolves a normalized spinor on $S^3 \subset \mathbb{C}^2$ inside an external, classical time parameter and presupposes an unmodeled classical apparatus to register discrete clicks. General relativity makes clocks and rulers dynamical fields $g_{\mu\nu}$, yet breaks down in affine-finite interior tidal singularities ($r \to 0^+$) and offers no structural reason for spin-$\frac{1}{2}$, gauge groups, three lepton families, or periodic chemistry. Simultaneously, pure mathematics treats integer carry arithmetic, analytic $L$-functions, and symplectic linear algebra as separate islands.

### Genesis via Systems Reverse Engineering

The investigative path behind *Torus Physics* (*Lekcja modulo*) grew out of systems reverse engineering rather than postulational guessing: tracing incompatibilities between relativity and quantum theory backward toward the minimal self-contained mechanism capable of generating both. An early catalyst was the superluminal Lorentz duality analyzed by [Dragan and Ekert (2020)](https://doi.org/10.1088/1367-2630/ab76f7) and extended to $1+3$ superluminal observers by [Dragan et al. (2023)](https://doi.org/10.1088/1361-6382/acad60), where changing inertial regimes flips $(1,3)$ and $(3,1)$ signatures. Crucially, however, [Lake (2025)](https://doi.org/10.1140/epjc/s10052-024-13667-9) demonstrated that in plain $4\mathrm{D}$ kinematics, swapping time and space labels without a genuine dynamical interaction reduces to coordinate relabeling. That critique forced our decisive shift: if $(1,3) \leftrightarrow (3,1)$ complementarity is real rather than notational, both sectors must emerge from a **coupled dynamical rule on two complex oscillations** whose Schur complement and symplectic wedge generate Lorentz signature and proper time directly.

### The Two Orders: Exploratory Dead Ends vs. Bottom-Up Formal Proof

Three years of intensive investigation—roughly a thousand analytical notes and GPU simulations on `Radeon Pro 560` hardware using fused multiply-add (`fma`) arithmetic—tested what survives rigorous computation: Cayley $SU(2)$ steps kept norm drift down to $6.55 \times 10^{-8}$, passive-drain (`odplyw`) energy balance held to $2.3 \times 10^{-15}$ (double-precision floor), GPU kernels accelerated $96^3$/$128^3$ vortex collisions $40\times$, and holonomy invariants compressed state logs $24{,}291\times$. Just as importantly, that experimental phase exposed clear dead ends:

1. Pure single-component Gross–Pitaevskii buoyancy forces and $1/r^2$ vortex drag fail planetary weak-field equivalence and post-Newtonian bounds.
2. Purely scalar clock gradients $e^{-\Phi}$ alone satisfy PPN $\alpha = \beta = \gamma = 1$ yet emit spurious monopole-dipole radiation, requiring extension with the rank-2 transverse-traceless (TT) stiffness tensor.
3. Unregularized exponential clock metrics diverge tidally along radial null rays as $-M^2 E^2/r^4$ as $r \to 0^+$ ([`TidalCurvature.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/TidalCurvature.lean)).

In formal exposition, however, **the order of human inquiry is opposite to the order of proof**. Following the modern *Blueprint + Formal Proof Graph* methodology (Scholze's *Liquid Tensor Experiment*; Tao's *PFR*), we invert the narrative completely from bottom to top in Lean 4: every theorem compiles against frozen pure-Mathlib [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) with `0 sorryAx` and independent dual-kernel verification.

---

## 2. Fundamental Postulate, Return Decomposition, and the One Mirror

> **Fundamental Postulate (Author's Statement — Szymon Fiedorowicz):**  
> *I postulate that at the very foundation exists a single primordial object — a pair of mutually quadrature-coupled complex phase oscillations $(z_1, z_2) \in \mathbb{C}^2 \simeq \mathbb{R}^4$, one in imaginary quadrature ($i$) relative to the other, governed by one reversible 4-line rule of transformation ($x = nT + r$, canonical wedge $\Omega(u, v) = u_1 v_2 - u_2 v_1$). **Every field of mathematics emerges from this object** as the functional grammar of its returns, symmetries, and carries, just as **every law of physics emerges from this object** when one component acts as a temporal phase and the other as a spatial phase. **Consequently, the entirety of our reality originates from this single object — and the explicit goal of this work is to prove it rigorously, theorem by theorem.***

### Principle 0 and Notation Discipline

To prevent symbol collisions between quantum state mixing, modular resonance, and gravitation, our formal specification enforces a single notation system across all modules:

$$\Psi = R \begin{pmatrix} \cos(2\pi\chi)\, e^{2\pi i \theta_1} \\ \sin(2\pi\chi)\, e^{2\pi i \theta_2} \end{pmatrix} \in \mathbb{C}^2, \qquad |z_1|^2 + |z_2|^2 = R^2.$$

- **Mixing angle $\chi \in [0, 1/4]$ (turns):** Reserved solely for amplitude distribution on $S^3$ ($\tan(2\pi\chi) = R_2/R_1$). At $\chi = 1/8$, amplitudes equalize ($R_1 = R_2 = R/\sqrt{2}$).
- **Base $2$-torus resonance:** Time-like winding $\theta_t$ and space-like winding $\theta_s$ satisfy $\theta_t - 3\theta_s \equiv 0 \pmod 1$ with rational holonomies $(\vartheta_s, \vartheta_t) = (\frac{1}{6}, \frac{1}{2})$.
- **Clock depth $\Phi(\mathbf{x}, t) \in \mathbb{R}$:** Strictly reserved for gravitational/cosmological clock dilation $e^{-\Phi}$.

### The Three Letters of One Return ($x = nT + r$)

Before digits or rulers exist, recognizing a minimal uniform return period $T > 0$ splits any displacement $x$ uniquely ([`LekcjaModulo.Czesc1.P_R1`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc1.lean), [`Wnioski.M0_najkrotszy_powrot`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Wnioski.lean)):

$$x = n \cdot T + r, \qquad n = \lfloor x/T \rfloor \in \mathbb{Z} = \pi_1(S^1), \qquad \frac{r}{T} \in [0, 1) \subset \mathbb{R}/\mathbb{Z}.$$

- **Modular residue $r/T$:** Local phase on the dial, where external scale $T$ cancels out in relative comparisons (`P_R5`), illustrated by the exact $12 - 1 = 11$ encounters (`I_01_1`, `I_01_2`).
- **Topological counter $n \in \mathbb{Z}$:** Global winding memory ignored by a single dial, seeding discrete order and carry (`+`).
- **Period $T$:** The sole external dimensional scale.

Pairing two modes yields [`canonicalWedge`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean) $\Omega(u, v) = u_1 v_2 - u_2 v_1$ (`E112`, `E114`) and the involutive **One Mirror** ([`JednoLustro.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/JednoLustro.lean)): $\chi \mapsto \frac{1}{4} - \chi$, $y \mapsto 1/y$, $v \mapsto 1/v$, and $s \mapsto 1 - s$, fixed uniquely at $\chi = \frac{1}{8}$.

---

## 3. First-Principles Necessity: Bidirectional $SU(2)$ Reconstruction

In [`PrimordialOscillatorSelfSimulation.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean) and [`primordial_creation_unit.py`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/torus_engine/primordial_creation_unit.py), the discrete dynamical step takes a $4$-line rational Cayley quadrature form (`cayleyQuadratureCode`):

$$z'_1 = \frac{(1 - a^2) z_1 + 2ai\, z_2}{1 + a^2}, \qquad z'_2 = \frac{2ai\, z_1 + (1 - a^2) z_2}{1 + a^2}.$$

Each spinor $u \in \mathbb{C}^2$ induces a null $4$-vector on $t^2 - \|\mathbf{x}\|^2 = 0$, whereas coupling two states $(u, v)$ opens strict interior proper time (`lightcone_and_interior_proper_time_from_wedge`):

$$\tau^2 = (t_u + t_v)^2 - \|\mathbf{x}_u + \mathbf{x}_v\|^2 = 4\|\Omega(u, v)\|^2 > 0 \iff \Omega(u, v) \neq 0.$$

1. **Theorem (`E140`, `primordial_su2_code_reconstruction_iff`):** A linear map $(z_1, z_2) \mapsto (a z_1 + c z_2,\, b z_1 + d z_2)$ preserves $4\mathrm{D}$ norm and proper time $4\|\Omega\|^2$ *if and only if* $c = -\overline{b}$, $d = \overline{a}$, and $|a|^2 + |b|^2 = 1$ ($SU(2)$ coupling).
2. **Theorem (`E141`, `nested_self_simulation_and_qubit_resource_bound`):** One uncoupled qubit cannot uniformly double non-orthogonal phases ($3 \neq 2$), whereas across any tower $m_1, \dots, m_K \ge 2$, after $\prod m_j \ge 2^K$ ticks an internal subsystem runs the identical quadrature code across levels with invariant $S^3$ norm, $\tau^2$, and reference-clock readout.

---

## 4. Emergence of Mathematics: Carry-Free Cancellation vs. Carry Barriers

- **Branch I — Carry-Free Multiplication ($\times$, Bands P1–P4, Paper 1):** Phase defect $D(n,d) = 4\sin^2(\pi n/d) = 3 - \operatorname{tr} U_d(n)$ vanishes iff $d \mid n$, driving gap coalescence $(a,b) \to a+b$, CRT rings, $\mathbb{Z}[i]$ splitting, Bishop $3\mathrm{D}$ tori, $2^{17}$ solenoids ($K \ge 13$), and Mandelbrot cardioid excess $\frac{1}{2}\sin^2(\pi\vartheta)$ selecting $\vartheta = 1/5$ ($j(1/5) = 148176/25$, `E01`–`E05`). Weyl $O(1/N)$ phase decay leads to an unconditional Lean 4 proof of the **Weil RH over $\mathbb{F}_p$** for $y^2 = x^3 - x$ ([`FrobeniusAnalityka.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusAnalityka.lean)), Fermat $n=3,4$, Rank-0 BSD ($n=1,2$), Catalan $(2,3)$, polynomial AKS, sharp $\sqrt{5}$ Hurwitz, PNT $\psi(x)/x \to 1$ (`Goal_27`), and [**Companion Paper 1 (`E67`, `SkolemSL2Z.lean`)**](paper1_unimodular_skolem_lean4.pdf): explicit cutoff $B$ and $O(B)$ single-pass scanner equivalent to $\exists n,\, u_n = 0$ for all $\mathrm{GL}(2,\mathbb{Z})$ ($b = \pm 1$) recurrences.
- **Branch II — Carry Collision ($+/\times$, Bands P4–P6 & P13, Paper 2):** Addition couples prime channels across $a+b=c$, breaking flat integer derivations relative to $K[X]$ Mason–Stothers and giving `ArithmeticWedgePostulate` $\iff$ `Conjecture_EffectiveAbc` (`E113`) plus the $\mathrm{SL}_2(\mathbb{C})$ Hadamard infimum (`Goal_26`). [**Companion Paper 2 (`E130`, `PastenLocalGlobalWedge.lean`)**](paper2_local_lifts_vs_pasten_derivatives_lean4.pdf) classifies local radical lifts $(abc/\operatorname{rad})\mathbb{Z}$ vs. global Leibniz determinants $G(a,b,c)\mathbb{Z}$, separating them on $3+13=16$ as $8\mathbb{Z} \supsetneq 16\mathbb{Z}$. On $L$-functions, `Conjecture_DirichletGRH` $\iff \forall n,\, \lambda_n(\chi) \ge 0$ (`Goal_25`). In complexity, [`PvsNPWedgeCRTBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean) (`Goal_28`, `E127`–`E131`, `E139`) contrasts sign-canceling `det` (class `P`) and $\lceil\log_2 N\rceil$ threshold bisection against signless `perm`: Pólya's $3\times 3$ $0/512$ wall, $2^k$ CRT saddles, Grenet's $7\times 7$ lift, and universal characteristic-$2$ collapse $\operatorname{perm} = \det$ (`E139`).

---

## 5. Emergence of $3+1\mathrm{D}$ Spacetime, Reference Clocks, and Matter

- **$3+1=4$ Convex Hull, Tetrahedron Lift, and Schur `(3,1)` (`E137`):** Building on [Strassen (1988)](https://eudml.org/doc/153001), [Bryant–Tupper (2012)](https://doi.org/10.1016/j.aim.2012.08.008), and the [Nov 2026 Euclidean tensor spectrum](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026), [`FourSpaceDiversityAndReferenceClock.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean) proves that any coplanar 4th interior point adds `0` width, whereas lifting it to a regular tetrahedron ($h^2 = \frac{2}{3}a^2$) yields $(3a/\pi)\arccos(-1/3) \approx 1.825a \in (3a/2, 2a)$ and tripod $K_{1,3}$ factor $9/4$. Pairing this with [`Odzysk.sygnatura_przekatna_iff`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Odzysk.lean) proves coupling 3 spatial clocks to 1 hub flips the 4th sign negative iff $\kappa_1^2 < 3\kappa_2^2$.
- **Internal Reference Clock `S³` vs `S²` (`E138`):** Common phase rotations $v = e^{i\delta}u$ leave local `canonicalWedge` and `S²` blind even at $\delta = \pi$, while an internal reference clock reading `odplywDarkPortProb` $= \sin^2(\delta/2)$ restores chordal metric $2|\sin(\delta/2)|$. Under $\mathrm{SL}(2,\mathbb{C})$, $S^2$ identifies sky and qubit (`lorentz_SL2C`), and Wick rotations close Unruh rings (`2\pi/a`).
- **Equator $\chi = 1/8$, Gauge Links, Generations, and Atoms:** Our 5-pillar bridge proves operator Tsirelson $2\sqrt{2}$ (`Goal_08`), selects $\chi = 1/8$ (`E80`), forces $4\pi$ Hopf spinors & Pauli exclusion, builds lattice links $D_\mu \Psi_x$ with 3D Gauss conservation, stabilizes 3D Skyrme solitons at $R_* = \sqrt{E_4/E_2}$ (`Goal_27`), locks $\sin^2\theta_W = 3/8 \iff N_c = 3$ & strict $N = 3$ Koide exclusivity (`E98`), and derives $n^2$ orbitals, $2n^2$ shells, Mendeleev periods `Z=1..118`, and Hückel $4m+2$ ([`AtomyMendelejew.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/AtomyMendelejew.lean)). Moreover, [`ChemistryMappingsAndFineStructure.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/ChemistryMappingsAndFineStructure.lean) (`E142`–`E146`) proves two-sided Fock $\mathbb{R}^3 \leftrightarrow S^3$ & Hopf–KS duality (`E142`), $O(4)$ Hadamard $sp^3$ bonds matching $\arccos(-1/3)$ (`E143`), $S^3$ Madelung shells up to $Z=168$ (`E144`), $\mathbb{Z}/N\mathbb{Z}$ Hückel spectra (`E145`), and Gauss AGM bounds for $\alpha_{\mathrm{geom}}^{-1}(1/5) \in (137.049, 137.051)$ with $\alpha = Z_0/(2R_K)$ (`E146`), while [`KoideFromGeometryAndBoyleTurokHiggs.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/KoideFromGeometryAndBoyleTurokHiggs.lean) (`E147`–`E149`) derives $b=\sqrt{2}a$ and $Q=2/3$ from $\mathbb{Z}_3$ equipartition on $\chi=1/8$ (`E147`), certifies $\theta_0=2/9$ & $6\pi^5$ brackets (`E148`), and proves the [Boyle–Turok (2021)](https://arxiv.org/abs/2110.06258) zero-Higgs Weyl theorem (`n_0=0`, `(0,12,36,48)`, `arXiv:2110.06258`) via composite $\Omega(u,v)$ (`E149`).

---

## 6. Clock Gravity, Unified $\kappa \leftrightarrow G$ Quantum Gravity, and Tests

Multiplicative clock slowing $d\tau^2 = e^{-2\Phi}dt^2 - e^{2\Phi}d\mathbf{x}^2$ satisfies $1+z = e^{\Delta\Phi}$ at fixed $\vartheta = 1/5$, uniquely selects PPN $(\alpha,\beta,\gamma) = (1,1,1)$ (`E86`), links $d=3 \iff 2$ TT GW modes (`Goal_27`), and predicts critical shadow radius $b_{\mathrm{crit}} = 2eM$ (`+4.63%` vs. $3\sqrt{3}M$, `E87`).

In [**Companion Paper 3**](paper3_quantum_gravity_unified_action_lean4.pdf) ([`research/quantum-gravity/README.md`](https://torusphysics.com/QUANTUM_GRAVITY.md), $14$ Rust `nanoda`-checked modules across $45{,}455$ declarations), two suites close the semiclassical bridge:

1. **Unified Stiffness $\mathcal{K} > 0$ (`E136`, [`UnifiedActionBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/UnifiedActionBridge.lean)):** Fixes $G = c^4/(64\pi\mathcal{K})$ from static clock dilation and modal mass $\mu_{\mathrm{TT}} = c^2 V/(16\pi G)$ from TT strain, locking BMV entanglement (`E133`) and two-pulse TT vacuum weights $(0,\, 8\pi G\hbar\omega^3/(c^2 V))$ vs. classical $(4\pi\dots)$ (`E132`) with 0 free ratios.
2. **Skyrme Core Regularization (`E135`, [`CoreRegularization.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/CoreRegularization.lean)):** Substituting $s_\ell(r) = \sqrt{r^2 + \ell^2}$ ($\ell = \sqrt{E_4/E_2} > 0$) cures $-M^2 E^2/r^4$ (`E134`), proves null completeness on $(-\infty,+\infty)$ with throat curvature $E^2(M-\ell)/\ell^3$, recovers $-M^2 E^2/r^4$ as $\ell \to 0^+$, and keeps $b_{\mathrm{crit}} = 2eM$ for $0 < \ell \le 2M$.

| Empirical Test / Protocol | Standard Prediction | Torus Physics Prediction | Lean Anchor |
|---|---|---|---|
| Horizon photon shadow | $b_{\mathrm{crit}} = 3\sqrt{3}M$ | $b_{\mathrm{crit}} = 2eM$ (`+4.63%`, $0<\ell\le 2M$) | `E87`, `E135` |
| Two-pulse TT noise vs. $G$ | Uncoupled $\kappa$, symmetric $W$ | $(0,\, 8\pi G\hbar\omega^3/(c^2 V))$ tied to BMV $G$ | `E132`, `E136` |
| Redshift & $\alpha$ stability | Unconstrained parameter drift | Exact $1+z=e^{\Delta\Phi}$ with fixed $\vartheta=1/5$ | `SilnikFizyczny`, `E05` |

---

## 7. Epistemic Protocol and Explicit Open Frontiers

- **Six Architectural Safeguards ([`PROOF_PROTOCOL.md`](https://torusphysics.com/PROOF_PROTOCOL.md)):** Frozen pure-Mathlib [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) (`9` anti-tautology tests + `28` `Goal_*` targets), Safeguard A (no unused binders), Safeguard B (`0` custom structures), Safeguard C (one-way imports; Category B fits excluded from `Spec.lean`), isolated-memory C++ `SafeVerify` + Rust `nanoda`, and Safeguard F semantic grounding.
- **Honest Open Boundaries:** Millennium targets remain unassumed `Conjecture_* : Prop` types, never axioms. Microscopic lattice derivation of $\mathcal{K}$, nonlinear spin-2 backreaction, full $SU(3)\times SU(2)$ confinement, and cosmological anchors ($T_{\mathrm{CMB}}, H_0$) stay explicitly open.

---

## 8. Guide to the Living Formal Proof Corpus (`torusphysics.com`)

| Paper Section | Interactive Bands / Targets | Primary Lean 4 Modules & Papers |
|---|---|---|
| §2 Seed, $x=nT+r$ | P1–P3, Seed Explorer | [`Czesc1.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc1.lean), [`Wnioski.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Wnioski.lean), [`CompactionCore.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean) |
| §3 $SU(2)$ Code | P8–P9, `torus_engine` | [`PrimordialOscillatorSelfSimulation.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean) (`E140`–`E141`) |
| §4 Branch I (`×`) | P1–P4, `Goal_01`, `Goal_27` | [**Paper 1 (PDF)**](paper1_unimodular_skolem_lean4.pdf), [`SkolemSL2Z.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean), [`FrobeniusAnalityka.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusAnalityka.lean) |
| §4 Branch II (`+/×`) | P4–P6, P13, `Goal_25`–`28` | [**Paper 2 (PDF)**](paper2_local_lifts_vs_pasten_derivatives_lean4.pdf), [`PastenLocalGlobalWedge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean), [`PvsNPWedgeCRTBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean) |
| §5 $3+1=4$, Atoms | P7–P11, P14, `Goal_08`–`10` | [`FourSpaceDiversityAndReferenceClock.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean) (`E137`–`139`), [`ChemistryMappingsAndFineStructure.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/ChemistryMappingsAndFineStructure.lean) (`E142`–`146`), [`KoideFromGeometryAndBoyleTurokHiggs.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/KoideFromGeometryAndBoyleTurokHiggs.lean) (`E147`–`149`), [`AtomyMendelejew.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/AtomyMendelejew.lean) |
| §6 Clock & QG | P12, P14, Quantum Gravity | [**Paper 3 (PDF)**](paper3_quantum_gravity_unified_action_lean4.pdf), [`UnifiedActionBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/UnifiedActionBridge.lean), [`CoreRegularization.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/CoreRegularization.lean) |

---

## References

1. A. Dragan & A. Ekert, *Quantum principle of relativity*, New J. Phys. **22** (2020) 033038 — [DOI](https://doi.org/10.1088/1367-2630/ab76f7).
2. A. Dragan, K. Dębski, S. Charzyński, K. Turzyński & A. Ekert, *Relativity of superluminal observers in 1+3 spacetime*, CQG **40** (2023) 025013 — [DOI](https://doi.org/10.1088/1361-6382/acad60).
3. M. J. Lake, *The (1+3)-dimensional 'quantum principle of relativity' is Einstein's principle of relativity*, Eur. Phys. J. C **85** (2025) 92 — [DOI](https://doi.org/10.1140/epjc/s10052-024-13667-9).
4. V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. **384** (1988), 102–152 — [EuDML](https://eudml.org/doc/153001).
5. D. Bryant & P. F. Tupper, *Hyperconvexity and tight-span theory*, Adv. Math. **231** (2012), 3172–3198 — [DOI](https://doi.org/10.1016/j.aim.2012.08.008).
6. OpenAI Math, *Euclidean geometry in the asymptotic spectrum of tensors* (Nov 24, 2026) — [Preprint](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).
7. H. Pasten, *Arithmetic derivatives through geometry of numbers*, Canad. Math. Bull. **65** (2022) — [DOI](https://doi.org/10.4153/S0008439521000990) · [`arXiv:2106.16165`](https://arxiv.org/abs/2106.16165).
8. G. Pólya, *Aufgabe 424 (Permanent vs. Determinant Sign Problem)*, Arch. Math. Phys. **20** (1913), 271.
9. B. Grenet, *An upper bound for the permanent versus determinant problem* (2011) — [PDF](http://www.lirmm.fr/~grenet/publis/Gre11.pdf).
10. K. L. Manders & L. Adleman, *NP-complete decision problems for binary quadratics*, JCSS **16** (1978), 168–184 — [DOI](https://doi.org/10.1016/0022-0000(78)90044-2).
11. H. Yilmaz, *New approach to general relativity*, Phys. Rev. **111** (1958), 1417–1426 — [DOI](https://doi.org/10.1103/PhysRev.111.1417).
12. V. A. Fock, *Zur Theorie des Wasserstoffatoms*, Z. Phys. **98** (1935), 145–154 — [DOI](https://doi.org/10.1007/BF01336904); P. Kustaanheimo & E. Stiefel (1965) — [DOI](https://doi.org/10.1515/crll.1965.218.204).
13. Y. Koide, *Fermion-boson two-body model of quarks and leptons and Cabibbo mixing*, Lett. Nuovo Cim. **34** (1982), 201–205 — [DOI](https://doi.org/10.1007/BF02817096); Phys. Rev. D **28** (1983), 252 — [DOI](https://doi.org/10.1103/PhysRevD.28.252).
14. M. Parikh, F. Wilczek & G. Zahariade, *Signatures of quantization of gravity*, Phys. Rev. D **104** (2021), 046021 — [DOI](https://doi.org/10.1103/PhysRevD.104.046021).
15. S. Bose et al., PRL **119** (2017) 240401 — [DOI](https://doi.org/10.1103/PhysRevLett.119.240401); C. Marletto & V. Vedral, PRL **119** (2017) 240402 — [DOI](https://doi.org/10.1103/PhysRevLett.119.240402).
16. L. Boyle & N. Turok, *Cancelling the vacuum energy and Weyl anomaly in the standard model with dimension-zero scalar fields* (2021) — [`arXiv:2110.06258`](https://arxiv.org/abs/2110.06258).
17. S. Fiedorowicz, *Torus Physics (Lekcja modulo) Formal Corpus & Wave-2 Manuscript*, [`https://torusphysics.com`](https://torusphysics.com), 2026.
