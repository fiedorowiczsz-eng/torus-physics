# The Primordial Creation Unit. A Quadrature Rule and the Programme of Emergent Spacetime

- **Author:** Szymon Fiedorowicz ([torusphysics.com](https://torusphysics.com) · [`torusphysics@gmail.com`](mailto:torusphysics@gmail.com) · [`@TorusPhysics`](https://x.com/TorusPhysics))
- **Revision** 12 December 2026 · 2.6.0 · [Previous PDF](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper0_primordial_creation_unit.pdf)
- **Editions:** [Official PDF (A4)](paper0_primordial_creation_unit.pdf) · [Printable Journal Web Edition](https://torusphysics.com/paper.html) · [LaTeX Source (`paper0_primordial_creation_unit_foundational_theory.tex`)](paper0_primordial_creation_unit_foundational_theory.tex) · [Interactive Proof Graph](https://torusphysics.com/)
- Preprint. This revision corrects the statement of E140 in the prose, preserves the existing Lean proof and records the field equation in Section 5. AI tools assisted with drafting, code and checks. Formal verification concerns the stated propositions. Independent scientific review remains open.
- SafeVerify audited 5,137 theorem objects across 103 modules. The C++ kernel replayed 2,191 constants in the target closures. Safeguard A checked 423 public theorems. Rust nanoda checked 56,029 declarations in the combined dependency closure of 79 new theorems and 14,706 in the separate Paper 1 run. These sets overlap.
- Lean 4 and Mathlib · 98 authored and 4 external modules · 79 nodes · 158 links · 67/67 NumPy tests
- **Frozen Pins:** `Spec.lean` SHA-256 `80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f` · Wave-2 manuscript SHA-256 `a423270f10e7ce29fd8faa6e5818e82ae7add1e2d019d3be0b428bc5c61d6da3`

---

## Abstract

Can a single reversible rule account for the structures used in mathematics and physics? We study a candidate made of two complex amplitudes. We separate consequences of its invariants from assumptions needed to build larger models. A complex-linear map preserves both the norm and the full complex alternating form exactly when it belongs to SU(2). The scalar interval alone loses the determinant phase. Exchange symmetry selects a quadrature family with a free angle. The sequel, PCU II, studies a second action under weaker invariants and a prescribed dial advance. We also specify an executable field on a one-dimensional ring. The ring and its spatial coupling are additional postulates. The arithmetic results, the geometry of the readouts and the consequences of a chosen metric have distinct hypotheses. Deriving physical spacetime and a universal theory from the original rule remains an open research programme.

---

## 1. Introduction: Background Regress, Reverse Engineering, and the Two Orders

Modern foundational physics rests on two extraordinarily successful yet structurally incompatible pillars. Quantum mechanics evolves a normalized spinor on $S^3 \subset \mathbb{C}^2$ inside an external, classical time parameter and presupposes an unmodeled classical apparatus to register discrete clicks. General relativity makes clocks and rulers dynamical fields $g_{\mu\nu}$, yet breaks down in affine-finite interior tidal singularities ($r \to 0^+$) and offers no structural reason for spin-$\frac{1}{2}$, gauge groups, three lepton families, or periodic chemistry. Simultaneously, pure mathematics treats integer carry arithmetic, analytic $L$-functions, and symplectic linear algebra as separate islands.

The algebra assigns an interval to two spinors. Interpreting that interval as elapsed physical time requires additional assumptions about clocks, observers and measurement. In particular, one local update does not specify which sites are neighbours.

### Genesis via Systems Reverse Engineering

The investigative path behind *Torus Physics* (*Lekcja modulo*) grew out of systems reverse engineering rather than postulational guessing: tracing incompatibilities between relativity and quantum theory backward toward the minimal self-contained mechanism capable of generating both. An early catalyst was the superluminal Lorentz duality analyzed by [Dragan and Ekert (2020)](https://doi.org/10.1088/1367-2630/ab76f7) and extended to $1+3$ superluminal observers by [Dragan et al. (2023)](https://doi.org/10.1088/1361-6382/acad60), where changing inertial regimes flips $(1,3)$ and $(3,1)$ signatures. Crucially, however, [Lake (2025)](https://doi.org/10.1140/epjc/s10052-024-13667-9) demonstrated that in plain $4\mathrm{D}$ kinematics, swapping time and space labels without a genuine dynamical interaction reduces to coordinate relabeling. We ask which additional dynamics could give physical meaning to the algebraic signature.

### The Two Orders: Exploratory Dead Ends vs. Bottom-Up Formal Proof

Three years of intensive investigation—roughly a thousand analytical notes and GPU simulations on `Radeon Pro 560` hardware using fused multiply-add (`fma`) arithmetic—tested what survives rigorous computation: Cayley $SU(2)$ steps kept norm drift down to $6.55 \times 10^{-8}$, passive-drain (`odplyw`) energy balance held to $2.3 \times 10^{-15}$ (double-precision floor), GPU kernels accelerated $96^3$/$128^3$ vortex collisions $40\times$, and holonomy invariants compressed state logs $24{,}291\times$. Just as importantly, that experimental phase exposed clear dead ends:

1. Pure single-component Gross–Pitaevskii buoyancy forces and $1/r^2$ vortex drag fail planetary weak-field equivalence and post-Newtonian bounds.
2. Purely scalar clock gradients $e^{-\Phi}$ alone satisfy PPN $\alpha = \beta = \gamma = 1$ yet emit spurious monopole-dipole radiation, requiring extension with the rank-2 transverse-traceless (TT) stiffness tensor.
3. Unregularized exponential clock metrics diverge tidally along radial null rays as $-M^2 E^2/r^4$ as $r \to 0^+$ ([`TidalCurvature.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/TidalCurvature.lean)).

In formal exposition, however, **the order of human inquiry is opposite to the order of proof**. Following the modern *Blueprint + Formal Proof Graph* methodology (Scholze's *Liquid Tensor Experiment*; Tao's *PFR*), we invert the narrative completely from bottom to top in Lean 4: every theorem compiles against frozen pure-Mathlib [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) with `0 sorryAx` and independent dual-kernel verification.

---

## 2. Fundamental Postulate, Return Decomposition, and the One Mirror

The following paragraph states the motivating hypothesis in the author's words. The universal claim is a research objective. Each theorem below has its own assumptions.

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

## 3. Reconstruction from the full complex wedge

In [`PrimordialOscillatorSelfSimulation.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean) and [`primordial_creation_unit.py`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/torus_engine/primordial_creation_unit.py), the discrete dynamical step takes a $4$-line rational Cayley quadrature form (`cayleyQuadratureCode`):

$$z'_1 = \frac{(1 - a^2) z_1 + 2ai\, z_2}{1 + a^2}, \qquad z'_2 = \frac{2ai\, z_1 + (1 - a^2) z_2}{1 + a^2}.$$

Each spinor defines a null four-vector. For a pair, the scalar interval is positive exactly when $\Omega(u,v)\ne 0$.

$$\tau^2=(t_u+t_v)^2-\|\mathbf{x}_u+\mathbf{x}_v\|^2=4|\Omega(u,v)|^2.$$

**Theorem E140** (`primordial_su2_code_reconstruction_iff`). A complex-linear map $L(z_1,z_2)=(az_1+cz_2,bz_1+dz_2)$ preserves the norm for all states and the full complex wedge $\Omega(Lu,Lv)=\Omega(u,v)$ for all pairs if and only if $c=-\overline b$, $d=\overline a$ and $|a|^2+|b|^2=1$. Equivalently, $L\in SU(2)$.

**Correction.** Since $\Omega(Lu,Lv)=\det(L)\Omega(u,v)$, norm preservation allows $U(2)$ and the scalar $4|\Omega|^2$ loses the determinant phase. The map $iI$ preserves both but has determinant $-1$. The full complex wedge fixes the determinant to one.

**Theorem E141** (`nested_self_simulation_and_qubit_resource_bound`). No complex-linear norm-preserving map sends the equatorial states at phases zero and a quarter turn to those at zero and a half turn, respectively. Their inner product would change. For an independently specified list of K periods, each at least two, their product M is at least two to the power K. Iterating Q through M steps multiplies its angle by M and preserves the norm, the pair interval and the stated reference-clock readout.

PCU II proves that exact preservation of the alternating form on every pair already forces complex linearity. With the norm and exact exchange symmetry one obtains Q with a free angle. A different question fixes the advance of a relative phase and preserves norms and all pairwise scalar intervals. There are then two possible actions on the Bloch readouts. The alternative F is antiunitary and conjugates the wedge, so E140 excludes it. Four successive readouts can span affine dimension three for F. This is a geometry of records with a common reference. Counting returns additionally uses a supplied memory register and increment operation.

[PCU II](https://torusphysics.com/papers/pcu-ii.html) · [Proof catalogue](https://torusphysics.com/proof-catalog.html)

---

## 4. Arithmetic, carry-free cancellation and carry barriers

The determinant is shared notation across these models. Deriving arithmetic from single-site dynamics would require a separate theorem. The supplement to Paper 2 treats 32 + 49 = 81. Both determinant images have generator 3024, yet an individual lift extends exactly when 20 divides its parameter. The comparisons with external manuscripts preserve their hypotheses.

[Paper 2 supplement](https://torusphysics.com/papers/paper2-supplement.html) · [Conditional comparisons](https://torusphysics.com/papers/comparisons.html)

- **Branch I — Carry-Free Multiplication ($\times$, Bands P1–P4, Paper 1):** Phase defect $D(n,d) = 4\sin^2(\pi n/d) = 3 - \operatorname{tr} U_d(n)$ vanishes iff $d \mid n$, driving gap coalescence $(a,b) \to a+b$, CRT rings, $\mathbb{Z}[i]$ splitting, Bishop $3\mathrm{D}$ tori, $2^{17}$ solenoids ($K \ge 13$), and Mandelbrot cardioid excess $\frac{1}{2}\sin^2(\pi\vartheta)$ selecting $\vartheta = 1/5$ ($j(1/5) = 148176/25$, `E01`–`E05`). Weyl $O(1/N)$ phase decay leads to an unconditional Lean 4 proof of the **Weil RH over $\mathbb{F}_p$** for $y^2 = x^3 - x$ ([`FrobeniusAnalityka.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusAnalityka.lean)), Fermat $n=3,4$, Rank-0 BSD ($n=1,2$), Catalan $(2,3)$, polynomial AKS, sharp $\sqrt{5}$ Hurwitz, PNT $\psi(x)/x \to 1$ (`Goal_27`), and [**Companion Paper 1 (`E67`, `SkolemSL2Z.lean`)**](paper1_unimodular_skolem_lean4.pdf): explicit cutoff $B$ and $O(B)$ single-pass scanner equivalent to $\exists n,\, u_n = 0$ for all $\mathrm{GL}(2,\mathbb{Z})$ ($b = \pm 1$) recurrences.
- **Branch II — Carry Collision ($+/\times$, Bands P4–P6 & P13, Paper 2):** Addition couples prime channels across $a+b=c$, breaking flat integer derivations relative to $K[X]$ Mason–Stothers and giving `ArithmeticWedgePostulate` $\iff$ `Conjecture_EffectiveAbc` (`E113`) plus the $\mathrm{SL}_2(\mathbb{C})$ Hadamard infimum (`Goal_26`). [**Companion Paper 2 (`E130`, `PastenLocalGlobalWedge.lean`)**](paper2_local_lifts_vs_pasten_derivatives_lean4.pdf) classifies local radical lifts $(abc/\operatorname{rad})\mathbb{Z}$ vs. global Leibniz determinants $G(a,b,c)\mathbb{Z}$, separating them on $3+13=16$ as $8\mathbb{Z} \supsetneq 16\mathbb{Z}$. On $L$-functions, `Conjecture_DirichletGRH` $\iff \forall n,\, \lambda_n(\chi) \ge 0$ (`Goal_25`). In complexity, [`PvsNPWedgeCRTBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean) (`Goal_28`, `E127`–`E131`, `E139`) contrasts sign-canceling `det` (class `P`) and $\lceil\log_2 N\rceil$ threshold bisection against signless `perm`: Pólya's $3\times 3$ $0/512$ wall, $2^k$ CRT saddles, Grenet's $7\times 7$ lift, and universal characteristic-$2$ collapse $\operatorname{perm} = \det$ (`E139`).

---

## 5. A postulated field, reference clocks and geometric readouts

### Dynamics on a one-dimensional ring

Postulate a periodic chain of N sites with spacing one. Each site x carries a complex two-component field and velocity. Each oriented link from x to x+1 is a fixed unit complex number. Indices are taken modulo N. The ring and the spatial coupling are extra assumptions. Their derivation from Q remains open.

Let $\Psi_x,\Pi_x\in\mathbb C^2$, $U_x\in U(1)$ and $\rho_x=\Psi_x^\dagger\Psi_x$. In lattice units the equation is

$$\dot\Psi_x=\Pi_x,\qquad\dot U_x=0,$$

$$\dot\Pi_x=\kappa(\overline{U_x}\Psi_{x+1}+U_{x-1}\Psi_{x-1}-2\Psi_x)-\mu^2\Psi_x-\lambda\rho_x\Psi_x.$$

The real coefficients $\kappa$, $\mu$ and $\lambda$ specify the spatial coupling, mass scale and cubic interaction, respectively. The implementation defaults to 1, 1 and 0. The number of sites, background links and initial fields and velocities are separate input data. The numerical step h enters velocity Verlet. First advance the velocity by half a step using the old force, then advance the field by a full step using that velocity. Recompute the force on the entire new field and complete the velocity step. The field is left unnormalized.

The one-dimensional equation has no Skyrme force, dynamical gauge field or U(2) link. The static scaling test and the free linear envelope calculation are separate. A reduction to coupled Manakov–Maxwell dynamics has not been established.

[Implementation at 5d4d3d1](https://github.com/fiedorowiczsz-eng/torus-physics/blob/5d4d3d1ae51e2edbcf213e6b5e2e804b8f227497/torus_engine/layer_b_relativistic.py#L10-L76) · [Field note](https://torusphysics.com/ring.html)

### Related geometric and static results

These models use additional assumptions.

- **$3+1=4$ Convex Hull, Tetrahedron Lift, and Schur `(3,1)` (`E137`):** Building on [Strassen (1988)](https://eudml.org/doc/153001), [Bryant–Tupper (2012)](https://doi.org/10.1016/j.aim.2012.08.008), and the [Nov 2026 Euclidean tensor spectrum](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026), [`FourSpaceDiversityAndReferenceClock.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean) proves that any coplanar 4th interior point adds `0` width, whereas lifting it to a regular tetrahedron ($h^2 = \frac{2}{3}a^2$) yields $(3a/\pi)\arccos(-1/3) \approx 1.825a \in (3a/2, 2a)$ and tripod $K_{1,3}$ factor $9/4$. Pairing this with [`Odzysk.sygnatura_przekatna_iff`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Odzysk.lean) proves coupling 3 spatial clocks to 1 hub flips the 4th sign negative iff $\kappa_1^2 < 3\kappa_2^2$.
- **Internal Reference Clock `S³` vs `S²` (`E138`):** Common phase rotations $v = e^{i\delta}u$ leave local `canonicalWedge` and `S²` blind even at $\delta = \pi$, while an internal reference clock reading `odplywDarkPortProb` $= \sin^2(\delta/2)$ restores chordal metric $2|\sin(\delta/2)|$. Under $\mathrm{SL}(2,\mathbb{C})$, $S^2$ identifies sky and qubit (`lorentz_SL2C`), and Wick rotations close Unruh rings (`2\pi/a`).
- **Equator $\chi = 1/8$, Gauge Links, Generations, and Atoms:** Our 5-pillar bridge proves operator Tsirelson $2\sqrt{2}$ (`Goal_08`), selects $\chi = 1/8$ (`E80`), forces $4\pi$ Hopf spinors and treats lattice links separately. The static scaling test $E_4 = E_2 + 3E_0$ (`Goal_27`) concerns stationarity at unit scale. Additional relations include $\sin^2\theta_W = 3/8 \iff N_c = 3$ & strict $N = 3$ Koide exclusivity (`E98`), and derives $n^2$ orbitals, $2n^2$ shells, Mendeleev periods `Z=1..118`, and Hückel $4m+2$ ([`AtomyMendelejew.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/AtomyMendelejew.lean)). Moreover, [`ChemistryMappingsAndFineStructure.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/ChemistryMappingsAndFineStructure.lean) (`E142`–`E146`) proves two-sided Fock $\mathbb{R}^3 \leftrightarrow S^3$ & Hopf–KS duality (`E142`), $O(4)$ Hadamard $sp^3$ bonds matching $\arccos(-1/3)$ (`E143`), $S^3$ Madelung shells up to $Z=168$ (`E144`), $\mathbb{Z}/N\mathbb{Z}$ Hückel spectra (`E145`), and Gauss AGM bounds for $\alpha_{\mathrm{geom}}^{-1}(1/5) \in (137.049, 137.051)$ with $\alpha = Z_0/(2R_K)$ (`E146`), while [`KoideFromGeometryAndBoyleTurokHiggs.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/KoideFromGeometryAndBoyleTurokHiggs.lean) (`E147`–`E149`) derives $b=\sqrt{2}a$ and $Q=2/3$ from $\mathbb{Z}_3$ equipartition on $\chi=1/8$ (`E147`), certifies $\theta_0=2/9$ & $6\pi^5$ brackets (`E148`), and proves the [Boyle–Turok (2021)](https://arxiv.org/abs/2110.06258) zero-Higgs Weyl theorem (`n_0=0`, `(0,12,36,48)`, `arXiv:2110.06258`) via composite $\Omega(u,v)$ (`E149`).

---

## 6. Clock Gravity, Unified $\kappa \leftrightarrow G$ Quantum Gravity, and Tests

Here the exponential metric is an additional model choice. Its weak-field parameters and critical impact parameter are consequences of that choice. They have not been obtained by evolving the ring. The table gives conditional comparisons. A measurement would need an independently calibrated source and a detector model.

For $d\tau^2=e^{-2\Phi}dt^2-e^{2\Phi}d\mathbf{x}^2$, the defined factor $1+z=e^{\Phi_{\mathrm{obs}}-\Phi_{\mathrm{em}}}$ composes multiplicatively (`E65`). The separate cardioid calculation (`E05`) gives $\vartheta=1/5$. It does not derive charge running or its absence. Matching the weak-field expansion gives $(\alpha_{\mathrm{PPN}},\beta_{\mathrm{PPN}},\gamma_{\mathrm{PPN}})=(1,1,1)$ in the stated convention (`E86`). The critical impact parameter $b_{\mathrm{crit}}=2eM$ exceeds Schwarzschild's $3\sqrt{3}M$ by about 4.63% (`E87`). Separately, a transverse traceless wave in three spatial dimensions has two polarization components.

In [**Companion Paper 3**](paper3_quantum_gravity_unified_action_lean4.pdf) ([`research/quantum-gravity/README.md`](https://torusphysics.com/QUANTUM_GRAVITY.md), $14$ Rust `nanoda`-checked modules across $45{,}455$ declarations), the following results assume the action and core profile of that paper.

1. **Unified Stiffness $\mathcal{K} > 0$ (`E136`, [`UnifiedActionBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/UnifiedActionBridge.lean)):** Fixes $G = c^4/(64\pi\mathcal{K})$ from static clock dilation and modal mass $\mu_{\mathrm{TT}} = c^2 V/(16\pi G)$ from TT strain, locking BMV entanglement (`E133`) and two-pulse TT vacuum weights $(0,\, 8\pi G\hbar\omega^3/(c^2 V))$ vs. classical $(4\pi\dots)$ (`E132`) with 0 free ratios.
2. **Skyrme Core Regularization (`E135`, [`CoreRegularization.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/CoreRegularization.lean)):** Substituting $s_\ell(r) = \sqrt{r^2 + \ell^2}$ ($\ell = \sqrt{E_4/E_2} > 0$) cures $-M^2 E^2/r^4$ (`E134`), extends the specified radial null curve over $(-\infty,+\infty)$ with throat curvature $E^2(M-\ell)/\ell^3$, recovers $-M^2 E^2/r^4$ as $\ell \to 0^+$, and keeps $b_{\mathrm{crit}} = 2eM$ for $0 < \ell \le 2M$.

| Observable | Reference case | Model consequence | Lean Anchor |
|---|---|---|---|
| Critical impact parameter | $b_{\mathrm{crit}} = 3\sqrt{3}M$ | $b_{\mathrm{crit}} = 2eM$ (`+4.63%`, $0<\ell\le 2M$) | `E87`, `E135` |
| Two-pulse TT noise vs. $G$ | Classical symmetric weights | $(0,\, 8\pi G\hbar\omega^3/(c^2 V))$ tied to BMV $G$ | `E132`, `E136` |
| Redshift factor | Equal potentials ($1+z=1$) | $1+z=e^{\Delta\Phi}$ | `E65` |

---

## 7. Epistemic Protocol and Explicit Open Frontiers

- **Six Architectural Safeguards ([`PROOF_PROTOCOL.md`](https://torusphysics.com/PROOF_PROTOCOL.md)):** Frozen pure-Mathlib [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) (`9` anti-tautology tests + `28` `Goal_*` targets), Safeguard A (selected public theorems), Safeguard B (`0` custom structures), Safeguard C (one-way imports; Category B fits excluded from `Spec.lean`), isolated-memory C++ `SafeVerify` + Rust `nanoda`, and Safeguard F semantic grounding.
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
