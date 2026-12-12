# The Primordial Creation Unit II

*Internal time, minimal memory and the geometry of four readings*

A research note for Szymon Fiedorowicz's Torus Physics programme<br>
12 December 2026 · v2.6.0<br>
Unrefereed research preprint. Prepared with AI assistance. No priority or external endorsement is claimed.

[PDF](./pcu-ii.pdf) · [LaTeX](./pcu-ii.tex) · [Web edition](https://torusphysics.com/papers/pcu-ii.html) · [Po polsku](https://torusphysics.com/papers/pcu-ii-pl.html) · [Paper 0](./PAPER0_PRIMORDIAL_CREATION_UNIT.md) · [Proof catalogue](https://torusphysics.com/proof-catalog.html)

## Abstract

What can two complex amplitudes record about their own evolution? We use the relative phase of two modes as a clock dial. Preserving the squared norm and every pair interval while prescribing the dial advance leaves exactly two actions on Bloch vectors. The quadrature step of [Paper 0](./PAPER0_PRIMORDIAL_CREATION_UNIT.md) fixes one coordinate, so every trajectory is planar. An alternative antiunitary step reverses that coordinate. Four consecutive readings then span three affine dimensions on an open set. At a quarter turn and a particular initial latitude they form a regular tetrahedron.

Let the nonzero dial make one turn in $q$ steps at $\omega=\pi/q$. The chosen antiunitary representative restores the entire spinor after two turns. For odd $q$ and $X_0>0$, the sign of the first Bloch coordinate $X$ records the parity of the turn count. Distinguishing the first $K$ return samples requires exactly $\lceil K/2\rceil$ additional register states, even if the decoder sees the spinor. With three steps per turn, the incoming state can trigger a reversible carry into a supplied register.

### From the postulate to a test

[Paper 0, §2](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper0_primordial_creation_unit_foundational_theory.tex#L151-L167) proposes that a single reversible rule generates both a time reference and spatial relations. Its decomposition $x=nT+r$ separates a return count from a remainder. A phase can supply the remainder. Where is the integer $n$ stored? And how many independent directions can one trajectory reveal when records are compared in the same frame? Both questions have finite tests.

> **Scope.** The dimension here belongs to a set of observation records. Identifying a physical space, a proper time or a realizable quantum evolution requires further evidence. The alternative step changes the assumptions of Paper 0.

## Contents

1. [What does the original rule fix?](#1-what-does-the-original-rule-fix)
2. [Two actions on observable states](#2-two-actions-on-observable-states)
3. [When do four readings span space?](#3-when-do-four-readings-span-space)
4. [What survives a return of the dial?](#4-what-survives-a-return-of-the-dial)
5. [From a phase to a reversible count](#5-from-a-phase-to-a-reversible-count)
6. [What would distinguish the two rules?](#6-what-would-distinguish-the-two-rules)
7. [Formal scope and reproducibility](#7-formal-scope-and-reproducibility)

## 1. What does the original rule fix?

For $u=(z_1,z_2)$ and $v$ in $\mathbb C^2$, write $N$ for the squared norm, $\Omega$ for the complex alternating form and $I$ for the pair interval of [Paper 0, §3](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper0_primordial_creation_unit_foundational_theory.tex#L237-L249).

$$
N(u)=|z_1|^2+|z_2|^2,\quad \Omega(u,v)=z_1v_2-z_2v_1,\quad I(u,v)=4|\Omega(u,v)|^2.
$$

The [spinor identity](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L244-L266) evaluates the Minkowski square of the **sum** of two assigned null four-vectors. It is positive exactly when $\Omega(u,v)\ne0$. Taking this number as elapsed proper time between events would require a separate construction.

> **The E140 correction.** In [edition 88cea458](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper0_primordial_creation_unit_foundational_theory.tex#L250-L262), the prose required $N$ and $I$. For a complex-linear $L$, norm preservation gives $L\in\mathrm U(2)$ by polarization. Every such $L$ preserves $I$ since $\Omega(Lu,Lv)=\det(L)\Omega(u,v)$. For instance, $iI_2$ has determinant $-1$. [E140 in Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L294-L301) uses the full complex $\Omega$. The [revised Paper 0](https://torusphysics.com/paper.html#e140) corrects the prose. The theorem in Lean is unchanged.

> **Proposition 1. Reconstruction without assumed linearity.** If $G$ preserves $\Omega$ on all pairs, then $G$ is complex-linear with determinant one. If it also preserves $N$, then $G\in\mathrm{SU}(2)$. Conversely every such matrix preserves both quantities.

**Proof.** Put $p=G(e_1)$ and $q=G(e_2)$ for the standard basis. Since $\Omega(p,q)=1$, they form a basis. The coordinates of $G(u)$ in it are $\Omega(G(u),q)=z_1$ and $\Omega(p,G(u))=z_2$. Thus $G(u)=z_1p+z_2q$. Norm preservation gives unitarity. The converse follows from the determinant identity. $\square$

Now impose exact commutation with $S(z_1,z_2)=(z_2,z_1)$. In the special unitary matrix with columns $(a,b)$ and $(-\bar b,\bar a)$ this makes $a$ real and $b$ imaginary. The resulting family and its finite [Cayley parametrization](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L43-L58) are

$$
Q_\omega=\begin{pmatrix}\cos\omega&i\sin\omega\\ i\sin\omega&\cos\omega\end{pmatrix},\qquad \omega=2\arctan t,\quad t\in\mathbb R.
$$

The field, two channels and swap are inputs. The angle remains free. The finite chart omits $-I_2$. It has $\cos\omega=(1-t^2)/(1+t^2)$ and $\sin\omega=2t/(1+t^2)$.

**Lean 4 · SeedAudit** [`paper_counterexample`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.paper_counterexample) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L18)) · [`wedge_forces_linear`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.wedge_forces_linear) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L181)) · [`exchange_selects_quadrature`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.exchange_selects_quadrature) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L45)) · [`reconstruction_without_linearity`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.reconstruction_without_linearity) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L199)) · [`cayley_angle`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.cayley_angle) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L168))

### A dial within one state

$$
X=2\operatorname{Re}(z_1\bar z_2),\qquad C=(z_1+z_2)\overline{(z_1-z_2)}.
$$

The two modes $z_1\pm z_2$ acquire factors $e^{\pm i\omega}$. Hence $Q_\omega$ fixes $X$ and multiplies $C$ by $e^{2i\omega}$. A common phase shift leaves both readings unchanged. If $C=0$ the phase is undefined. For $\omega\in\pi\mathbb Z$ the dial is stationary. [E138](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L423-L446) compares a state with a phase-shifted reference. Advancing both signals by the same $Q_\omega$ keeps the dark-port contrast $\|u-v\|^2/4$ constant by unitarity. Here a single state supplies both modes.

**Lean 4 · SeedAudit** [`fixed_axis`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.fixed_axis) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L95)) · [`orbit_in_plane`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.orbit_in_plane) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L102)) · [`common_clock_constant`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.common_clock_constant) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L111)) · [`clock_common_phase`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.clock_common_phase) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L127)) · [`clock_advance`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.clock_advance) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L141))

## 2. Two actions on observable states

We now replace exact preservation of $\Omega$ by preservation of its magnitude, drop exact commutation with the swap, and prescribe the advance of $C$. For the [Bloch convention](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L301-L326) $B=(X,Y,Z)$, we have $Y=2\operatorname{Im}(\bar z_1z_2)$ and $Z=|z_1|^2-|z_2|^2$. Expanding gives

$$
C=Z+iY,\qquad X^2+|C|^2=N^2,
$$

$$
I(u,v)+(N(u)-N(v))^2=(X(u)-X(v))^2+|C(u)-C(v)|^2.
$$

At equal norm, $I$ is the squared Euclidean distance between readings.

> **Theorem 2. A single global sign.** Let $G$ be any map on $\mathbb C^2$ preserving $N$ for every state and $I$ for every pair. Fix $\omega\in\mathbb R$ and suppose $C(Gu)=e^{2i\omega}C(u)$ for all $u$. Then one sign $\varepsilon\in\{+1,-1\}$ works for every input, so $X(Gu)=\varepsilon X(u)$.

**Proof.** The radial identity gives $X(Gu)^2=X(u)^2$. The distance identity preserves squared differences of $X$. Subtraction yields $X(Gu)X(Gv)=X(u)X(v)$. Set $v=(1,1)$, with $X(v)=2$, to fix the sign globally. $\square$

This classifies readings. An input-dependent common phase can still change the spinor representative. Both signs occur.

**Lean 4 · Generation** [`clock_coordinates`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.clock_coordinates) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L131)) · [`metric_identity`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.metric_identity) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L141)) · [`radius`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.radius) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L200)) · [`two_branches`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.two_branches) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L211))

### A fixed representative for the second sign

Use $Q_\omega$ for the positive sign. For the negative sign set

$$
J(z_1,z_2)=(i\bar z_1,-i\bar z_2),\qquad F_\omega=Q_\omega J.
$$

Direct substitution gives $J^2=I_2$, $JQ_\omega=Q_\omega J$, $C(Ju)=C(u)$ and $X(Ju)=-X(u)$. Consequently $F_\omega$ is antiunitary, preserves $N$ and $I$, and satisfies

$$
F_\omega^{-1}=F_{-\omega},\quad F_\omega^2=Q_{2\omega},\quad \Omega(F_\omega u,F_\omega v)=\overline{\Omega(u,v)}.
$$

Also $F_\omega S=-SF_\omega$. The minus sign disappears on rays. Exact exchange and the full wedge condition each exclude this choice. It adds conjugation without an external switch or an additional continuous parameter.

**Lean 4 · Generation** [`J_twice`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.J_twice) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L20)) · [`J_commutes`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.J_commutes) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L26)) · [`J_clock`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.J_clock) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L70)) · [`F_inverse`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_inverse) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L31)) · [`F_twice`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_twice) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L36)) · [`F_swap`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_swap) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L42)) · [`F_norm`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_norm) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L45)) · [`F_wedge`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_wedge) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L50)) · [`F_interval`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_interval) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L57)) · [`F_axis`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_axis) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L63)) · [`F_clock`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_clock) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L75))

### Comparing successive records

For $G$ as in Theorem 2, $I(u,Gu)=|C(Gu)-C(u)|^2+(1-\varepsilon)^2X(u)^2$. For $Q=Q_\omega$ the interval is just the squared dial chord. With $F=F_\omega$, the identity $\Omega(u,Qu)=i\sin\omega\,(z_1^2-z_2^2)$ gives

$$
I(u,Qu)=4\sin^2\omega\,|z_1^2-z_2^2|^2,\qquad I(u,Fu)=I(u,Qu)+4X(u)^2.
$$

As $F^n=J^nQ^n$, reflecting odd records would flatten the orbit but generally alter cross-time distances. We need one calibrated frame and access to earlier records.

**Lean 4 · SeedAudit** [`successor_wedge`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.successor_wedge) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L81)) · [`successor_interval`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.successor_interval) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L87)) · [`clock_chord_interval`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.SeedAudit.clock_chord_interval) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean#L147))

**Lean 4 · Generation** [`F_successor_interval`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_successor_interval) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L150))

## 3. When do four readings span space?

Put $p_j=B(G^ju)$ and take the differences from $p_0$ as columns. Define

$$
V=\det[p_1-p_0,\ p_2-p_0,\ p_3-p_0].
$$

The tetrahedral volume is $|V|/6$. Nonzero $V$ means affine dimension three. Every $Q$ trajectory has constant $X$, even with a different angle at each step. Thus $V=0$.

> **Theorem 3. Rank criterion.** For $G=F_\omega$, write $s=\sin(2\omega)$, $c=\cos(2\omega)$ and $p_0=(x,y,z)$. Then $V=8s^3x(y^2+z^2)$. Full rank holds exactly when $s$, $X(u)$ and $C(u)$ are all nonzero. No normalization is required.

**Proof.** The induced motion is $(x,y,z)\mapsto(-x,cy+sz,cz-sy)$. Substituting three iterates into the determinant gives $2sx(y^2+z^2)((c^2+s^2+1)^2-4c^2)$. Use $c^2+s^2=1$ and $y^2+z^2=|C|^2$. $\square$

The three strict conditions persist on an open set by continuity.

**Lean 4 · Generation** [`original_zero`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.original_zero) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L188)) · [`F_move`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.F_move) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L175)) · [`signed_volume`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.signed_volume) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L165)) · [`rank_formula`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.rank_formula) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L192)) · [`rank_criterion`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.rank_criterion) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L280))

### The sharp bound and the regular tetrahedron

For $N=1$ let $t=x^2\in[0,1]$. Then $V^2=64s^6t(1-t)^2$. The factorization

$$
4-27t(1-t)^2=(3t-1)^2(4-3t)
$$

gives $27V^2\le256$, with equality exactly at $t=1/3$ and $|s|=1$. At $\omega=\pi/4$, opposite indices have scalar product $2x^2-1$ and adjacent indices have scalar product $-x^2$ for the $F$ orbit. At this latitude both equal $-1/3$, giving six squared distances $8/3$. An explicit choice is

$$
u_0=(\cos\theta,\sin\theta),\qquad \theta=\tfrac12\arcsin(1/\sqrt3).
$$

![Q keeps records 0 to 3 in one plane. F puts 0 and 2 above 1 and 3. All six edges in the second configuration have the same length before projection.](./pcu-geometry.svg)

**Figure 1.** The same $u_0$ and quarter turn give a square under $Q$ and a regular tetrahedron under $F$. Solid segments join consecutive records. Dashes complete the six pairs. These are orthographic projections. Maximizing volume fixes the initial latitude up to sign.

**Lean 4 · Generation** [`volume_bound`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.volume_bound) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L289)) · [`tetrahedron`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.tetrahedron) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L370)) · [`volume_attained`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.volume_attained) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L383)) · [`witness`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.witness) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L412))

## 4. What survives a return of the dial?

Fix an integer $q\ge1$ and $\omega=\pi/q$. Let $u_n=F_\omega^nu_0$ and use subscripts for its readings. The dial multiplier $e^{2\pi i/q}$ has order $q$. For $C_0\ne0$, sample each completed turn at $n=qk$, including $k=0$. At $q=1$ the dial appears stationary. Calling each step a turn uses the specified angular convention.

$$
X_{qk}=(-1)^{qk}X_0,\qquad C_{qk}=C_0,\qquad F_\omega^{2q}=Q_{2\omega}^q=Q_{2\pi}=I_2.
$$

For odd $q$ and $X_0>0$, the sign gives the parity of $k$. A known negative initial sign reverses the convention. At $X_0=0$ this test fails. For even $q$ the readings already repeat at $q$, while $F_\omega^q=Q_\pi=-I_2$. In every case the chosen representative returns exactly at $2q$. Some special inputs may have a shorter period.

![Seven dials numbered 0 through 6. The hands point up, down-right, down-left and repeat. The signs beneath steps 0, 3 and 6 are positive, negative and positive.](./pcu-dial.svg)

**Figure 2.** Three steps per turn, starting with $C_0$ real and positive and $X_0>0$. The hand gives the phase of $C$, with positive $Z$ upward and positive $Y$ to the right. At steps 0 and 3 the hands agree and the signs differ. At steps 0 and 6 even the spinors agree.

**Lean 4 · Generation** [`orbit_readout`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.orbit_readout) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L79)) · [`signed_returns`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.signed_returns) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L89)) · [`dial_return`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.dial_return) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L304)) · [`full_return`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.full_return) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L116)) · [`no_counter_at_return`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.no_counter_at_return) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L98)) · [`no_full_counter`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.no_full_counter) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L107)) · [`no_counter_even_on_spinors`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.no_counter_even_on_spinors) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L125))

> **Theorem 4. Sharp storage for odd returns.** Let a decoder see the full spinor and a supplementary register in a finite set $A$. Exact recovery of $k=0,\ldots,K-1$ requires $|A|\ge\lceil K/2\rceil$. For odd $q$ and $X_0>0$ this many states suffice.

**Proof.** At all even returns the spinor is $u_0$. An exact decoder therefore needs distinct register values on these $\lceil K/2\rceil$ samples, for any $q$. Conversely assign $j=\lfloor k/2\rfloor$. For odd $q$ the decoder returns $2j+[X_{qk}<0]$, where brackets denote an indicator. This equals $k$, and the assigned slots lie in the stated range. $\square$

For $K=0$ the slot assertion is vacuous. For $K\ge1$ the register can be cyclic. No function of the recurring spinor alone can distinguish every return, even with unlimited precision. The bound concerns this $F_\omega$ and this sampling rule. Theorem 2 alone fixes no common phase history.

**Lean 4 · Generation** [`memory_bound`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.memory_bound) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L261)) · [`decode_turn`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.decode_turn) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L248)) · [`sharp_storage`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.sharp_storage) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L318))

> **Smallest joint example.** For $q=1,2$ the determinant vanishes. At $q=3$, the state of §3 gives $V^2=4$ and a parity bit. At $q=4$ it maximizes volume but the sign repeats at a complete return. Minimality is within this one-turn family.

**Lean 4 · Generation** [`three_steps`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.three_steps) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L392))

## 5. From a phase to a reversible count

Assigning a register slot to each sample proves a capacity bound. To implement the assignment we must update the register without being told the value of $k$. First consider the return section for odd $q$, $q\omega=\pi$ and $X_0>0$.

> **Proposition 5. Reversible carry.** Let $b=[X<0]$ be the observed bit and $j\in\mathbb Z$ a supplied high digit. A reversible update on $\{0,1\}\times\mathbb Z$ advances $L(b,j)=2j+b$ by one.

$$
T(b,j)=(1-b,j+b),\qquad T^{-1}(b,j)=(1-b,j-(1-b)).
$$

**Proof.** Substitution gives both inverse laws and $L(T(b,j))=L(b,j)+1$. The parity of $L$ determines $b$, hence $L$ is injective. By Theorem 4 the sampled pair and the $k$th iterate from $(0,0)$ both have value $k$, so they coincide. $\square$

$$
([X_{qk}<0],\lfloor k/2\rfloor)=T^k(0,0).
$$

For a finite horizon $K\ge1$, reduce $j$ modulo $\lceil K/2\rceil$ in both directions. The integer formula agrees with the cyclic one up to the last required sample.

**Lean 4 · Generation** [`reversible_carry`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.reversible_carry) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L333)) · [`sample_eq`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.sample_eq) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L343)) · [`value_injective`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.value_injective) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L349)) · [`samples_iterate`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.samples_iterate) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L353))

### A trigger on each elementary step

With $\omega=\pi/3$, assume $X_0>0$, $Y_0=0$ and $Z_0>0$. Use the current state to trigger a write to an integer register. Define

$$
A(u,j)=(F_{\pi/3}u,\ j+[X(u)<0\ \land\ Z(u)>0]).
$$

The three incoming values of $Z$ in a turn are $Z_0,-Z_0/2,-Z_0/2$. Only the first can trigger a carry, precisely when $X<0$. The dial then returns, and the sign flips. Induction with Proposition 5 gives

$$
A^{3k}(u_0,0)=(F_{\pi/3}^{3k}u_0,\lfloor k/2\rfloor).
$$

Undo the spinor step first and subtract the indicator evaluated there to reverse the update. No step number enters $A$. For the same exact step angle the sign pattern also persists when $|\arg C_0|<\pi/6$, since the cosines at the next two phases remain negative. This phase margin is an analytical extension.

**Lean 4 · Generation** [`tick_inverse`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.tick_inverse) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L441)) · [`section_signs`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.section_signs) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L448)) · [`tick_three`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.tick_three) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L463)) · [`autonomous_counter`](https://torusphysics.com/proof-catalog.html#TorusPhysics.PCU.Generation.autonomous_counter) ([Lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean#L473))

> **Resources.** The sign provides the low bit. The writable register and unit increment are supplied. An unbounded count needs unbounded capacity. For instance, ten samples indexed from zero need five register states because returns $0,2,4,6,8$ share one spinor.

### Outside exact resonance

If $\omega/\pi$ is irrational and $C_0\ne0$, equal readings at distinct steps would give $e^{2i(n-m)\omega}=1$, a contradiction. An inverse on that orbit can label steps given the initial phase and unlimited precision. A continuous real readout on the compact normalized state sphere is bounded. Such a readout cannot count indefinitely.

## 6. What would distinguish the two rules?

### Six distances and a common frame

For four normalized records set $D_{ij}=I(u_i,u_j)$. The Gram matrix of the three differences from the initial record has entries

$$
H_{ij}=\tfrac12(D_{0i}+D_{0j}-D_{ij}),\qquad i,j\in\{1,2,3\}.
$$

Indeed $H=M^{\mathrm{T}}M$ for the column matrix $M$ in §3, by polarization. Hence $\det H=V^2$. A positive determinant excludes every planar realization of the six distances. For the regular tetrahedron the diagonal is $8/3$, the off-diagonal entries are $4/3$, and $\det H=256/27$. These data determine the squared determinant but lose its sign.

The Bloch representation already bounds the Euclidean embedding dimension by three. Saturating it concerns four records on a sphere. It does not derive a spatial manifold, locality, signal propagation or a conversion from ticks to proper time. Preserving intervals under a simultaneous update of both inputs supplies no apparatus for comparing different instants.

### Why orientation matters

Unitary and antiunitary symmetries are familiar from [Wigner's theorem](https://doi.org/10.1063/1.1704188). With a prescribed dial action the elementary argument in §2 selects two particular actions on rays. No continuous path of norm- and interval-preserving actions starting at the identity reaches $F$. On the unit Bloch sphere a distance isometry preserves scalar products. The images of an orthonormal basis thus determine its orthogonal extension to all of $\mathbb R^3$. Along a continuous path the determinant stays $+1$, whereas the action of $F$ has determinant $-1$.

There is also a [complete positivity](https://doi.org/10.1016/0024-3795(75)90075-0) obstruction. On pure density matrices $F$ acts as $\rho\mapsto U\rho^{\mathrm{T}}U^\dagger$, with $U=Q_\omega\operatorname{diag}(i,-i)$. Pure projectors span the Hermitian matrices, fixing any linear channel extension. Partial transposition of the projector on $(|00\rangle+|11\rangle)/\sqrt2$ gives half the swap, with eigenvalue $-1/2$ on the antisymmetric state. Unitary conjugation leaves that eigenvalue unchanged. This excludes a deterministic gate on an arbitrary unknown qubit. Classical complex amplitudes obey different constraints.

> **A discriminating test.** Fix the initial state, dial advance and calibration independently. For $X_0\ne0$, measure the sign at each step and compare consecutive intervals. The predicted difference is $4X_0^2$. Reconstruct $H$ from four records in the full-rank regime. Sampling every second step loses the distinction because $F_\omega^2=Q_{2\omega}$. Programming a device to implement $F$ tests that implementation. The primordial hypothesis needs an independently identified physical system.

### A control and an open question

Rank alone cannot identify $F$. Take the Cayley parameter $1/2$, so $r=3/5$, $s=4/5$. From $(1,0)$, alternate $Q$ with $R=\operatorname{diag}(r+is,r-is)$. [Direct substitution](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/research/pcu-ii/two_axis_control.py) for the sequence $Q,R,Q$ gives $V=-6193152/9765625$. This control supplies a second axis and a switching bit. Can a single physical mechanism preserve the frame and distinguish histories at steps 0 and 6 of the three-step model? Any such record must reside beyond the recurring spinor.

## 7. Formal scope and reproducibility

### Reading the Lean results

Each Lean link opens a named result in the [proof catalogue](https://torusphysics.com/proof-catalog.html). The two modules contain 57 theorem declarations. In this edition, queries for all 57 in Lean 4.37.0-rc1 returned only the standard axioms propext, Classical.choice and Quot.sound.

**Reconstruction and the internal dial**<br>
[PrimordialReconstruction.lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialReconstruction.lean) · 13 theorems · TorusPhysics.PCU.SeedAudit<br>
The scalar counterexample, forced linearity, exact exchange, the Cayley chart, the constant axis, the dark port and the dial chord.

**Observable dynamics and storage**<br>
[PrimordialGeneration.lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialGeneration.lean) · 44 theorems · TorusPhysics.PCU.Generation<br>
The two actions, the fixed representative, the determinant and bound, the tetrahedron, returns, finite storage, reversible carry and the three-step trigger.

The exchange proof invokes [E140](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L294-L301). The return proofs use the iteration identity of [E141](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L413-L433). The earlier tetrahedron in E137 and the reference comparison in [E138](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L423-L446) provide context. Neither supplies the alternative update. The new results use the earlier Bloch map and interval conventions.

> **Analytical scope.** The unitary-group observation for the weaker hypotheses, openness, the full equality characterization, minimal turn size, cyclic reduction, phase margin, irrational case, Gram test, two-axis control, orientation and channel arguments are given here in prose. Lean proves the volume bound and exhibits equality separately. The finite-slot theorem gives a decoder. The autonomous update uses an integer register.

### Reproducing the declarations

Use the [pinned toolchain](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/lean-toolchain) and project dependencies. Run these commands at the repository root.

```bash
cd lean4
lake build TorusPhysics.Branch3_EmergentPhysics.PrimordialGeneration
lake env lean --stdin <<'LEAN'
import TorusPhysics.Branch3_EmergentPhysics.PrimordialGeneration
#print axioms TorusPhysics.PCU.SeedAudit.reconstruction_without_linearity
#print axioms TorusPhysics.PCU.Generation.full_return
LEAN
```

The second module imports the first. The two Lean queries inspect the axioms of representative results. The [verification protocol](https://torusphysics.com/PROOF_PROTOCOL.md) covers wider checks. [Spinor examples](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/research/pcu-ii/check_examples.py) use floating point for trajectories and exact fractions for a determinant sweep. A [two-axis control](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/research/pcu-ii/two_axis_control.py) uses rational arithmetic. These are mathematical checks. A physical hypothesis needs data.

### Sources

1. S. Fiedorowicz. [The Primordial Creation Unit](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper0_primordial_creation_unit_foundational_theory.tex), Paper 0, Torus Physics, December 2026, §§2 and 3. Historical edition [88cea458](https://github.com/fiedorowiczsz-eng/torus-physics/tree/88cea4584567f2ce8b659b8b6ecd62e1978878d8) and [revised Paper 0](./PAPER0_PRIMORDIAL_CREATION_UNIT.md).

2. S. Fiedorowicz. Torus Physics formalization at [88cea458](https://github.com/fiedorowiczsz-eng/torus-physics/tree/88cea4584567f2ce8b659b8b6ecd62e1978878d8). [PrimordialOscillatorSelfSimulation.lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean), lines [43-58](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L43-L58), [244-301](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L244-L301), [413-433](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L413-L433). [FourSpaceDiversityAndReferenceClock.lean](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean), lines [301-326](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L301-L326), [423-446](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L423-L446).

3. V. Bargmann. [Note on Wigner's Theorem on Symmetry Operations](https://doi.org/10.1063/1.1704188). Journal of Mathematical Physics 5 (7), 862-868 (1964). [DOI 10.1063/1.1704188](https://doi.org/10.1063/1.1704188).

4. M.-D. Choi. [Completely positive linear maps on complex matrices](https://doi.org/10.1016/0024-3795(75)90075-0). Linear Algebra and its Applications 10 (3), 285-290 (1975). [DOI 10.1016/0024-3795(75)90075-0](https://doi.org/10.1016/0024-3795(75)90075-0).
