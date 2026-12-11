# A Verified Cutoff and Single-Pass Zero Test for Second-Order Unimodular Integer Recurrences in Lean 4

- **Author:** Szymon Fiedorowicz ([torusphysics.com](https://torusphysics.com))
- **Official PDF (A4):** [`paper1_unimodular_skolem_lean4.pdf`](paper1_unimodular_skolem_lean4.pdf)
- **Web Journal Edition:** [Paper 1 HTML](https://torusphysics.com/papers/paper1.html) · [Foundational Paper 0 (PDF)](paper0_primordial_creation_unit.pdf)
- **LaTeX Source:** [`paper1_unimodular_skolem_lean4.tex`](paper1_unimodular_skolem_lean4.tex)
- **Verified Lean 4 Artifact:** [`lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean) (`Goal_01` in [`lean4/TorusPhysics/Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean))
- **Axioms:** `{propext, Classical.choice, Quot.sound}` only (`0 sorryAx`, verified by C++ `SafeVerify` & Rust `nanoda`)

## Abstract

We formalize in Lean 4 (`v4.37.0-rc1` + `Mathlib`) an explicit constructive zero-index cutoff and a single-pass Boolean decision procedure for the Skolem problem on all second-order unimodular integer recurrences $u_{n+2} = a u_{n+1} + b u_n$ with $a \in \mathbb{Z}$ and $b \in \{1, -1\}$ ($\det \in \{\pm 1\}$ in $\mathrm{GL}(2,\mathbb{Z})$). Unlike $p$-adic Skolem–Mahler–Lech arguments, the proof is completely elementary over $\mathbb{R}$ and $\mathbb{Z}$, separating hyperbolic ($\Delta > 0$), parabolic ($\Delta = 0$), and elliptic ($\Delta < 0$, periods $P \in \{3,4,6\}$) regimes. Incorporating a post-audit optimization, we replace quadratic prefix re-evaluation with an $O(B)$ single-pass state scanner (`czyZeroSkolemJednoPrzejscie`), prove exact Boolean equivalence with `czyZeroSkolemSL2Z`, prove sound/complete correspondence with $\exists n \in \mathbb{N},\ u_n = 0$, and bound coordinate magnitude growth along the scan by $(1 + |a| + |b|)^n \max(|u_0|, |u_1|)$.

## Main Verified Results (`0 sorryAx`)

1. **Explicit Cutoff `granicaSkolem2`:**
   $$B(a,b,u_0,u_1) = 6 + |a|\,|u_0| + |b| \bigl(|u_1| + (|a|+|b|)|u_0|\bigr)^2.$$
   - Hyperbolic + parabolic regimes ($\Delta = a^2 + 4b \ge 0$, arbitrary $b \in \mathbb{Z}$): `skolem_rzad2_hiperboliczny_jawna_granica`.
   - Full unimodular `GL(2,ℤ)` (`b = 1 ∨ b = -1`, including elliptic $a \in \{-1,0,1\}, b=-1$ with $P \in \{3,4,6\}$): `skolem_sl2z_bezwarunkowy`.
2. **Single-Pass Decision Procedure & State Growth Bound:**
   - `zeroPrzedKrokami` & `zeroPrzedKrokami_iff`: tail-recursive pair scanner with early halt on `z.1 = 0`.
   - `czyZeroSkolemJednoPrzejscie_eq_SL2Z`: pointwise equality `czyZeroSkolemJednoPrzejscie a b u0 u1 = czyZeroSkolemSL2Z a b u0 u1`.
   - `czyZeroSkolemJednoPrzejscie_iff`: $\texttt{czyZeroSkolemJednoPrzejscie}\ a\ b\ (u\ 0)\ (u\ 1) = \texttt{true} \iff \exists n,\ u_n = 0$.
   - `skolem_wzrost_stanu_jednego_przebiegu`: $\max(|z_1|, |z_2|) \le (1 + |a| + |b|)^n \max(|u_0|, |u_1|)$.

## Cutoff Sharpness & Bit-Cost Comparison

- Our cutoff $B$ is quadratic in $|u_0|, |u_1|$ rather than logarithmic in input bit-length $L$. For the constant sequence $a = 0, b = 1, u_0 = u_1 = t > 0$, $B = 6 + 4 t^2$ despite immediate non-vanishing.
- Thus our contribution lies in a self-contained elementary cutoff, full formal equivalence with the existential quantifier over $\mathbb{N}$, and $O(B)$ single-pass state scanning; incorporating logarithmic bounds from Min Sha (2019) and Kenison et al. (MFCS 2022) plus $p$-adic valuation lifting for general $|b| \ge 2$ non-cyclotomic recurrences are clear next steps.

## Reproduction

```bash
cd lean4
lake -q --log-level=error build TorusPhysics.Branch1_CarryFree.SkolemSL2Z TorusPhysics.Main safeverify
lake env .lake/build/bin/safeverify
```
