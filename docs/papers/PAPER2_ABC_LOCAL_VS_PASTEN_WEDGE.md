# Attainable Determinants of Local Lifts on `abc` Triples and Integer Leibniz Derivatives in Lean 4

- **Author:** Szymon Fiedorowicz ([torusphysics.com](https://torusphysics.com))
- **Official PDF (A4):** [`paper2_local_lifts_vs_pasten_derivatives_lean4.pdf`](paper2_local_lifts_vs_pasten_derivatives_lean4.pdf)
- **Web Journal Edition:** [Paper 2 HTML](https://torusphysics.com/papers/paper2.html) · [Foundational Paper 0 (PDF)](paper0_primordial_creation_unit.pdf)
- **LaTeX Source:** [`paper2_local_lifts_vs_pasten_derivatives_lean4.tex`](paper2_local_lifts_vs_pasten_derivatives_lean4.tex)
- **Verified Lean 4 Artifacts:** [`lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean) & [`lean4/TorusPhysics/CompactionCore.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean) (`Goal_22` & `E130`)
- **Axioms:** `{propext, Classical.choice, Quot.sound}` only (`0 sorryAx`, zero custom structures)

## Abstract

We determine the exact principal ideals of canonical antisymmetric $2 \times 2$ determinants $W = a d_b - b d_a$ attainable over a coprime triple $a + b = c$ ($a, b > 0$) under both local radical-divisibility lifts (`Goal_22`) and global integer Leibniz derivations $d : \mathbb{N} \to \mathbb{Z}$, proving all characterizations constructively in Lean 4 (`0 sorryAx`). We show that local lifts generate precisely $D\mathbb{Z}$ ($D = abc / \operatorname{rad}(abc)$), whereas global Leibniz maps coincide on $\mathbb{N}_{>0}$ with Pasten's weighted prime derivatives and generate precisely $G(a,b,c)\mathbb{Z} = \frac{\gcd(cAB,\, bAC,\, aBC)}{\gcd(A,B,C)}\mathbb{Z}$ with $A = H(a), B = H(b), C = H(c)$. On $3 + 13 = 16$, local witnesses attain $W = 8$ while every global Leibniz derivation forces $16 \mid W$ (attained at $W = 16$).

## Main Verified Results (`0 sorryAx`)

1. **Exact Local Radical Ideal (`lokalny_klin_osiagalny_ideal_iff`):**
   $$(\exists d_a, d_b, d_c \in \mathbb{Z},\ d_a + d_b = d_c \wedge g_a \mid d_a \wedge g_b \mid d_b \wedge g_c \mid d_c \wedge a d_b - b d_a = w) \iff (g_a g_b g_c) \mid w.$$
2. **Universal Leibniz Representation (`pochodnaPastena_leibniz`, `kazda_pochodna_leibniza_eq_pasten`):**
   Every integer map $d : \mathbb{N} \to \mathbb{Z}$ satisfying $d(xy) = x\,d(y) + y\,d(x)$ obeys on all $n \neq 0$:
   $$d(n) = \sum_{p \mid n} \left\lfloor \frac{n}{p} \right\rfloor v_p(n)\, d(p).$$
3. **Three-Minor Kernel Duality & Global Ideal (`obraz_jadra_przez_minory`, `globalny_klin_leibniza_ideal_iff`):**
   With $H(n) = \gcd_{p \mid n}\bigl(\lfloor n/p \rfloor v_p(n)\bigr)$, $A = H(a)$, $B = H(b)$, $C = H(c)$, and
   $$G(a, b, c) = \frac{\gcd(c A B,\ b A C,\ a B C)}{\gcd(A, B, C)},$$
   determinants $a d(b) - b d(a)$ from global Leibniz maps obeying $d(a) + d(b) = d(c)$ form precisely $G(a, b, c)\mathbb{Z}$.
4. **Strict Separation `8` vs `16` on `3 + 13 = 16` (`lokalny_vs_globalny_klin_separacja_3_13_16`):**
   - Local `Goal_22` lift $(1, 7, 8)$ attains $W = 8$.
   - Global Leibniz forces $16 \mid W$, and weights $t_2 = 0, t_3 = -1, t_{13} = 1$ attain $(d(3), d(13), d(16)) = (-1, 1, 0)$ with $W = 16$.

## Open Research Direction

Theorem `globalny_klin_leibniza_ideal_iff` classifies attainable determinants under unconstrained integer prime weights $t_p \in \mathbb{Z}$. Connecting this structural lattice gap directly to effective $abc$ inequalities ([Pasten 2022](https://doi.org/10.4153/S0008439521000990)) reduces to bounding the minimal weight norm $\max_{p \mid abc} |t_p|$ required to realize a nonzero element of $G(a,b,c)\mathbb{Z}$ across infinite families of high-power $abc$ triples.

## References

1. H. Pasten, *Arithmetic derivatives through geometry of numbers*, Canad. Math. Bull. **65** (2022), 906–923 — [doi:10.4153/S0008439521000990](https://doi.org/10.4153/S0008439521000990) ([arXiv:2106.16165](https://arxiv.org/abs/2106.16165)).
2. S. Fiedorowicz, *Torus Physics (Lekcja modulo) — Lean 4 Formalization*, [`PastenLocalGlobalWedge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean), [https://torusphysics.com](https://torusphysics.com).

## Reproduction

```bash
cd lean4
lake -q --log-level=error build TorusPhysics.Branch2_CarryCollision.PastenLocalGlobalWedge TorusPhysics.Main safeverify
lake env .lake/build/bin/safeverify
```
