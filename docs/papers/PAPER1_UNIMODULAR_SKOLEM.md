# A Verified Cutoff and Single-Pass Zero Test for Second-Order Unimodular Integer Recurrences in Lean 4

- **Author** Szymon Fiedorowicz ([torusphysics.com](https://torusphysics.com))
- **Preprint** December 2026. Revised 12 December 2026 for release 2.6.0. [Original preprint](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/PAPER1_UNIMODULAR_SKOLEM.md) · [Original LaTeX](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper1_unimodular_skolem_lean4.tex)
- **Editions** [Official PDF (A4)](paper1_unimodular_skolem_lean4.pdf) · [Paper 1 HTML](https://torusphysics.com/papers/paper1.html) · [LaTeX source](paper1_unimodular_skolem_lean4.tex) · [Foundational Paper 0 (PDF)](paper0_primordial_creation_unit.pdf)
- **Lean 4** [`SkolemSL2Z.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean) · [`Spec.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Spec.lean) · [`Main.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Main.lean) · [Step and iteration lemma](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean)

## Abstract

We formalize an elementary zero test in Lean 4 for integer recurrences $u_{n+2}=a u_{n+1}+b u_n$ with $b=\pm1$. An explicit cutoff reduces the existence of a zero to a finite search. For real characteristic roots the cutoff proof works for arbitrary integer coefficients. In the remaining unimodular cases, periodicity gives a witness among the first six terms whenever a zero exists. We prove that a single-pass Boolean scanner agrees with a reference search, characterize its answer by unbounded zero existence and bound the magnitudes of its intermediate coordinates. We compare its search length with the more general four-term test in Alin Galatan's ArithmeticJets. Neither search is uniformly shorter, and both can inspect exponentially many states in the binary input length.

## Cutoff and verified results

For $a,b,u_0,u_1\in\mathbb Z$, `granicaSkolem2` defines

$$B(a,b,u_0,u_1)=6+|a|\,|u_0|+|b|\bigl(|u_1|+(|a|+|b|)|u_0|\bigr)^2.$$

For $b=1$ or $b=-1$ and every integer sequence satisfying the recurrence, `skolem_sl2z_bezwarunkowy` proves

$$(\exists n\in\mathbb N,\ u_n=0)\iff(\exists n\le B(a,b,u_0,u_1),\ u_n=0).$$

This is the statement of `Goal_01_UnconditionalSkolemSL2Z`, proved in `Main` by `main_goal_01_skolem_sl2z`. It bounds a witness if one exists. A periodic sequence can have zeros arbitrarily far beyond the cutoff.

- **Real roots.** When $\Delta=a^2+4b\ge0$, `skolem_rzad2_hiperboliczny_jawna_granica` gives the same equivalence for arbitrary integer $a,b$. The proof treats zero coefficients separately. For $\Delta>0$ and $ab\ne0$, the nonvanishing argument for $Q(x,y)=y^2-a x y-b x^2$ uses both $u_0\ne0$ and a putative zero $u_n=0$. The input $(1,2,1,2)$ gives $u_n=2^n$ and $Q(1,2)=0$. Under the step $T(x,y)=(y,bx+ay)$ one has $Q(Tz)=-bQ(z)$.
- **Nonreal roots.** For $\Delta<0$ and $|b|=1$, necessarily $b=-1$. The respective periods $3,4,6$ for $a=-1,0,1$ need not be minimal. A zero at $n$ gives one at $n\bmod P$, where $n\bmod P<P\le6\le B$.
- **Matrix interpretation.** The companion matrix has determinant $-b$. For $A\in\mathrm{GL}(2,\mathbb Z)$ and an integer linear functional $\ell$, Cayley–Hamilton gives the recurrence for $\ell(A^n v)$ with $a=\operatorname{tr}A$ and $b=-\det A$. This reduction is outside the module's formal statements.

The following results are separate from `Goal_01`.

1. For any step on integer pairs and budget $k$, `zeroPrzedKrokami_iff` characterizes a true result by a zero first coordinate at some $i<k$.
2. For all integer inputs, `czyZeroSkolemJednoPrzejscie_eq_SL2Z` proves equality with the reference test `czyZeroSkolemSL2Z`.
3. For $b=\pm1$ and a sequence satisfying the recurrence, `czyZeroSkolemSL2Z_iff` and `czyZeroSkolemJednoPrzejscie_iff` prove that each test returns true exactly when some $u_n=0$, including $n=0$.
4. For all integer inputs and every $n\in\mathbb N$, `skolem_wzrost_stanu_jednego_przebiegu` bounds the coordinates of $z=T^n(u_0,u_1)$ by

$$\max(|z_1|,|z_2|)\le(1+|a|+|b|)^n\max(|u_0|,|u_1|).$$

## Search length and related work

Galatan's [ArithmeticJets](https://github.com/agalatan/arithmetic-jets/blob/16a7bfd98909c34bab11f2d0cdbaad736f51995d/ArithmeticJets/RankTwoTest.lean#L13-L91) already provides a single-pass test with early termination. Its `hasZero_correct` covers arbitrary integer coefficients, including singular recurrences and the identically zero sequence. In our notation the call is `hasZero b a u0 u1`. Its search is $0\le n<J$, where $J=\max(12,2M+2)$ and $M=\max(1,|u_0|,|u_1|,|u_2|,|u_3|)$. Our scanner tests $0\le n\le B$. Both sequences below stay positive, so each search runs to the end.

| Input $(a,b,u_0,u_1)$ | This paper, $B+1$ | ArithmeticJets, $J$ |
|---|---:|---:|
| $(0,1,10,10)$ | 407 | 22 |
| $(10,1,1,10)$ | 458 | 2042 |

These are coordinate tests, excluding cutoff computation. For $(0,1,t,t)$ with $t>0$, the counts are $7+4t^2$ and $\max(12,2t+2)$. The $O(B)$ estimate counts state updates. It follows from the definition, and no bit-cost model is formalized.

There is no uniform first-zero bound logarithmic in the magnitudes of the initial values. For $(2,-1,m,m-1)$ with $m\ge1$, the sequence $u_n=m-n$ first vanishes at $m$. In the unimodular repeated-root case $r=a/2=\pm1$, one can instead solve $n(u_1-r u_0)=-r u_0$ in nonnegative integers. If $u_1-r u_0=0$, a zero exists exactly when $u_0=0$. The verified scanner uses the original cutoff in all cases.

This is a specialized formalization of a known decidability result. For rational order two see [4], full version, Theorem C.2 and Appendix D. The point-target orbit problem [3] differs from hitting a coordinate subspace. Reversible integer recurrences through order seven are covered by [12] and [6]. Bacik [9] completed order four over algebraic numbers. For integer sequences through order four, [10] gives a coRP upper bound. Sha [5] treats simple recurrences with one dominant root or exactly two roots of maximal modulus whose quotient is not a root of unity.

## Reproduction

The repository pins Lean `v4.37.0-rc1` and [mathlib](https://github.com/leanprover-community/mathlib4/commit/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). From the public repository root, build the module and its dependencies.

```bash
cd lean4
lake build TorusPhysics.Branch1_CarryFree.SkolemSL2Z
```

Save the following as `CheckSkolem.lean` in that directory and run `lake env lean CheckSkolem.lean`.

```lean
import TorusPhysics.Branch1_CarryFree.SkolemSL2Z
open LekcjaModulo.SkolemDomino
#print axioms skolem_rzad2_hiperboliczny_jawna_granica
#print axioms skolem_sl2z_bezwarunkowy
#print axioms czyZeroSkolemSL2Z_iff
#print axioms zeroPrzedKrokami_iff
#print axioms czyZeroSkolemJednoPrzejscie_eq_SL2Z
#print axioms czyZeroSkolemJednoPrzejscie_iff
#print axioms skolem_wzrost_stanu_jednego_przebiegu
#eval granicaSkolem2 0 1 10 10 + 1
#eval granicaSkolem2 10 1 1 10 + 1
#eval czyZeroSkolemJednoPrzejscie 2 (-1) 97 96
#eval czyZeroSkolemJednoPrzejscie 2 (-1) 1 2
```

The seven declarations use only axioms from `propext`, `Classical.choice` and `Quot.sound`. The generic scanner theorem uses just `propext` and `Quot.sound`. The first two evaluations give the search lengths 407 and 458. The last two examples give `true` for $97-n$ and `false` for $1+n$. For the separate project-wide build and replay, see the [proof protocol](https://torusphysics.com/PROOF_PROTOCOL.md). From `lean4` the commands are

```bash
lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify
lake env .lake/build/bin/safeverify
```

**Revision and disclosure.** This edition corrects the proof exposition and literature review and adds a comparison with ArithmeticJets. The Lean statements and proofs are unchanged. OpenAI Codex assisted with the editorial revision, source comparison and typesetting.

## References

1. M. Mignotte, T. N. Shorey, and R. Tijdeman, *The distance between terms of an algebraic recurrence sequence*, J. Reine Angew. Math. **349** (1984), 63–76. [EuDML 152622](https://eudml.org/doc/152622).
2. N. K. Vereshchagin, *Occurrence of zero in a linear recursive sequence*, Math. Notes **38** (1985), 609–615. [doi:10.1007/BF01156238](https://doi.org/10.1007/BF01156238).
3. R. Kannan and R. J. Lipton, *Polynomial-time algorithm for the orbit problem*, J. ACM **33** (1986), 808–821. [doi:10.1145/6490.6496](https://doi.org/10.1145/6490.6496).
4. V. Chonev, J. Ouaknine, and J. Worrell, *On the Complexity of the Orbit Problem*, J. ACM **63** (2016), Art. 23. [doi:10.1145/2857050](https://doi.org/10.1145/2857050). [Full version](https://arxiv.org/abs/1303.2981v3), Theorem C.2 and Appendix D.
5. M. Sha, *Effective results on the Skolem Problem for linear recurrence sequences*, J. Number Theory **197** (2019), 228–249. [doi:10.1016/j.jnt.2018.08.012](https://doi.org/10.1016/j.jnt.2018.08.012). [Theorems 1.1 and 1.2](https://arxiv.org/abs/1505.07147v6).
6. G. Kenison, *On the Skolem Problem for Reversible Sequences*, MFCS 2022, LIPIcs **241** (2022), 61:1–61:15, Theorem 1. [doi:10.4230/LIPIcs.MFCS.2022.61](https://doi.org/10.4230/LIPIcs.MFCS.2022.61).
7. S. Fiedorowicz, *Torus Physics (Lekcja modulo) — Lean 4 Formalization*, [SkolemSL2Z.lean, revision 88cea458](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean) (2026). [https://torusphysics.com](https://torusphysics.com).
8. A. Galatan, *ArithmeticJets. An executable zero test for a second-order integer recurrence*, Lean 4, 2026. [RankTwoTest.lean, revision 16a7bfd9](https://github.com/agalatan/arithmetic-jets/blob/16a7bfd98909c34bab11f2d0cdbaad736f51995d/ArithmeticJets/RankTwoTest.lean), `hasZero_correct`. See also [SkolemRankTwo.lean](https://github.com/agalatan/arithmetic-jets/blob/16a7bfd98909c34bab11f2d0cdbaad736f51995d/ArithmeticJets/SkolemRankTwo.lean), `finite_zero_test`.
9. P. Bacik, *Completing the Picture for the Skolem Problem on Order-4 Linear Recurrence Sequences*, TheoretiCS **4** (2025), Art. 28, 1–11. [doi:10.46298/theoretics.25.28](https://doi.org/10.46298/theoretics.25.28).
10. P. Bacik, J. Ouaknine, and J. Worrell, *On the Complexity of the Skolem Problem at Low Orders*, SODA 2026, 5255–5269. [doi:10.1137/1.9781611978971.191](https://doi.org/10.1137/1.9781611978971.191).
11. P. Bacik, T. Karimov, F. Luca, J. Nieuwveld, J. Ouaknine, D. Purser, and J. Worrell, *A Survey of the Skolem and Positivity Problems for Linear Recurrence Sequences*, [manuscript, 26 July 2026](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf), Sections 5.3–5.4.
12. R. J. Lipton, F. Luca, J. Nieuwveld, J. Ouaknine, D. Purser, and J. Worrell, *On the Skolem Problem and the Skolem Conjecture*, LICS 2022, 1–9, Theorem 4.1. [doi:10.1145/3531130.3533328](https://doi.org/10.1145/3531130.3533328).
13. J. M. Lockhart, *The Skolem Problem for 2 × 2 Matrices, Arctangents and Recursive Solvability*, Albanian J. Math. **1** (2007), 13–16. [doi:10.51286/albjm/1172703839](https://doi.org/10.51286/albjm/1172703839).
14. L. de Moura and S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 28 (2021), 625–635. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
15. The mathlib Community, *The Lean Mathematical Library*, CPP 2020, ACM. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
