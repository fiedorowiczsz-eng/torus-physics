# Conditional comparisons with OpenAI’s mathematics preprints

*What the abc, Dirichlet GRH and permanent statements would imply in Torus Physics*

**Comparative research note · Torus Physics v2.6.0 · 12 December 2026**

Unrefereed, AI-assisted research note for Szymon Fiedorowicz’s Torus Physics programme.

[Web edition](https://torusphysics.com/papers/comparisons.html) · [Paper 2](https://torusphysics.com/papers/paper2.html) · [Supplement](https://torusphysics.com/papers/paper2-supplement.html)

## Abstract

Three comparisons require different inputs. An abc estimate gives a strict integer inequality after increasing a multiplier by one. A statement about primitive Dirichlet characters implies the project's version of GRH after checking which zeros are excluded. A circuit lower bound for the permanent still needs a compatible upper bound for computing affine determinants. All three deductions retain their hypotheses.

**Streszczenie.** Porównujemy treść twierdzeń z ustaloną wersją repozytorium OpenAI. W oszacowaniu abc zwiększamy mnożnik o jeden. Dla GRH sprawdzamy, które zera pomija każda definicja. Przy permanencie potrzebne są dwie przesłanki dotyczące tej samej miary kosztu. Torus Physics nie importuje dowodów OpenAI. Te implikacje nie rozstrzygają samodzielnie żadnej z omawianych hipotez. Dodatek do Paper 2 osobno opisuje włókno dla $32+49=81$.

## 1. Which statements are being compared?

All OpenAI links below refer to [`openai/math` at `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/README.md#L1-L13). Its README describes research materials at different stages of verification. The [12 December release history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#L5-L28) lists the abc and Dedekind zeta manuscripts, both dated **11 December 2026**. The circuit paper is from [24 November 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#L47-L60). The pinned revision reached the main branch on 12 December at 17:28:30 UTC (GitHub activity 54396328933). These dates distinguish editions and repository events. We draw no conclusion about priority or influence.

The local module `ConditionalComparisons.lean` imports `TorusPhysics.Main`. Its declarations are in `TorusPhysics.AbcBridge`. The [Torus Physics baseline](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/lean-toolchain) and the [pinned OpenAI source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain) use Lean 4.37.0-rc1 and 4.34.1 respectively. The comparisons use local formulations of selected statements. No OpenAI proof is imported or independently certified here.

## 2. From a real abc bound to the local wedge

Let $a,b$ be positive coprime integers with $a+b=c$. Put $R=\operatorname{rad}(abc)$, the product of the distinct primes dividing $abc$. The [external definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Basic.lean#L9-L13) uses the product over `primeFactors`. The local lemma [`same_radical`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.same_radical) identifies that expression with the project's radical by definition.

**Source.** In [*The abc conjecture*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L125-L154), OpenAI gives a bound of the form $c\le\max(B_\delta,R^{1+\delta})$ for each real $\delta>0$. Here $B_\delta\ge1$, so this would also give $c\le B_\delta R^{1+\delta}$. The comparison follows the multiplicative statement [`explicit_abc_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L55-L59). Its [Lean cutoff](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L28-L41) is written differently. We do not identify their numerical values.

> **Assumption.** Fix $f:\mathbb R\to\mathbb N$. The proposition [`TorusPhysics.AbcBridge.Conjecture_SourceBound`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.Conjecture_SourceBound) requires, for every real $\delta>0$ and every triple above,
>
> $$
> c\le f(\delta)\,R^{1+\delta}.
> $$
>
> The multiplier depends on $\delta$ alone. The local module takes this entire assertion as a hypothesis.

Choose natural numbers $p>q>0$. Set $\delta=p/q-1$ using real division and [define $K$](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.K) by $K=f(\delta)+1$. Since $R>0$, increasing the multiplier makes the comparison strict. Raising to the positive power $q$ then gives exactly the integer target

$$
c\le f(\delta)R^{1+\delta}<K R^{p/q}
\quad\Longrightarrow\quad c^q<K^qR^p.
$$

This is [`effective`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.effective). It preserves the exponent and supplies one admissible $K$ under the stated hypothesis. It gives no bound with a freely prescribed smaller constant.

### What changes in Paper 2?

By [E113](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/CompactionCore.lean#L225-L239), for $q>0$ the integer target is equivalent to the [local wedge postulate](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Spec.lean#L720-L731) at the same $p,q,K$. Each triple must admit an additive local lift with $W\ne0$ satisfying $|W|^qR^q<(abK)^qR^p$. The smallest possible $|W|$ is $D=abc/R$. Substituting it and cancelling $(ab)^q$ recovers $c^q<K^qR^p$. This explains the conditional implication [`local_wedge`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.local_wedge).

The [arithmetic saving in §1.6](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L420-L452) also uses $x/\operatorname{rad}(x)$ for $x=a,b,c$. In its introductory model, the three divisibility factors multiply to $D^{T/2}$ for even $T$. The text then passes to three integral matrices with a choice at each place. The common factor alone supplies no derivation of the [E130 classification](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L577-L601) or bound on prime weights.

Two local results in the same module are independent of this external bound. For every positive primitive triple, [`weighted_image`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.weighted_image) identifies divisibility by the global generator with the existence of integer prime weights producing that determinant and satisfying additivity on the triple. The [Paper 2 supplement](https://torusphysics.com/papers/paper2-supplement.html) explains why this leaves a further question about extending a particular lift.

For $K>0$, [`height_iff`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.height_iff) identifies the [four scalar conditions in E108](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.HeightWitness) with the integer abc target. In the reverse direction, one can take $w=q\,\log\,c$, $d=0$, $\lambda_1=w/12$ and $\lambda_2=13w/12$. Proving those conditions from independent geometric data would require a further argument.

### The precise consequences of the assumed bound

For the same $p>q>0$, [`modified_frey`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.modified_frey) yields the project's [modified Frey inequality](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Spec.lean#L517-L522) with multiplier $4096K^6$. In its notation, $\Delta=16(abc)^2$ and $c_4=16(a^2+ab+b^2)$. The conclusion is

$$
\max(\Delta,c_4^3)^q<(4096K^6)^q\operatorname{rad}(\Delta)^{6p}.
$$

The formula concerns this specified family and radical. It makes no assertion for arbitrary elliptic curves with their minimal discriminants and conductors.

The following seven deductions each assume [`Conjecture_SourceBound`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.Conjecture_SourceBound). In each item $K$ uses **that item's** $p/q$. All variables in the displayed Diophantine conditions are natural numbers. The suffixes refer to existing graph edges. The links open the exact local declarations.

- [`from_bound_E25`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.from_bound_E25), $p/q=7/6$. If $x,y>0$, $z\ge2$, $n\ge4$, $\gcd(x,y)=1$ and $x^n+y^n=z^n$, then $z^{6n-21}<K^6$ and $z^3<K^6$.
- [`from_bound_E26`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.from_bound_E26), $p/q=6/5$. If $x,y,c>0$, $m,n\ge3$, $\gcd(y^n,c)=1$ and $y^n+c=x^m$, both $x^m$ and $y^n$ are less than $K^5c^6$.
- [`from_bound_E27`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.from_bound_E27), $p/q=10/9$. Take $x,y,d>0$. If $\gcd(y^3,d)=1$ and $y^3+d=x^2$, then $x<K^9d^{10}$. If $\gcd(x^2,d)=1$ and $x^2+d=y^3$, then $y^2<K^9d^{10}$.
- [`non_wieferich`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.non_wieferich) (E71), $p/q=6/5$. Infinitely many primes $\ell$ satisfy $\ell^2\nmid 2^{\ell-1}-1$.
- [`from_bound_E74`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.from_bound_E74), $p/q=7/6$. Take $a,b,x,y,D>0$, $y\le ax$ and $\gcd(by^n,D)=1$. If $by^n+D=ax^n$, then $(ax^n)^6<K^6(ab)^7a^7x^{14}D^7$. Here $D$ denotes the difference in this equation.
- [`from_bound_E88`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.from_bound_E88), $p/q=11/10$. If $x,c\ge1$, $z\ge2$, $m\ge2$, $n\ge3$, $\gcd(x^m,c)=1$ and $x^m+c=z^n$, both $(z^n)^5$ and $(x^m)^5$ are less than $K^{60}c^{66}$.
- [`from_bound_E109`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.from_bound_E109), $p/q=2/1$. If $x,y>0$, $z\ge2$, $n\ge7$, $\gcd(x,y)=1$ and $x^n+y^n=z^n$, then $z^{n-6}<K$ and $2\le K$.

## 3. Primitive Dirichlet characters and trivial zeros

The December manuscript [*The extended Riemann hypothesis for Dedekind zeta functions*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/README.md) concerns Dedekind zeta functions. The premise compared here follows the form of the accompanying [Dirichlet GRH declaration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L176-L182).

> **Assumption.** [`Conjecture_SourceGRH`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.Conjecture_SourceGRH) says that for every modulus $q\ge1$, primitive Dirichlet character $\chi$ modulo $q$ and complex zero $s$ of $L(\chi,s)$ outside the following set of trivial zeros, $\operatorname{Re}(s)=1/2$.

The [external convention](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L40-L50) and the local [`trivialZeros`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.trivialZeros) use the same cases, with $n=0,1,\ldots$.

| Character | Excluded integers |
|:---|:---|
| Modulus $1$ | $-2(n+1)$ |
| Modulus $q>1$, odd $\chi$ | $-2n-1$ |
| Modulus $q>1$, even $\chi$ | $-2n$ |

The [Torus Physics statement](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Spec.lean#L527-L538) excludes negative even integers for all moduli. For $q>1$ it also excludes negative odd integers and zero, regardless of parity. It separately requires $s\ne1$. Thus every zero tested by the project passes the source's exclusions. The extra condition at $1$ is unused in [`primitive_grh`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.primitive_grh). The implication runs from the assumed source statement to the project's formulation.

Under the **same assumption**, [`ordinary_rh`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.ordinary_rh) uses [Goal 14](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Main.lean#L112-L113) to reach Mathlib's `RiemannHypothesis`. Neither conclusion here removes the hypothesis or treats imprimitive characters.

## 4. The permanent and affine determinants

OpenAI's [*Circuit lower bounds for Hamiltonian cycle and the permanent*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/README.md) is a November paper. In the accompanying [`corollary12`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/VPVNP/Separation.lean#L31-L36), the permanent clause concerns exact arithmetic circuits over fields of characteristic other than two. Specializing the clause to $\mathbb Q$ motivates the first assumption below.

The [project's projection question](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Spec.lean#L1011-L1016) asks whether, for every $d\in\mathbb N$, some order $n\ge1$ admits no representation of the form

$$
\operatorname{per}(A)=\det\left(L_0+\sum_{i,j=1}^n A_{ij}L_{ij}\right)
$$

for all rational $n\times n$ matrices $A$, using fixed rational $m\times m$ matrices $L_0,L_{ij}$ with $m\le n^d+d$.

> **Two assumptions on a single function.** Fix $\operatorname{cost}:\mathbb N\to\mathbb N$. The local theorem [`projection_gap`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.projection_gap) requires both statements below.
>
> 1. **`lower`.** For every $C\in\mathbb N$ there is $M$ such that $n^C<\operatorname{cost}(n)$ for all $n\ge M$.
> 2. **`compile`.** For each $d\in\mathbb N$ there are $C,N$ such that, for every $n\ge N$ and $m\le n^d+d$, any such representation valid on every input implies $\operatorname{cost}(n)\le n^C$.

For a fixed $d$ take $C,N$ from `compile` and then $M$ from `lower` at that same $C$. At $n=N+M+1$ a representation would force incompatible inequalities. This proves the projection statement conditional on both inputs.

The local theorem leaves `cost` abstract. An application to circuit size would still have to connect the external polynomial and circuit conventions to this function and justify the polynomial cost of computing the affine forms and determinant. The module supplies neither that construction nor the circuit lower bound. This reduction gives no conclusion about Boolean P versus NP.
