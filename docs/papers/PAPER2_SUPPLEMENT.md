# Which local lifts extend to a Leibniz derivative?

*The determinant fibre for 32 + 49 = 81 and the two questions behind E130*

**Paper 2 supplement · Torus Physics v2.6.0 · 12 December 2026**

Unrefereed, AI-assisted research note for Szymon Fiedorowicz’s Torus Physics programme.

[Web edition](https://torusphysics.com/papers/paper2-supplement.html) · [Paper 2](https://torusphysics.com/papers/paper2.html) · [Comparisons](https://torusphysics.com/papers/comparisons.html) · [PDF](paper2-supplement.pdf) · [LaTeX](paper2-supplement.tex)

## Abstract

The triples $(-80,-28,-108)$ and $(-48,21,-27)$ both give the determinant $3024$ on $32+49=81$. Only the first comes from a global integer Leibniz derivative. We describe every such fibre, including the one over zero. In each fibre exactly one residue class out of twenty extends, even though the local and global determinant images coincide.

**Streszczenie.** Dla $32+49=81$ oba zbiory osiągalnych wyznaczników to $3024\mathbb Z$. Po ustaleniu wyznacznika tylko co dwudzieste podniesienie lokalne pochodzi od jednej pochodnej spełniającej regułę Leibniza na wszystkich iloczynach. W przykładzie $3+13=16$ z E130 różnią się już same zbiory wyznaczników. Lean obejmuje konkretny przykład z okresem 20. Ogólny opis okresu i rodziny z nieograniczonym okresem podajemy jako dowody na papierze. Równoważność skalarna E108 nie daje niezależnego oszacowania abc.

## 1. A determinant and the values behind it

Let $a,b,c$ be positive integers with $a+b=c$ and $\gcd(a,b)=1$. We call such a triple primitive. Write $\operatorname{rad}(n)$ for the product of the distinct primes dividing $n$, put $R=\operatorname{rad}(abc)$ and set $g_x=x/\operatorname{rad}(x)$. A **local lift** is a triple of integers $(u,v,z)$ satisfying

$$
u+v=z,\qquad g_a\mid u,\qquad g_b\mid v,\qquad g_c\mid z.
$$

Its determinant is $W=av-bu$. The **fibre** over $w$ consists of all local lifts with $W=w$. A lift **extends** if one map $d:\mathbb N\to\mathbb Z$ takes these very values at $a,b,c$ and obeys $d(xy)=x\,d(y)+y\,d(x)$ for every $x,y\in\mathbb N$. We require additivity only at the given sum. The map can depend on the lift.

[Paper 2, E130](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L577-L601) determines the two images. The [local image](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L41-L49) is $D\mathbb Z$, where $D=g_ag_bg_c=abc/R$. For [the original example](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L529-L571), $3+13=16$, the lift $(1,7,8)$ gives $W=8$. A global derivative has $z=32d(2)$, so $W=3z-16u$ is divisible by $16$. The values $(-1,1,0)$ attain $16$ with weights $(d(2),d(3),d(13))=(0,-1,1)$. The images are $8\mathbb Z$ and $16\mathbb Z$.

### Three lifts over a single value

For $32+49=81$ the two images agree. The table keeps $W=3024$ fixed and moves by $t$ copies of $(32,49,81)$ from its first row. The last column gives the required prime values in the order $2,7,3$.

| $t$ | $(u,v,z)$ | Extension |
|---:|:---|:---|
| $0$ | $(-80,-28,-108)$ | Yes, $(-1,-2,-1)$ |
| $1$ | $(-48,21,-27)$ | No, $80\nmid -48$ |
| $20$ | $(560,952,1512)$ | Yes, $(7,68,14)$ |

## 2. Why the period is twenty

Since $32=2^5$, $49=7^2$ and $81=3^4$, the [radicals](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.radicals) are $2,7,3$. Thus $R=42<81$. A [local lift](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.LocalLift) requires $16\mid u$, $7\mid v$, $27\mid z$ and $u+v=z$. Its [determinant](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.W) is $32v-49u$, so the local generator is $16\cdot7\cdot27=3024$ by the local image theorem.

For a map satisfying the [Leibniz rule](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.Leibniz), repeated multiplication gives $d(p^e)=e p^{e-1}d(p)$ for $e\ge1$. On [these three powers](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.on_powers) this forces

$$
u=80d(2),\qquad v=14d(7),\qquad z=108d(3).
$$

Conversely, we can prescribe the three prime values independently and use the weighted derivative below. This gives a [necessary and sufficient test](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.extends_iff) for [extension](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.Extends). In addition to $u+v=z$, the three requirements are $80\mid u$, $14\mid v$ and $108\mid z$.

> **Fibre theorem.** For every $m\in\mathbb Z$, [all local lifts](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.fibre) with $W=3024m$ are given by
>
> $$
> (u,v,z)=m(-80,-28,-108)+t(32,49,81),\qquad t\in\mathbb Z.
> $$
>
> The [extension criterion](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.period) is $20\mid t$. Both [determinant images](https://torusphysics.com/proof-catalog.html#TorusPhysics.PastenFibre.images) are $3024\mathbb Z$.

**Proof.** The point at $t=0$ extends and has the required determinant since $32(-28)-49(-80)=3024$. Subtract it from any other lift in the fibre. The difference satisfies $32\Delta v=49\Delta u$. Coprimality gives $\Delta u=32t$ and $\Delta v=49t$ for a unique integer $t$, whence $\Delta z=81t$. Conversely every such shift preserves all local conditions and $W$.

The extension test now reads $80\mid32t$, $14\mid49t$ and $108\mid81t$. Cancelling the respective gcds gives $5\mid t$, $2\mid t$ and $4\mid t$. Their least common multiple is $20$. For $t=20s$ the prime values are $(-m+8s,-2m+70s,-m+15s)$. The point $t=0$ in every fibre proves equality of the images.

### The weighted description for any positive primitive triple

For integer prime weights $\tau_p$ define $d_\tau(0)=0$ and, for $n>0$,

$$
d_\tau(n)=\sum_{p\mid n}\frac{n}{p}v_p(n)\tau_p,\qquad
H(n)=\gcd_{p\mid n}\left(\frac{n}{p}v_p(n)\right),\qquad H(1)=0.
$$

Here $v_p(n)$ is the exponent of $p$ in $n$. The [product rule](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L136-L141) follows from addition of valuations. [Conversely](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L197-L204), take $\tau_p=d(p)$. The formula then recovers $d$ on positive integers. Only the primes dividing $abc$ matter for this triple. We may set every other weight to zero without changing the three values.

**Scope of the calculation.** The six theorems in `TorusPhysics.PastenFibre` concern $32+49=81$. The proof of the image statement invokes the local image lemma from Paper 2 and uses the explicit point at $t=0$ for the global realization. It gives no uniform bound on the size of prime weights across triples.

## 3. The general period and its limits

Write $(A,B,C)=(H(a),H(b),H(c))$. By Bézout's identity each derivative value ranges over multiples of its own $H$. The prime supports are pairwise disjoint, so the three choices are independent before imposing $u+v=z$. The [global image theorem](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L318-L326) and its [prime-weight formulation](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.weighted_image) give

$$
G=\frac{\gcd(cAB,bAC,aBC)}{\gcd(A,B,C)},\qquad
W\text{ attainable globally}\ \Longleftrightarrow\ G\mid W.
$$

In the second formulation one quantifies over $\tau$ with $d_\tau(a)+d_\tau(b)=d_\tau(c)$ and $a\,d_\tau(b)-b\,d_\tau(a)=W$. Each coefficient in $H(x)$ is a multiple of $g_x$, so every global lift is local and $D\mid G$.

### A paper argument for the period

The rest of this section is a paper proof, beyond the formalized statements. For $a,b>1$, let $L$ be the group of local value triples and $P$ its subgroup of extendible triples. Define

$$
k=\operatorname{lcm}_{x\in\{a,b,c\}}\frac{H(x)}{\gcd(H(x),x)}.
$$

The kernel of $W$ on $L$ is $\mathbb Z(a,b,c)$ by coprimality. On $P$ it is $k\mathbb Z(a,b,c)$, since $H(x)\mid tx$ for all three coordinates exactly when $k\mid t$. A fibre with $G\nmid W$ has no global point. Otherwise start at any global point in it. The extendible shifts are precisely the multiples of $k$, hence one residue class modulo $k$ from any local starting point.

The determinant maps $L/P$ onto $D\mathbb Z/G\mathbb Z$. In its kernel subtract a global triple of the same determinant to obtain a representative of determinant zero. Two such representatives differ by a global shift exactly when their parameters agree modulo $k$. Hence $[L:P]=kG/D$, and $P=L$ exactly when $G=D$ and $k=1$.

For $3+13=16$ we get $G/D=2$ and $k=2$. A local determinant $8m$ has a global realization exactly for even $m$. In each such fibre every second lift extends. For $32+49=81$ we get $G/D=1$ and $k=20$.

If a summand is $1$, the equation $d(1)=0$ rules out every nonzero global shift. At most one value triple in a fibre extends. At $1+1=2$ only the zero triple extends and $G=0$.

### Equal images with unbounded period

Let $n=2^j$ with $j\ge1$ and $c=3^n$. Seek squarefree $a,b>1$ with $a+b=c$ and $3\nmid ab$. They are coprime. Then $A=B=1$, $C=n3^{n-1}$, so $G=\gcd(c,bC,aC)=3^{n-1}=D$ and $k=n$.

Such pairs exist for all sufficiently large $j$. Among $2\le a\le c-2$ take $a\equiv2\pmod{12}$, so $b\equiv7\pmod{12}$. Neither summand is divisible by $3$ or $4$. There are $N=c/12+O(1)$ candidates. For each prime $5\le p\le\sqrt c$, the two forbidden classes modulo $p^2$ remove at most $2(N/p^2+1)$ candidates since $12$ is invertible modulo $p^2$. The total removed is below $N/2+2\sqrt c<N$ eventually, using $\sum_{r\ge5}r^{-2}<\int_4^\infty x^{-2}\,dx=1/4$. Here $R=3ab>c$. This family leaves the case $R<c$ undecided.

## 4. What the scalar conditions in E108 can prove

For $p,q,K\in\mathbb N$ with $K>0$, [`EffectiveAbc`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Spec.lean#L485-L490) asks that $c^q<K^qR^p$ for every positive primitive triple. The [scalar witness](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.HeightWitness) in E108 asks, for each such triple, for real numbers $\lambda_1,\lambda_2,w,d$ with

$$
\lambda_2=13\lambda_1-d,\qquad 12\lambda_1=w+d,
$$

$$
q\,\log\,c\le w,\qquad \lambda_2-\lambda_1<q\,\log\,K+p\,\log\,R.
$$

Here $d$ is a real scalar. The identities give $\lambda_2-\lambda_1=w$. Combining the inequalities and exponentiating proves the target, as in [E108](https://github.com/fiedorowiczsz-eng/torus-physics/blob/88cea4584567f2ce8b659b8b6ecd62e1978878d8/lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean#L284-L331). In reverse, take logarithms of the target and choose

$$
w=q\,\log\,c,\qquad d=0,\qquad \lambda_1=w/12,\qquad \lambda_2=13w/12.
$$

Thus [`height_iff`](https://torusphysics.com/proof-catalog.html#TorusPhysics.AbcBridge.height_iff) proves equivalence for the same parameters. No condition $p>q$ is needed here. These four real numbers can be obtained from the desired inequality itself. The equivalence supplies neither Arakelov data nor an independent upper bound. The [separate comparison note](https://torusphysics.com/papers/comparisons.html) explains what follows if one assumes an external bound.

## 5. Related work and publication record

**Héctor Pastén.** [*Arithmetic derivatives through geometry of numbers*](https://doi.org/10.4153/S0008439521000990), *Canadian Mathematical Bulletin* **65** (2022), 906-923. Sections 2.1, 2.2 and 2.4 of [arXiv:2106.16165v3](https://arxiv.org/abs/2106.16165v3) develop the derivative and Wronskian. Pastén studies bounded prime weights on the integers. Here the domain is $\mathbb N$, and for a fixed triple it suffices to use finitely supported weights.

**Oleksiy Babanskyy.** [*Exact bounded fibres and the cost of primitive Wronskians*](https://github.com/aconsciousfractal/FCIG-Exact-Fibre-Geometry-Arithmetic-Derivatives/blob/f4fab2568ffa2ee204add0a3656da4d09317319a/paper/Exact-Fibre-Geometry-Arithmetic-Derivatives.tex#L55-L78) distinguishes the smallest prime-weight norm for any nonzero determinant from the cost of attaining its positive generator. The [integer-row image lemma](https://github.com/aconsciousfractal/FCIG-Exact-Fibre-Geometry-Arithmetic-Derivatives/blob/f4fab2568ffa2ee204add0a3656da4d09317319a/paper/Exact-Fibre-Geometry-Arithmetic-Derivatives.tex#L153-L176) gives the formula for $G$ above. His $g_n$ denotes our $H(n)$. The [commit dated 30 September 2026](https://github.com/aconsciousfractal/FCIG-Exact-Fibre-Geometry-Arithmetic-Derivatives/blob/6592493195d0b19b315f098e242f09d385398473/paper/Exact-Fibre-Geometry-Arithmetic-Derivatives.tex#L159-L169) contains the formula. GitHub recorded branch creation on 1 October at 02:12:25 UTC (activity 45097939550). The repository's visibility then is unconfirmed.

**Alin Galatan's arithmetic-jets repository.** [`PastenImage.step_dvd_iff`](https://github.com/agalatan/arithmetic-jets/blob/687da87a59bbf12eb38761d3b5e8b721af720cdd/ArithmeticJets/PastenImage.lean#L89-L126) formalizes this image, with $s=G$. [*Derivative Candidates*](https://github.com/agalatan/arithmetic-jets/blob/687da87a59bbf12eb38761d3b5e8b721af720cdd/docs/DerivativeCandidates.md#L77-L110) uses the same $k$ for a translation in a projected norm estimate. GitHub recorded the branch for [PR 307](https://github.com/agalatan/arithmetic-jets/pull/307) on 9 December 2026 at 09:06:48 UTC (activity 53852381542).

**Torus Physics.** The first confirmed public [project code](https://github.com/fiedorowiczsz-eng/torus-physics/blob/d3a8c7b926b9109c0eadd2d908ca749324d34aec/README.md#L1-L18) dates to 9 December 2026 at 21:22:17 UTC (CreateEvent 29713898419). The first confirmed branch with [E130](https://github.com/fiedorowiczsz-eng/torus-physics/blob/625b69138d4fc72e4693b661f1c6976fd5fbd265/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L529-L601) and the [Paper 2 source](https://github.com/fiedorowiczsz-eng/torus-physics/blob/625b69138d4fc72e4693b661f1c6976fd5fbd265/papers/paper2_local_lifts_vs_pasten_derivatives_lean4.tex#L16-L93) dates to 10 December at 21:53:16 UTC (activity 54128579000, public CreateEvent 29901426075 one second later). Both files reached [the main branch](https://github.com/fiedorowiczsz-eng/torus-physics/tree/d53365e9cfe6e601d400ff0d538f1036cfa0803f/papers) at 23:29:22 UTC. The first [Paper 2 PDF](https://github.com/fiedorowiczsz-eng/torus-physics/blob/b05fca5b373a4fe2de87004f280ec26bed981a04/papers/paper2_local_lifts_vs_pasten_derivatives_lean4.pdf) located in the repository dates to 11 December at 08:22:33 UTC.

These are GitHub records checked on 12 December 2026. Commit times, branch creation and public visibility are distinct events. Their dates establish neither discovery dates nor priority.
