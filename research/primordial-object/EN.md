# One turn. What follows from it?

A proposal for communicating the research and organizing the atlas. The headline asks a question that each paper can answer for a precisely defined case.

## What is the primordial object?

Start with a periodic phase, a period $T>0$ and a choice of origin. Every real coordinate $x$ has a unique representation $x=nT+r$ with integer $n$ and $0\le r<T$. The remainder locates the phase in one cycle. The integer identifies the copy of the interval containing $x$. A phase reading alone loses that integer. Interpreting it as a count of completed turns also requires a trajectory and an initial reference.

A second ingredient compares two coordinate pairs. Fix a commutative ring $R$ and a basis for $R^2$. Bilinearity, vanishing on equal arguments and normalization on the basis vectors determine $\Omega(u,v)=u_1v_2-u_2v_1$. Over the reals it gives the signed area of a parallelogram. This is a classical property of the determinant. The project provides a checked proof and uses the form in several constructions. Connecting the phase decomposition to this choice of form requires an explicit map. [Definition](../../lean4/TorusPhysics/Spec.lean#L713) · [Uniqueness theorem](../../lean4/TorusPhysics/CompactionCore.lean#L37)

One phase modulo a period gives a circle. Two independent phase coordinates, each with its own periodic identification, give the state space $S^1\times S^1$, a torus. The quotient has an intrinsic description. Embedding the torus in three-dimensional space is an additional construction. A physical oscillator requires an evolution law, a measurable quantity and a readout. The same phase space admits stationary states and rotations at different rates. The emergence of a physical clock is therefore a research question. [Torus parametrization](../../lean4/LekcjaModulo/ZanurzenieFraktal3D.lean#L40)

## Two paths through the research

- **Mathematics.** Follow a definition to an invariant, then to an equivalence or a counterexample. A first article could open with $3+13=16$. A local lift attains wedge value 8. Under a single global Leibniz law every attainable wedge is divisible by 16, and 16 is attained. Readers can see exactly what changes when the extra law is imposed. [Arithmetic derivatives paper](../../papers/PAPER2_ABC_LOCAL_VS_PASTEN_WEDGE.md)
- **Physics.** Follow a specified model to an instrument readout. For two weak detector pulses coupling to one quantized gravitational wave mode, the leading excitation and de-excitation weights, in common units, are 0 and 4. A particular classical drive with the same symmetrized covariance gives 2 and 2. Quantization and detector coupling are inputs. A further paper could ask whether a single Torus action fixes the fluctuation scale and coupling to matter. [Detector theorem](../../lean4/TorusPhysics/QuantumGravity/TidalDetector.lean#L44)

The reverse direction suggests a reconstruction problem. Specify a class of objects, a map to observations and the symmetries that readings cannot distinguish. Ask when equal observations imply equivalence of the objects. A single phase gives a counterexample to unique recovery of the original coordinate: it takes the same value at every $x+kT$. Any extra data needed for recovery belong in the theorem statement. Research on individual cases can proceed while universality remains open.

## How to explore the atlas

Keep the existing proof map and test a second entrance through mathematics and physics. The phase decomposition would sit at the centre, next to the form Ω and its assumptions. The three existing branches provide a finer classification. A spatial view would initially show only a selected object and its neighbours. Motion stops on selection and can be disabled. Search and a flat list lead to the same cards, each with a stable address.

Each card would show a plain-language claim, its exact Lean declaration, assumptions, sources and interpretation. A reverse arrow would identify a proved converse or equivalence. Modelling assumptions, experimental results and thematic links would each carry a distinct label. Before expanding the map, ask three readers to find a proof, a physical assumption and an open question. Their success would give us a practical criterion for keeping the spatial view.

## Publication sequence

Use “One turn. What follows from it?” as the invitation. Lead with the 8 versus 16 example and its Lean proof. Follow it with the single-pass algorithm for a specified class of recurrences. The third article could present the detector result beside its classical control and the model assumptions. Each article should identify prior work, its own contribution and a reproduction procedure. A shared foundation for mathematics and physics remains the guiding hypothesis. [Recurrence paper](../../papers/PAPER1_UNIMODULAR_SKOLEM.md) · [Quantum gravity report, in Polish](../quantum-gravity/README.md)
