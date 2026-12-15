# Torus Physics 2.6.0

Szymon Fiedorowicz · Preprints revised 12 December 2026 · [Previous snapshot](https://github.com/fiedorowiczsz-eng/torus-physics/tree/88cea4584567f2ce8b659b8b6ecd62e1978878d8) · [Repository](https://github.com/fiedorowiczsz-eng/torus-physics)

This release includes AI-assisted research, implementation and editing. The manuscripts have not undergone independent peer review. The date above identifies the revision. The manifest records when the files were generated. Git history records publication.

## What changed

- [Paper 0, E140](https://torusphysics.com/paper.html#e140) now states the full complex alternating-form hypothesis. The scalar interval alone loses the determinant phase. Multiplication by i preserves norms and intervals and reverses the sign of Ω. The original Lean theorem and its identifier remain unchanged.
- [PCU II](https://torusphysics.com/papers/pcu-ii.html) and its [Polish guide](https://torusphysics.com/papers/pcu-ii-pl.html) distinguish Q from the antiunitary representative F. Four records can span three affine dimensions. The clock construction uses an explicitly supplied register. These are mathematical statements about readouts and storage. Physical locality and the choice of angle remain open.
- [Paper 0 §5](https://torusphysics.com/paper.html#ring) and the [ring specification](https://torusphysics.com/ring.html) document fixed U(1) links in one spatial dimension. The lattice and its coupling are inputs. At release time the [OpenWave application](https://github.com/openwave-labs/openwave/discussions/790) was pending. [Admission for testing](https://github.com/openwave-labs/openwave/discussions/790#discussioncomment-20368182) followed on 13 December 2026. See the [M12 column](https://github.com/openwave-labs/openwave/blob/main/MODELS.md#torphy-m12) for subsequent assessments. The separate [M12.1 implementation check](https://github.com/openwave-labs/openwave/discussions/790#discussioncomment-20433628) closed on 15 December 2026. It covers one longitudinal frequency on one initial state and awards no criterion.
- [Paper 1](https://torusphysics.com/papers/paper1.html) clarifies the cutoff and formal verification scope for unimodular recurrences. It cites the more general [ArithmeticJets implementation](https://github.com/agalatan/arithmetic-jets/blob/16a7bfd98909c34bab11f2d0cdbaad736f51995d/ArithmeticJets/RankTwoTest.lean). No priority claim is made.
- The [Paper 2 supplement](https://torusphysics.com/papers/paper2-supplement.html) distinguishes the image 3024ℤ from the period-20 condition on a particular lift. The [comparison note](https://torusphysics.com/papers/comparisons.html) states its abc, GRH and permanent assumptions. These implications do not validate the external proofs. The original PDFs of Papers 2 and 3 are unchanged.

## How to verify

[The graph](https://torusphysics.com/proof_graph_ssot.json) preserves 158 edge bindings on 79 nodes. [The catalogue](https://torusphysics.com/proof-catalog.html) groups 79 new theorems and 30 definitions into 17 reading groups. The [full declaration index](https://torusphysics.com/declaration-index.json) covers all 3,049 exported entries including external modules. Reading groups and formal dependencies are separate.

SafeVerify audited 5,137 theorem objects across 103 modules. The C++ kernel replayed 2,191 constants in the target closures. Safeguard A checked 423 public theorems. Rust nanoda checked 56,029 declarations in the combined dependency closure of 79 new theorems and 14,706 in the separate Paper 1 run. These sets overlap. Each count describes a different scope. 9 calibrations and 28 specification targets passed. The frozen specification SHA-256 remains `80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f`. The 67 engine tests include numerical controls. They do not measure empirical accuracy.

See the [protocol](https://torusphysics.com/PROOF_PROTOCOL.md), [recorded inputs and results](https://github.com/fiedorowiczsz-eng/torus-physics/tree/main/research/verification) and [full manifest](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/MANIFEST_SHA256.txt). Run `./verify.sh --fast` for offline release checks with dependencies installed. Run `./verify.sh` for the Lean compilation and kernel replay. After building, run `python3 scripts/verify_nanoda.py` and `python3 scripts/verify_nanoda.py --paper1` with leanexport and nanoda_bin available. The first run uses 57 PCU II and 22 arithmetic or comparison theorem roots. The second uses nine SkolemSL2Z theorem entries, including two generated equation lemmas. Formal verification applies to the stated mathematical propositions. It does not establish a physical theory.

## PDFs revised 11 December 2026, preserved in the 12 December snapshot

- [Paper 0](https://raw.githubusercontent.com/fiedorowiczsz-eng/torus-physics/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper0_primordial_creation_unit.pdf) `f8ffcf84495cbb1ad55c5f3d02419d4acf01c536f05991a7b70a89a3ff753487`
- [Paper 1](https://raw.githubusercontent.com/fiedorowiczsz-eng/torus-physics/88cea4584567f2ce8b659b8b6ecd62e1978878d8/papers/paper1_unimodular_skolem_lean4.pdf) `44066d5be0f9c4bf0e3603f9ea675d928656446b6bf5310a320735a00af34bc0`

## Current PDFs and SHA-256

- [paper0_primordial_creation_unit.pdf](https://torusphysics.com/papers/paper0_primordial_creation_unit.pdf) `7de4c47ec2a0a303cd17f6a35c71cfb79f7d9553ae66711232f4a67c96d42bc4`
- [paper1_unimodular_skolem_lean4.pdf](https://torusphysics.com/papers/paper1_unimodular_skolem_lean4.pdf) `bf688d0704df01e1e1622c09be5c5d6945aebe865a39e0fd84aae97a775d3759`
- [paper2-supplement.pdf](https://torusphysics.com/papers/paper2-supplement.pdf) `8fd135ec2485423d1d3bd2cd8aa4e220ee6fd307bf0ca2207154039ebcc133d5`
- [paper2_local_lifts_vs_pasten_derivatives_lean4.pdf](https://torusphysics.com/papers/paper2_local_lifts_vs_pasten_derivatives_lean4.pdf) `b533092a24f371188c34375f4429b6ed237f102f21252a160f7c6ac45113bc4b`
- [paper3_quantum_gravity_unified_action_lean4.pdf](https://torusphysics.com/papers/paper3_quantum_gravity_unified_action_lean4.pdf) `e3426a6b4609b61f7ac291caac58289113d29e70a9d33206bf38d6268e890773`
- [pcu-ii.pdf](https://torusphysics.com/papers/pcu-ii.pdf) `3f024b80ee9293727d168662ea000c5b78b9ced54135a08d09679a9511f98199`
