# Lean 4 Module Map (`TorusPhysics` EN Entry Facades + `LekcjaModulo` Core)

All GitHub directories and Python modules in this repository use clean English names, while preserving the underlying Lean 4 identifiers in `lean4/LekcjaModulo/` so every declaration matches `lean4/narzedzia/graf-aktualny-lean.json` verbatim (`0 sorryAx`, `0` custom axioms).

## 1. English Thematic Entry Modules (`lean4/TorusPhysics/`)

| English Entry Module | Topics Covered (Bands) |
|---|---|
| [`TorusPhysics.Spec`](lean4/TorusPhysics/Spec.lean) | **Zero-Trust Frozen Specification** (imports ONLY `Lean`/`Mathlib.*`, 9 calibrations/anti-tautologies, Safeguard B `Conjecture_*` defs & Goals 01–28, SHA-256 pinned in [`Spec.lean.sha256`](lean4/TorusPhysics/Spec.lean.sha256)) |
| [`TorusPhysics.CompactionCore`](lean4/TorusPhysics/CompactionCore.lean) | Bidirectional Wedge Compaction & Double-Cover Core (bilinear rigidity, flat `ℤ` collapse vs `K[X]`, `SU(2)` wedge, Reyssat bound refutation, `ArithmeticWedgePostulate ↔ EffectiveAbc`) |
| [`TorusPhysics.Main`](lean4/TorusPhysics/Main.lean) | Zero-Trust proof bridge proving all 28 `Spec.Goal_*` theorems (`0 sorryAx`, batched `#assert_clean_axioms`, Safeguard A verified) |
| [`TorusPhysics.Part1_Geometry3DMandelbrot`](lean4/TorusPhysics/Part1_Geometry3DMandelbrot.lean) | Modular Turn, 3D Bishop Torus, 2^17 Solenoid, 3D Mandelbrot Cardioid 1/5 (Band P1) |
| [`TorusPhysics.Part2_ArithmeticCRT`](lean4/TorusPhysics/Part2_ArithmeticCRT.lean) | Prime Windings, Carry-Free CRT Tower, Fermat Necklace, Z[i], Eisenstein Reciprocity (Band P2) |
| [`TorusPhysics.Part3_OperatorAtlasWeilRH`](lean4/TorusPhysics/Part3_OperatorAtlasWeilRH.lean) | Torus Operator Atlas (FFT/Weyl), Zeta Mirror, Full Weil RH over F_p (Band P3) |
| [`TorusPhysics.Part4_DominoAndMathPhysicsBridge`](lean4/TorusPhysics/Part4_DominoAndMathPhysicsBridge.lean) | Unconditional SL(2,Z) Skolem, Weil-Li S^1, Mason-Stothers abc, Szpiro/Silverman/Roth/GRH Dominoes, CompactionCore & Bridges (Bands P4-P7) |
| [`TorusPhysics.Part5_QuantumHopfSpacetime`](lean4/TorusPhysics/Part5_QuantumHopfSpacetime.lean) | Operator Tsirelson 2sqrt(2), SU(2) Equator chi=1/8, Hopf S3->S2, SL(2,C) Sky=Qubit & Penrose Twistors (Bands P8-P9) |
| [`TorusPhysics.Part6_GaugeSkyrmeAtomsGravity`](lean4/TorusPhysics/Part6_GaugeSkyrmeAtomsGravity.lean) | SU(N) Wilson Loops, 3D Skyrme, Runge-Lenz SO(4) H-Spectrum, Fock S3 Shells (118) & PPN Clock Gravity +4.63% (Bands P10-P12) |
| [`TorusPhysics.Part7_MillenniumAndEmergentConstants`](lean4/TorusPhysics/Part7_MillenniumAndEmergentConstants.lean) | All 7 Clay Millennium Corridors, Domino II (Lagarias/Tijdeman/Baker/sigma(p^k)) & Canonical Physics / Matrix TT Waves (Bands P13-P14) |

## 2. Core Formalization Modules (`lean4/LekcjaModulo/` & `LanglandsFirstMainLemma/`)

| Lean Module | English Topic | File |
|---|---|---|
| `LekcjaModulo.Basic` | Base module helpers & shared utilities | [`lean4/LekcjaModulo/Basic.lean`](lean4/LekcjaModulo/Basic.lean) |
| `LekcjaModulo.Czesc1` | Part I: Modular turn, circle windings & threshold K>=13 | [`lean4/LekcjaModulo/Czesc1.lean`](lean4/LekcjaModulo/Czesc1.lean) |
| `LekcjaModulo.Czesc2` | Part II: Primes, quadratic residues & discrete cycles | [`lean4/LekcjaModulo/Czesc2.lean`](lean4/LekcjaModulo/Czesc2.lean) |
| `LekcjaModulo.ArytmetykaObiegow` | Carry-free CRT isomorphism, Fermat necklace & Eisenstein lattice | [`lean4/LekcjaModulo/ArytmetykaObiegow.lean`](lean4/LekcjaModulo/ArytmetykaObiegow.lean) |
| `LekcjaModulo.TorusFraktalHolonomia` | Torus holonomy & exact 1/5 cardioid identity | [`lean4/LekcjaModulo/TorusFraktalHolonomia.lean`](lean4/LekcjaModulo/TorusFraktalHolonomia.lean) |
| `LekcjaModulo.ZanurzenieFraktal3D` | 3D Bishop torus (+/-4pi), bijective 2^17 solenoid & 3D Mandelbrot | [`lean4/LekcjaModulo/ZanurzenieFraktal3D.lean`](lean4/LekcjaModulo/ZanurzenieFraktal3D.lean) |
| `LekcjaModulo.DodatekE_Atlas` | Torus operator atlas (Conv<->FFT), Laplacian & Weyl O(1/N) decay | [`lean4/LekcjaModulo/DodatekE_Atlas.lean`](lean4/LekcjaModulo/DodatekE_Atlas.lean) |
| `LekcjaModulo.Czesc3` | Part III: Complex zeta chain, Jacobi theta & orthogonality | [`lean4/LekcjaModulo/Czesc3.lean`](lean4/LekcjaModulo/Czesc3.lean) |
| `LekcjaModulo.JednoLustro` | Self-dual Clifford mirror (chi = 1/8) & phase swap | [`lean4/LekcjaModulo/JednoLustro.lean`](lean4/LekcjaModulo/JednoLustro.lean) |
| `LekcjaModulo.RzutLustra` | Zeta reflection symmetry & Hardy Z(t) real wave | [`lean4/LekcjaModulo/RzutLustra.lean`](lean4/LekcjaModulo/RzutLustra.lean) |
| `LekcjaModulo.RHObwarzanek` | Elliptic curve y^2=x^3-x over F_p & Hasse bound | [`lean4/LekcjaModulo/RHObwarzanek.lean`](lean4/LekcjaModulo/RHObwarzanek.lean) |
| `LekcjaModulo.FrobeniusMost` | Frobenius bridge over F_p | [`lean4/LekcjaModulo/FrobeniusMost.lean`](lean4/LekcjaModulo/FrobeniusMost.lean) |
| `LekcjaModulo.FrobeniusNormaPierwsza` | Norm calculations over finite fields | [`lean4/LekcjaModulo/FrobeniusNormaPierwsza.lean`](lean4/LekcjaModulo/FrobeniusNormaPierwsza.lean) |
| `LekcjaModulo.FrobeniusKlasyfikacja` | Classification of signs & Jacobi characters | [`lean4/LekcjaModulo/FrobeniusKlasyfikacja.lean`](lean4/LekcjaModulo/FrobeniusKlasyfikacja.lean) |
| `LekcjaModulo.FrobeniusSlad` | Frobenius trace identity | [`lean4/LekcjaModulo/FrobeniusSlad.lean`](lean4/LekcjaModulo/FrobeniusSlad.lean) |
| `LekcjaModulo.FrobeniusRozszerzenia` | Field extensions F_{p^n} | [`lean4/LekcjaModulo/FrobeniusRozszerzenia.lean`](lean4/LekcjaModulo/FrobeniusRozszerzenia.lean) |
| `LekcjaModulo.FrobeniusDzeta` | Local zeta function polynomials | [`lean4/LekcjaModulo/FrobeniusDzeta.lean`](lean4/LekcjaModulo/FrobeniusDzeta.lean) |
| `LekcjaModulo.FrobeniusPunktyDzeta` | Point counts & zeta logarithmic derivative | [`lean4/LekcjaModulo/FrobeniusPunktyDzeta.lean`](lean4/LekcjaModulo/FrobeniusPunktyDzeta.lean) |
| `LekcjaModulo.FrobeniusJacobi` | Jacobi sum Frobenius evaluation | [`lean4/LekcjaModulo/FrobeniusJacobi.lean`](lean4/LekcjaModulo/FrobeniusJacobi.lean) |
| `LekcjaModulo.FrobeniusSemiprymitywny` | Semiprimitive congruence p = 3 mod 4 case | [`lean4/LekcjaModulo/FrobeniusSemiprymitywny.lean`](lean4/LekcjaModulo/FrobeniusSemiprymitywny.lean) |
| `LekcjaModulo.FrobeniusHasseDavenport` | Hasse-Davenport product relation | [`lean4/LekcjaModulo/FrobeniusHasseDavenport.lean`](lean4/LekcjaModulo/FrobeniusHasseDavenport.lean) |
| `LekcjaModulo.FrobeniusRozszerzeniaWzor` | Point-count formula over all F_{p^n} | [`lean4/LekcjaModulo/FrobeniusRozszerzeniaWzor.lean`](lean4/LekcjaModulo/FrobeniusRozszerzeniaWzor.lean) |
| `LekcjaModulo.FrobeniusDzetaKrzywej` | Rationality & functional equation of Z_E(u) | [`lean4/LekcjaModulo/FrobeniusDzetaKrzywej.lean`](lean4/LekcjaModulo/FrobeniusDzetaKrzywej.lean) |
| `LekcjaModulo.FrobeniusAnalityka` | Convergent Euler/Zeta series & Re(s) = 1/2 zeros | [`lean4/LekcjaModulo/FrobeniusAnalityka.lean`](lean4/LekcjaModulo/FrobeniusAnalityka.lean) |
| `LekcjaModulo.FrobeniusSzeregZbiezny` | Convergence of Dirichlet/Taylor expansion | [`lean4/LekcjaModulo/FrobeniusSzeregZbiezny.lean`](lean4/LekcjaModulo/FrobeniusSzeregZbiezny.lean) |
| `LekcjaModulo.GrafPokrycWynikan` | Mason-Stothers abc, Reyssat/n' filters, Dominoes & 4 Math->Physics bridges | [`lean4/LekcjaModulo/GrafPokrycWynikan.lean`](lean4/LekcjaModulo/GrafPokrycWynikan.lean) |
| `LekcjaModulo.SkolemDomino` | Unconditional SL(2,Z) Skolem, Silverman non-Wieferich, Frey-Szpiro, Li S^1, GRH witnesses | [`lean4/LekcjaModulo/SkolemDomino.lean`](lean4/LekcjaModulo/SkolemDomino.lean) |
| `LekcjaModulo.FizykaNoweMosty` | Operator Tsirelson SOS 2sqrt(2), SU(2) Equator chi=1/8, Runge-Lenz SO(4), PPN gamma=beta=1, SU(N) Wilson, Twistors | [`lean4/LekcjaModulo/FizykaNoweMosty.lean`](lean4/LekcjaModulo/FizykaNoweMosty.lean) |
| `LekcjaModulo.MilenijneMosty` | 7 Clay Millennium Corridors (YM, BSD, NS, S^3, P/NP, Hodge, RH), Lagarias->RH, sigma(p^k)<2p^k, Tijdeman-Catalan & Baker-Skolem | [`lean4/LekcjaModulo/MilenijneMosty.lean`](lean4/LekcjaModulo/MilenijneMosty.lean) |
| `LekcjaModulo.KorytarzPvsNP` | P vs NP intermediate bridge: Polya (1913) 2x2/3x3 det vs permanent barrier, 2^k CRT hypercube & O(log N) threshold bisection | [`lean4/LekcjaModulo/KorytarzPvsNP.lean`](lean4/LekcjaModulo/KorytarzPvsNP.lean) |
| `LekcjaModulo.FizykaStaleZjawiska` | Weinberg 3/8<->N_c=3, 3/5 sphere, Koide N=3, No-Cloning, Robertson, Optical Thm, Kramers, Dirac g=2 & H_D^2, Higgs, 16D, C_F=4/3, Throat/16/15/3x3 TT GW | [`lean4/LekcjaModulo/FizykaStaleZjawiska.lean`](lean4/LekcjaModulo/FizykaStaleZjawiska.lean) |
| `LekcjaModulo.LabAbcGRH` | Two-track frontier lab: Mumford-Noether node cancellation, SL_2(C) variational wedge infimum, 3-way Wronskian additivity defect Delta_add, squarefree c < 2*rad(abc), linear-log Arakelov/Parshin reduction to abc, exponent-2 Fermat n>=7, finite Euler Re>0 / Frobenius sqrt(p) / Hadamard / Weil-Li GRH, LTE & gaussSum=sqrt(N) | [`lean4/LekcjaModulo/LabAbcGRH.lean`](lean4/LekcjaModulo/LabAbcGRH.lean) |
| `LekcjaModulo.Czesc4` | Part IV: Quantum correlation bounds & Bell CHSH 2*sqrt(2) | [`lean4/LekcjaModulo/Czesc4.lean`](lean4/LekcjaModulo/Czesc4.lean) |
| `LekcjaModulo.Czesc5` | Part V: Discrete loop dynamics & spacetime networks | [`lean4/LekcjaModulo/Czesc5.lean`](lean4/LekcjaModulo/Czesc5.lean) |
| `LekcjaModulo.Stozek` | Causal light-cone geometry | [`lean4/LekcjaModulo/Stozek.lean`](lean4/LekcjaModulo/Stozek.lean) |
| `LekcjaModulo.Odzysk` | SL(2,C) sky-to-qubit correspondence & metric recovery | [`lean4/LekcjaModulo/Odzysk.lean`](lean4/LekcjaModulo/Odzysk.lean) |
| `LekcjaModulo.AtomyMendelejew` | Fock stereographic map R^3->S^3, 2n^2 shells & Mendeleev Z=1..118 | [`lean4/LekcjaModulo/AtomyMendelejew.lean`](lean4/LekcjaModulo/AtomyMendelejew.lean) |
| `LekcjaModulo.SilnikFizyczny` | U(1) Kogut-Susskind, 3D Skyrme, Koide 2/3, e^-Phi metric & +4.63% shadow | [`lean4/LekcjaModulo/SilnikFizyczny.lean`](lean4/LekcjaModulo/SilnikFizyczny.lean) |
| `LekcjaModulo.EpilogDodatki` | Epilogue & Appendices: Schur (n,1), Hueckel 4m+2 & extras | [`lean4/LekcjaModulo/EpilogDodatki.lean`](lean4/LekcjaModulo/EpilogDodatki.lean) |
| `LekcjaModulo.Kandydaci` | Fixed-point candidates & quarter-turn symmetry | [`lean4/LekcjaModulo/Kandydaci.lean`](lean4/LekcjaModulo/Kandydaci.lean) |
| `LekcjaModulo.Naprawy` | Verified technical repairs & bounds | [`lean4/LekcjaModulo/Naprawy.lean`](lean4/LekcjaModulo/Naprawy.lean) |
| `LekcjaModulo.PetlaN` | N-link loop closure bounds | [`lean4/LekcjaModulo/PetlaN.lean`](lean4/LekcjaModulo/PetlaN.lean) |
| `LekcjaModulo.Wnioski` | Summary structural corollaries | [`lean4/LekcjaModulo/Wnioski.lean`](lean4/LekcjaModulo/Wnioski.lean) |
| `SafeVerify Kernel Replay` | Independent Lean.Kernel.Environment.replay verifier (`lake exe safeverify`) | [`lean4/narzedzia/SafeVerify.lean`](lean4/narzedzia/SafeVerify.lean) |
| `LanglandsFirstMainLemma (4 modules)` | External Apache-2.0 Hasse-Davenport lift by Fukuhiro Ueda | [`lean4/LanglandsFirstMainLemma/provenance.json`](lean4/LanglandsFirstMainLemma/provenance.json) |
