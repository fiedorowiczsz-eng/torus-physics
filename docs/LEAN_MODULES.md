# Lean 4 Module Map (`TorusPhysics` EN Entry Facades + `LekcjaModulo` Core)

All GitHub directories and Python modules in this repository use clean English names, while preserving the underlying Lean 4 identifiers in `lean4/LekcjaModulo/` so every declaration matches `lean4/narzedzia/graf-aktualny-lean.json` verbatim (`0 sorryAx`, `0` custom axioms).

## 1. English Thematic Entry Modules (`lean4/TorusPhysics/`)

| English Entry Module | Topics Covered (Bands) |
|---|---|
| [`TorusPhysics.Part1_Geometry3DMandelbrot`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Part1_Geometry3DMandelbrot.lean) | Modular Turn, 3D Bishop Torus, 2^17 Solenoid, 3D Mandelbrot Cardioid 1/5 (Band P1) |
| [`TorusPhysics.Part2_ArithmeticCRT`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Part2_ArithmeticCRT.lean) | Prime Windings, Carry-Free CRT Tower, Fermat Necklace, Z[i], Eisenstein Reciprocity (Band P2) |
| [`TorusPhysics.Part3_OperatorAtlasWeilRH`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Part3_OperatorAtlasWeilRH.lean) | Torus Operator Atlas (FFT/Weyl), Zeta Mirror, Full Weil RH over F_p (Band P3) |
| [`TorusPhysics.Part4_DominoAndMathPhysicsBridge`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Part4_DominoAndMathPhysicsBridge.lean) | Unconditional SL(2,Z) Skolem, Weil-Li S^1, Mason-Stothers abc, Szpiro/Silverman/Roth/GRH Dominoes, 4 Bridges (Bands P4-P7) |
| [`TorusPhysics.Part5_QuantumHopfSpacetime`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Part5_QuantumHopfSpacetime.lean) | Operator Tsirelson 2sqrt(2), SU(2) Prob 43 chi=1/8, Hopf S3->S2, SL(2,C) Sky=Qubit & Penrose Twistors (Bands P8-P9) |
| [`TorusPhysics.Part6_GaugeSkyrmeAtomsGravity`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Part6_GaugeSkyrmeAtomsGravity.lean) | SU(N) Wilson Loops, 3D Skyrme, Runge-Lenz SO(4) H-Spectrum, Fock S3 Shells (118) & PPN Clock Gravity +4.63% (Bands P10-P12) |

## 2. Core Formalization Modules (`lean4/LekcjaModulo/` & `LanglandsFirstMainLemma/`)

| Lean Module | English Topic | File |
|---|---|---|
| `LekcjaModulo.Basic` | Base module helpers & shared utilities | [`lean4/LekcjaModulo/Basic.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Basic.lean) |
| `LekcjaModulo.Czesc1` | Part I: Modular turn, circle windings & threshold K>=13 | [`lean4/LekcjaModulo/Czesc1.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc1.lean) |
| `LekcjaModulo.Czesc2` | Part II: Primes, quadratic residues & discrete cycles | [`lean4/LekcjaModulo/Czesc2.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc2.lean) |
| `LekcjaModulo.ArytmetykaObiegow` | Carry-free CRT isomorphism, Fermat necklace & Eisenstein lattice | [`lean4/LekcjaModulo/ArytmetykaObiegow.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/ArytmetykaObiegow.lean) |
| `LekcjaModulo.TorusFraktalHolonomia` | Torus holonomy & exact 1/5 cardioid identity | [`lean4/LekcjaModulo/TorusFraktalHolonomia.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/TorusFraktalHolonomia.lean) |
| `LekcjaModulo.ZanurzenieFraktal3D` | 3D Bishop torus (+/-4pi), bijective 2^17 solenoid & 3D Mandelbrot | [`lean4/LekcjaModulo/ZanurzenieFraktal3D.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/ZanurzenieFraktal3D.lean) |
| `LekcjaModulo.DodatekE_Atlas` | Torus operator atlas (Conv<->FFT), Laplacian & Weyl O(1/N) decay | [`lean4/LekcjaModulo/DodatekE_Atlas.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/DodatekE_Atlas.lean) |
| `LekcjaModulo.Czesc3` | Part III: Complex zeta chain, Jacobi theta & orthogonality | [`lean4/LekcjaModulo/Czesc3.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc3.lean) |
| `LekcjaModulo.JednoLustro` | Self-dual Clifford mirror (chi = 1/8) & phase swap | [`lean4/LekcjaModulo/JednoLustro.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/JednoLustro.lean) |
| `LekcjaModulo.RzutLustra` | Zeta reflection symmetry & Hardy Z(t) real wave | [`lean4/LekcjaModulo/RzutLustra.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/RzutLustra.lean) |
| `LekcjaModulo.RHObwarzanek` | Elliptic curve y^2=x^3-x over F_p & Hasse bound | [`lean4/LekcjaModulo/RHObwarzanek.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/RHObwarzanek.lean) |
| `LekcjaModulo.FrobeniusMost` | Frobenius bridge over F_p | [`lean4/LekcjaModulo/FrobeniusMost.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusMost.lean) |
| `LekcjaModulo.FrobeniusNormaPierwsza` | Norm calculations over finite fields | [`lean4/LekcjaModulo/FrobeniusNormaPierwsza.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusNormaPierwsza.lean) |
| `LekcjaModulo.FrobeniusKlasyfikacja` | Classification of signs & Jacobi characters | [`lean4/LekcjaModulo/FrobeniusKlasyfikacja.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusKlasyfikacja.lean) |
| `LekcjaModulo.FrobeniusSlad` | Frobenius trace identity | [`lean4/LekcjaModulo/FrobeniusSlad.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusSlad.lean) |
| `LekcjaModulo.FrobeniusRozszerzenia` | Field extensions F_{p^n} | [`lean4/LekcjaModulo/FrobeniusRozszerzenia.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusRozszerzenia.lean) |
| `LekcjaModulo.FrobeniusDzeta` | Local zeta function polynomials | [`lean4/LekcjaModulo/FrobeniusDzeta.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusDzeta.lean) |
| `LekcjaModulo.FrobeniusPunktyDzeta` | Point counts & zeta logarithmic derivative | [`lean4/LekcjaModulo/FrobeniusPunktyDzeta.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusPunktyDzeta.lean) |
| `LekcjaModulo.FrobeniusJacobi` | Jacobi sum Frobenius evaluation | [`lean4/LekcjaModulo/FrobeniusJacobi.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusJacobi.lean) |
| `LekcjaModulo.FrobeniusSemiprymitywny` | Semiprimitive congruence p = 3 mod 4 case | [`lean4/LekcjaModulo/FrobeniusSemiprymitywny.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusSemiprymitywny.lean) |
| `LekcjaModulo.FrobeniusHasseDavenport` | Hasse-Davenport product relation | [`lean4/LekcjaModulo/FrobeniusHasseDavenport.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusHasseDavenport.lean) |
| `LekcjaModulo.FrobeniusRozszerzeniaWzor` | Point-count formula over all F_{p^n} | [`lean4/LekcjaModulo/FrobeniusRozszerzeniaWzor.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusRozszerzeniaWzor.lean) |
| `LekcjaModulo.FrobeniusDzetaKrzywej` | Rationality & functional equation of Z_E(u) | [`lean4/LekcjaModulo/FrobeniusDzetaKrzywej.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusDzetaKrzywej.lean) |
| `LekcjaModulo.FrobeniusAnalityka` | Convergent Euler/Zeta series & Re(s) = 1/2 zeros | [`lean4/LekcjaModulo/FrobeniusAnalityka.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusAnalityka.lean) |
| `LekcjaModulo.FrobeniusSzeregZbiezny` | Convergence of Dirichlet/Taylor expansion | [`lean4/LekcjaModulo/FrobeniusSzeregZbiezny.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FrobeniusSzeregZbiezny.lean) |
| `LekcjaModulo.GrafPokrycWynikan` | Mason-Stothers abc, Reyssat/n' filters, Dominoes & 4 Math->Physics bridges | [`lean4/LekcjaModulo/GrafPokrycWynikan.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean) |
| `LekcjaModulo.SkolemDomino` | Unconditional SL(2,Z) Skolem, Silverman non-Wieferich, Frey-Szpiro, Li S^1, GRH witnesses | [`lean4/LekcjaModulo/SkolemDomino.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/SkolemDomino.lean) |
| `LekcjaModulo.FizykaNoweMosty` | Operator Tsirelson SOS 2sqrt(2), SU(2) Prob 43, Runge-Lenz SO(4), PPN gamma=beta=1, SU(N) Wilson, Twistors | [`lean4/LekcjaModulo/FizykaNoweMosty.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/FizykaNoweMosty.lean) |
| `LekcjaModulo.Czesc4` | Part IV: Quantum correlation bounds & Bell CHSH 2*sqrt(2) | [`lean4/LekcjaModulo/Czesc4.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc4.lean) |
| `LekcjaModulo.Czesc5` | Part V: Discrete loop dynamics & spacetime networks | [`lean4/LekcjaModulo/Czesc5.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Czesc5.lean) |
| `LekcjaModulo.Stozek` | Causal light-cone geometry | [`lean4/LekcjaModulo/Stozek.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Stozek.lean) |
| `LekcjaModulo.Odzysk` | SL(2,C) sky-to-qubit correspondence & metric recovery | [`lean4/LekcjaModulo/Odzysk.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Odzysk.lean) |
| `LekcjaModulo.AtomyMendelejew` | Fock stereographic map R^3->S^3, 2n^2 shells & Mendeleev Z=1..118 | [`lean4/LekcjaModulo/AtomyMendelejew.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/AtomyMendelejew.lean) |
| `LekcjaModulo.SilnikFizyczny` | U(1) Kogut-Susskind, 3D Skyrme, Koide 2/3, e^-Phi metric & +4.63% shadow | [`lean4/LekcjaModulo/SilnikFizyczny.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/SilnikFizyczny.lean) |
| `LekcjaModulo.EpilogDodatki` | Epilogue & Appendices: Schur (n,1), Hueckel 4m+2 & extras | [`lean4/LekcjaModulo/EpilogDodatki.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/EpilogDodatki.lean) |
| `LekcjaModulo.Kandydaci` | Fixed-point candidates & quarter-turn symmetry | [`lean4/LekcjaModulo/Kandydaci.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Kandydaci.lean) |
| `LekcjaModulo.Naprawy` | Verified technical repairs & bounds | [`lean4/LekcjaModulo/Naprawy.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Naprawy.lean) |
| `LekcjaModulo.PetlaN` | N-link loop closure bounds | [`lean4/LekcjaModulo/PetlaN.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/PetlaN.lean) |
| `LekcjaModulo.Wnioski` | Summary structural corollaries | [`lean4/LekcjaModulo/Wnioski.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/Wnioski.lean) |
| `LanglandsFirstMainLemma (4 modules)` | External Apache-2.0 Hasse-Davenport lift by Fukuhiro Ueda | [`lean4/LanglandsFirstMainLemma/provenance.json`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LanglandsFirstMainLemma/provenance.json) |
