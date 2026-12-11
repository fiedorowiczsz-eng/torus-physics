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
| [`TorusPhysics.Part6_GaugeSkyrmeAtomsGravity`](lean4/TorusPhysics/Part6_GaugeSkyrmeAtomsGravity.lean) | SU(N) Wilson Loops, 3D Skyrme, Runge-Lenz SO(4) H-Spectrum, Fock S3 Shells (118), PPN Clock Gravity (+4.63%) & QuantumGravity (Bands P10-P12) |
| [`TorusPhysics.Part7_MillenniumAndEmergentConstants`](lean4/TorusPhysics/Part7_MillenniumAndEmergentConstants.lean) | All 7 Clay Millennium Corridors, Domino II (Lagarias/Tijdeman/Baker/sigma(p^k)) & Canonical Physics / Matrix TT Waves (Bands P13-P14) |

## 1b. Wave 2.3 Modular Proof Hierarchy (`TorusPhysics/Branch1..3/`, 24 Files)

| Modular Proof Unit (`TorusPhysics v2`) | Focus & Closed Spec Anchors | File |
|---|---|---|
| `TorusPhysics.Branch1_CarryFree.SkolemSL2Z` | Unconditional order-2 & full `SL(2,ℤ)` decidable Skolem (`Goal_01`) | [`lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean`](lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean) |
| `TorusPhysics.Branch1_CarryFree.CatalanAndLebesgue` | Levi ben Gerson `{2,3}` & Lebesgue `x² + 1 ≠ yⁿ` (`Goal_27`) | [`lean4/TorusPhysics/Branch1_CarryFree/CatalanAndLebesgue.lean`](lean4/TorusPhysics/Branch1_CarryFree/CatalanAndLebesgue.lean) |
| `TorusPhysics.Branch1_CarryFree.AKSHurwitzAndEllipticSkolem` | Polynomial AKS primality, sharp `√5` Hurwitz & elliptic 4-ray Skolem (`Goal_27`) | [`lean4/TorusPhysics/Branch1_CarryFree/AKSHurwitzAndEllipticSkolem.lean`](lean4/TorusPhysics/Branch1_CarryFree/AKSHurwitzAndEllipticSkolem.lean) |
| `TorusPhysics.Branch1_CarryFree.LagariasBakerSkolemAndPNT` | Lagarias `σ(p^k)` & `n=12`, Baker domino, dominant-root Skolem, PNT/Dirichlet/zeta zeros (`Goals 21, 27`) | [`lean4/TorusPhysics/Branch1_CarryFree/LagariasBakerSkolemAndPNT.lean`](lean4/TorusPhysics/Branch1_CarryFree/LagariasBakerSkolemAndPNT.lean) |
| `TorusPhysics.Branch1_CarryFree.FermatAndBSDRankZero` | Unconditional Fermat (`3∣n ∨ 4∣n`, `a⁴±b⁴≠c²`) & BSD rank-0 `E₁/E₂` (`Goal_27`) | [`lean4/TorusPhysics/Branch1_CarryFree/FermatAndBSDRankZero.lean`](lean4/TorusPhysics/Branch1_CarryFree/FermatAndBSDRankZero.lean) |
| `TorusPhysics.Branch2_CarryCollision.SilvermanAndWeilLiWitnesses` | Silverman non-Wieferich (`Goal_13`), Weil–Li `S¹` (`Goal_05`), witness density `½` (`Goal_06`) | [`lean4/TorusPhysics/Branch2_CarryCollision/SilvermanAndWeilLiWitnesses.lean`](lean4/TorusPhysics/Branch2_CarryCollision/SilvermanAndWeilLiWitnesses.lean) |
| `TorusPhysics.Branch2_CarryCollision.LiouvilleFreySzpiroAndMordell` | Liouville (`Goal_03`), Mordell family (`Goal_04`), Frey–Szpiro `⇔ EffectiveAbc` (`Goal_12`) | [`lean4/TorusPhysics/Branch2_CarryCollision/LiouvilleFreySzpiroAndMordell.lean`](lean4/TorusPhysics/Branch2_CarryCollision/LiouvilleFreySzpiroAndMordell.lean) |
| `TorusPhysics.Branch2_CarryCollision.ClayMillenniumCorridors` | Non-vacuous YM, BSD, Navier–Stokes `𝕋³`, Poincaré `S³`, CRT & CM Hodge corridors (`Goals 15–20`) | [`lean4/TorusPhysics/Branch2_CarryCollision/ClayMillenniumCorridors.lean`](lean4/TorusPhysics/Branch2_CarryCollision/ClayMillenniumCorridors.lean) |
| `TorusPhysics.Branch2_CarryCollision.UnaryNoGoAndBezoutWedge` | Track A: LTE tower, monomial-lift no-go & bounded Bézout wedge (`Goal_23`) | [`lean4/TorusPhysics/Branch2_CarryCollision/UnaryNoGoAndBezoutWedge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/UnaryNoGoAndBezoutWedge.lean) |
| `TorusPhysics.Branch2_CarryCollision.DirichletStripAndWeilLi` | Track B: Dirichlet critical strip, `‖gaussSum‖ = √N`, off-line Weil–Li blow-up (`Goal_24`) | [`lean4/TorusPhysics/Branch2_CarryCollision/DirichletStripAndWeilLi.lean`](lean4/TorusPhysics/Branch2_CarryCollision/DirichletStripAndWeilLi.lean) |
| `TorusPhysics.Branch2_CarryCollision.WronskianAndPrimitiveGRH` | `{log p}` independence, integer Mason–Stothers, Reyssat wall, `GRH ⇔ Weil–Li` (`Goal_25`) | [`lean4/TorusPhysics/Branch2_CarryCollision/WronskianAndPrimitiveGRH.lean`](lean4/TorusPhysics/Branch2_CarryCollision/WronskianAndPrimitiveGRH.lean) |
| `TorusPhysics.Branch2_CarryCollision.MumfordNoetherAndSL2CWedge` | Mumford–Noether cancellation, `SL₂(ℂ)` infimum, `Δ_add` defect, Euler `Re>0` (`Goal_26`) | [`lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean) |
| `TorusPhysics.Branch2_CarryCollision.PastenLocalGlobalWedge` | Local radical ideal `(abc/rad)ℤ` vs global Pasten–Leibniz `G(a,b,c)ℤ` (`8ℤ ⊋ 16ℤ`, `Goal_22` / `E130`) | [`lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean) |
| `TorusPhysics.Branch2_CarryCollision.PvsNPWedgeCRTBridge` | Pólya `2×2`/`3×3` `det` vs `perm`, Grenet `7×7` lift (`E131`), `2^k` CRT hypercube & `⌈log₂ N⌉` bisection (`Goal_28`) | [`lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean`](lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson` | `MacierzC`, Landau CHSH (`Goal_07`) & operator Tsirelson SOS `2√2` (`Goal_08`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/MatrixHilbertAndTsirelson.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/MatrixHilbertAndTsirelson.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors` | `SU(2)` Open Problem 43 (`Goal_10`), `SO(4)` Hydrogen (`Goal_09`), Wilson loops & Twistors | [`lean4/TorusPhysics/Branch3_EmergentPhysics/EquatorSU2CoulombAndTwistors.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/EquatorSU2CoulombAndTwistors.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.ClockGravityPPNAndShadow` | `∃!` PPN `(1,1,1)`, horizonless photon sphere & `+4.63%` EHT shadow bracket (`Goal_11`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/ClockGravityPPNAndShadow.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/ClockGravityPPNAndShadow.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.WeinbergKoideAndQuantumInfo` | `3/8 ⇔ N_c=3`, `3/5` sphere, strict `N=3` Koide lock, no-cloning, Robertson, Optical Thm | [`lean4/TorusPhysics/Branch3_EmergentPhysics/WeinbergKoideAndQuantumInfo.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/WeinbergKoideAndQuantumInfo.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.KramersDiracHiggsAndTopology` | Kramers `T²=-I`, `g_s=2`, chiral Dirac, `U(1)/SU(2)` Higgs, Cooper/monopole/Hall | [`lean4/TorusPhysics/Branch3_EmergentPhysics/KramersDiracHiggsAndTopology.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/KramersDiracHiggsAndTopology.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.HurwitzSU3GWAndDerrickSkyrme` | Hurwitz `{1,2,4,8}` vs `16D`, `SU(3)` `4/3`, throat `2`/`16/15`, `2` TT GW modes, `D`-dim Derrick (`Goal_27`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/HurwitzSU3GWAndDerrickSkyrme.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/HurwitzSU3GWAndDerrickSkyrme.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.FourSpaceDiversityAndReferenceClock` | `3+1=4` tetrahedron `(3a/π)arccos(-1/3)`, `K₁,₃` `9/4`, Schur `(3,1)`, `S³ vs S²` internal clock & `CharP 2` `perm = det` (`E137`–`E139`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.PrimordialOscillatorSelfSimulation` | 4-line Cayley quadrature code, interior `3+1D` `τ² = 4‖Ω‖²`, bidirectional `SU(2)` reconstruction & `K`-level nested self-simulation (`E140`–`E141`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.ChemistryMappingsAndFineStructure` | Bidirectional Fock `ℝ³ ↔ S³`, Hopf–KS Coulomb, `O(4)` `sp³` `-1/3`, `S³` Madelung `Z=2..168`, `ℤ/Nℤ` Hückel `4m+2`, AGM `α_geom⁻¹(1/5)` & `α = Z₀/(2R_K)` (`E142`–`E146`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/ChemistryMappingsAndFineStructure.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/ChemistryMappingsAndFineStructure.lean) |
| `TorusPhysics.Branch3_EmergentPhysics.KoideFromGeometryAndBoyleTurokHiggs` | First-principles `ℤ₃` equipartition `Q = 2/3`, `θ₀ = 2/9` lepton mass brackets & `6π⁵`, and Boyle–Turok (`arXiv:2110.06258`) Weyl zero-Higgs `(0,12,36,48)` with composite `Ω(u,v)` (`E147`–`E149`) | [`lean4/TorusPhysics/Branch3_EmergentPhysics/KoideFromGeometryAndBoyleTurokHiggs.lean`](lean4/TorusPhysics/Branch3_EmergentPhysics/KoideFromGeometryAndBoyleTurokHiggs.lean) |
| `TorusPhysics.QuantumGravity (14 modules)` | Quantum Gravity extension: unified `κ ↔ G` action, TT detector `0/4κ² vs 2κ²`, BMV entanglement & `ℓ > 0` core regularization (`E132–E136`) | [`lean4/TorusPhysics/QuantumGravity.lean`](lean4/TorusPhysics/QuantumGravity.lean) |

## 2. Core Formalization & Backwards-Compatibility Modules (`lean4/LekcjaModulo/` & `LanglandsFirstMainLemma/`)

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
| `LekcjaModulo.SkolemDomino` | Backwards-compatibility re-export hub -> `TorusPhysics/Branch{1,2}_*/` (Skolem, Silverman, Liouville/Frey/Mordell, Catalan, AKS/Hurwitz) | [`lean4/LekcjaModulo/SkolemDomino.lean`](lean4/LekcjaModulo/SkolemDomino.lean) |
| `LekcjaModulo.FizykaNoweMosty` | Backwards-compatibility re-export hub -> `TorusPhysics/Branch3_EmergentPhysics/` (Tsirelson, SU(2) chi=1/8, SO(4), PPN, Wilson, Twistors) | [`lean4/LekcjaModulo/FizykaNoweMosty.lean`](lean4/LekcjaModulo/FizykaNoweMosty.lean) |
| `LekcjaModulo.MilenijneMosty` | Backwards-compatibility re-export hub -> `TorusPhysics/Branch{1,2}_*/` (Clay Corridors, Fermat/BSD, Lagarias/PNT/Baker-Skolem) | [`lean4/LekcjaModulo/MilenijneMosty.lean`](lean4/LekcjaModulo/MilenijneMosty.lean) |
| `LekcjaModulo.KorytarzPvsNP` | Backwards-compatibility re-export hub -> `TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean` (Polya 2x2/3x3, 2^k CRT, bisection) | [`lean4/LekcjaModulo/KorytarzPvsNP.lean`](lean4/LekcjaModulo/KorytarzPvsNP.lean) |
| `LekcjaModulo.FizykaStaleZjawiska` | Backwards-compatibility re-export hub -> `TorusPhysics/Branch3_EmergentPhysics/` (Weinberg/Koide/QI, Kramers/Dirac/Higgs, Hurwitz/SU(3)/PPN/Derrick) | [`lean4/LekcjaModulo/FizykaStaleZjawiska.lean`](lean4/LekcjaModulo/FizykaStaleZjawiska.lean) |
| `LekcjaModulo.LabAbcGRH` | Backwards-compatibility re-export hub -> `TorusPhysics/Branch2_CarryCollision/` (Unary no-go, Dirichlet/Weil-Li, Wronskian, Mumford-Noether/SL2(C)) | [`lean4/LekcjaModulo/LabAbcGRH.lean`](lean4/LekcjaModulo/LabAbcGRH.lean) |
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
