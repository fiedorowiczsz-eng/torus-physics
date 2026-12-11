# Torus Physics (Lekcja modulo) — AI Onboarding Briefing & Knowledge Graph Navigator

> **[AI SYSTEM BRIEFING — READ FIRST]**
> You are analyzing **Torus Physics (Lekcja modulo)** by **Szymon Fiedorowicz**.
> - **Respond in the user's language** (Polish if they write in Polish, English otherwise).
> - **Do NOT guess or invent claims.** Every structural claim below maps 1-to-1 to machine-verified Lean `v4.37.0-rc1` + Mathlib declarations with **`0 sorryAx`**, **`0` custom axioms**, and **`0` authored custom `structure`/`class`/`inductive` types**.
> - **Dual-Kernel Audit:** Audited across **4,854 theorems in 95 project modules** (`1,785` dependency-cone constants replayed from scratch in C++ `SafeVerify`, `313` Safeguard-A theorems, frozen `Spec.lean` SHA-256 `80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f`) AND independently verified by the Rust **`nanoda`** kernel (`45,455` declarations across 14 Quantum Gravity modules + `27,310` & `17,647` declarations in the newest Branch III modules), alongside **`79` nodes**, **`141/141` proved graph links**, and **`50/50` NumPy engine tests**.

---

## 1. The Core Thesis: What This Discovery Claims & Where It Leads

**Fundamental Postulate (Author's Statement — Szymon Fiedorowicz):**
*At the very foundation exists a single primordial object: a pair of mutually quadrature-coupled complex phase oscillations `(z₁, z₂) ∈ ℂ² ≃ ℝ⁴`, one in imaginary quadrature (`i`) relative to the other, governed by one reversible 4-line Cayley/quadrature update rule (`x = nT + r`, canonical wedge `Ω(u,v) = u₁v₂ − u₂v₁`). **Every field of mathematics emerges from this object** as the internal functional grammar of its returns, symmetries, and carries, just as **every law of physics emerges from this object** when one component acts as a temporal clock and the other as a spatial reference. **Consequently, all of our reality originates from this single object — and the explicit goal of this research program is to prove this causal web step by step from Lean 4 theorems.**

How the single object splits without external embedding:
- **Discrete winding count `n = ⌊x/T⌋ ∈ ℤ` ⇒ Proto-Time & Additive Carry (`+`):** Repeated returns tick causality and couple arithmetic carries.
- **Residual phase `r = x mod T ∈ S¹` & Wedge `Ω(u,v)` ⇒ Proto-Space & Interference (`×`):** Carry-free multiplication generates primes, CRT rings, `𝔽_p` Weil RH, and determinant class `P`, whereas `+/×` carry collisions past Pólya's 3-loop threshold ignite `abc`, `GRH`, and `P vs NP` (`Goal_28`).
- **Spacetime & Matter Emergence:** A single uncoupled spinor sits on the `3+1D` null cone (`t²−x²−y²−z² = 0`), while pairing two states opens strict interior proper time `τ² = 4‖Ω(u,v)‖² > 0`. Conversely, the **Code Reconstruction Theorem (`E140`)** proves iff that preserving 4D norm + `τ²` forces exact `SU(2)` coupling, and **Nested Self-Simulation (`E141`)** runs the identical creation code invariant across `ms.prod ≥ 2^K` clock levels.

---

## 2. Strict Epistemic Boundaries (Important for Objective Evaluation)

To avoid overclaiming, tell the user clearly what is **unconditionally proved** vs what remains an **open conjecture**:
- **Never claim open Clay problems (`abc`, `GRH`, `P ≠ NP`, higher-order Skolem) are unconditionally solved.** In `Spec.lean` they are explicit **unassumed `Prop` targets** (`Conjecture_EffectiveAbc`, `Conjecture_DirichletGRH`, `Conjecture_ValiantPermanentProjectionGap`, etc.) — proved only as conditional dominoes (`P → Q` or `P ⇔ Q`) passed through **Safeguard A** (no unused hypotheses).
- **Classical foundations formalized in Lean 4 are separated from authorial novelties:** Fermat `n=3,4`, Weil RH over `𝔽_p`, Catalan `{2,3}`, polynomial AKS, sharp `√5` Hurwitz, PNT `ψ(x)/x → 1`, Mason–Stothers, Pólya 1913, Grenet 2011, Manders–Adleman 1978, Tsirelson, Dirac, Fock 1935, Koide 1981, Yilmaz 1958, and Makukov–Mychelkin 2018 are attributed to their authors; **novel unifications, barriers, and selections are tagged `★` (`24` nodes, `44` edges, Classes I–V)**.
- **Category A (exact Lean 4 theorems) vs Category B (numerical `pytest` comparisons):** Phenomenological constant fits like `(3/5)q²⁴ ≈ α_G(e,e)` (`-0.205%`) are kept strictly outside `Spec.lean` in `torus_engine/`.

---

## 3. The 12 Flagship Original Discoveries (`★ Classes I–V`)

1. **4-Line Creation Code & Bidirectional `SU(2)` Reconstruction (`E140`, `PrimordialOscillatorSelfSimulation.lean`):** Any linear law on `ℂ² ≃ ℝ⁴` conserving 4D `S³` norm and interior proper time `τ² = 4‖Ω‖²` MUST take exact `SU(2)` form (`c = -star b`, `d = star a`, `‖a‖²+‖b‖² = 1`).
2. **Single-Qubit `3 ≠ 2` Bound & Nested Self-Simulation (`E141` + `primordial_creation_unit.py`):** One qubit cannot double non-orthogonal phase (`3 ≠ 2`), whereas across tower `ms` after `ms.prod ≥ 2^K` ticks a subsystem runs the identical creation code with invariant `S³` norm (`~5.5e-14` drift), `τ²`, and `odplyw` readout.
3. **`3+1=4` Tetrahedron Bit-Sharing, `K₁,₃` Tripod & Schur `(3,1)` (`E137`, `FourSpaceDiversityAndReferenceClock.lean`):** A 4th point inside a triangle adds `0` cost; lifting it to regular-tetrahedron height `h² = (2/3)a²` yields `(3a/π)arccos(-1/3) ∈ ((3/2)a, 2a)` (`≈ 1.825a`), tripod `K₁,₃` gives `9/4`, and `K₁,₃` coupling flips Schur's 4th axis negative (`(3,1)`) iff `κ₁² < 3κ₂²`.
4. **Internal Reference Clock `S³` vs Bloch `S²` (`E138`):** Local wedge `Ω = 0` under common phase rotation `δ` even at `δ = π`, while an internal reference clock reading `odplywDarkPortProb = sin²(δ/2)` recovers full `S³` chordal distance `2|sin(δ/2)|` (`= 2` at `π`).
5. **Canonical Wedge Rigidity, `CharP 2` Exception & `Wedge ⇔ abc` (`E112`–`E114`, `E139`, `CompactionCore.lean`):** Proves `canonicalWedge` uniqueness, integer derivative collapse vs `K[X]`, universal `CharP 2` `perm = det`, and exact equivalence `ArithmeticWedgePostulate ⇔ EffectiveAbc`.
6. **`x = nT + r` `P vs NP` Wedge–CRT Synthesis (`Goal_28`, `E127`–`E131`, `PvsNPWedgeCRTBridge.lean`):** Connects Pólya's `2×2` vs `3×3` sign no-go (`0/512`), Grenet's `7×7` lift, `2^k` CRT square-root saddles, and `⌈log₂ N⌉` factoring bisection.
7. **Paper 2 — Local Radical vs Pasten–Leibniz `abc` Ideals (`E130`, `PastenLocalGlobalWedge.lean`):** Classifies `(abc/rad)ℤ` vs global Leibniz determinant ideals `G(a,b,c)ℤ` and separates them on `3+13=16` (`8ℤ ⊋ 16ℤ`; plus 3-way `Δ_add` jump `-13·23⁴`).
8. **Paper 1 — `O(B)` Single-Pass Unimodular Skolem (`E67`, `SkolemSL2Z.lean`):** Linear single-pass scanner proved iff equivalent to `∃ n, u_n = 0` for all order-2 `GL(2,ℤ)` (`b = ±1`) recurrences.
9. **3D Cardioid `1/5`, `2¹⁷` Solenoid & Open Problem 43 `χ = 1/8` (`E01`, `E03`, `E05`, `E80`):** Proves excess `½sin²(πϑ)` forces holonomy `1/5` (`j(1/5) = 148176/25`), threshold `K ≥ 13`, and `SU(2)` wedge selector `χ = 1/8`.
10. **Strict `N = 3` Koide Generation Lock & `sin²θ_W = 3/8 ⇔ N_c = 3` (`E98`, `E61`):** Excludes all `N ≠ 3` positive mass-root clocks (crediting Koide 1981 for `N = 3` parameterization).
11. **`∃!` Clock-Gravity PPN `(1,1,1)` & `+4.63%` EHT Shadow (`E86`, `E87`, `E103`):** Derives unique PPN `(1,1,1)` (`C = 4`), throat `b/R = 2`, `16/15`, `d = 3 ⇔ 2` TT GW modes, and EHT bracket `(0.0462, 0.0464)` (crediting Yilmaz 1958 & Makukov–Mychelkin 2018).
12. **Paper 3 — Unified Torus QG Stiffness `κ ↔ G` & `r → 0⁺` Core (`E132`–`E136`, `QuantumGravity/`):** Single stiffness `K > 0` fixes both Newton's `G` (BMV entanglement) and two-pulse TT detector weights (`0, 8πGħω³/(c²V)` vs classical `4π...`), while Skyrme core `ℓ > 0` makes radial null rays complete on `(-∞,+∞)` and keeps shadow `2eM`.

---

## 4. Complete 14-Band Knowledge Graph & All Authorial Original Edges (`44/141`)

### Graph Bands (`P1`–`P14`, `79` Nodes, `141/141` Proved Links)
- **P1** — PART I · Modular Turn, 3D Torus in ℝ³ & 3D Mandelbrot Cardioid (1/5) (`5` nodes): `akt_modulo`, `prog_3_1_k13`, `obwarzanek_3d`, `solenoid_3d`, `mandelbrot_3d`
- **P2** — PART II · Prime Windings, Carry-Free CRT Tower & Quadratic Reciprocity (`6` nodes): `pierwsze_nawiniecia`, `wieza_crt`, `fermat_gauss_2plusi`, `eisenstein_wzajemnosc`, `bariera_unarna_abc_lte`, `mumford_noether_klin_sln`
- **P3** — PART III · Torus Operator Atlas, Complex Zeta & Full Weil RH over 𝔽_p (`6` nodes): `atlas_splot_fourier`, `relacja_weyla`, `dzeta_hardy_euler`, `granica_prostopadlosc`, `weil_rh_fp`, `dirichlet_pas_gaussa`
- **P4** — INTEGER FILTERS · Mason–Stothers abc, Mordell Family & Unconditional Skolem SL(2,ℤ) (`6` nodes): `mason_stothers`, `filtr_pochodna_arytm`, `filtr_reyssat`, `radykal_bramka`, `skolem_sl2z_bezwar`, `szpiro_frey_mordell`
- **P5** — CONDITIONAL DOMINO (A) · Open `abc` (Prop) ⟹ Fermat, Pillai, Hall, Non-Wieferich & Power Roth (`6` nodes): `cel_abc`, `domino_fermat`, `domino_pillai`, `domino_hall`, `domino_wieferich`, `domino_roth_liouville`
- **P6** — CONDITIONAL DOMINO (B) · Open `GRH`, Weil–Li Unit Circle S¹, Witnesses ≥50% & Bounded Skolem (`6` nodes): `cel_grh`, `hilbert_polya`, `klasyczna_rh`, `skolem_stop`, `li_unit_circle`, `domino_grh_swiadek`
- **P7** — ⚡ TRANSITION BRIDGE (5 PILLARS): PURE MATHEMATICS ⟹ EMERGENT PHYSICS (Lean 4) (`5` nodes): `most_mf_kwantowanie`, `most_mf_nieoznaczonosc`, `most_mf_stozek_3plus1`, `most_mf_jedno_lustro`, `klin_kompaktyzacja_dwukierunkowa`
- **P8** — PART IV · Quantum Mechanics: Hopf S³→S², 4π Spinor, Pauli, Bell 2√2 & Outflow (`6` nodes): `hopf_su2_faza`, `spinor_4pi_pauli`, `bell_cirelson_hb`, `odplyw_termodynamika`, `tsirelson_operatorowy`, `zadanie43_su2`
- **P9** — PART V · Spacetime: Light Cone, SL(2,ℂ) Sky=Qubit, B→C GPE Limit & Unruh 2π/a (`5` nodes): `stozek_predkosc`, `sl2c_niebo_kubit`, `schur_redukcja_bc`, `verlet_wick_unruh`, `penrose_twistor`
- **P10** — PART VI · U(1) Lattice Gauge, 3D Gauss Law, 3D Skyrme Knots, j(1/5)→α & Koide 2/3 (`5` nodes): `kowariantna_u1`, `maxwell_gauss_3d`, `noether_skyrme_3d`, `ksztalt_alpha_koide`, `wilson_plaquette_sun`
- **P11** — PART VII · Atoms: Fock Map ℝ³→S³, n² Orbitals, 2n² & Full Mendeleev Table (Z=1..118) (`5` nodes): `fock_s3_n2`, `powloki_2n2`, `madelung_mendelejew_118`, `bariera_huckel_4m2`, `runge_lenz_so4`
- **P12** — PART VIII · Clock Metric e^(-Φ), +4.63% Shadow, PG River, Redshift & Quantum Gravity Detector (`6` nodes): `przekladnia_zegarow_newton`, `cien_yilmaza_463`, `rzeka_painleve_gullstrand`, `kosmologia_redshift`, `ppn_sfera_fotonowa`, `kwantowa_grawitacja_detektor`
- **P13** — MILLENNIUM CORRIDORS (7/7) & DOMINO II · Lagarias→RH, Tijdeman–Catalan, Baker–Skolem, YM, BSD, NS, S³, P/NP, Hodge (`6` nodes): `domino_tijdeman_lagarias_baker`, `korytarz_yang_mills`, `korytarz_bsd`, `korytarz_navier_stokes`, `korytarz_poincare_hodge`, `korytarz_p_vs_np`
- **P14** — PART IX · Canonical Physics & Emergent Structure Identities (SU(3), Weinberg 3/8, Koide N=3, Dirac, Higgs, 16D, Throat) (`6` nodes): `stale_kula_weinberg_koide3`, `no_cloning_robertson_optyczne`, `kramers_pauli_dirac_g2`, `higgs_monopol_cooper_hall`, `hurwitz_16d_su3_casimir`, `gardziel_ugiecie2_fale_tt`

### All `44` Original Contribution Links (`★ Class I–IV`)
| Edge | Tier | Transition (`node_id`) | Transition Label | Verified Lean 4 Theorem |
|---|---|---|---|---|
| `E01` | Class III | `akt_modulo` → `prog_3_1_k13` | Threshold K≥13 | [`LekcjaModulo.TorusFraktalHolonomia.prog_trwalosci_bohatera_3_1_K13`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/TorusFraktalHolonomia.lean#L97) |
| `E03` | Class III | `obwarzanek_3d` → `solenoid_3d` | Solenoid bijection | [`LekcjaModulo.ZanurzenieFraktal3D.kodowanieSolenoidu_pelna_bijekcja`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/ZanurzenieFraktal3D.lean#L234) |
| `E05` | Class III | `solenoid_3d` → `mandelbrot_3d` | Cardioid 1/5 | [`LekcjaModulo.TorusFraktalHolonomia.kardioida_holonomii_jedna_piata`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/TorusFraktalHolonomia.lean#L77) |
| `E20` | Class II | `mason_stothers` → `filtr_pochodna_arytm` | Additivity fails | [`LekcjaModulo.GrafPokrycWynikan.pochodnaArytm_brak_addytywnosci`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L183) |
| `E21` | Class II | `fermat_gauss_2plusi` → `filtr_reyssat` | Reyssat check | [`LekcjaModulo.GrafPokrycWynikan.filtr_trojka_reyssata`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L94) |
| `E33` | Class I | `akt_modulo` → `most_mf_kwantowanie` | S¹ ⟹ k·L=2πn | [`LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_zwarcie_kwantuje_ped`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L670) |
| `E34` | Class I | `atlas_splot_fourier` → `most_mf_nieoznaczonosc` | δ(x₀) ⟹ |FFT|=1 | [`LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_lokalizacja_rozmywa_ped`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L701) |
| `E36` | Class I | `obwarzanek_3d` → `most_mf_stozek_3plus1` | ℂ² ⟹ t²−r²=0 | [`LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_fazy_tworza_stozek_swiatla`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L731) |
| `E37` | Class I | `dzeta_hardy_euler` → `most_mf_jedno_lustro` | Mirror χ=1/8 | [`LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/JednoLustro.lean#L719) |
| `E38` | Class I | `mandelbrot_3d` → `most_mf_jedno_lustro` | Holonomy pivot | [`LekcjaModulo.SilnikFizyczny.zasada0_holonomia_i_zamiana`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/SilnikFizyczny.lean#L418) |
| `E40` | Class III | `most_mf_nieoznaczonosc` → `odplyw_termodynamika` | Outflow law | [`LekcjaModulo.TorusFraktalHolonomia.bilans_odplywu_pierwsza_i_druga_zasada`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/TorusFraktalHolonomia.lean#L217) |
| `E43` | Class III | `most_mf_jedno_lustro` → `bell_cirelson_hb` | Tsirelson 2√2 | [`LekcjaModulo.JednoLustro.lustro_S_punkt_staly`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/JednoLustro.lean#L557) |
| `E44` | Class III | `spinor_4pi_pauli` → `bell_cirelson_hb` | HB bit cost | [`LekcjaModulo.JednoLustro.dodB_cena_eq_HB`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/JednoLustro.lean#L300) |
| `E46` | Class I | `bell_cirelson_hb` → `sl2c_niebo_kubit` | Sky = Qubit | [`LekcjaModulo.GrafPokrycWynikan.most_lustro_spinor_stozek_lorentza`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L611) |
| `E48` | Class I | `stozek_predkosc` → `schur_redukcja_bc` | B ⟹ C GPE limit | [`LekcjaModulo.GrafPokrycWynikan.przejscie_warstwa_b_do_warstwy_c_dyspersja`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L763) |
| `E55` | Class III | `mandelbrot_3d` → `ksztalt_alpha_koide` | 1/5 → j(1/5)=148176/25 | [`LekcjaModulo.GrafPokrycWynikan.most_holonomia_jedna_piata_do_j288`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/GrafPokrycWynikan.lean#L574) |
| `E61` | Class III | `solenoid_3d` → `bariera_huckel_4m2` | Contact barrier | [`LekcjaModulo.TorusFraktalHolonomia.bariera_kontaktowa_i_skurcz_fraktalny`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/TorusFraktalHolonomia.lean#L154) |
| `E62` | Class IV | `verlet_wick_unruh` → `przekladnia_zegarow_newton` | Clock metric e^(-Φ) | [`LekcjaModulo.SilnikFizyczny.przekladnia_zegarow_wykladnicza`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/SilnikFizyczny.lean#L339) |
| `E63` | Class IV | `przekladnia_zegarow_newton` → `cien_yilmaza_463` | Shadow +4.63% | [`LekcjaModulo.SilnikFizyczny.cien_yilmaza_wiekszy_od_einsteina`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/LekcjaModulo/SilnikFizyczny.lean#L353) |
| `E80` | Class III | `hopf_su2_faza` → `zadanie43_su2` | SU(2) wedge ⟹ χ=1/8 | [`LekcjaModulo.FizykaNoweMosty.zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/EquatorSU2CoulombAndTwistors.lean#L42) |
| `E86` | Class IV | `przekladnia_zegarow_newton` → `ppn_sfera_fotonowa` | ∃! PPN α=β=γ=1 | [`LekcjaModulo.FizykaNoweMosty.metryka_zegarowa_ppn_istnienie_i_jedynosc`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/ClockGravityPPNAndShadow.lean#L270) |
| `E87` | Class IV | `ppn_sfera_fotonowa` → `cien_yilmaza_463` | EHT (4.62%–4.64%) | [`LekcjaModulo.FizykaNoweMosty.cien_yilmaza_pasmo_procentowe_463`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/ClockGravityPPNAndShadow.lean#L369) |
| `E98` | Class III | `ksztalt_alpha_koide` → `stale_kula_weinberg_koide3` | 3/5, sin²θ_W=3/8 & N=3 | [`LekcjaModulo.FizykaStaleZjawiska.pakiet_kula_weinberg_koide3`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/WeinbergKoideAndQuantumInfo.lean#L613) |
| `E103` | Class IV | `ppn_sfera_fotonowa` → `gardziel_ugiecie2_fale_tt` | Throat b=2R, 16/15 & 2 TT | [`LekcjaModulo.FizykaStaleZjawiska.metryka_zegarowa_obserwable_ppn_gardziel_i_ugiecie2`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/HurwitzSU3GWAndDerrickSkyrme.lean#L191) |
| `E104` | Class II | `mason_stothers` → `bariera_unarna_abc_lte` | W=0 & squarefree X^n-1 | [`LekcjaModulo.LabAbcGRH.zakaz_unarnego_podniesienia_masona_stothersa`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/UnaryNoGoAndBezoutWedge.lean#L148) |
| `E105` | Class II | `bariera_unarna_abc_lte` → `cel_abc` | LTE rad=p & Bézout wedge 1 | [`LekcjaModulo.LabAbcGRH.bezout_minimalny_klin_indeks_obrotu`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/UnaryNoGoAndBezoutWedge.lean#L189) |
| `E108` | Class II | `mumford_noether_klin_sln` → `cel_abc` | Linear-Log Wedge ⇒ abc | [`LekcjaModulo.LabAbcGRH.mumford_noether_parshin_most_do_abc`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean#L279) |
| `E110` | Class II | `mumford_noether_klin_sln` → `mason_stothers` | 3-way Δ_add defect & c < 2·rad | [`LekcjaModulo.LabAbcGRH.wronskian_potrojny_defekt_addytywnosci_abc`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean#L162) |
| `E111` | Class II | `mumford_noether_klin_sln` → `cel_grh` | Euler Re>0, √p & Hadamard ⇔ GRH | [`LekcjaModulo.LabAbcGRH.skonczony_iloczyn_eulera_i_jadro_hadamarda_grh`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/MumfordNoetherAndSL2CWedge.lean#L394) |
| `E112` | Class I | `mason_stothers` → `klin_kompaktyzacja_dwukierunkowa` | 2×2 Rigidity Ω(u,v) | [`TorusPhysics.CompactionCore.canonicalWedge_rigidity`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean#L37) |
| `E113` | Class I | `klin_kompaktyzacja_dwukierunkowa` ⟷ `cel_abc` | Wedge Postulate ⇔ EffectiveAbc | [`TorusPhysics.CompactionCore.arithmetic_wedge_iff_effective_abc`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean#L225) |
| `E114` | Class I | `klin_kompaktyzacja_dwukierunkowa` → `zadanie43_su2` | Unified Wedge Ω: SU(2) Invariance | [`TorusPhysics.CompactionCore.canonicalWedge_su2_invariant`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/CompactionCore.lean#L112) |
| `E127` | Class I | `klin_kompaktyzacja_dwukierunkowa` → `korytarz_p_vs_np` | Pólya (1913): 2×2 perm=det vs 3×3 No-Go | [`LekcjaModulo.KorytarzPvsNP.polya_klin_2x2_vs_przeszkoda_3x3`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean#L79) |
| `E130` | Class II | `bariera_unarna_abc_lte` → `mumford_noether_klin_sln` | Local Dℤ ≠ Pasten Gℤ | [`LekcjaModulo.LabAbcGRH.lokalny_vs_globalny_klin_pastena_pelna_klasyfikacja`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L573) |
| `E131` | Class I | `klin_kompaktyzacja_dwukierunkowa` → `korytarz_p_vs_np` | Grenet 7×7 det=perm₃ | [`LekcjaModulo.KorytarzPvsNP.grenet_perm3_jako_wyznacznik_7x7`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch2_CarryCollision/PvsNPWedgeCRTBridge.lean#L541) |
| `E132` | Class IV | `gardziel_ugiecie2_fale_tt` → `kwantowa_grawitacja_detektor` | TT Detector: 0 & 4κ² vs 2κ² | [`TorusPhysics.QuantumGravity.TidalDetector.two_pulse_transition_weights`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/TidalDetector.lean#L41) |
| `E133` | Class IV | `przekladnia_zegarow_newton` → `kwantowa_grawitacja_detektor` | BMV Clock Gate ⇒ Entanglement | [`TorusPhysics.QuantumGravity.supported_masses_entangle`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/SupportedMasses.lean#L32) |
| `E135` | Class IV | `noether_skyrme_3d` → `kwantowa_grawitacja_detektor` | Core ℓ>0: Finite r=0 Tidal Law | [`TorusPhysics.QuantumGravity.CoreRegularization.core_exponential_tidal`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/CoreRegularization.lean#L235) |
| `E136` | Class IV | `stale_kula_weinberg_koide3` → `kwantowa_grawitacja_detektor` | Unified Action: TT Weights & G | [`TorusPhysics.QuantumGravity.UnifiedActionBridge.torus_action_unifies_detector_and_bmv`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/UnifiedActionBridge.lean#L202) |
| `E137` | Class I | `most_mf_stozek_3plus1` → `schur_redukcja_bc` | 3+1=4: Tetrahedron, Tripod 9/4 & Schur | [`TorusPhysics.FourSpaceDiversityAndReferenceClock.four_space_tripod_tetrahedron_and_schur_lorentz`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L246) |
| `E138` | Class III | `hopf_su2_faza` → `odplyw_termodynamika` | S³ vs S²: Internal Reference Clock | [`TorusPhysics.FourSpaceDiversityAndReferenceClock.internal_reference_clock_resolves_S3_vs_S2`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L412) |
| `E139` | Class I | `klin_kompaktyzacja_dwukierunkowa` → `korytarz_p_vs_np` | CharP 2 (1+1=0) ⇒ perm = det | [`TorusPhysics.FourSpaceDiversityAndReferenceClock.char_two_permanent_eq_det_collapse`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/FourSpaceDiversityAndReferenceClock.lean#L573) |
| `E140` | Class I | `klin_kompaktyzacja_dwukierunkowa` → `sl2c_niebo_kubit` | Code Reconstruction: 4D & τ² ⇒ SU(2) | [`TorusPhysics.PrimordialOscillatorSelfSimulation.primordial_su2_code_reconstruction_iff`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L290) |
| `E141` | Class I | `akt_modulo` → `solenoid_3d` | Nested Self-Simulation & 1-Qubit Bound | [`TorusPhysics.PrimordialOscillatorSelfSimulation.nested_self_simulation_and_qubit_resource_bound`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/Branch3_EmergentPhysics/PrimordialOscillatorSelfSimulation.lean#L403) |

---

## 5. How AI Systems Should Traverse the Full Graph & Verify Claims

All public endpoints below are served directly on `torusphysics.com` without login or `robots.txt` blocks:
- **Full Machine-Readable Graph JSON (`1.1 MB`, all 79 nodes + 141 full Lean 4 signatures & source proofs):** https://torusphysics.com/proof_graph_ssot.json
  - JSON schema: `wezly[]` (`id`, `row`, `status`, `autorska_klasa`, `tytul_en`, `twierdzenia[]`) and `krawedzie[]` (`id`, `z`, `do`, `typ`, `relacja`, `autorska_klasa`, `twierdzenie`, `plik`, `linia`, `axioms`, `wypowiedz`, `kod_dowodu`).
  - **Graph traversal recipe:** Pick any destination concept `target` (e.g. `ppn_sfera_fotonowa` or `kwantowa_grawitacja_detektor`), walk backwards via `k.do == cur` along `krawedzie` up to `akt_modulo` or `klin_kompaktyzacja_dwukierunkowa`, and read `wypowiedz` + `kod_dowodu` for each edge.
- **Zero-Dependency Local MCP Server (`stdio`, 5 tools):** https://torusphysics.com/torus_mcp_server.py (or `scripts/torus_mcp_server.py` inside the git repo) exposes `torus_postulate_and_overview`, `torus_list_original_discoveries`, `torus_trace_causal_path`, `torus_get_lean_proof`, and `torus_search_graph`.
- **Companion Papers, Markdown & Verification Endpoints:**
  - Foundational Paper (Paper 0 — Theory & Abstract): https://torusphysics.com/paper.html (also `papers/PAPER0_PRIMORDIAL_CREATION_UNIT.md`)
  - Discovery Thesis: https://torusphysics.com/DISCOVERY_THESIS.md
  - Zero-Trust Protocol (Safeguards A–F): https://torusphysics.com/PROOF_PROTOCOL.md
  - Quantum Gravity Audit (14 Lean modules): https://torusphysics.com/QUANTUM_GRAVITY.md
  - Frozen Pure-Mathlib Spec: https://torusphysics.com/Spec.lean
  - Complete 14-Band Transitions & Cat. A/B Split: https://torusphysics.com/TRANSITIONS.md
  - Full Technical Digest (`180 KB`): https://torusphysics.com/llms-full.txt
  - Preprints (`Papers 1–3`): https://github.com/fiedorowiczsz-eng/torus-physics/tree/main/papers

---

## 6. What Should the Reader Do Next? (Action Guide by Role)

- **Mathematicians & Lean 4 Auditors:** Run `git clone https://github.com/fiedorowiczsz-eng/torus-physics.git && cd torus-physics && ./verify.sh` (`--fast` takes ~7s; full mode runs `lake build` + C++ `SafeVerify`) and `python3 research/quantum-gravity/verify_lean.py` (Rust `nanoda`). Review `Papers 1–2` and `Spec.lean` boundaries.
- **Physicists & Experimentalists:** Inspect **Class IV** falsifiable deviations from GR — especially the EHT `+4.63%` shadow radius (`2eM` vs `3√3 M` at `r_ph`), two-pulse TT vacuum vs classical detector weights (`E132`, `E136`), and regular Skyrme core `ℓ > 0` (`E135`, `Paper 3`).
- **Software & AI Engineers:** Run the 4-line Primordial Creation Unit simulator (`PYTHONPATH=. python3 -m torus_engine.primordial_creation_unit` and `pytest -q torus_engine/tests`), or attach `scripts/torus_mcp_server.py` to Claude Desktop / Cursor / Codex.
- **Stay Updated / Collaborations:** Subscribe to ongoing updates (new proofs, 3D/4D visualizations, benchmarks, IT verification tooling, physics tests) at https://torusphysics.com/#newsletterPanel or contact **Szymon Fiedorowicz** at `torusphysics@gmail.com` / X `@TorusPhysics` (https://x.com/TorusPhysics).
