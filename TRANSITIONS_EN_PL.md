# Math ⟹ Physics Transitions & Formulas (`EN / PL`, Lean 4 SSOT)

Technical reference of all **12 bands**, **50 nodes**, and **65 Lean-verified links** (`0 sorryAx`, `0` custom axioms). Interactive explorer: **https://torusphysics.com/**.

---

## ⚡ Explicit Math ⟹ Physics Transition Bridge (`Band P7`, `6/6` Proved Edges)

| ID | Bridge Step (EN / PL) | Lean 4 Theorem (`0 sorry`) | Core Mechanism |
|---|---|---|---|
| `E33` | **Modular Turn x = nT + r $\to$ Compact S¹ ⟹ Mom. Quanta** *(Akt modulo x = nT + r $\to$ Zwarcie S¹ ⟹ Kwant pędu)* | [`LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_zwarcie_kwantuje_ped`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L658) | **EN:** Circle periodicity exp(ikL)=1 converts continuous geometry directly into quantized momenta kL = 2πn.<br>**PL:** Zwarcie okręgu ℝ/ℤ wymusza jednoznaczność fazy exp(ikL)=1, rodząc dyskretne stany pędu. |
| `E34` | **Torus Atlas: Conv ↔ FFT $\to$ Weyl Dual ⟹ Uncertainty** *(Atlas T²: splot ↔ FFT $\to$ Weyl ⟹ Nieoznaczoność)* | [`LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_lokalizacja_rozmywa_ped`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L689) | **EN:** Exact position localization on ZMod N forces unit-modulus spectral spread across all momenta.<br>**PL:** Stan skupiony w 1 punkcie tarczy rozmywa się dokładnie równomiernie po wszystkich pędach (moduł 1). |
| `E35` | **Weyl Algebra & O(1/N) Decay $\to$ Weyl Dual ⟹ Uncertainty** *(Relacja Weyla i zanik O(1/N) $\to$ Weyl ⟹ Nieoznaczoność)* | [`LekcjaModulo.DodatekE_Atlas.weyl_srednia_strzalek_ograniczenie`](LekcjaModulo/LekcjaModulo/DodatekE_Atlas.lean#L162) | **EN:** Phase cancellation scaling as O(1/N) bridges number-theoretic Weyl sums with wave interference.<br>**PL:** Interferencja faz obrotu tłumiąca sumę Weyla jak O(1/N) daje matematyczny mechanizm wygaszania fal. |
| `E36` | **3D Torus in ℝ³ (±4π) $\to$ ℂ² Spinor ⟹ 3+1D Cone & U(1)** *(Obwarzanek ℝ³ (±4π) $\to$ Fazy ℂ² ⟹ Stożek 3+1D & U(1))* | [`LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_fazy_tworza_stozek_swiatla`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L719) | **EN:** Two complex torus phases inherently build a null 3+1D light-cone 4-vector invariant under U(1).<br>**PL:** Para faz (z₁,z₂)∈ℂ² sama generuje 4-wektor stożka światła t²−x²−y²−z²=0 z ukrytą symetrią U(1). |
| `E37` | **Zeta C: Mirror & Hardy Z(t) $\to$ Mirror χ=1/8 ⟹ Physics Pivot** *(Dzeta C: Lustro & Hardy Z(t) $\to$ Jedno Lustro χ=1/8 ⟹ Oś Fizyki)* | [`LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly`](LekcjaModulo/LekcjaModulo/JednoLustro.lean#L719) | **EN:** Exact phase-exchange symmetry fixes χ=1/8 as the self-dual pivot connecting zeta symmetry to physics.<br>**PL:** Symetria zamiany obu obiegów χ ↔ 1/4−χ w tym samym punkcie ustala proporcję pól fizyki i lustra dzety. |
| `E38` | **3D Mandelbrot Cardioid $\to$ Mirror χ=1/8 ⟹ Physics Pivot** *(Fraktal Mandelbrota 3D $\to$ Jedno Lustro χ=1/8 ⟹ Oś Fizyki)* | [`LekcjaModulo.SilnikFizyczny.zasada0_holonomia_i_zamiana`](LekcjaModulo/LekcjaModulo/SilnikFizyczny.lean#L418) | **EN:** Principle 0 two-phase doublet conserves R² and turns circle holonomy into Hopf base coordinates.<br>**PL:** Wektor dwufazowy Zasady 0 zachowuje normę R² i wiąże kąt mieszania z holonomią S². |

---

## 🔗 Conditional Domino Links & Integer Filters (`Bands P4–P6`)

Open number-theoretic conjectures (`abc`, `GRH`, bounded `Skolem`) are typed strictly as unassumed `Prop` propositions, **never axioms** (`0 custom axioms`). All arrows below compile with `0 sorry`:

| ID | From Hypothesis / Filter $\to$ Target | Lean 4 Theorem (`0 sorry`) | Mathematical Statement (EN / PL) |
|---|---|---|---|
| `E25` | **Open Goal: Effective abc $\to$ Effective Fermat (n ≥ 4)** | [`LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_fermata`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L306) | **EN:** Unconditional Lean 4 implication: effective abc(7/6) bounds Fermat exponent & size z^(6n-21) < K⁶.<br>**PL:** Bezwarunkowa implikacja Lean 4: efektywne abc(7/6) wymusza z^(6n-21) < K⁶ dla n ≥ 4. |
| `E26` | **Open Goal: Effective abc $\to$ Pillai–Catalan Bound** | [`LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_pillai_catalana`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L347) | **EN:** Unconditional Lean 4 implication: abc(6/5) bounds exponential Pillai–Catalan solutions y^n + c = x^m.<br>**PL:** Bezwarunkowa implikacja Lean 4: abc(6/5) zamyka y^n + c = x^m przez x^m < K⁵·c⁶ (m,n ≥ 3). |
| `E27` | **Open Goal: Effective abc $\to$ Hall Separation |x² − y³|** | [`LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_halla`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L389) | **EN:** Unconditional Lean 4 implication: abc(10/9) forces explicit lower/upper bounds on |x² − y³| = d.<br>**PL:** Bezwarunkowa implikacja Lean 4: abc(10/9) daje dwustronne ograniczenie odstępu |x² − y³| = d. |
| `E30` | **Open Goal: Dirichlet GRH $\to$ Mathlib RiemannHypothesis** | [`LekcjaModulo.GrafPokrycWynikan.krawedz_grh_do_klasycznej_rh`](LekcjaModulo/LekcjaModulo/GrafPokrycWynikan.lean#L464) | **EN:** Specializing modulus N=1 yields the official Mathlib.RiemannHypothesis with zero sorry.<br>**PL:** Dla mod 1 i charakteru χ = 1 z UogolnionaHRDirichlet wynika wprost Mathlib.RiemannHypothesis. |

---

## 🗺️ Complete 12-Band Architecture (`P1`–`P12`)

### P1: PART I · Modular Turn, 3D Torus in ℝ³ & 3D Mandelbrot Cardioid (1/5)
*CZĘŚĆ I · Geometria Obrotu, Torus w ℝ³ i Fraktal Mandelbrota 3D*

- ✅ **Modular Turn x = nT + r** *(Akt modulo x = nT + r)* — `Compact circle ℝ/ℤ & winding ℤ` | Engine: `warstwa_a_obiegi.WiezaCRT` | Lean: `LekcjaModulo.Czesc1.I_01_1`, `LekcjaModulo.Czesc1.I_01_12`
- ✅ **3:1 Threshold K ≥ 13** *(Próg 3:1 i pamięć K≥13)* — `Fixed points on discrete ring` | Engine: `warstwa_a_obiegi.zanurzenie_solenoidu_3d` | Lean: `LekcjaModulo.TorusFraktalHolonomia.prog_trwalosci_bohatera_3_1_K13`, `LekcjaModulo.Kandydaci.K2_punkty_stale`
- ✅ **3D Torus in ℝ³ (±4π)** *(Obwarzanek ℝ³ (±4π))* — `Zero self-intersection, ∫K dA = 0` | Engine: `warstwa_a_obiegi.zanurzenie_solenoidu_3d` | Lean: `LekcjaModulo.ZanurzenieFraktal3D.odleglosc_kw_od_rdzenia_stala`, `LekcjaModulo.ZanurzenieFraktal3D.krzywizna_gaussa_obwarzanka_plus_minus_4pi`
- ✅ **3D Solenoid & 2¹⁷ Tower** *(Solenoid 3D i wieża 2¹⁷)* — `Bijective coding, area → 0` | Engine: `warstwa_a_obiegi.solenoid_binarny` | Lean: `LekcjaModulo.ZanurzenieFraktal3D.kodowanieSolenoidu_bijekcja`, `LekcjaModulo.ZanurzenieFraktal3D.objetosc_przekroju_wiezy_dazy_do_zera`
- ✅ **3D Mandelbrot Cardioid** *(Fraktal Mandelbrota 3D)* — `z ↦ z² + c(ϑ) yields exact 1/5` | Engine: `warstwa_a_obiegi.rura_mandelbrota_3d` | Lean: `LekcjaModulo.ZanurzenieFraktal3D.punkt_staly_kardioidy_mandelbrota_3d`, `LekcjaModulo.TorusFraktalHolonomia.kardioida_holonomii_jedna_piata`

### P2: PART II · Prime Windings, Carry-Free CRT Tower & Quadratic Reciprocity
*CZĘŚĆ II · Liczby Pierwsze, Wieża CRT bez Przeniesień i Wzajemność Kwadratowa*

- ✅ **Primes from Windings** *(Pierwsze z nawinięć)* — `Irreducible degrees & sieve` | Engine: `warstwa_a_obiegi.WiezaCRT` | Lean: `LekcjaModulo.EpilogDodatki.E_1`, `LekcjaModulo.Czesc1.I_02_14`
- ✅ **Carry-Free CRT Tower** *(Wieża CRT bez przeniesień)* — `Ring iso ZMod(mn) ≃ ZMod m×n` | Engine: `warstwa_a_obiegi.WiezaCRT` | Lean: `LekcjaModulo.ArytmetykaObiegow.crt_obwarzanek_izomorfizm`, `LekcjaModulo.ArytmetykaObiegow.crt_rozpad_na_petle`
- ✅ **Fermat, 5=(2+i)(2-i) & PRNG** *(Fermat, 5=(2+i)(2-i) & PRNG)* — `Necklace, Gaussian Z[i] & cycles` | Engine: `warstwa_a_obiegi.WiezaCRT` | Lean: `LekcjaModulo.ArytmetykaObiegow.male_twierdzenie_fermata_naszyjnik`, `LekcjaModulo.EpilogDodatki.E_2`, `LekcjaModulo.Czesc2.II_05_11_pelne`
- ✅ **Eisenstein Reciprocity** *(Nici Eisensteina & reszty)* — `Diagonal lines & quadratic char` | Engine: `warstwa_a_obiegi.WiezaCRT` | Lean: `LekcjaModulo.ArytmetykaObiegow.eisenstein_podzial_nici_obwarzanka`, `LekcjaModulo.Kandydaci.K4_pekanie_to_cwiercobrot`

### P3: PART III · Torus Operator Atlas, Complex Zeta & Full Weil RH over 𝔽_p
*CZĘŚĆ III · Atlas Operatorów T², Dzeta Riemanna i Pełna HR Weila nad 𝔽_p*

- ✅ **Torus Atlas: Conv ↔ FFT** *(Atlas T²: splot ↔ FFT)* — `Modes φ_{m,n} & discrete Δ` | Engine: `warstwa_a_obiegi.AtlasDzialan` | Lean: `LekcjaModulo.DodatekE_Atlas.twierdzenie_o_splocie`, `LekcjaModulo.DodatekE_Atlas.laplasjan_charakter_wlasny`
- ✅ **Weyl Algebra & O(1/N) Decay** *(Relacja Weyla i zanik O(1/N))* — `Noncommutativity on ZMod N` | Engine: `warstwa_a_obiegi.AtlasDzialan` | Lean: `LekcjaModulo.DodatekE_Atlas.relacja_weyla_torus_nieprzemienny`, `LekcjaModulo.DodatekE_Atlas.weyl_srednia_strzalek_ograniczenie`
- ✅ **Zeta C: Mirror & Hardy Z(t)** *(Dzeta C: Lustro & Hardy Z(t))* — `Mellin, Λ(1-s)=Λ(s) & Euler` | Engine: `rzut lustra / Hardy Z(t)` | Lean: `LekcjaModulo.RzutLustra.dzeta_z_nawiniec`, `LekcjaModulo.RzutLustra.lustro_dzety`, `LekcjaModulo.RzutLustra.pierwsze_w_dzecie`, `LekcjaModulo.RzutLustra.rzut_lustra`
- ✅ **Orthogonality & ×/+ Barrier** *(Prostopadłość i blokada ×/+)* — `Off-line zeros (F) & log p indep.` | Engine: `Jacobi theta / log p` | Lean: `LekcjaModulo.Czesc3.III_12_18`, `LekcjaModulo.Naprawy.III_12_23_naprawa`, `LekcjaModulo.Czesc3.jacobiTheta_inv`
- ✅ **Full Weil RH over F_p** *(Pełna HR Weila nad F_p)* — `y²=x³−x ⇒ Z_E(u) ⇒ Re s = ½` | Engine: `Frobenius L-function (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.most_weil_fp_pelna_hipoteza_riemanna`, `RHObwarzanek.hasse_bound`, `LekcjaModulo.FrobeniusAnalityka.zetaS_zero_re`

### P4: INTEGER FILTERS · Polynomial Mason–Stothers abc vs Integer Traps (Reyssat, n')
*FILTRY NAD ℤ & WIELOMIANY · Mason–Stothers (abc w K[t]) vs Pułapki nad ℤ*

- ✅ **Mason–Stothers (abc in K[t])** *(Mason–Stothers (abc w K[t]))* — `Unconditional Wronskian proof` | Engine: `Polynomial abc (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.mason_stothers_wielomiany`
- ✅ **Arithmetic Deriv Trap (ℕ)** *(Pułapka pochodnej n' nad ℕ)* — `Leibniz holds, (3+5)'=12≠2` | Engine: `Counterexample over ℕ` | Lean: `LekcjaModulo.GrafPokrycWynikan.pochodnaArytm_mul`, `LekcjaModulo.GrafPokrycWynikan.pochodnaArytm_brak_addytywnosci`
- ✅ **Reyssat Triple Filter** *(Filtr trójki Reyssata)* — `2+3¹⁰·109=23⁵ ⇒ 427·rad < c < rad²` | Engine: `Extremal abc check (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.filtr_trojka_reyssata`
- ✅ **Radical Power Bound** *(Bramka radykału potęg)* — `rad(x^m·y^n·z^k) ≤ x·y·z` | Engine: `Radical inequality (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.radykal_poteg_iloczynu_le`, `LekcjaModulo.GrafPokrycWynikan.radykal_potega_srodek_le`

### P5: CONDITIONAL DOMINO (A) · Open `abc` (Prop) ⟹ Fermat, Pillai–Catalan & Hall
*DOMINO WARUNKOWE (A) · Cel otwarty `abc` (Prop) ⟹ Fermat, Pillai–Catalan, Hall*

- 🧱 **Open Goal: Effective abc** *(Cel otwarty: Efektywna abc)* — `Explicit Prop target (no axiom)` | Engine: `HipotezaAbcWykladnik` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_fermata`
- 🔗 **Effective Fermat (n ≥ 4)** *(Granica Fermata (n ≥ 4))* — `z^(6n-21) < K⁶ from abc(7/6)` | Engine: `Conditional domino (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_fermata`
- 🔗 **Pillai–Catalan Bound** *(Granica Pillai–Catalan)* — `x^m, y^n < K⁵·c⁶ from abc(6/5)` | Engine: `Conditional domino (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_pillai_catalana`
- 🔗 **Hall Separation |x² − y³|** *(Separacja Halla |x² − y³|)* — `Two-sided bound from abc(10/9)` | Engine: `Conditional domino (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_halla`

### P6: CONDITIONAL DOMINO (B) · Open `GRH` (Prop), Hermitian Spectrum & Bounded Skolem
*DOMINO WARUNKOWE (B) · Cel otwarty `GRH`, Spektrum Hilberta–Pólyi & Skolem*

- 🧱 **Open Goal: Dirichlet GRH** *(Cel otwarty: GRH Dirichleta)* — `Generalized L(s, χ) Prop target` | Engine: `UogolnionaHRDirichlet` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_grh_do_klasycznej_rh`
- ✅ **Hermitian Hilbert–Pólya** *(Spektrum Hilberta–Pólyi)* — `H*=H ⇒ E∈ℝ ⇒ Re(½+iE)=½` | Engine: `Spectral theorem (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_hilbert_polya_spektralna`
- 🔗 **Mathlib RiemannHypothesis** *(Klasyczna RH (Mathlib))* — `N=1, χ=1 ⇒ RiemannHypothesis` | Engine: `Mathlib.RiemannHypothesis` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_grh_do_klasycznej_rh`
- 🔗 **Matrix Loop & Bounded Skolem** *(Pętla M^n i problem Skolema)* — `Bound B ⇒ decidable halting` | Engine: `Recurrence loop (Lean 4)` | Lean: `LekcjaModulo.GrafPokrycWynikan.krawedz_skolem_macierz_rekurencja`, `LekcjaModulo.GrafPokrycWynikan.krawedz_skolem_rozstrzygalnosc_petli`

### P7: ⚡ TRANSITION BRIDGE: PURE MATHEMATICS ⟹ EMERGENT PHYSICS (4 Lean 4 theorems)
*⚡ MOST PRZEJŚCIA: OD CZYSTEJ MATEMATYKI DO FIZYKI (4 twierdzenia w Lean 4)*

- ✅ **Compact S¹ ⟹ Mom. Quanta** *(Zwarcie S¹ ⟹ Kwant pędu)* — `exp(ikL)=1 ⇔ k·L = 2πn` | Engine: `warstwa_a_obiegi.AtlasDzialan` | Lean: `LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_zwarcie_kwantuje_ped`
- ✅ **Weyl Dual ⟹ Uncertainty** *(Weyl ⟹ Nieoznaczoność)* — `Localized δ ⇒ flat |FFT| = 1` | Engine: `warstwa_a_obiegi.AtlasDzialan` | Lean: `LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_lokalizacja_rozmywa_ped`
- ✅ **ℂ² Spinor ⟹ 3+1D Cone & U(1)** *(Fazy ℂ² ⟹ Stożek 3+1D & U(1))* — `t²−x²−y²−z²=0, fiber invariant` | Engine: `warstwa_c_t3_gpe.rzut_hopfa_s2` | Lean: `LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_fazy_tworza_stozek_swiatla`
- ✅ **Mirror χ=1/8 ⟹ Physics Pivot** *(Jedno Lustro χ=1/8 ⟹ Oś Fizyki)* — `Fixed point across domains` | Engine: `warstwa_c_t3_gpe.faza_berry_hopfa` | Lean: `LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly`, `LekcjaModulo.SilnikFizyczny.zasada0_holonomia_i_zamiana`

### P8: PART IV · Quantum Mechanics: Hopf S³→S², 4π Spinor, Pauli, Bell 2√2 & Outflow
*CZĘŚĆ IV · Mechanika Kwantowa: Sfera Hopfa S³, Spin ½, Zakaz Pauliego, Bell i Odpływ*

- ✅ **Hopf S³→S² & SU(2) Norm** *(Sfera Hopfa S³→S² & SU(2))* — `Hidden phase & χ invariance` | Engine: `warstwa_c_t3_gpe.faza_berry_hopfa` | Lean: `LekcjaModulo.SilnikFizyczny.su2_zachowuje_norme_dubletu`, `LekcjaModulo.SilnikFizyczny.manakov_energia_niezalezna_od_chi`
- ✅ **Spin ½ (4π) & Pauli Exclusion** *(Spin ½ (4π) & Zakaz Pauliego)* — `Double cover sign & antisymm.` | Engine: `warstwa_c_t3_gpe.rzut_hopfa_s2` | Lean: `LekcjaModulo.TorusFraktalHolonomia.podwojny_obieg_spinora_hopf`, `LekcjaModulo.AtomyMendelejew.zakaz_pauliego_antysymetria`
- ✅ **Bell 2√2 & Bit Cost (HB)** *(Bell 2√2 & Cena HB)* — `Tsirelson bound & bit deficit` | Engine: `Bell / Cirelson S=2√2` | Lean: `LekcjaModulo.JednoLustro.lustro_S_punkt_staly`, `LekcjaModulo.JednoLustro.dodB_cena_eq_HB`
- ✅ **Passive Outflow: 1st/2nd Law** *(Pasywny odpływ: I i II zasada)* — `Exact damping energy balance` | Engine: `warstwa_c_t3_gpe.PasywnyOdplyw` | Lean: `LekcjaModulo.TorusFraktalHolonomia.bilans_odplywu_pierwsza_i_druga_zasada`, `LekcjaModulo.Czesc4.IV_13_8`

### P9: PART V · Spacetime: Light Cone, SL(2,ℂ) Sky=Qubit, B→C GPE Limit & Unruh 2π/a
*CZĘŚĆ V · Czasoprzestrzeń: Stożek Światła, SL(2,ℂ) Niebo=Kubit, Redukcja B→C i Unruh*

- ✅ **Light Cone & Speed Limit** *(Stożek & granica prędkości)* — `Rapidity chain |tanh Ση| < 1` | Engine: `warstwa_b_relatywistyczna.KowariantnySilnikFazowy` | Lean: `LekcjaModulo.Stozek.lancuch_ram_predkosci`
- ✅ **SL(2,ℂ): Sky Sphere = Qubit** *(SL(2,ℂ): Niebo = Kubit)* — `Minkowski interval det(AXA†)` | Engine: `warstwa_c_t3_gpe.sl2c_dzialanie_na_czterowektor` | Lean: `LekcjaModulo.JednoLustro.lorentz_SL2C`, `LekcjaModulo.GrafPokrycWynikan.most_lustro_spinor_stozek_lorentza`
- ✅ **Schur (n,1) & B→C GPE Limit** *(Schur (n,1) & Redukcja B→C)* — `Lorentz signature & k⁴/(8μ³)` | Engine: `warstwa_b_relatywistyczna.redukcja_do_gpe` | Lean: `LekcjaModulo.Odzysk.Q_schur`, `LekcjaModulo.GrafPokrycWynikan.przejscie_warstwa_b_do_warstwy_c_dyspersja`
- ✅ **Reversible Verlet & Unruh** *(Verlet ±dt, Wick & Unruh)* — `Exact +dt/-dt & Wick period 2π/a` | Engine: `warstwa_b_relatywistyczna.KowariantnySilnikFazowy` | Lean: `LekcjaModulo.SilnikFizyczny.krokVerleta_odwracalnosc`, `LekcjaModulo.Stozek.wick`, `LekcjaModulo.Stozek.euklid_najmniejszy`

### P10: PART VI · U(1) Lattice Gauge, 3D Gauss Law, 3D Skyrme Knots, j(1/5)→α & Koide 2/3
*CZĘŚĆ VI · Siły Cechowania U(1), Prawo Gaussa 3D, Skyrme 3D, 1/α i Kąt Koidego*

- ✅ **Lattice U(1) Gauge Link** *(Połączenie U_{x,μ} & cechowanie)* — `Exact covariant energy invariance` | Engine: `warstwa_c_t3_gpe.T3CechowanieEM` | Lean: `LekcjaModulo.SilnikFizyczny.kowRoznica_cechowanie`, `LekcjaModulo.SilnikFizyczny.energiaLinkow_niezmiennicza`
- ✅ **3D Kogut–Susskind Gauss Law** *(Kogut–Susskind: Gauss 3D)* — `Exact lattice div E − ρ invariant` | Engine: `warstwa_c_t3_gpe.T3CechowanieEM` | Lean: `LekcjaModulo.SilnikFizyczny.zachowanie_prawa_gaussa_3d`
- ✅ **Noether ± Charge & 3D Skyrme** *(Noether ±ωA² & Skyrme 3D)* — `Derrick no-go bypassed at R*` | Engine: `warstwa_b_relatywistyczna.energia_skalowania_skyrme_3d` | Lean: `LekcjaModulo.SilnikFizyczny.relatywistyczny_ladunek_dwa_znaki`, `LekcjaModulo.SilnikFizyczny.derrick_zakaz_3d_i_stabilizacja_skyrme`
- ✅ **j(1/5)→α⁻¹ & Koide 1/8↔2/3** *(j(1/5)→α⁻¹ & Koide 1/8↔2/3)* — `Forced aspect ratio & lepton mass` | Engine: `warstwa_b_relatywistyczna.lancuch_ksztaltu_wymuszonego_alpha` | Lean: `LekcjaModulo.GrafPokrycWynikan.most_holonomia_jedna_piata_do_j288`, `LekcjaModulo.SilnikFizyczny.koide_kat_osmej_obrotu_iff_dwie_trzecie`

### P11: PART VII · Atoms: Fock Map ℝ³→S³, n² Orbitals, 2n² & Full Mendeleev Table (Z=1..118)
*CZĘŚĆ VII · Atomy: Rzut Focka ℝ³→S³, Orbitale n², 2n² i Pełna Tablica Mendelejewa (118)*

- ✅ **Fock Map ℝ³→S³ & n² States** *(Rzut Focka ℝ³→S³ & n²)* — `Coulomb momentum on Hopf S³` | Engine: `atomy_mendelejew.rzut_focka_s3` | Lean: `LekcjaModulo.AtomyMendelejew.rzutFocka_lezy_na_S3`, `LekcjaModulo.AtomyMendelejew.liczba_orbitali_S3_eq_kwadrat`
- ✅ **Closed Shell Capacities 2n²** *(Pojemności powłok 2n²)* — `[2, 8, 18, 32, 50] from S³×2` | Engine: `atomy_mendelejew.pojemnosc_powloki` | Lean: `LekcjaModulo.AtomyMendelejew.pojemnoscPowloki_eq_2n_kw`, `LekcjaModulo.AtomyMendelejew.pojemnosci_pieciu_powlok`
- ✅ **Madelung ⟹ 118 Elements** *(Madelung ⟹ Mendelejew 118)* — `Periods & noble gases Z=2..118` | Engine: `atomy_mendelejew.tablica_mendelejewa` | Lean: `LekcjaModulo.GrafPokrycWynikan.most_s3_fock_pauli_mendelejew_118`, `LekcjaModulo.AtomyMendelejew.kolejnosc_podpowlok_madelunga`
- ✅ **Contact Shrink & Hückel 4m+2** *(Skurcz chemii & Hückel 4m+2)* — `Aromatic stability from ±k modes` | Engine: `atomy_mendelejew.weryfikuj_ortonormalnosc_s3` | Lean: `LekcjaModulo.EpilogDodatki.E_9`, `LekcjaModulo.TorusFraktalHolonomia.bariera_kontaktowa_i_skurcz_fraktalny`

### P12: PART VIII · Clock Metric e^(-Φ), Falsifiable +4.63% BH Shadow, PG River & Redshift
*CZĘŚĆ VIII · Grawitacja Zegarowa e^(-Φ), Cień +4,63%, Rzeka PG i Kosmologia*

- ✅ **Clock Metric e^(-Φ) & Newton** *(Przekładnia e^(-Φ) & Newton)* — `Exponential metric & PPN β=γ=1` | Engine: `warstwa_b_relatywistyczna.metryka_wykladnicza_i_cien` | Lean: `LekcjaModulo.SilnikFizyczny.przekladnia_zegarow_wykladnicza`, `LekcjaModulo.Czesc4.IV_13_16`
- ✅ **BH Shadow +4.63% (2e>3√3)** *(Cień dziury +4,63% (2e>3√3))* — `Falsifiable EHT clock prediction` | Engine: `warstwa_b_relatywistyczna.metryka_wykladnicza_i_cien` | Lean: `LekcjaModulo.SilnikFizyczny.cien_yilmaza_wiekszy_od_einsteina`
- ✅ **Painlevé–Gullstrand River** *(Rzeka Painlevégo–Gullstranda)* — `Outward light cone across r_s` | Engine: `warstwa_b_relatywistyczna.stozki_rzeki_painleve_gullstrand` | Lean: `LekcjaModulo.SilnikFizyczny.stozki_rzeki_pg`
- ✅ **Redshift e^(ΔΦ) & Epilogue** *(Redshift e^(ΔΦ) & Epilog)* — `Multiplicative 1+z composition` | Engine: `warstwa_b_relatywistyczna.redshift_kosmologiczny` | Lean: `LekcjaModulo.GrafPokrycWynikan.most_zegar_cien_rzeka_redshift`, `LekcjaModulo.SilnikFizyczny.kosmologiczny_redshift_skladanie`
