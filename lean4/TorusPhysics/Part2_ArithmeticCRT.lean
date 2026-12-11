import LekcjaModulo.ArytmetykaObiegow
import LekcjaModulo.Czesc1
import LekcjaModulo.Czesc2
import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.EpilogDodatki
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.Kandydaci
import LekcjaModulo.RHObwarzanek
import LekcjaModulo.RzutLustra
import TorusPhysics.Branch1_CarryFree.AKSHurwitzAndEllipticSkolem
import TorusPhysics.Branch1_CarryFree.CatalanAndLebesgue
import TorusPhysics.Branch1_CarryFree.FermatAndBSDRankZero
import TorusPhysics.Branch1_CarryFree.LagariasBakerSkolemAndPNT
import TorusPhysics.Branch1_CarryFree.SkolemSL2Z
import TorusPhysics.Branch2_CarryCollision.ClayMillenniumCorridors
import TorusPhysics.Branch2_CarryCollision.LiouvilleFreySzpiroAndMordell
import TorusPhysics.Branch2_CarryCollision.MumfordNoetherAndSL2CWedge
import TorusPhysics.Branch2_CarryCollision.PastenLocalGlobalWedge
import TorusPhysics.Branch2_CarryCollision.PvsNPWedgeCRTBridge
import TorusPhysics.Branch2_CarryCollision.SilvermanAndWeilLiWitnesses
import TorusPhysics.Branch2_CarryCollision.UnaryNoGoAndBezoutWedge
import TorusPhysics.Branch2_CarryCollision.WronskianAndPrimitiveGRH
import TorusPhysics.Branch3_EmergentPhysics.ChemistryMappingsAndFineStructure

/-
Torus Physics (`TorusPhysics.Part2_ArithmeticCRT`)
Part II: Prime Windings, Carry-Free CRT Tower, Fermat Necklace, Z[i] & Eisenstein Reciprocity

Machine-verified English entry facade re-exporting and checking the core Lean 4
theorems (`0 sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace TorusPhysics

-- Edge [E06] Modular Turn x = nT + r -> Primes from Windings: Irreducible
#check @_root_.LekcjaModulo.EpilogDodatki.E_1
-- Node [pierwsze_nawiniecia] Primes from Windings
#check @_root_.LekcjaModulo.Czesc1.I_02_14
-- Edge [E07] Modular Turn x = nT + r -> Carry-Free CRT Tower: CRT Ring Iso
#check @_root_.LekcjaModulo.ArytmetykaObiegow.crt_obwarzanek_izomorfizm
-- Edge [E08] Primes from Windings -> Carry-Free CRT Tower: Loop split
#check @_root_.LekcjaModulo.ArytmetykaObiegow.crt_rozpad_na_petle
-- Edge [E09] Primes from Windings -> Fermat, 5=(2+i)(2-i) & PRNG: Fermat necklace
#check @_root_.LekcjaModulo.ArytmetykaObiegow.male_twierdzenie_fermata_naszyjnik
-- Node [fermat_gauss_2plusi] Fermat, 5=(2+i)(2-i) & PRNG
#check @_root_.LekcjaModulo.EpilogDodatki.E_2
-- Node [fermat_gauss_2plusi] Fermat, 5=(2+i)(2-i) & PRNG
#check @_root_.LekcjaModulo.Czesc2.II_05_11_pelne
-- Edge [E10] Carry-Free CRT Tower -> Eisenstein Reciprocity: Eisenstein lines
#check @_root_.LekcjaModulo.ArytmetykaObiegow.eisenstein_podzial_nici_obwarzanka
-- Edge [E11] Fermat, 5=(2+i)(2-i) & PRNG -> Eisenstein Reciprocity: Splitting mod 4
#check @_root_.LekcjaModulo.Kandydaci.K4_pekanie_to_cwiercobrot
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.lte_wieza_poteg_i_radykal
-- Edge [E104] Mason–Stothers (abc in K[t]) -> LTE Tower & Wronskian Collider: W=0 & squarefree X^n-1
#check @_root_.LekcjaModulo.LabAbcGRH.zakaz_unarnego_podniesienia_masona_stothersa
-- Edge [E105] LTE Tower & Wronskian Collider -> Open Goal: Effective abc: LTE rad=p & Bézout wedge 1
#check @_root_.LekcjaModulo.LabAbcGRH.bezout_minimalny_klin_indeks_obrotu
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.wronskian_arytmetyczny_podzielnosc_ab
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.wronskian_arytmetyczny_domyka_abc_gdy_addytywna
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.reyssat_wronskian_bariera_addytywna
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.abc_bariera_unarna_zestaw
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.zderzacz_torusa_abc_i_grh_zestaw
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.lokalny_klin_osiagalny_ideal_iff
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.globalny_klin_leibniza_ideal_iff
-- Node [bariera_unarna_abc_lte] LTE Tower & Wronskian Collider
#check @_root_.LekcjaModulo.LabAbcGRH.lokalny_vs_globalny_klin_separacja_3_13_16
-- Edge [E130] LTE Tower & Wronskian Collider -> SL₂(ℂ) Wedge & 3-Way Δ_add: Local Dℤ ≠ Pasten Gℤ
#check @_root_.LekcjaModulo.LabAbcGRH.lokalny_vs_globalny_klin_pastena_pelna_klasyfikacja
-- Node [mumford_noether_klin_sln] SL₂(ℂ) Wedge & 3-Way Δ_add
#check @_root_.LekcjaModulo.LabAbcGRH.mumford_noether_kasowanie_wezlow
-- Node [mumford_noether_klin_sln] SL₂(ℂ) Wedge & 3-Way Δ_add
#check @_root_.LekcjaModulo.LabAbcGRH.wariacyjny_klin_sl2c_hadamard_infimum
-- Edge [E110] SL₂(ℂ) Wedge & 3-Way Δ_add -> Mason–Stothers (abc in K[t]): 3-way Δ_add defect & c < 2·rad
#check @_root_.LekcjaModulo.LabAbcGRH.wronskian_potrojny_defekt_addytywnosci_abc
-- Edge [E108] SL₂(ℂ) Wedge & 3-Way Δ_add -> Open Goal: Effective abc: Linear-Log Wedge ⇒ abc
#check @_root_.LekcjaModulo.LabAbcGRH.mumford_noether_parshin_most_do_abc
-- Edge [E109] Open Goal: Effective abc -> Effective Fermat (n ≥ 4): abc(2) ⇒ z^(n-6) < K (n≥7)
#check @_root_.LekcjaModulo.LabAbcGRH.krawedz_abc_wykladnik2_do_fermata_n7
-- Edge [E111] SL₂(ℂ) Wedge & 3-Way Δ_add -> Open Goal: Dirichlet GRH: Euler Re>0, √p & Hadamard ⇔ GRH
#check @_root_.LekcjaModulo.LabAbcGRH.skonczony_iloczyn_eulera_i_jadro_hadamarda_grh
-- Node [mumford_noether_klin_sln] SL₂(ℂ) Wedge & 3-Way Δ_add
#check @_root_.LekcjaModulo.LabAbcGRH.atak_mumford_noether_abc_grh_zestaw
-- Edge [E12] Carry-Free CRT Tower -> Torus Atlas: Conv ↔ FFT: Conv ↔ FFT
#check @_root_.LekcjaModulo.DodatekE_Atlas.twierdzenie_o_splocie
-- Edge [E15] Fermat, 5=(2+i)(2-i) & PRNG -> Zeta C: Mirror & Hardy Z(t): Euler product
#check @_root_.LekcjaModulo.RzutLustra.pierwsze_w_dzecie
-- Edge [E17] Eisenstein Reciprocity -> Full Weil RH over F_p: Hasse bound
#check @_root_.RHObwarzanek.hasse_bound
-- Edge [E21] Fermat, 5=(2+i)(2-i) & PRNG -> Reyssat Triple Filter: Reyssat check
#check @_root_.LekcjaModulo.GrafPokrycWynikan.filtr_trojka_reyssata
-- Edge [E67] Carry-Free CRT Tower -> Uncond. SL(2,ℤ) Skolem: Single-pass Skolem
#check @_root_.LekcjaModulo.SkolemDomino.czyZeroSkolemJednoPrzejscie_iff
-- Edge [E69] Eisenstein Reciprocity -> Szpiro→abc & Mordell ∞: ∞ Mordell (mod 4)
#check @_root_.LekcjaModulo.SkolemDomino.mordell_brak_punktow_rodzina
-- Edge [E72] Fermat, 5=(2+i)(2-i) & PRNG -> Non-Wieferich Primes ∞: Squarefree ⇒ non-W.
#check @_root_.LekcjaModulo.SkolemDomino.czynnik_jednokrotny_nie_wieferich
-- Edge [E73] Primes from Windings -> Hurwitz 1/√5, Liouville & Roth: Liouville bound
#check @_root_.LekcjaModulo.SkolemDomino.twierdzenie_liouvillea_bezwarunkowe
-- Edge [E76] Fermat, 5=(2+i)(2-i) & PRNG -> AKS & Witness ½ + GRH⇒2(log n)²: Witness density ≥50%
#check @_root_.LekcjaModulo.SkolemDomino.gestosc_swiadkow_podgrupy_polowa
-- Edge [E96] Carry-Free CRT Tower -> P vs NP CRT Roots Corridor: CRT x²≡a ⇒ 2^k roots
#check @_root_.LekcjaModulo.MilenijneMosty.p_vs_np_crt_rozszczepienie_kwadratowe
-- Edge [E97] P vs NP CRT Roots Corridor -> Primes from Windings: Nontriv. √1 ⇒ factors N
#check @_root_.LekcjaModulo.MilenijneMosty.p_vs_np_nietrywialny_pierwiastek_faktoryzuje
-- Edge [E115] Primes from Windings -> Tijdeman, Lagarias & Baker: Prime power σ(p^k) < 2 p^k
#check @_root_.LekcjaModulo.MilenijneMosty.sigmaDiv_potega_pierwszej_mniejsza_niz_2n
-- Edge [E116] Fermat, 5=(2+i)(2-i) & PRNG -> Effective Fermat (n ≥ 4): Uncond. Fermat 3∣n∨4∣n & a⁴±b⁴≠c²
#check @_root_.LekcjaModulo.MilenijneMosty.fermat_bezwarunkowy_3_4_wielokrotnosci
-- Edge [E118] Primes from Windings -> Pillai–Catalan Bound: Catalan {2, 3}: Levi ben Gerson
#check @_root_.LekcjaModulo.SkolemDomino.catalan_levi_ben_gerson_2_3_bezwarunkowy
-- Edge [E119] Fermat, 5=(2+i)(2-i) & PRNG -> Pillai–Catalan Bound: Lebesgue–Catalan: x²+1 ≠ yⁿ
#check @_root_.LekcjaModulo.SkolemDomino.catalan_lebesgue_x2_plus_1_bezwarunkowy
-- Edge [E120] Fermat, 5=(2+i)(2-i) & PRNG -> Uncond. SL(2,ℤ) Skolem: Elliptic Order-2 Skolem: 4 rays
#check @_root_.LekcjaModulo.SkolemDomino.skolem_rzad2_eliptyczny_promienie_i_krotnosc_bezwarunkowy
-- Edge [E124] Primes from Windings -> Zeta C: Mirror & Hardy Z(t): PNT ψ(x)/x→1, Dirichlet & Zeta Zeros
#check @_root_.LekcjaModulo.MilenijneMosty.pnt_dirichlet_i_dyskretnosc_zer_dzety_bezwarunkowe
-- Edge [E128] Fermat, 5=(2+i)(2-i) & PRNG -> P vs NP CRT Roots Corridor: 2^k CRT Hypercube & 2^k−2 Factor Saddles
#check @_root_.LekcjaModulo.KorytarzPvsNP.crt_hiperszescian_2_do_k_i_siodla_faktoryzacji
-- Edge [E145] Carry-Free CRT Tower -> Contact Shrink & Hückel 4m+2: Clock ℤ/Nℤ ⇒ Hückel 4m+2 vs 4m Rings
#check @_root_.TorusPhysics.ChemistryMappingsAndFineStructure.huckel_modular_clock_spectrum_and_4m2_aromaticity

end TorusPhysics
