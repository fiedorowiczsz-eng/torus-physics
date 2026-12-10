import LekcjaModulo.ArytmetykaObiegow
import LekcjaModulo.Czesc1
import LekcjaModulo.Czesc2
import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.EpilogDodatki
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.Kandydaci
import LekcjaModulo.LabAbcGRH
import LekcjaModulo.MilenijneMosty
import LekcjaModulo.RHObwarzanek
import LekcjaModulo.RzutLustra
import LekcjaModulo.SkolemDomino

/-
Torus Physics (`TorusPhysics.Part2_ArithmeticCRT`)
Part II: Prime Windings, Carry-Free CRT Tower, Fermat Necklace, Z[i] & Eisenstein Reciprocity

Machine-verified English entry facade re-exporting and checking the core Lean 4
theorems (`0 sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace TorusPhysics

#check @LekcjaModulo.EpilogDodatki.E_1
#check @LekcjaModulo.Czesc1.I_02_14
#check @LekcjaModulo.ArytmetykaObiegow.crt_obwarzanek_izomorfizm
#check @LekcjaModulo.ArytmetykaObiegow.crt_rozpad_na_petle
#check @LekcjaModulo.ArytmetykaObiegow.male_twierdzenie_fermata_naszyjnik
#check @LekcjaModulo.EpilogDodatki.E_2
#check @LekcjaModulo.Czesc2.II_05_11_pelne
#check @LekcjaModulo.ArytmetykaObiegow.eisenstein_podzial_nici_obwarzanka
#check @LekcjaModulo.Kandydaci.K4_pekanie_to_cwiercobrot
#check @LekcjaModulo.LabAbcGRH.lte_wieza_poteg_i_radykal
#check @LekcjaModulo.LabAbcGRH.zakaz_unarnego_podniesienia_masona_stothersa
#check @LekcjaModulo.LabAbcGRH.bezout_minimalny_klin_indeks_obrotu
#check @LekcjaModulo.LabAbcGRH.wronskian_arytmetyczny_podzielnosc_ab
#check @LekcjaModulo.LabAbcGRH.wronskian_arytmetyczny_domyka_abc_gdy_addytywna
#check @LekcjaModulo.LabAbcGRH.reyssat_wronskian_bariera_addytywna
#check @LekcjaModulo.LabAbcGRH.abc_bariera_unarna_zestaw
#check @LekcjaModulo.LabAbcGRH.zderzacz_torusa_abc_i_grh_zestaw
#check @LekcjaModulo.LabAbcGRH.mumford_noether_kasowanie_wezlow
#check @LekcjaModulo.LabAbcGRH.wariacyjny_klin_sl2c_hadamard_infimum
#check @LekcjaModulo.LabAbcGRH.wronskian_potrojny_defekt_addytywnosci_abc
#check @LekcjaModulo.LabAbcGRH.mumford_noether_parshin_most_do_abc
#check @LekcjaModulo.LabAbcGRH.krawedz_abc_wykladnik2_do_fermata_n7
#check @LekcjaModulo.LabAbcGRH.skonczony_iloczyn_eulera_i_jadro_hadamarda_grh
#check @LekcjaModulo.LabAbcGRH.atak_mumford_noether_abc_grh_zestaw
#check @LekcjaModulo.DodatekE_Atlas.twierdzenie_o_splocie
#check @LekcjaModulo.RzutLustra.pierwsze_w_dzecie
#check @RHObwarzanek.hasse_bound
#check @LekcjaModulo.GrafPokrycWynikan.filtr_trojka_reyssata
#check @LekcjaModulo.SkolemDomino.czyZeroSkolemSL2Z_iff
#check @LekcjaModulo.SkolemDomino.mordell_brak_punktow_rodzina
#check @LekcjaModulo.SkolemDomino.czynnik_jednokrotny_nie_wieferich
#check @LekcjaModulo.SkolemDomino.twierdzenie_liouvillea_bezwarunkowe
#check @LekcjaModulo.SkolemDomino.gestosc_swiadkow_podgrupy_polowa
#check @LekcjaModulo.MilenijneMosty.p_vs_np_crt_rozszczepienie_kwadratowe
#check @LekcjaModulo.MilenijneMosty.p_vs_np_nietrywialny_pierwiastek_faktoryzuje

end TorusPhysics
