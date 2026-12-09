import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.JednoLustro
import LekcjaModulo.RzutLustra
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.Stozek
import LekcjaModulo.TorusFraktalHolonomia

/-
Torus Physics (`TorusPhysics.Part4_DominoAndMathPhysicsBridge`)
Parts III->IV: Integer Filters (Reyssat, n'), Mason-Stothers abc, Conditional Dominoes (abc/GRH/Skolem) & 4-Theorem Math->Physics Bridge

Machine-verified English entry facade re-exporting and checking the core Lean 4
theorems (`0 sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace TorusPhysics

#check @LekcjaModulo.GrafPokrycWynikan.mason_stothers_wielomiany
#check @LekcjaModulo.GrafPokrycWynikan.pochodnaArytm_mul
#check @LekcjaModulo.GrafPokrycWynikan.pochodnaArytm_brak_addytywnosci
#check @LekcjaModulo.GrafPokrycWynikan.filtr_trojka_reyssata
#check @LekcjaModulo.GrafPokrycWynikan.radykal_poteg_iloczynu_le
#check @LekcjaModulo.GrafPokrycWynikan.radykal_potega_srodek_le
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_fermata
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_pillai_catalana
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_halla
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_grh_do_klasycznej_rh
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_hilbert_polya_spektralna
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_skolem_macierz_rekurencja
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_skolem_rozstrzygalnosc_petli
#check @LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_zwarcie_kwantuje_ped
#check @LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_lokalizacja_rozmywa_ped
#check @LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_fazy_tworza_stozek_swiatla
#check @LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly
#check @LekcjaModulo.SilnikFizyczny.zasada0_holonomia_i_zamiana
#check @LekcjaModulo.RzutLustra.lustro_dzety
#check @LekcjaModulo.RzutLustra.rzut_lustra
#check @LekcjaModulo.DodatekE_Atlas.weyl_srednia_strzalek_ograniczenie
#check @LekcjaModulo.SilnikFizyczny.su2_zachowuje_norme_dubletu
#check @LekcjaModulo.TorusFraktalHolonomia.bilans_odplywu_pierwsza_i_druga_zasada
#check @LekcjaModulo.TorusFraktalHolonomia.podwojny_obieg_spinora_hopf
#check @LekcjaModulo.JednoLustro.lustro_S_punkt_staly
#check @LekcjaModulo.Stozek.lancuch_ram_predkosci
#check @LekcjaModulo.SilnikFizyczny.koide_kat_osmej_obrotu_iff_dwie_trzecie

end TorusPhysics
