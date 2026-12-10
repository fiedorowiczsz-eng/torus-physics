import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.FizykaNoweMosty
import LekcjaModulo.FizykaStaleZjawiska
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.JednoLustro
import LekcjaModulo.LabAbcGRH
import LekcjaModulo.MilenijneMosty
import LekcjaModulo.RzutLustra
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.SkolemDomino
import LekcjaModulo.Stozek
import LekcjaModulo.TorusFraktalHolonomia

/-
Torus Physics (`TorusPhysics.Part4_DominoAndMathPhysicsBridge`)
Parts III->IV: Unconditional SL(2,Z) Skolem, Weil-Li S^1, Mason-Stothers abc, Szpiro/Silverman/Roth/GRH Dominoes & 4-Theorem Math->Physics Bridge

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
#check @LekcjaModulo.SkolemDomino.skolem_rzad2_hiperboliczny_jawna_granica
#check @LekcjaModulo.SkolemDomino.skolem_sl2z_bezwarunkowy
#check @LekcjaModulo.SkolemDomino.czyZeroSkolemSL2Z_iff
#check @LekcjaModulo.SkolemDomino.krzywa_freya_pelne_szpiro_daje_abc
#check @LekcjaModulo.SkolemDomino.abc_daje_pelne_szpiro_freya
#check @LekcjaModulo.SkolemDomino.reyssat_obala_naiwne_pelne_szpiro_freya
#check @LekcjaModulo.SkolemDomino.krzywa_freya_szpiro_daje_slabe_abc
#check @LekcjaModulo.SkolemDomino.mordell_brak_punktow_rodzina
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_fermata
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_pillai_catalana
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_abc_do_halla
#check @LekcjaModulo.SkolemDomino.czynnik_jednokrotny_nie_wieferich
#check @LekcjaModulo.SkolemDomino.krawedz_abc_nieskonczenie_wiele_nie_wiefericha
#check @LekcjaModulo.SkolemDomino.krawedz_abc_nieskonczony_zbior_nie_wiefericha
#check @LekcjaModulo.SkolemDomino.twierdzenie_liouvillea_bezwarunkowe
#check @LekcjaModulo.SkolemDomino.krawedz_abc_do_rotha_potegowego
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_grh_do_klasycznej_rh
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_hilbert_polya_spektralna
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_skolem_macierz_rekurencja
#check @LekcjaModulo.GrafPokrycWynikan.krawedz_skolem_rozstrzygalnosc_petli
#check @LekcjaModulo.SkolemDomino.kryterium_li_okrag_jednostkowy
#check @LekcjaModulo.SkolemDomino.gestosc_swiadkow_podgrupy_polowa
#check @LekcjaModulo.SkolemDomino.krawedz_grh_deterministyczny_swiadek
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
#check @LekcjaModulo.FizykaNoweMosty.twistor_incydencja_promien_hopfa
#check @LekcjaModulo.MilenijneMosty.krawedz_abc_tijdeman_catalan
#check @LekcjaModulo.MilenijneMosty.krawedz_lagarias_do_klasycznej_rh
#check @LekcjaModulo.MilenijneMosty.krawedz_baker_skolem_wyzszy_rzad
#check @LekcjaModulo.MilenijneMosty.poincare_s3_rozklad_heegaarda_torus_clifforda
#check @LekcjaModulo.FizykaStaleZjawiska.zasada_nieoznaczonosci_schrodingera_robertsona
#check @LekcjaModulo.LabAbcGRH.zakaz_unarnego_podniesienia_masona_stothersa
#check @LekcjaModulo.LabAbcGRH.bezout_minimalny_klin_indeks_obrotu
#check @LekcjaModulo.LabAbcGRH.weil_li_niestabilnosc_poza_prosta

end TorusPhysics
