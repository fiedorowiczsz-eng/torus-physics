import LekcjaModulo.AtomyMendelejew
import LekcjaModulo.Czesc4
import LekcjaModulo.FizykaNoweMosty
import LekcjaModulo.FizykaStaleZjawiska
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.JednoLustro
import LekcjaModulo.Odzysk
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.Stozek
import LekcjaModulo.TorusFraktalHolonomia

/-
Torus Physics (`TorusPhysics.Part5_QuantumHopfSpacetime`)
Parts IV-V: Operator Tsirelson 2*sqrt(2), SU(2) Open Problem 43 (chi=1/8), Hopf S^3->S^2, SL(2,C) Sky=Qubit & Penrose Twistor Null Rays

Machine-verified English entry facade re-exporting and checking the core Lean 4
theorems (`0 sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace TorusPhysics

#check @LekcjaModulo.SilnikFizyczny.su2_zachowuje_norme_dubletu
#check @LekcjaModulo.SilnikFizyczny.manakov_energia_niezalezna_od_chi
#check @LekcjaModulo.TorusFraktalHolonomia.podwojny_obieg_spinora_hopf
#check @LekcjaModulo.AtomyMendelejew.zakaz_pauliego_antysymetria
#check @LekcjaModulo.JednoLustro.lustro_S_punkt_staly
#check @LekcjaModulo.JednoLustro.dodB_cena_eq_HB
#check @LekcjaModulo.TorusFraktalHolonomia.bilans_odplywu_pierwsza_i_druga_zasada
#check @LekcjaModulo.Czesc4.IV_13_8
#check @LekcjaModulo.FizykaNoweMosty.cirelson_landau_kwadrat_komutatora
#check @LekcjaModulo.FizykaNoweMosty.twierdzenie_cirelsona_operatorowe
#check @LekcjaModulo.FizykaNoweMosty.zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma
#check @LekcjaModulo.Stozek.lancuch_ram_predkosci
#check @LekcjaModulo.JednoLustro.lorentz_SL2C
#check @LekcjaModulo.GrafPokrycWynikan.most_lustro_spinor_stozek_lorentza
#check @LekcjaModulo.Odzysk.Q_schur
#check @LekcjaModulo.GrafPokrycWynikan.przejscie_warstwa_b_do_warstwy_c_dyspersja
#check @LekcjaModulo.SilnikFizyczny.krokVerleta_odwracalnosc
#check @LekcjaModulo.Stozek.wick
#check @LekcjaModulo.Stozek.euklid_najmniejszy
#check @LekcjaModulo.FizykaNoweMosty.twistor_incydencja_zerowa_helikalnosc
#check @LekcjaModulo.FizykaNoweMosty.twistor_incydencja_promien_hopfa
#check @LekcjaModulo.SilnikFizyczny.energiaLinkow_niezmiennicza
#check @LekcjaModulo.SilnikFizyczny.derrick_zakaz_3d_i_stabilizacja_skyrme
#check @LekcjaModulo.AtomyMendelejew.rzutFocka_lezy_na_S3
#check @LekcjaModulo.SilnikFizyczny.przekladnia_zegarow_wykladnicza
#check @LekcjaModulo.FizykaStaleZjawiska.pauli_dirac_czynnik_zyromagnetyczny_dwa
#check @LekcjaModulo.FizykaStaleZjawiska.mechanizm_higgsa_dublet_su2_cechowanie_unitarne

end TorusPhysics
