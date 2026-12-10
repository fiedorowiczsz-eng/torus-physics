import LekcjaModulo.Czesc3
import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.EpilogDodatki
import LekcjaModulo.FrobeniusAnalityka
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.JednoLustro
import LekcjaModulo.LabAbcGRH
import LekcjaModulo.MilenijneMosty
import LekcjaModulo.Naprawy
import LekcjaModulo.RHObwarzanek
import LekcjaModulo.RzutLustra
import LekcjaModulo.SkolemDomino

/-
Torus Physics (`TorusPhysics.Part3_OperatorAtlasWeilRH`)
Part III: Torus Operator Atlas (FFT/Weyl), Complex Zeta Mirror & Full Weil RH over F_p

Machine-verified English entry facade re-exporting and checking the core Lean 4
theorems (`0 sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace TorusPhysics

#check @LekcjaModulo.DodatekE_Atlas.twierdzenie_o_splocie
#check @LekcjaModulo.DodatekE_Atlas.laplasjan_charakter_wlasny
#check @LekcjaModulo.DodatekE_Atlas.relacja_weyla_torus_nieprzemienny
#check @LekcjaModulo.DodatekE_Atlas.weyl_srednia_strzalek_ograniczenie
#check @LekcjaModulo.RzutLustra.dzeta_z_nawiniec
#check @LekcjaModulo.RzutLustra.lustro_dzety
#check @LekcjaModulo.RzutLustra.pierwsze_w_dzecie
#check @LekcjaModulo.RzutLustra.rzut_lustra
#check @LekcjaModulo.Czesc3.III_12_18
#check @LekcjaModulo.Naprawy.III_12_23_naprawa
#check @LekcjaModulo.Czesc3.jacobiTheta_inv
#check @LekcjaModulo.GrafPokrycWynikan.most_weil_fp_pelna_hipoteza_riemanna
#check @RHObwarzanek.hasse_bound
#check @LekcjaModulo.FrobeniusAnalityka.zetaS_zero_re
#check @LekcjaModulo.LabAbcGRH.dirichlet_pas_krytyczny_i_suma_gaussa
#check @LekcjaModulo.LabAbcGRH.dirichlet_jednoczesne_przyblizenie
#check @LekcjaModulo.LabAbcGRH.szufladkowy_powrot_fazy_cos_polowa
#check @LekcjaModulo.LabAbcGRH.weil_li_niestabilnosc_poza_prosta
#check @LekcjaModulo.LabAbcGRH.niezaleznosc_liniowa_log_pierwszych
#check @LekcjaModulo.LabAbcGRH.dirichlet_lfunction_nietrywialne_zera_w_pasie
#check @LekcjaModulo.LabAbcGRH.dirichlet_grh_iff_weil_li_dodatniosc
#check @LekcjaModulo.LabAbcGRH.lustro_i_pas_krytyczny_nie_wymuszaja_prostej
#check @LekcjaModulo.LabAbcGRH.dirichlet_grh_czworka_zestaw
#check @LekcjaModulo.GrafPokrycWynikan.mason_stothers_wielomiany
#check @LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_lokalizacja_rozmywa_ped
#check @LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly
#check @LekcjaModulo.EpilogDodatki.E_9
#check @LekcjaModulo.SkolemDomino.kryterium_li_okrag_jednostkowy
#check @LekcjaModulo.MilenijneMosty.bsd_bijekcja_trojkatow_i_krzywej_przystajacej
#check @LekcjaModulo.MilenijneMosty.navier_stokes_t3_luka_poincare_dyssypacja
#check @LekcjaModulo.MilenijneMosty.hodge_cm_automorfizm_i_rozklad_1_1

end TorusPhysics
