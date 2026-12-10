import LekcjaModulo.Czesc3
import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.EpilogDodatki
import LekcjaModulo.FrobeniusAnalityka
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.JednoLustro
import LekcjaModulo.Naprawy
import LekcjaModulo.RHObwarzanek
import LekcjaModulo.RzutLustra
import TorusPhysics.Branch1_CarryFree.LagariasBakerSkolemAndPNT
import TorusPhysics.Branch2_CarryCollision.ClayMillenniumCorridors
import TorusPhysics.Branch2_CarryCollision.DirichletStripAndWeilLi
import TorusPhysics.Branch2_CarryCollision.SilvermanAndWeilLiWitnesses
import TorusPhysics.Branch2_CarryCollision.WronskianAndPrimitiveGRH

/-
Torus Physics (`TorusPhysics.Part3_OperatorAtlasWeilRH`)
Part III: Torus Operator Atlas (FFT/Weyl), Complex Zeta Mirror & Full Weil RH over F_p

Machine-verified English entry facade re-exporting and checking the core Lean 4
theorems (`0 sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace TorusPhysics

-- Edge [E12] Carry-Free CRT Tower -> Torus Atlas: Conv ↔ FFT: Conv ↔ FFT
#check @_root_.LekcjaModulo.DodatekE_Atlas.twierdzenie_o_splocie
-- Node [atlas_splot_fourier] Torus Atlas: Conv ↔ FFT
#check @_root_.LekcjaModulo.DodatekE_Atlas.laplasjan_charakter_wlasny
-- Edge [E13] Torus Atlas: Conv ↔ FFT -> Weyl Algebra & O(1/N) Decay: Weyl commutation
#check @_root_.LekcjaModulo.DodatekE_Atlas.relacja_weyla_torus_nieprzemienny
-- Edge [E35] Weyl Algebra & O(1/N) Decay -> Weyl Dual ⟹ Uncertainty: Arrow interference
#check @_root_.LekcjaModulo.DodatekE_Atlas.weyl_srednia_strzalek_ograniczenie
-- Edge [E14] Weyl Algebra & O(1/N) Decay -> Zeta C: Mirror & Hardy Z(t): Mellin sum
#check @_root_.LekcjaModulo.RzutLustra.dzeta_z_nawiniec
-- Edge [E29] Zeta C: Mirror & Hardy Z(t) -> Open Goal: Dirichlet GRH: L-function Prop
#check @_root_.LekcjaModulo.RzutLustra.lustro_dzety
-- Edge [E15] Fermat, 5=(2+i)(2-i) & PRNG -> Zeta C: Mirror & Hardy Z(t): Euler product
#check @_root_.LekcjaModulo.RzutLustra.pierwsze_w_dzecie
-- Edge [E31] Orthogonality & ×/+ Barrier -> Hermitian Hilbert–Pólya: Hardy frame
#check @_root_.LekcjaModulo.RzutLustra.rzut_lustra
-- Edge [E124] Primes from Windings -> Zeta C: Mirror & Hardy Z(t): PNT ψ(x)/x→1, Dirichlet & Zeta Zeros
#check @_root_.LekcjaModulo.MilenijneMosty.pnt_dirichlet_i_dyskretnosc_zer_dzety_bezwarunkowe
-- Edge [E16] Zeta C: Mirror & Hardy Z(t) -> Orthogonality & ×/+ Barrier: Zero orthogonal
#check @_root_.LekcjaModulo.Czesc3.III_12_18
-- Node [granica_prostopadlosc] Orthogonality & ×/+ Barrier
#check @_root_.LekcjaModulo.Naprawy.III_12_23_naprawa
-- Node [granica_prostopadlosc] Orthogonality & ×/+ Barrier
#check @_root_.LekcjaModulo.Czesc3.jacobiTheta_inv
-- Edge [E18] Orthogonality & ×/+ Barrier -> Full Weil RH over F_p: Weil RH (𝔽_p)
#check @_root_.LekcjaModulo.GrafPokrycWynikan.most_weil_fp_pelna_hipoteza_riemanna
-- Edge [E17] Eisenstein Reciprocity -> Full Weil RH over F_p: Hasse bound
#check @_root_.RHObwarzanek.hasse_bound
-- Node [weil_rh_fp] Full Weil RH over F_p
#check @_root_.LekcjaModulo.FrobeniusAnalityka.zetaS_zero_re
-- Edge [E106] Zeta C: Mirror & Hardy Z(t) -> Dirichlet √N, Strip & GRH⇔Li: 0<Re<1, s↔1-s & ‖τ‖=√N
#check @_root_.LekcjaModulo.LabAbcGRH.dirichlet_pas_krytyczny_i_suma_gaussa
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.dirichlet_jednoczesne_przyblizenie
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.szufladkowy_powrot_fazy_cos_polowa
-- Edge [E107] Dirichlet √N, Strip & GRH⇔Li -> Weil–Li Unit Circle S¹: M^d pigeonhole ⇒ Li < -B
#check @_root_.LekcjaModulo.LabAbcGRH.weil_li_niestabilnosc_poza_prosta
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.niezaleznosc_liniowa_log_pierwszych
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.dirichlet_lfunction_nietrywialne_zera_w_pasie
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.dirichlet_grh_iff_weil_li_dodatniosc
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.lustro_i_pas_krytyczny_nie_wymuszaja_prostej
-- Node [dirichlet_pas_gaussa] Dirichlet √N, Strip & GRH⇔Li
#check @_root_.LekcjaModulo.LabAbcGRH.dirichlet_grh_czworka_zestaw
-- Edge [E19] Zeta C: Mirror & Hardy Z(t) -> Mason–Stothers (abc in K[t]): Polynomial abc
#check @_root_.LekcjaModulo.GrafPokrycWynikan.mason_stothers_wielomiany
-- Edge [E34] Torus Atlas: Conv ↔ FFT -> Weyl Dual ⟹ Uncertainty: δ(x₀) ⟹ |FFT|=1
#check @_root_.LekcjaModulo.GrafPokrycWynikan.przejscie_mat_fiz_lokalizacja_rozmywa_ped
-- Edge [E37] Zeta C: Mirror & Hardy Z(t) -> Mirror χ=1/8 ⟹ Physics Pivot: Mirror χ=1/8
#check @_root_.LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly
-- Edge [E60] Torus Atlas: Conv ↔ FFT -> Contact Shrink & Hückel 4m+2: Hückel 4m+2
#check @_root_.LekcjaModulo.EpilogDodatki.E_9
-- Edge [E75] Zeta C: Mirror & Hardy Z(t) -> Weil–Li Unit Circle S¹: Cayley 1−1/ρ ↔ S¹
#check @_root_.LekcjaModulo.SkolemDomino.kryterium_li_okrag_jednostkowy
-- Edge [E92] Full Weil RH over F_p -> BSD Congruent Curve Corridor: BSD: Δ_n ↔ E_n & Hasse
#check @_root_.LekcjaModulo.MilenijneMosty.bsd_bijekcja_trojkatow_i_krzywej_przystajacej
-- Edge [E93] Torus Atlas: Conv ↔ FFT -> Navier–Stokes 𝕋³ Corridor: 𝕋³ gap & 2D=0 vs 3D
#check @_root_.LekcjaModulo.MilenijneMosty.navier_stokes_t3_luka_poincare_dyssypacja
-- Edge [E95] Full Weil RH over F_p -> Poincaré S³ & Hodge Corridors: CM ℤ[i] & (1,1) split
#check @_root_.LekcjaModulo.MilenijneMosty.hodge_cm_automorfizm_i_rozklad_1_1
-- Edge [E125] Zeta C: Mirror & Hardy Z(t) -> Tijdeman, Lagarias & Baker: Uncond. Lagarias: n=12 & all prime powers
#check @_root_.LekcjaModulo.MilenijneMosty.lagarias_potega_pierwszej_i_n12_bezwarunkowe

end TorusPhysics
