"""Zunifikowany trójwarstwowy silnik geometryczny Wydania Przyczynowego („Lekcja modulo”).

Warstwy:
- Warstwa A (`warstwa_a_obiegi`): zagnieżdżenie euklidesowe 3D (solenoid i rura Mandelbrota),
  wieża CRT bez przeniesień oraz Atlas Działań (splot/FFT, √L, ciepło, relacja Weyla).
- Warstwa B (`warstwa_b_relatywistyczna`): kowariantny silnik fazowy 2. rzędu w czasie i przestrzeni
  (ω² − k² = μ², dwa znaki ładunku Noether, stabilizacja Skyrme'a w 3D, odwracalny Verlet),
  sieciowy spinor Diraca 1D oraz redukcja do GPE przy małych pędach.
- Warstwa C (`warstwa_c_t3_gpe`): granica niskich prędkości Manakov SU(2) + dynamiczny Maxwell
  Koguta–Susskinda w kanonicznej konwencji `torus_fiz` + pasywny `odpływ` + rzut SL(2, ℂ).
- Atomy i Mendelejew (`atomy_mendelejew`): rzut Focka ℝ³ → S³, harmoniki hipersferyczne
  oraz pełna Tablica Mendelejewa (Z = 1..118) z reguły ekranowania (n + l, n).
"""

from .atoms_mendeleev import (
    ELEMENTY,
    harmonika_s3,
    pojemnosc_powloki,
    rzut_focka_s3,
    tablica_mendelejewa,
    weryfikuj_ortonormalnosc_s3,
)
from .layer_a_windings import (
    AtlasDzialan,
    WiezaCRT,
    kardioida_c,
    rura_mandelbrota_3d,
    solenoid_binarny,
    zanurzenie_solenoidu_3d,
)
from .layer_b_relativistic import (
    KowariantnySilnikFazowy,
    SpinorDiraca1D,
    energia_skalowania_skyrme_3d,
    lancuch_ksztaltu_wymuszonego_alpha,
    metryka_wykladnicza_i_cien,
    redshift_kosmologiczny,
    redukcja_do_gpe,
    stozki_rzeki_painleve_gullstrand,
)
from .layer_c_t3_gpe import (
    PasywnyOdplyw,
    T3CechowanieEM,
    faza_berry_hopfa,
    rzut_hopfa_s2,
    sl2c_dzialanie_na_czterowektor,
    wektor_na_hermitowska,
)
from .lab_abc_grh import (
    analiza_czworki_weila_li,
    audyt_ataku_eulera_hadamarda_grh,
    audyt_ekstremalnych_trojek_abc,
    audyt_klina_mumforda_noethera_sl2c,
    audyt_mostu_posredniego_p_vs_np,
    audyt_sum_gaussa_dirichleta,
    audyt_wiezy_eulera_lte,
    bezout_minimalny_klin,
    radykal_int,
    szufladkowy_powrot_fazy,
)
from .primordial_creation_unit import (
    krok_jednostki_kreacji,
    symuluj_zagniezdzone_swiaty,
)

__all__ = [
    "WiezaCRT",
    "AtlasDzialan",
    "kardioida_c",
    "zanurzenie_solenoidu_3d",
    "rura_mandelbrota_3d",
    "solenoid_binarny",
    "KowariantnySilnikFazowy",
    "SpinorDiraca1D",
    "energia_skalowania_skyrme_3d",
    "lancuch_ksztaltu_wymuszonego_alpha",
    "metryka_wykladnicza_i_cien",
    "stozki_rzeki_painleve_gullstrand",
    "redukcja_do_gpe",
    "redshift_kosmologiczny",
    "T3CechowanieEM",
    "PasywnyOdplyw",
    "rzut_hopfa_s2",
    "faza_berry_hopfa",
    "wektor_na_hermitowska",
    "sl2c_dzialanie_na_czterowektor",
    "ELEMENTY",
    "rzut_focka_s3",
    "pojemnosc_powloki",
    "harmonika_s3",
    "weryfikuj_ortonormalnosc_s3",
    "tablica_mendelejewa",
    "radykal_int",
    "bezout_minimalny_klin",
    "audyt_ekstremalnych_trojek_abc",
    "audyt_wiezy_eulera_lte",
    "audyt_sum_gaussa_dirichleta",
    "szufladkowy_powrot_fazy",
    "analiza_czworki_weila_li",
    "audyt_klina_mumforda_noethera_sl2c",
    "audyt_ataku_eulera_hadamarda_grh",
    "audyt_mostu_posredniego_p_vs_np",
    "krok_jednostki_kreacji",
    "symuluj_zagniezdzone_swiaty",
]
