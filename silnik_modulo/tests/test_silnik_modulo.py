"""Kompleksowa bateria testów trójwarstwowego silnika geometrycznego `silnik_modulo`."""
from __future__ import annotations

import math

import numpy as np

from silnik_modulo import (
    ELEMENTY,
    AtlasDzialan,
    KowariantnySilnikFazowy,
    PasywnyOdplyw,
    SpinorDiraca1D,
    T3CechowanieEM,
    WiezaCRT,
    energia_skalowania_skyrme_3d,
    faza_berry_hopfa,
    harmonika_s3,
    kardioida_c,
    lancuch_ksztaltu_wymuszonego_alpha,
    metryka_wykladnicza_i_cien,
    pojemnosc_powloki,
    redshift_kosmologiczny,
    redukcja_do_gpe,
    rura_mandelbrota_3d,
    rzut_focka_s3,
    rzut_hopfa_s2,
    sl2c_dzialanie_na_czterowektor,
    solenoid_binarny,
    stozki_rzeki_painleve_gullstrand,
    tablica_mendelejewa,
    weryfikuj_ortonormalnosc_s3,
    zanurzenie_solenoidu_3d,
)
from silnik_modulo.warstwa_a_obiegi import prog_paczkowania_udzial


# --- Warstwa A: Solenoid 3D, Fraktal Mandelbrota 3D, CRT, Atlas Działań ---


def test_solenoid_3d_zanurzenie_bez_samoprzeciec() -> None:
    res = zanurzenie_solenoidu_3d(R=4.0, radii=(0.9, 0.25, 0.05), windings=(3, 7, 11), n_samples=2048)
    assert len(res["pietra"]) == 4  # rdzeń + 3 piętra
    stats = res["statystyki_pieter"]
    for st in stats:
        assert st["odl_od_rdzenia_max_blad"] < 1e-12
        assert st["min_odstep_nierownoleglych"] > 0.04
    # Całkowite pole przekroju wszystkich 231 nitek 3. piętra jest mniejsze niż pole przekroju 1. rury
    assert res["pole_przekroju_ostatniego_pietra"] < math.pi * (0.9 ** 2)


def test_rura_mandelbrota_3d_punkt_staly_i_jedna_piata() -> None:
    res = rura_mandelbrota_3d()
    for th, branch in res["galezie"].items():
        assert branch["reziduum_punktu_stalego"] < 1e-15, f"Błąd punktu stałego dla ϑ={th}"
        assert abs(branch["modul_mnoznika"] - 1.0) < 1e-15
        # Dla ułamków 1/6 i 1/2 po 6 i 2 krokach mnożnik wraca do 1
        assert branch["punkty_3d"].shape == (128, 3)

    udzial = prog_paczkowania_udzial()
    assert abs(udzial["c0_sq"] - 1.0 / 16.0) < 1e-15
    assert abs(udzial["delta_s"] - 1.0 / 8.0) < 1e-15
    assert abs(udzial["delta_t"] - 1.0 / 2.0) < 1e-15
    assert abs(udzial["udzial"] - 0.2) < 1e-15


def test_kardioida_nadwyzka_uniwersalna() -> None:
    c0_sq = abs(kardioida_c(0.0)) ** 2
    for th in np.linspace(0.0, 1.0, 37):
        nadwyzka = abs(kardioida_c(float(th))) ** 2 - c0_sq
        teoria = 0.5 * (math.sin(math.pi * float(th)) ** 2)
        assert abs(nadwyzka - teoria) < 1e-15


def test_solenoid_binarny_17_bitow() -> None:
    res = solenoid_binarny(17, phi0_turn=0.123456)
    assert res["pojemnosc"] == 131072
    assert len(res["fazy_wiezy"]) == 17


def test_wieza_crt_bez_przeniesien() -> None:
    wieza = WiezaCRT((2, 3, 5, 7, 11, 13))
    assert wieza.okres_pelny == 30030
    a, b = 12345, 21987
    ra, rb = wieza.koduj(a), wieza.koduj(b)
    assert wieza.dekoduj(wieza.dodaj(ra, rb)) == (a + b) % wieza.okres_pelny
    assert wieza.dekoduj(wieza.pomnoz(ra, rb)) == (a * b) % wieza.okres_pelny


def test_atlas_dzialan_splot_i_fft() -> None:
    rng = np.random.default_rng(42)
    f = rng.normal(size=32) + 1j * rng.normal(size=32)
    g = rng.normal(size=32) + 1j * rng.normal(size=32)
    s_direct = AtlasDzialan.splot_1d(f, g)
    s_fft = AtlasDzialan.splot_przez_fft(f, g)
    assert np.max(np.abs(s_direct - s_fft)) < 1e-12


def test_atlas_dzialan_operatorowy_t2() -> None:
    res = AtlasDzialan.rachunek_operatorowy_t2(N=32, t_cieplo=0.05)
    assert res["blad_funkcji_wlasnej"] < 1e-13
    assert res["blad_pierwiastka_L"] < 1e-13
    assert res["blad_polgrupy_ciepla"] < 1e-13


def test_atlas_dzialan_relacja_weyla() -> None:
    res = AtlasDzialan.relacja_weyla(N=24, a=5, k=7)
    assert res["blad_komutacji"] < 1e-13


# --- Warstwa B: Kowariantny Silnik Czasoprzestrzenny, Dirac, Skyrme, Kosmologia ---


def test_warstwa_b_odwracalnosc_verleta_nieliniowego() -> None:
    rng = np.random.default_rng(101)
    N = 24
    alpha = rng.uniform(-math.pi, math.pi, size=N)
    silnik = KowariantnySilnikFazowy(N=N, kappa=0.8, mu=1.3, lam=0.45, links=np.exp(1j * alpha))
    psi0 = rng.normal(size=(N, 2)) + 1j * rng.normal(size=(N, 2))
    pi0 = rng.normal(size=(N, 2)) + 1j * rng.normal(size=(N, 2))

    psi1, pi1 = silnik.ewoluuj(psi0, pi0, dt=0.02, kroki=50)
    psi2, pi2 = silnik.ewoluuj(psi1, pi1, dt=-0.02, kroki=50)
    assert np.max(np.abs(psi2 - psi0)) < 1e-13
    assert np.max(np.abs(pi2 - pi0)) < 1e-13


def test_warstwa_b_zachowanie_energii_i_stozek_dyspersji() -> None:
    silnik = KowariantnySilnikFazowy(N=48, kappa=1.0, mu=1.5, lam=0.0)
    omega, psi0, pi0 = silnik.widmo_dyspersji_swobodnej(mode_m=3, znak_czestosci=1)
    # Sprawdź wzór relatywistyczny ω² − Ω²(k) = μ²
    k = 2.0 * math.pi * 3 / 48
    k_eff2 = 4.0 * math.sin(0.5 * k) ** 2
    assert abs((omega ** 2 - k_eff2) - 1.5 ** 2) < 1e-13

    e0 = silnik.energia(psi0, pi0)
    q0 = silnik.ladunek_noether(psi0, pi0)
    psiT, piT = silnik.ewoluuj(psi0, pi0, dt=0.005, kroki=400)
    eT = silnik.energia(psiT, piT)
    qT = silnik.ladunek_noether(psiT, piT)
    assert abs(eT - e0) / e0 < 1e-5
    # Velocity Verlet zachowuje ładunek Noether dokładnie!
    assert abs(qT - q0) < 1e-13

    # Ewolucja fazy dokładnie o exp(-i ω T) w granicy małego dt
    T_tot = 400 * 0.005
    phase_err = np.max(np.abs(psiT - np.exp(-1j * omega * T_tot) * psi0))
    assert phase_err < 1e-4


def test_warstwa_b_dwa_znaki_ladunku_czastka_antyczastka() -> None:
    silnik = KowariantnySilnikFazowy(N=32, kappa=0.6, mu=2.0, lam=0.0)
    _, psi_pos, pi_pos = silnik.widmo_dyspersji_swobodnej(mode_m=2, znak_czestosci=1)
    _, psi_neg, pi_neg = silnik.widmo_dyspersji_swobodnej(mode_m=2, znak_czestosci=-1)
    q_pos = silnik.ladunek_noether(psi_pos, pi_pos)
    q_neg = silnik.ladunek_noether(psi_neg, pi_neg)
    assert q_pos > 0.0
    assert q_neg < 0.0
    assert abs(q_pos + q_neg) < 1e-13


def test_warstwa_b_redukcja_do_gpe() -> None:
    res = redukcja_do_gpe(N=64, kappa=1.0, mu=25.0, dt=0.0005, T=1.2)
    assert res["blad_wzgledny_L2"] < 0.005


def test_warstwa_b_derrick_vs_skyrme_3d() -> None:
    lams = np.linspace(0.2, 4.0, 2001)
    res = energia_skalowania_skyrme_3d(E2=2.0, E0=0.0, E4=8.0, lam_grid=lams)
    # Bez E4 energia Derricka jest ściśle rosnąca
    assert np.all(np.diff(res["E_derrick"]) > 0)
    # Z członem E4 minimum leży w √(E4/E2) = √(8/2) = 2.0, energia = 2√(16) = 8.0
    assert abs(res["lam_min_num"] - 2.0) < 2e-3
    assert abs(res["E_min_num"] - 8.0) < 1e-5
    assert abs(res["lam_teor_E0_zero"] - 2.0) < 1e-15


def test_warstwa_b_spinor_diraca_1d() -> None:
    dirac = SpinorDiraca1D(N=20, mu=1.2, c=1.0)
    H = dirac.macierz_hamiltonianu()
    assert np.max(np.abs(H - H.conj().T)) < 1e-14
    evals = np.linalg.eigvalsh(H)
    for m in range(20):
        e_neg, e_pos = dirac.wartosci_wlasne_mody(m)
        assert np.min(np.abs(evals - e_pos)) < 1e-12
        assert np.min(np.abs(evals - e_neg)) < 1e-12
    # Sprawdź ścisłą unitarność kroku Cayleya
    rng = np.random.default_rng(19)
    psi0 = rng.normal(size=40) + 1j * rng.normal(size=40)
    psi1 = dirac.krok_cayleya(psi0, dt=0.05)
    assert abs(np.linalg.norm(psi1) - np.linalg.norm(psi0)) < 1e-14
    psi_back = dirac.krok_cayleya(psi1, dt=-0.05)
    assert np.max(np.abs(psi_back - psi0)) < 1e-14


def test_warstwa_b_redshift_kosmologiczny() -> None:
    phi1, phi2, phi3 = 0.12, 0.45, 0.91
    z12 = redshift_kosmologiczny(phi1, phi2)
    z23 = redshift_kosmologiczny(phi2, phi3)
    z13 = redshift_kosmologiczny(phi1, phi3)
    assert abs(z12 * z23 - z13) < 1e-14


# --- Warstwa C: Cechowanie U(1), Maxwell 3D, Hopf/Berry, Odpływ, SL(2, ℂ) ---


def test_warstwa_c_niezmienniczosc_cechowania_1d() -> None:
    rng = np.random.default_rng(77)
    N = 32
    psi = rng.normal(size=(N, 2)) + 1j * rng.normal(size=(N, 2))
    U = np.exp(1j * rng.uniform(-math.pi, math.pi, size=N))
    alpha = rng.uniform(-math.pi, math.pi, size=N)
    e0 = T3CechowanieEM.energia_linkow_1d(psi, U, kappa=0.7)
    psi_p, U_p = T3CechowanieEM.transformuj_cechowanie_1d(psi, U, alpha)
    e1 = T3CechowanieEM.energia_linkow_1d(psi_p, U_p, kappa=0.7)
    assert abs(e1 - e0) < 1e-13


def test_warstwa_c_prawo_gaussa_3d() -> None:
    rng = np.random.default_rng(88)
    shape = (3, 8, 8, 8)
    E = rng.normal(size=shape)
    A = rng.normal(size=shape)
    J = rng.normal(size=shape)
    rho = rng.normal(size=(8, 8, 8))
    res = T3CechowanieEM.sprawdz_prawo_gaussa_ampere(E, A, J, rho, dt=0.05)
    assert res["max_div_rotB"] < 1e-13
    assert res["max_dryf_gaussa"] < 1e-13


def test_warstwa_c_hopf_wspolna_faza_i_berry_sin2() -> None:
    chi = 1.0 / 8.0  # torus Clifforda -> ½ obrotu (znak minus!)
    psi = np.array([math.cos(2 * math.pi * chi) * np.exp(0.4j), math.sin(2 * math.pi * chi) * np.exp(-0.7j)])
    n_przed = rzut_hopfa_s2(psi)
    n_po = rzut_hopfa_s2(np.exp(1.23j) * psi)
    assert np.max(np.abs(n_przed - n_po)) < 1e-15

    # Faza geometryczna Berry'ego: 2π sin²(2πχ)? Sprawdź dla kilku kątów χ ∈ {0, 1/12, 1/8, 1/6, 1/4}
    for th in (1.0 / 12.0, 1.0 / 8.0, 1.0 / 6.0):
        res = faza_berry_hopfa(th, n_steps=4000)
        assert res["blad"] < 1e-3, f"Błąd fazy Berry'ego dla χ={th}: {res}"


def test_warstwa_c_sl2c_minkowski_i_pasywny_odplyw() -> None:
    # Macierz z SL(2, ℂ): M = diag(e^{η/2}, e^{-η/2}) · SU(2) (boost + obrót)
    eta = 0.73
    boost = np.array([[math.exp(0.5 * eta), 0.0], [0.0, math.exp(-0.5 * eta)]], dtype=complex)
    th = 0.41
    rot = np.array([[math.cos(th), 1j * math.sin(th)], [1j * math.sin(th), math.cos(th)]], dtype=complex)
    M = boost @ rot
    x = np.array([3.5, -1.1, 0.8, 1.9], dtype=float)
    res = sl2c_dzialanie_na_czterowektor(M, x)
    assert abs(res["det_M"] - 1.0) < 1e-14
    assert res["blad_niezmienniczosci"] < 1e-13

    rng = np.random.default_rng(5)
    psi0 = rng.normal(size=(16, 2)) + 1j * rng.normal(size=(16, 2))
    gamma = np.linspace(0.0, 0.3, 16)
    odp = PasywnyOdplyw(psi0, gamma)
    for _ in range(10):
        _, _, blad = odp.krok_tlumienia(0.1)
        assert blad < 1e-13


# --- Atomy, Sfera Hopfa–Focka S³ i Tablica Mendelejewa ---


def test_atomy_rzut_focka_na_s3() -> None:
    rng = np.random.default_rng(314)
    p = rng.normal(size=(50, 3)) * 3.0
    u = rzut_focka_s3(p, p0=1.7)
    norm_sq = np.sum(u ** 2, axis=1)
    assert np.max(np.abs(norm_sq - 1.0)) < 1e-14


def test_atomy_harmoniki_s3_ortonormalnosc() -> None:
    res = weryfikuj_ortonormalnosc_s3(n_samples=120000, seed=2026)
    assert res["liczba_orbitali"] == 14
    assert res["max_blad_grama"] < 0.025


def test_atomy_tablica_mendelejewa_118() -> None:
    assert len(ELEMENTY) == 118
    assert [pojemnosc_powloki(n) for n in (1, 2, 3, 4, 5)] == [2, 8, 18, 32, 50]
    tbl = tablica_mendelejewa()
    assert tbl["dlugosci_okresow"] == [2, 8, 8, 18, 18, 32, 32]
    assert tbl["gazy_szlachetne"] == [2, 10, 18, 36, 54, 86, 118]
    assert [tbl["pierwiastki"][z - 1]["symbol"] for z in (1, 2, 6, 10, 18, 26, 36, 54, 79, 86, 118)] == [
        "H", "He", "C", "Ne", "Ar", "Fe", "Kr", "Xe", "Au", "Rn", "Og"
    ]
    assert tbl["pierwiastki"][5]["konfiguracja"] == "1s^2 2s^2 2p^2"
    assert tbl["pierwiastki"][117]["konfiguracja"].endswith("7p^6")


def test_warstwa_b_lancuch_ksztaltu_wymuszonego_alpha() -> None:
    res = lancuch_ksztaltu_wymuszonego_alpha()
    assert abs(res["lambda"] - 0.2) < 1e-15
    assert abs(res["j_lambda"] - 148176.0 / 25.0) < 1e-10
    assert abs(res["y_star"] - 1.36007058) < 1e-7
    assert abs(res["inv_alpha"] - 137.0502) < 1e-3
    assert res["blad_wzgledny"] < 2e-4


def test_warstwa_b_metryka_wykladnicza_i_cien() -> None:
    r = np.linspace(0.5, 4.0, 351)  # zawiera dokładnie r/rs = 1.0
    res = metryka_wykladnicza_i_cien(r)
    assert abs(res["b_min_r_over_rs"] - 1.0) < 1e-12
    assert abs(res["b_min_wartosc"] - math.e) < 1e-12
    teor_procent = 100.0 * ((2.0 * math.e) / (3.0 * math.sqrt(3.0)) - 1.0)
    assert abs(res["nadwyzka_procent"] - teor_procent) < 1e-12
    assert abs(res["nadwyzka_procent"] - 4.626716) < 1e-5
    assert res["gamma_ppn"] == 1.0
    assert res["beta_ppn"] == 1.0
    assert np.allclose(res["tempo_zegara"] * res["rozciagniecie_linijki"], 1.0)


def test_warstwa_b_stozki_rzeki_pg() -> None:
    stozki = stozki_rzeki_painleve_gullstrand((10.0, 2.0, 1.0, 0.5))
    # Na zewnątrz (r > rs): promień wychodzący ucieka (c_out > 0)
    assert stozki[0]["c_out"] > 0.0
    assert stozki[1]["c_out"] > 0.0
    # Na horyzoncie (r = rs): v = 1, c_out = 0
    assert abs(stozki[2]["v_rzeki"] - 1.0) < 1e-15
    assert abs(stozki[2]["c_out"]) < 1e-15
    # Wewnątrz (r < rs): obie krawędzie stożka opadają do środka
    assert stozki[3]["c_out"] < 0.0
    assert stozki[3]["c_in"] < 0.0
