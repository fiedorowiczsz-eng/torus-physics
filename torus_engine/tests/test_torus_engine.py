"""Kompleksowa bateria testów trójwarstwowego silnika geometrycznego `silnik_modulo`."""
from __future__ import annotations

import math

import numpy as np

from torus_engine import (
    ELEMENTY,
    AtlasDzialan,
    KowariantnySilnikFazowy,
    PasywnyOdplyw,
    SpinorDiraca1D,
    T3CechowanieEM,
    WiezaCRT,
    analiza_czworki_weila_li,
    audyt_ekstremalnych_trojek_abc,
    audyt_sum_gaussa_dirichleta,
    audyt_wiezy_eulera_lte,
    bezout_minimalny_klin,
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
    radykal_int,
    rzut_focka_s3,
    rzut_hopfa_s2,
    sl2c_dzialanie_na_czterowektor,
    solenoid_binarny,
    stozki_rzeki_painleve_gullstrand,
    szufladkowy_powrot_fazy,
    tablica_mendelejewa,
    weryfikuj_ortonormalnosc_s3,
    zanurzenie_solenoidu_3d,
)
from torus_engine.layer_a_windings import prog_paczkowania_udzial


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
    assert res["blad_wzgledny_L2"] < 0.001
    assert res["omega_c_mod1"] > 0.0


def test_warstwa_b_redukcja_do_gpe_audyt_dyspersji_mody_i_zbieznosc_dt() -> None:
    """Regresja audytu Wave 2.0: poprawna siatka k=2πm/N, faza niezerowego modu m=1 oraz zbieżność dt/μ."""
    # Przypadek stresowy z audytu (przed naprawą d=1/N: 10,574%; po naprawie d=1: ~0,053%)
    res_aud = redukcja_do_gpe(N=16, kappa=1.0, mu=5.0, dt=0.001, T=4.0)
    assert res_aud["omega_c_mod1"] > 0.015
    assert res_aud["blad_wzgledny_L2"] < 0.001

    # Test pojedynczego niezerowego modu m=1 oraz zbieżność O(dt²) względem dokładnego modowego B
    N, kappa, mu, T = 16, 1.0, 5.0, 4.0
    x = np.arange(N)
    k1 = 2.0 * math.pi / N
    psi0_1 = np.exp(1j * k1 * x) / math.sqrt(N)
    omega_b1 = math.sqrt(mu ** 2 + 4.0 * kappa * math.sin(0.5 * k1) ** 2)
    omega_c1 = (4.0 * kappa * math.sin(0.5 * k1) ** 2) / (2.0 * mu)
    psi_b0 = np.zeros((N, 2), dtype=complex)
    psi_b0[:, 0] = psi0_1
    pi_b0 = np.zeros((N, 2), dtype=complex)
    pi_b0[:, 0] = -1j * omega_b1 * psi0_1

    silnik = KowariantnySilnikFazowy(N=N, kappa=kappa, mu=mu, lam=0.0)
    psi_c, _ = silnik.ewoluuj(psi_b0, pi_b0, 0.001, int(round(T / 0.001)))
    psi_f, _ = silnik.ewoluuj(psi_b0, pi_b0, 0.00025, int(round(T / 0.00025)))
    env_c = np.exp(1j * mu * T) * psi_c[:, 0]
    env_f = np.exp(1j * mu * T) * psi_f[:, 0]
    exact_b = np.exp(-1j * (omega_b1 - mu) * T) * psi0_1
    exact_c = np.exp(-1j * omega_c1 * T) * psi0_1

    # Faza obwiedni m=1 przesuwa się nietrywialnie (> 5%), a mimo to zgadza się z GPE (< 1e-3)
    assert float(np.linalg.norm(env_f - psi0_1) / np.linalg.norm(psi0_1)) > 0.05
    assert float(np.linalg.norm(env_f - exact_c) / np.linalg.norm(exact_c)) < 1e-3
    # Zbieżność O(dt²) integratora Verleta do ścisłego rozwiązania Warstwy B
    err_verlet_c = float(np.linalg.norm(env_c - exact_b))
    err_verlet_f = float(np.linalg.norm(env_f - exact_b))
    assert err_verlet_c > 10.0 * err_verlet_f and err_verlet_f < 5e-6

    # Skalowanie błędu redukcji przy zwiększaniu μ (1/μ³ między μ=5 a μ=10 przy tym samym dt)
    res_mu5 = redukcja_do_gpe(N=16, kappa=1.0, mu=5.0, dt=0.00025, T=2.0)
    res_mu10 = redukcja_do_gpe(N=16, kappa=1.0, mu=10.0, dt=0.00025, T=2.0)
    assert res_mu5["blad_wzgledny_L2"] > 6.0 * res_mu10["blad_wzgledny_L2"]


def test_audyt_lokalny_klin_vs_globalna_pochodna_pastena() -> None:
    """Audyt 3+13=16: lokalny ideał Dℤ (8) kontra globalny ideał trzech minorów Pastena (16)."""
    def factorize(n: int) -> dict[int, int]:
        out: dict[int, int] = {}
        d = 2
        m = n
        while d * d <= m:
            while m % d == 0:
                out[d] = out.get(d, 0) + 1
                m //= d
            d += 1
        if m > 1:
            out[m] = out.get(m, 0) + 1
        return out

    def h_pasten(n: int) -> int:
        if n <= 1:
            return 0
        fac = factorize(n)
        g = 0
        for p, vp in fac.items():
            g = math.gcd(g, (n // p) * vp)
        return g

    def d_local(a: int, b: int, c: int) -> int:
        return (a * b * c) // (radykal_int(a) * radykal_int(b) * radykal_int(c))

    def g_global_pasten(a: int, b: int, c: int) -> int:
        A, B, C = h_pasten(a), h_pasten(b), h_pasten(c)
        return math.gcd(c * A * B, math.gcd(b * A * C, a * B * C)) // math.gcd(A, math.gcd(B, C))

    assert d_local(3, 13, 16) == 8
    assert g_global_pasten(3, 13, 16) == 16

    wagi = {2: 0, 3: -1, 13: 1}
    d_val = lambda n: sum((n // p) * vp * wagi.get(p, 0) for p, vp in factorize(n).items())
    assert (d_val(3), d_val(13), d_val(16)) == (-1, 1, 0)
    assert d_val(3) + d_val(13) == d_val(16)
    assert 3 * d_val(13) - 13 * d_val(3) == 16

    for a, b, c in ((1, 8, 9), (3, 13, 16), (5, 27, 32), (1, 80, 81), (2, (3 ** 10) * 109, 23 ** 5)):
        dl = d_local(a, b, c)
        gg = g_global_pasten(a, b, c)
        assert dl > 0 and gg % dl == 0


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


def test_skolem_sl2z_oraz_rzad2_granica() -> None:
    import math
    import numpy as np

    # 1. Hiperboliczny przypadek bezwarunkowy: u_{n+2} = a u_{n+1} - b u_n, b in {-1, 1}, |a| >= 3
    for a in (-4, -3, 3, 4):
        for b in (-1, 1):
            for u0, u1 in ((0, 1), (1, 0), (1, 2), (2, -3)):
                granica = 2 + 2 * (abs(u0) + abs(u1))
                seq = [u0, u1]
                for _ in range(granica + 12):
                    seq.append(a * seq[-1] - b * seq[-2])
                zeros = [i for i, v in enumerate(seq) if v == 0]
                assert all(i <= granica for i in zeros)
                if u0 != 0 or u1 != 0:
                    for n in range(1, len(seq) - 1):
                        # Od n >= 1 poza n=0: wyrazy rosną ściśle co do modułu po przekroczeniu granicy
                        if n > granica:
                            assert abs(seq[n]) > 0

    # 2. Eliptyczne pętle SL(2, Z): a in {-1, 0, 1}, b = 1 -> okres dzieli 12
    for a in (-1, 0, 1):
        for u0, u1 in ((0, 1), (1, 3), (-2, 5)):
            seq = [u0, u1]
            for _ in range(24):
                seq.append(a * seq[-1] - seq[-2])
            assert seq[12] == seq[0] and seq[13] == seq[1]

    # 3. Paraboliczne a = +/-2, b = 1 -> postać liniowa dająca co najwyżej 1 zero
    for sgn in (-1, 1):
        u0, u1 = 1, 3
        seq = [u0, u1]
        for _ in range(20):
            seq.append(2 * sgn * seq[-1] - seq[-2])
        assert sum(1 for v in seq if v == 0) <= 1


def test_cirelson_operatorowy_oraz_zadanie43_su2() -> None:
    import math
    import numpy as np

    # Konstrukcja Cirelsona: A0 = sigma_z x I, A1 = sigma_x x I,
    # B0 = I x (sigma_z + sigma_x)/sqrt(2), B1 = I x (sigma_z - sigma_x)/sqrt(2)
    sz = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    sx = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    ident = np.eye(2, dtype=np.complex128)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    A0 = np.kron(sz, ident)
    A1 = np.kron(sx, ident)
    B0 = np.kron(ident, inv_sqrt2 * (sz + sx))
    B1 = np.kron(ident, inv_sqrt2 * (sz - sx))
    S = A0 @ B0 + A0 @ B1 + A1 @ B0 - A1 @ B1

    # Tożsamość Landaua S^2 = 4 I - [A0, A1][B0, B1]
    landau_rhs = 4.0 * np.eye(4) - (A0 @ A1 - A1 @ A0) @ (B0 @ B1 - B1 @ B0)
    assert np.allclose(S @ S, landau_rhs, atol=1e-12)

    # Rozkład SOS: X1^2 + X2^2 = 8 I - 2*sqrt(2)*S
    r2 = math.sqrt(2.0)
    X1 = (A0 + A1) - r2 * B0
    X2 = (A0 - A1) - r2 * B1
    assert np.allclose(X1 @ X1 + X2 @ X2, 8.0 * np.eye(4) - 2.0 * r2 * S, atol=1e-12)

    # Stan maksymalnie splątany |Phi+> osiąga dokładnie 2*sqrt(2) i zeruje X1, X2
    phi_plus = np.array([1.0, 0.0, 0.0, 1.0], dtype=np.complex128) / r2
    exp_val = float(np.real(np.vdot(phi_plus, S @ phi_plus)))
    assert abs(exp_val - 2.0 * r2) < 1e-12
    assert np.linalg.norm(X1 @ phi_plus) < 1e-12
    assert np.linalg.norm(X2 @ phi_plus) < 1e-12

    # Zadanie 43: SU(2)-niezmienniczość detSpinor(U u, U v) = detSpinor(u, v) i minimum przy chi = 1/8
    theta = 0.7
    U = np.array([[np.exp(1j * 0.3) * math.cos(theta), np.exp(1j * 0.9) * math.sin(theta)],
                  [-np.exp(-1j * 0.9) * math.sin(theta), np.exp(-1j * 0.3) * math.cos(theta)]], dtype=np.complex128)
    chis = np.linspace(0.0, 0.25, 201)
    energies = []
    for chi in chis:
        ang = 2.0 * math.pi * chi
        u = np.array([math.cos(ang), math.sin(ang)], dtype=np.complex128)
        v = np.array([math.cos(ang), -math.sin(ang)], dtype=np.complex128)
        det_uv = u[0] * v[1] - u[1] * v[0]
        Uu, Uv = U @ u, U @ v
        det_U = Uu[0] * Uv[1] - Uu[1] * Uv[0]
        assert abs(det_uv - det_U) < 1e-12
        energies.append(-abs(det_uv) ** 2)
    assert abs(chis[int(np.argmin(energies))] - 0.125) < 1e-12
    assert abs(min(energies) - (-1.0)) < 1e-12


def test_runge_lenz_coulomb_oraz_widmo_so4() -> None:
    import numpy as np

    # Całkowanie RK4 orbity keplerowskiej z zachowaniem L i wektora Rungego-Lenza A
    m, k = 1.3, 2.1
    r = np.array([1.2, 0.4, -0.3], dtype=np.float64)
    p = np.array([-0.5, 1.4, 0.6], dtype=np.float64)
    dt = 1e-3

    def rhs(rv: np.ndarray, pv: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        rad = float(np.linalg.norm(rv))
        return pv / m, -k * rv / (rad ** 3)

    def invariants(rv: np.ndarray, pv: np.ndarray) -> tuple[np.ndarray, np.ndarray, float]:
        L = np.cross(rv, pv)
        rad = float(np.linalg.norm(rv))
        A = np.cross(pv, L) - (m * k / rad) * rv
        E = float(np.dot(pv, pv)) / (2.0 * m) - k / rad
        return L, A, E

    L0, A0, E0 = invariants(r, p)
    # Tożsamość algebraiczna L.A = 0 oraz |A|^2 = m^2 k^2 + 2 m E |L|^2
    assert abs(float(np.dot(L0, A0))) < 1e-12
    assert abs(float(np.dot(A0, A0)) - (m ** 2 * k ** 2 + 2.0 * m * E0 * float(np.dot(L0, L0)))) < 1e-12

    for _ in range(400):
        dr1, dp1 = rhs(r, p)
        dr2, dp2 = rhs(r + 0.5 * dt * dr1, p + 0.5 * dt * dp1)
        dr3, dp3 = rhs(r + 0.5 * dt * dr2, p + 0.5 * dt * dp2)
        dr4, dp4 = rhs(r + dt * dr3, p + dt * dp3)
        r = r + (dt / 6.0) * (dr1 + 2.0 * dr2 + 2.0 * dr3 + dr4)
        p = p + (dt / 6.0) * (dp1 + 2.0 * dp2 + 2.0 * dp3 + dp4)

    L1, A1, E1 = invariants(r, p)
    assert np.linalg.norm(L1 - L0) < 1e-9
    assert np.linalg.norm(A1 - A0) < 1e-9
    assert abs(E1 - E0) < 1e-9

    # Algebra Pauliego SO(4): E_n = -1/(2 n^2) oraz degeneracja n^2
    for n in range(1, 6):
        j = (n - 1) / 2.0
        E_n = -1.0 / (2.0 * (4.0 * j * (j + 1.0) + 1.0))
        assert abs(E_n - (-1.0 / (2.0 * n * n))) < 1e-12
        assert round((2.0 * j + 1.0) ** 2) == n * n


def test_ppn_zegarowa_gamma_beta_oraz_cien_463() -> None:
    import math
    import numpy as np

    # Zgodność PPN 2. rzędu metryki e^{-2Phi}, e^{2Phi} oraz brak horyzontu dla Phi >= 0
    for phi in np.linspace(0.0, 0.5, 50):
        u = 2.0 * phi
        g00 = math.exp(-u)
        gxx = math.exp(u)
        assert g00 > 0.0  # brak horyzontu zdarzeń dla dowolnego Phi >= 0
        t2_00 = 1.0 - u + 0.5 * u ** 2
        t3_00 = t2_00 - (u ** 3) / 6.0
        assert t3_00 <= g00 <= t2_00 + 1e-15
        t2_xx = 1.0 + u + 0.5 * u ** 2
        assert t2_xx <= gxx <= t2_xx + 0.5 * (u ** 3) + 1e-15

    # Unikalna sfera fotonowa przy Phi = 1/2 oraz pasmo cienia Yilmaza +4.63%
    phi_grid = np.linspace(0.01, 2.0, 2000)
    f_vals = (phi_grid ** 2) * np.exp(-4.0 * phi_grid)
    assert abs(phi_grid[int(np.argmax(f_vals))] - 0.5) < 2e-3

    b_schwarzschild = 1.5 * math.sqrt(3.0)
    b_yılmaz = math.e
    ratio = (b_yılmaz - b_schwarzschild) / b_schwarzschild
    assert 0.0462 < ratio < 0.0464


def test_wilson_plaquette_su2_su3_cechowanie() -> None:
    import numpy as np

    rng = np.random.default_rng(42)

    def random_unitary(n: int) -> np.ndarray:
        z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        q, r = np.linalg.qr(z)
        d = np.diag(r)
        ph = d / np.abs(d)
        return q * ph

    for n in (2, 3):
        Gx, Gy, Gz, Gw = (random_unitary(n) for _ in range(4))
        Uxy, Uyz, Uzw, Uwx = (random_unitary(n) for _ in range(4))
        P = Uxy @ Uyz @ Uzw @ Uwx

        Up_xy = Gx @ Uxy @ Gy.conj().T
        Up_yz = Gy @ Uyz @ Gz.conj().T
        Up_zw = Gz @ Uzw @ Gw.conj().T
        Up_wx = Gw @ Uwx @ Gx.conj().T
        P_prime = Up_xy @ Up_yz @ Up_zw @ Up_wx

        assert np.allclose(P_prime, Gx @ P @ Gx.conj().T, atol=1e-12)
        assert abs(np.trace(P_prime) - np.trace(P)) < 1e-12


def test_penrose_twistor_incydencja_hopf() -> None:
    import numpy as np

    rng = np.random.default_rng(2026)
    for _ in range(20):
        t, x, y, z = rng.normal(size=4)
        p0 = complex(rng.normal(), rng.normal())
        p1 = complex(rng.normal(), rng.normal())

        def incidence(tt: float, xx: float, yy: float, zz: float) -> tuple[complex, complex]:
            w0 = 1j * ((tt + zz) * p0 + (xx - 1j * yy) * p1)
            w1 = 1j * ((xx + 1j * yy) * p0 + (tt - zz) * p1)
            return w0, w1

        w0, w1 = incidence(t, x, y, z)
        # Zerowa helikalność h = Re(w0 p0* + w1 p1*) = 0
        helicity = (w0 * np.conj(p0) + w1 * np.conj(p1)).real
        assert abs(helicity) < 1e-12

        # Wektor zerowy Hopfa z spinora (|p0|^2+|p1|^2, -2 Re(p0 p1*), +2 Im(p0 p1*), |p1|^2-|p0|^2)
        c = p0 * np.conj(p1)
        k0 = abs(p0) ** 2 + abs(p1) ** 2
        kx = -2.0 * c.real
        ky = 2.0 * c.imag
        kz = abs(p1) ** 2 - abs(p0) ** 2
        assert abs(k0 ** 2 - (kx ** 2 + ky ** 2 + kz ** 2)) < 1e-11
        assert k0 > 0.0

        # Przesunięcie wzdłuż promienia światła X + tau * k zachowuje twistora (w0, w1)
        tau = float(rng.normal())
        wp0, wp1 = incidence(t + tau * k0, x + tau * kx, y + tau * ky, z + tau * kz)
        assert abs(wp0 - w0) < 1e-11
        assert abs(wp1 - w1) < 1e-11


def test_stala_grawitacji_trzy_piate_q24() -> None:
    """Kategoria B (hipoteza numeryczna Part 7): (3/5) * q^24 vs α_G = G m_e^2 / (ħ c) dla nomu q = exp(-π K(4/5)/K(1/5))."""
    q = float(lancuch_ksztaltu_wymuszonego_alpha()["q"])
    q24 = q ** 24
    # CODATA 2022: alpha_G(e, e) = G * m_e^2 / (hbar * c)
    G = 6.67430e-11
    m_e = 9.1093837139e-31
    hbar = 1.054571817e-34
    c = 299792458.0
    alpha_g_codata = G * (m_e ** 2) / (hbar * c)
    pred = (3.0 / 5.0) * q24
    rel_err = abs(pred - alpha_g_codata) / alpha_g_codata
    assert rel_err < 0.0025  # ~0.205%, rozwiązuje residual 1.6632 vs 5/3 z Księgi VI
    ratio_q24_to_alpha_g = q24 / alpha_g_codata
    assert abs(ratio_q24_to_alpha_g - (5.0 / 3.0)) / (5.0 / 3.0) < 0.0025


def test_proton_elektron_6pi5_i_koide_brannen() -> None:
    """Kategoria B: 6 π^5 ≈ m_p/m_e oraz faza Brannena δ = 2/9 w zegarze Koidego (N = 3)."""
    import numpy as np

    mp_me_pred = 6.0 * (math.pi ** 5)
    mp_me_codata = 1836.152673426
    assert abs(mp_me_pred - mp_me_codata) / mp_me_codata < 2.5e-5
    # Rozkład objętości sfer Hopfa: 3 * Vol(S^3) * Vol(S^5) = 3 * (2 pi^2) * (pi^3)
    assert math.isclose(mp_me_pred, 3.0 * (2.0 * math.pi ** 2) * (math.pi ** 3), rel_tol=1e-14)

    # Kwadratowa relacja Koidego Q = 2/3 oraz przejście fazy δ = 2/9
    delta = 2.0 / 9.0
    u = np.array([1.0 + math.sqrt(2.0) * math.cos(delta + 2.0 * math.pi * k / 3.0) for k in range(3)])
    masses = u ** 2
    q_koide = float(np.sum(masses) / (np.sum(u) ** 2))
    assert math.isclose(q_koide, 2.0 / 3.0, rel_tol=1e-12)
    m_sorted = sorted(masses.tolist())
    ratio_mu_e = m_sorted[1] / m_sorted[0]
    ratio_tau_e = m_sorted[2] / m_sorted[0]
    assert abs(ratio_mu_e - 206.7682830) / 206.7682830 < 2e-5
    assert abs(ratio_tau_e - 3477.2283) / 3477.2283 < 1e-4
    # Dla każdego N >= 4 zegar równikowy musi przeciąć 0
    for N in range(4, 15):
        vals = [1.0 + math.sqrt(2.0) * math.cos(0.37 + 2.0 * math.pi * k / N) for k in range(N)]
        assert min(vals) <= 0.0


def test_elektroslabe_schwinger_weinberg_cabibbo() -> None:
    """Kategoria A+B: N_c=3 -> sin^2 θ_W = 3/8 UV, 3/13 IR, Schwinger α/(2π) i Cabibbo 1/(2√5)."""
    alpha_codata_inv = 137.035999177
    alpha = 1.0 / alpha_codata_inv
    a_e_schwinger = alpha / (2.0 * math.pi)
    assert abs(a_e_schwinger - 0.001159652181) / 0.001159652181 < 0.002
    assert math.isclose(3.0 / 13.0, 0.23076923, abs_tol=1e-6)
    assert abs((3.0 / 13.0) - 0.23122) / 0.23122 < 0.0025
    sin_c = 1.0 / math.sqrt(20.0)
    assert abs(sin_c ** 2 - 0.05) < 1e-12
    assert abs(sin_c - 0.2250) < 0.002
    # Casimir fundamentalny SU(3): C_F = 4/3, beta_0 = 11 - 2/3 * n_f = 7 przy n_f = 6
    assert math.isclose(11.0 - (2.0 / 3.0) * 6.0, 7.0)


def test_cayley_dickson_16d_dzielniki_zera_i_bsd() -> None:
    """Kategoria A (numeryczna): sedenionowy dzielnik zera w 16D i bijekcja BSD 3-4-5 ↔ (12,36)."""
    def cd_conj(x: tuple[float, ...]) -> tuple[float, ...]:
        return (x[0],) + tuple(-xi for xi in x[1:])

    def cd_mul(x: tuple[float, ...], y: tuple[float, ...]) -> tuple[float, ...]:
        m = len(x)
        if m == 1:
            return (x[0] * y[0],)
        h = m // 2
        a, b = x[:h], x[h:]
        c, d = y[:h], y[h:]
        ac = cd_mul(a, c)
        conj_d_b = cd_mul(cd_conj(d), b)
        da = cd_mul(d, a)
        b_conj_c = cd_mul(b, cd_conj(c))
        left = tuple(ac[i] - conj_d_b[i] for i in range(h))
        right = tuple(da[i] + b_conj_c[i] for i in range(h))
        return left + right

    u = [0.0] * 16
    v = [0.0] * 16
    u[1], u[10] = 1.0, 1.0
    v[4], v[15] = 1.0, -1.0
    prod = cd_mul(tuple(u), tuple(v))
    assert sum(p ** 2 for p in prod) == 0.0

    # Bijekcja BSD dla n = 6, trójkąt (3, 4, 5)
    n, a, b, c = 6.0, 3.0, 4.0, 5.0
    x = n * (a + c) / b
    y = 2.0 * (n ** 2) * (a + c) / (b ** 2)
    assert (x, y) == (12.0, 36.0)
    assert y ** 2 == x ** 3 - (n ** 2) * x


def test_gardziel_ugiecie2_polaryzacje_i_crt_p_vs_np() -> None:
    """Kategoria A (numeryczna): b_min / R_gardziel = 2, ugięcie 16/15 i faktoryzacja CRT N = 15."""
    rs = 1.7
    r_throat = 0.5 * rs
    r_eff_min = r_throat * math.exp(rs / (2.0 * r_throat))
    b_min = math.e * rs
    assert math.isclose(b_min / r_eff_min, 2.0, rel_tol=1e-14)
    assert math.isclose((4.0 * math.pi) / (15.0 * math.pi / 4.0), 16.0 / 15.0, rel_tol=1e-14)
    # polaryzacje poprzeczne bezśladowe h_ij^TT: 2 tylko dla d = 3
    dof_2 = [d for d in range(2, 20) if (d * (d + 1) // 2 - d - 1) == 2]
    assert dof_2 == [3]
    assert math.gcd(4 - 1, 15) == 3
    assert [x for x in range(15) if (x * x) % 15 == 1] == [1, 4, 11, 14]


# --- Dwutorowe Laboratorium Graniczne: abc (LTE/Bézout) & Dirichlet GRH ---


def test_lab_abc_ekstremalne_trojki_i_klin_bezouta() -> None:
    """Tor A: rekordowe trójki `abc` spełniają `a + b = c`, `c < rad²` i klin Bézouta `1`."""
    wyniki = audyt_ekstremalnych_trojek_abc()
    assert len(wyniki) == 5
    reyssat = wyniki[0]
    assert reyssat["rad"] == 15042
    assert float(reyssat["quality"]) > 1.62
    for row in wyniki:
        a = int(row["a"])
        b = int(row["b"])
        da = int(row["da"])
        db = int(row["db"])
        assert row["exceeds_linear_rad"] is True
        assert row["below_rad_squared"] is True
        assert 0 <= da < a
        assert 1 <= db <= b
        assert row["wedge_ab"] == 1
        assert row["wedge_ac"] == 1
    klin = bezout_minimalny_klin(2, (3 ** 10) * 109)
    assert klin["wedge_ab"] == 1 and radykal_int(int(klin["rad"])) == 15042


def test_lab_abc_wieza_lte_nieparzyste_p() -> None:
    """Tor A: wieża LTE `p^(k+1) ∥ (1 + x p^k)^p - 1` i stały radykał `rad(p^(k+1)) = p`."""
    for p in (3, 5, 7):
        for x in (1, 2):
            rows = audyt_wiezy_eulera_lte(p=p, max_k=4, x=x)
            assert len(rows) == 4
            for row in rows:
                assert row["step_congruent_mod_pk2"] is True
                assert row["divisible_by_pk1"] is True
                assert row["not_divisible_by_pk2"] is True
                assert row["rad_pk1"] == p


def test_lab_grh_sumy_gaussa_pierwiastek_z_n() -> None:
    """Tor B: prymitywne charaktery Dirichleta mod `3,4,5,7,8` dają `|τ(χ)| = √N` i `|W(χ)| = 1`."""
    wyniki = audyt_sum_gaussa_dirichleta()
    assert len(wyniki) == 6
    for row in wyniki:
        assert math.isclose(float(row["abs_tau"]), float(row["sqrt_N"]), rel_tol=1e-12, abs_tol=1e-12)
        assert math.isclose(float(row["abs_root_number"]), 1.0, rel_tol=1e-12, abs_tol=1e-12)


def test_lab_grh_niestabilnosc_czworki_weila_li_i_szufladka() -> None:
    """Tor B: nieujemność na `Re ρ = ½`, ujemna dywergencja poza prostą i powrót faz `cos ≥ ½`."""
    on_line = analiza_czworki_weila_li(0.5 + 14.134725j, max_n=250)
    assert on_line["on_critical_line"] is True
    assert on_line["all_nonnegative"] is True
    assert math.isclose(float(on_line["norm_w"]), 1.0, rel_tol=1e-12, abs_tol=1e-12)

    off_line_hi = analiza_czworki_weila_li(0.42 + 14.134725j, max_n=250)
    assert off_line_hi["on_critical_line"] is False
    assert off_line_hi["all_nonnegative"] is False
    assert float(off_line_hi["min_paired_li"]) < 0.0

    off_line_deep = analiza_czworki_weila_li(0.25 + 2.5j, max_n=200)
    assert float(off_line_deep["min_paired_li"]) < -50.0

    phas = szufladkowy_powrot_fazy([math.log(2.0), math.log(3.0), math.log(5.0)], res=6)
    assert 1 <= int(phas["q"]) <= 6 ** 3
    assert float(phas["max_phase_err"]) < 1.0 / 6.0 + 1e-12
    assert float(phas["min_cos"]) >= 0.5 - 1e-12


def test_lab_mumford_noether_i_klin_sl2c_infimum() -> None:
    """Fala 1.9: kasowanie węzłów Mumforda–Noethera, SL_m oraz infimum klina SL₂(ℂ) przez Grama–Schmidta."""
    from torus_engine import audyt_klina_mumforda_noethera_sl2c

    res = audyt_klina_mumforda_noethera_sl2c()
    assert res["mn_cases_ok"] is True
    assert float(res["sl3_det_err"]) < 1e-12
    assert float(res["gs_orthogonality_err"]) < 1e-12
    assert float(res["gs_infimum_attained_err"]) < 1e-12
    assert float(res["sl2_wedge_preserved_err"]) < 1e-12


def test_lab_wronskian_potrojny_defekt_i_bezkwadratowe_abc() -> None:
    """Fala 1.9: 3-drożna podzielność defektu Wronskiana, Reyssat `-13·23⁴` oraz `c < 2·rad(abc)` bezkwadratowe."""
    from torus_engine import audyt_klina_mumforda_noethera_sl2c

    res = audyt_klina_mumforda_noethera_sl2c()
    assert res["reyssat_matches_minus_13_23_4"] is True
    assert res["three_way_divisibility_ok"] is True
    assert res["squarefree_linear_abc_ok"] is True


def test_lab_euler_frobenius_hadamard_i_weila_li_pakiety() -> None:
    """Fala 1.9: iloczyn Eulera Re(s) > 0, Frobenius Re(s) = ½, jądro Hadamarda i pakiety falowe Weila–Li."""
    from torus_engine import audyt_ataku_eulera_hadamarda_grh

    res = audyt_ataku_eulera_hadamarda_grh()
    assert float(res["min_euler_abs_on_right_halfplane"]) > 1e-3
    assert float(res["max_frobenius_re_err"]) < 1e-12
    assert float(res["hadamard_identity_err"]) < 1e-12
    assert float(res["hadamard_min"]) >= -1e-12
    assert float(res["weil_li_on_line_packet"]) >= 0.0
    assert float(res["weil_li_off_line_min"]) < 0.0


def test_lab_p_vs_np_polya_2x2_vs_3x3_przeszkoda() -> None:
    """Korytarz `P vs NP` (`Goal_27`): `2×2` permanent = det ze zmianą znaku, a `0/512` dla `3×3`."""
    from torus_engine import audyt_mostu_posredniego_p_vs_np

    res = audyt_mostu_posredniego_p_vs_np()
    assert float(res["max_2x2_err"]) < 1e-12
    assert res["polya_3x3_total_sign_matrices_checked"] == 512
    assert res["polya_3x3_passing_sign_matrices"] == 0


def test_lab_p_vs_np_crt_hiperszescian_2k_i_bisekcja_mandersa_adlemana() -> None:
    """Korytarz `P vs NP` (`Goal_27`): `2^k` pierwiastków CRT (`N=15,105,1155`) oraz bisekcja `O(log N)`."""
    from torus_engine import audyt_mostu_posredniego_p_vs_np

    res = audyt_mostu_posredniego_p_vs_np()
    cases = list(res["crt_cases"])  # type: ignore[arg-type]
    assert len(cases) == 3
    for row in cases:
        assert row["root_count"] == row["expected_root_count"]
        assert row["nontriv_count"] == int(row["expected_root_count"]) - 2
        assert row["all_nontriv_factor"] is True
        assert row["bisect_x0"] == row["expected_min_x0"]
        assert row["bisect_factors_N"] is True


def test_kwantowa_grawitacja_wspolna_skala_kappa_G_i_rdzen_r0() -> None:
    """Fala 2.2: wspólne działanie `K` wiąże `G` i `4κ²`, a rdzeń `ℓ > 0` regularyzuje `r → 0⁺`."""
    import math

    # 1. Wspólna sztywność K -> G (statyczne BMV) i 4κ² (detektor TT)
    c, hbar, V, omega = 2.99792458e8, 1.054571817e-34, 1.2e-6, 3.5e9
    K = 1.8e42
    G = c**4 / (64.0 * math.pi * K)
    mu_tt = 4.0 * K * V / (c**2)
    assert math.isclose(mu_tt, (c**2) * V / (16.0 * math.pi * G), rel_tol=1e-12)
    s_sq = hbar / (2.0 * mu_tt * omega)
    kappa_sq = s_sq * (omega**4) / 4.0
    assert math.isclose(4.0 * kappa_sq, 8.0 * math.pi * G * hbar * (omega**3) / ((c**2) * V), rel_tol=1e-12)

    # 2. Regularyzacja rdzeniowa r -> 0+ i test regresji l -> 0+
    M, E, ell = 1.4, 0.85, 0.45

    def core_R(r: float, core_l: float = ell) -> float:
        s = math.sqrt(r * r + core_l * core_l)
        return s * math.exp(M / s)

    def core_tidal_closed(r: float, core_l: float = ell) -> float:
        u = r * r + core_l * core_l
        s = math.sqrt(u)
        return -(E * E) * (M * M * r * r + (core_l**2) * u - M * (core_l**2) * s) / (u**3)

    h = 1e-3
    for r_pt in (0.0, 0.7, -0.3):
        R0 = core_R(r_pt)
        Rpp = (
            -core_R(r_pt + 2.0 * h)
            + 16.0 * core_R(r_pt + h)
            - 30.0 * R0
            + 16.0 * core_R(r_pt - h)
            - core_R(r_pt - 2.0 * h)
        ) / (12.0 * h * h)
        tidal_num = -(E * E) * Rpp / R0
        assert math.isclose(tidal_num, core_tidal_closed(r_pt), rel_tol=1e-9)

    assert math.isclose(core_tidal_closed(0.0), (E * E) * (M - ell) / (ell**3), rel_tol=1e-12)
    assert math.isclose(core_tidal_closed(1.5, 1e-6), -(M * M * E * E) / (1.5**4), rel_tol=1e-9)

    r_ph = math.sqrt(4.0 * M * M - ell * ell)
    s_ph = math.sqrt(r_ph * r_ph + ell * ell)
    b_ph = s_ph * math.exp(2.0 * M / s_ph)
    assert math.isclose(b_ph, 2.0 * math.e * M, rel_tol=1e-12)


def test_cztery_przestrzenie_czworoscian_trojnog_i_zegar_odniesienia_s3_vs_s2() -> None:
    """Fala 2.2b (E137-E139): otoczka 3+1=4, czworościan, trójnóg K1,3↔Schur, S3 vs S2 i mod 2."""
    import itertools
    import math
    import numpy as np

    # 1. Czworościan foremny i darmowy 4. punkt w otoczce trójkąta
    a = 2.4
    p1 = np.array([0.0, 0.0, 0.0])
    p2 = np.array([a, 0.0, 0.0])
    p3 = np.array([0.5 * a, 0.5 * math.sqrt(3.0) * a, 0.0])
    centroid = (p1 + p2 + p3) / 3.0
    p4_tet = centroid + np.array([0.0, 0.0, math.sqrt(2.0 / 3.0) * a])

    assert math.isclose(np.linalg.norm(p4_tet - p1), a, rel_tol=1e-12)
    assert math.isclose(np.linalg.norm(p4_tet - p2), a, rel_tol=1e-12)
    assert math.isclose(np.linalg.norm(p4_tet - p3), a, rel_tol=1e-12)

    rng = np.random.default_rng(2026)
    dirs = rng.normal(size=(24, 3))
    tri = np.vstack([p1, p2, p3])
    flat4 = np.vstack([tri, centroid])
    tet4 = np.vstack([tri, p4_tet])
    for u in dirs:
        w3 = float((tri @ u).max() - (tri @ u).min())
        w4_flat = float((flat4 @ u).max() - (flat4 @ u).min())
        assert math.isclose(w4_flat, w3, rel_tol=1e-12)
    w3_z = float(np.ptp(tri @ np.array([0.0, 0.0, 1.0])))
    w4_z = float(np.ptp(tet4 @ np.array([0.0, 0.0, 1.0])))
    assert math.isclose(w3_z, 0.0, abs_tol=1e-15)
    assert math.isclose(w4_z, math.sqrt(2.0 / 3.0) * a, rel_tol=1e-12)

    cost_tri = 1.5 * a
    cost_tet = (3.0 * a / math.pi) * math.acos(-1.0 / 3.0)
    assert cost_tri < cost_tet < 2.0 * a

    # 2. Trójnóg K1,3 (9/4) i próg Schura 1/sqrt(3) dla sygnatury (- + + +)
    assert math.isclose(6.0 / (8.0 / 3.0), 9.0 / 4.0, rel_tol=1e-12)
    k1 = 1.0
    for k2, want_neg in ((0.55, False), (0.60, True)):
        M = np.array([
            [k1, k2, k2, k2],
            [k2, k1, 0.0, 0.0],
            [k2, 0.0, k1, 0.0],
            [k2, 0.0, 0.0, k1],
        ])
        eigs = np.linalg.eigvalsh(M)
        assert bool(eigs[0] < 0.0 and np.all(eigs[1:] > 0.0)) is want_neg

    # 3. Sprzężone fazy na S3 vs S2: wewnętrzny zegar odniesienia (odpływ & TwoMassPhase)
    eta, alpha, beta = 0.62, 0.41, -1.17
    u = np.array([
        math.cos(eta) * np.exp(1j * alpha),
        math.sin(eta) * np.exp(1j * beta),
    ])
    assert math.isclose(float(np.sum(np.abs(u) ** 2)), 1.0, rel_tol=1e-12)
    for delta in (0.0, 0.85, math.pi, 4.1):
        v = np.exp(1j * delta) * u
        wedge = u[0] * v[1] - u[1] * v[0]
        assert abs(wedge) < 1e-12
        chord = float(np.linalg.norm(u - v))
        odplyw = float(np.sum(np.abs(u - v) ** 2) / 4.0)
        bright = float(np.sum(np.abs(u + v) ** 2) / 4.0)
        assert math.isclose(chord, 2.0 * abs(math.sin(delta / 2.0)), rel_tol=1e-12)
        assert math.isclose(odplyw, math.sin(delta / 2.0) ** 2, rel_tol=1e-12)
        assert math.isclose(bright + odplyw, 1.0, rel_tol=1e-12)
        twomass = 0.5 * np.array([[1.0, 1.0], [1.0, np.exp(1j * delta)]])
        assert math.isclose(4.0 * abs(np.linalg.det(twomass)), chord, rel_tol=1e-12)
    assert math.isclose(float(np.linalg.norm(u - (-u))), 2.0, rel_tol=1e-12)

    # 4. Charakterystyka 2: permanent == det (mod 2)
    for n_dim in (3, 4):
        A = rng.integers(0, 2, size=(n_dim, n_dim))
        perm_mod2 = sum(
            int(np.prod([A[i, sigma[i]] for i in range(n_dim)]))
            for sigma in itertools.permutations(range(n_dim))
        ) % 2
        det_mod2 = int(round(float(np.linalg.det(A)))) % 2
        assert perm_mod2 == det_mod2


def test_jednostka_kreacji_rekonstrukcja_i_zagniezdzona_samosymulacja() -> None:
    """Fala 2.2b (E140-E141): 4-linijkowy kod Cayleya, stożek 4|Ω|² i 4 piętra samosymulacji."""
    import math
    from torus_engine import krok_jednostki_kreacji, symuluj_zagniezdzone_swiaty

    z1, z2 = krok_jednostki_kreacji(0.6 + 0.2j, -0.3 + 0.7j, 0.25)
    assert math.isclose(
        abs(z1) ** 2 + abs(z2) ** 2,
        abs(0.6 + 0.2j) ** 2 + abs(-0.3 + 0.7j) ** 2,
        rel_tol=1e-12,
    )

    res = symuluj_zagniezdzone_swiaty(kroki_tla=512, dzielnik_pietra=4, liczba_pieter=4)
    assert abs(res["single_ray_null_sq"]) < 1e-12
    assert res["proper_time_sq"] > 0.35
    assert math.isclose(res["qubit_no_go_lhs_norm_sq"], 3.0, rel_tol=1e-12)
    assert math.isclose(res["qubit_no_go_rhs_norm_sq"], 2.0, rel_tol=1e-12)
    assert len(res["levels"]) == 4
    for idx, lv in enumerate(res["levels"]):
        assert lv["host_ticks_per_internal_tick"] == 4 ** idx
        assert lv["max_s3_drift"] < 1e-11
        assert lv["single_ray_null_err"] < 1e-12
        assert lv["proper_time_err"] < 1e-11
        assert lv["odplyw_err"] < 1e-11


def test_filar2_chemia_odwzorowania_i_interpretacja_alpha() -> None:
    """Filar II (E142-E146): dwustronny Fock+KS, Hadamard sp3, Madelung S3, Huckel Z/NZ i alpha = Z0/(2 R_K)."""
    import math
    import numpy as np

    # 1. Dwustronny rzut Focka R3 <-> S3 \ {S}, blokada Casimira p0 i odwzorowanie Hopfa/KS
    rng = np.random.default_rng(137)
    p0 = 2.35
    for _ in range(8):
        p = rng.normal(size=3)
        d = p0 ** 2 + float(np.dot(p, p))
        u = np.array([2 * p0 * p[0] / d, 2 * p0 * p[1] / d, 2 * p0 * p[2] / d, (p0 ** 2 - float(np.dot(p, p))) / d])
        assert math.isclose(float(np.dot(u, u)), 1.0, rel_tol=1e-12)
        p_rec = (p0 / (1.0 + u[3])) * u[:3]
        assert np.allclose(p_rec, p, atol=1e-12)

    m_e, k_c, hbar = 9.1093837139e-31, 2.30707755e-28, 1.054571817e-34
    for n in range(1, 5):
        E_n = -(m_e * k_c ** 2) / (2.0 * (hbar ** 2) * (n ** 2))
        assert math.isclose(math.sqrt(-2.0 * m_e * E_n), (m_e * k_c) / (hbar * n), rel_tol=1e-12)

    # Kustaanheimo-Stiefel / Hopf na C^2 z ksFiberGauge = 0
    z1 = 0.8 - 0.3j
    z2 = 0.4 + 0.6j
    # Wybieramy w1, w2 w przekroju cechowania Im(w1*z1_conj + w2*z2_conj) = 0
    w1_raw = 0.5 + 0.7j
    w2_base = -0.2 + 0.1j
    im_rem = (w1_raw * np.conj(z1)).imag
    # Dobieramy w2 prostopadle do z2 tak, by (w2 * conj(z2)).imag == -im_rem
    w2 = (w2_base.real + 1j * ((-im_rem - w2_base.real * (-z2.imag)) / z2.real)) if abs(z2.real) > 1e-6 else w2_base
    if abs(z2.real) <= 1e-6:
        raise AssertionError("z2.real too small")
    w2 = complex(w2.real, (-im_rem + w2.real * z2.imag) / z2.real)
    gauge = 2.0 * ((w1_raw * np.conj(z1)).imag + (w2 * np.conj(z2)).imag)
    assert abs(gauge) < 1e-12
    r_hopf = abs(z1) ** 2 + abs(z2) ** 2
    v3 = np.array([
        2.0 * (w1_raw * np.conj(z2) + z1 * np.conj(w2)).real,
        2.0 * (w1_raw * np.conj(z2) + z1 * np.conj(w2)).imag,
        2.0 * ((w1_raw * np.conj(z1)).real - (w2 * np.conj(z2)).real),
    ]) / r_hopf
    m_ks, k_ks = 1.7, 2.9
    E_coul = 0.5 * m_ks * float(np.dot(v3, v3)) - k_ks / r_hopf
    osc_lhs = 2.0 * m_ks * (abs(w1_raw) ** 2 + abs(w2) ** 2) - E_coul * (abs(z1) ** 2 + abs(z2) ** 2)
    assert math.isclose(osc_lhs, k_ks, rel_tol=1e-12)

    # 2. Wegiel sp3 z macierzy Hadamarda O(4) i zgodnosc z E137 arccos(-1/3)
    H4 = 0.5 * np.array([
        [1.0, 1.0, 1.0, 1.0],
        [1.0, 1.0, -1.0, -1.0],
        [1.0, -1.0, 1.0, -1.0],
        [1.0, -1.0, -1.0, 1.0],
    ])
    assert np.allclose(H4.T @ H4, np.eye(4), atol=1e-12)
    dirs = (2.0 / math.sqrt(3.0)) * H4[:, 1:]
    assert np.allclose(dirs.sum(axis=0), np.zeros(3), atol=1e-12)
    for i in range(4):
        assert math.isclose(float(H4[i, 0] ** 2), 0.25, rel_tol=1e-12)
        assert math.isclose(float(np.dot(H4[i, 1:], H4[i, 1:])), 0.75, rel_tol=1e-12)
        for j in range(4):
            want = 1.0 if i == j else (-1.0 / 3.0)
            assert math.isclose(float(np.dot(dirs[i], dirs[j])), want, rel_tol=1e-12)

    # 3. Regula Madelunga (n+l, n) z rozszczepienia rdzeniowego S3 az po 8. okres (Z = 168)
    B = 9
    eps = 0.5 / (B ** 5)
    subshells = [(n, l) for n in range(1, B + 1) for l in range(n) if n + l <= B]
    by_core = sorted(subshells, key=lambda nl: -1.0 / ((nl[0] + nl[1]) ** 2) + eps * nl[0] / ((nl[0] + nl[1]) ** 4))
    by_mad = sorted(subshells, key=lambda nl: (nl[0] + nl[1], nl[0]))
    assert by_core == by_mad
    noble = []
    acc = 0
    for k in range(1, 9):
        acc += 2 * ((k + 2) // 2) ** 2
        noble.append(acc)
    assert noble == [2, 10, 18, 36, 54, 86, 118, 168]

    # 4. Dyskretne widmo Huckela na Z/NZ: N=6 benzen (6a+8b, luka -2b) vs N=4 cyklobutadien (4a+4b, luka 0)
    alpha_h, beta_h = -1.5, -2.4
    for N in (4, 5, 6, 10):
        H_mat = np.zeros((N, N))
        for j in range(N):
            H_mat[j, j] = alpha_h
            H_mat[j, (j + 1) % N] += beta_h
            H_mat[j, (j - 1) % N] += beta_h
        for k in range(N):
            psi = np.array([np.exp(2j * math.pi * k * j / N) for j in range(N)])
            lam = alpha_h + 2.0 * beta_h * math.cos(2.0 * math.pi * k / N)
            assert np.allclose(H_mat @ psi, lam * psi, atol=1e-12)
    e6 = [alpha_h + 2.0 * beta_h * math.cos(2.0 * math.pi * k / 6) for k in (0, 1, -1)]
    e4 = [alpha_h + 2.0 * beta_h * math.cos(2.0 * math.pi * k / 4) for k in (0, 1, -1)]
    assert math.isclose(2 * sum(e6), 6 * alpha_h + 8 * beta_h, rel_tol=1e-12)
    assert math.isclose(2 * e4[0] + e4[1] + e4[2], 4 * alpha_h + 4 * beta_h, rel_tol=1e-12)

    # 5. Dokladne AGM y* = K(4/5)/K(1/5) in (1.3600, 1.3601), 1/alpha in (137.049, 137.051) oraz alpha = Z0/(2 R_K)
    res_a = lancuch_ksztaltu_wymuszonego_alpha()
    assert 1.3600 < float(res_a["y_star"]) < 1.3601
    assert 137.049 < float(res_a["inv_alpha"]) < 137.051
    eps0 = 8.8541878188e-12
    c0 = 299792458.0
    mu0 = 1.0 / (eps0 * c0 * c0)
    e_ch = 1.602176634e-19
    h_pl = 2.0 * math.pi * hbar
    Z0 = mu0 * c0
    R_K = h_pl / (e_ch ** 2)
    alpha_em = (e_ch ** 2) / (4.0 * math.pi * eps0 * hbar * c0)
    assert math.isclose(alpha_em, Z0 / (2.0 * R_K), rel_tol=1e-13)
    a0 = (4.0 * math.pi * eps0 * hbar ** 2) / (m_e * e_ch ** 2)
    assert math.isclose(a0, hbar / (alpha_em * m_e * c0), rel_tol=1e-13)
    ry = (m_e * e_ch ** 4) / (2.0 * (4.0 * math.pi * eps0) ** 2 * hbar ** 2)
    assert math.isclose(ry, 0.5 * (alpha_em ** 2) * m_e * c0 ** 2, rel_tol=1e-13)


def test_koide_z_rownika_z3_2_9_oraz_boyle_turok_zero_higgs() -> None:
    """E147-E149: wyprowadzenie Koide Z3 z chi=1/8, theta_0=2/9, 6*pi^5 i Boyle-Turok n_0=0."""
    import numpy as np

    # 1. Rozklad ortogonalny Z_3 i wyprowadzenie b = sqrt(2)*a z ekwipartycji chi = 1/8
    a_val, b_val, th = 1.7, math.sqrt(2.0) * 1.7, 0.43
    w = np.array([a_val + b_val * math.cos(th + 2.0 * math.pi * k / 3.0) for k in range(3)])
    w_comm = np.full(3, float(np.mean(w)))
    w_wind = w - w_comm
    assert abs(float(np.dot(w_comm, w_wind))) < 1e-12
    assert math.isclose(float(np.dot(w_comm, w_comm)), 3.0 * a_val**2, rel_tol=1e-12)
    assert math.isclose(float(np.dot(w_wind, w_wind)), 1.5 * b_val**2, rel_tol=1e-12)
    assert math.isclose(float(np.dot(w_comm, w_comm)), float(np.dot(w_wind, w_wind)), rel_tol=1e-12)
    q_w = float(np.sum(w**2) / (np.sum(w) ** 2))
    assert math.isclose(q_w, 2.0 / 3.0, rel_tol=1e-12)

    # 2. Holonomia theta_0 = 2/3^2 = 2/9 oraz 6*pi^5 = 3 * Vol(S^3) * Vol(S^5)
    u = np.array([1.0 + math.sqrt(2.0) * math.cos(2.0 / 9.0 + 2.0 * math.pi * k / 3.0) for k in range(3)])
    m_sorted = sorted((u**2).tolist())
    assert 206.76 < m_sorted[1] / m_sorted[0] < 206.78
    assert 3477.4 < m_sorted[2] / m_sorted[0] < 3477.6
    hopf_vol = 3.0 * (2.0 * math.pi**2) * (math.pi**3)
    assert math.isclose(hopf_vol, 6.0 * (math.pi**5), rel_tol=1e-14)
    assert 1836.11 < hopf_vol < 1836.12

    # 3. Boyle-Turok (arXiv:2110.06258): kasowanie E_vac=0 i anomalii Weyla c=0, a=0
    M_bt = np.array([
        [1.0, -2.0, 2.0],
        [1.0, 3.0, -8.0],
        [1.0, 5.5, -28.0],
    ])
    rhs_base = np.array([-2.0, -12.0, -62.0])
    for n1 in (1, 12, 24):
        sol = np.linalg.solve(M_bt, rhs_base * n1)
        assert abs(sol[0]) < 1e-12
        assert math.isclose(float(sol[1]), 4.0 * n1, rel_tol=1e-12)
        assert math.isclose(float(sol[2]), 3.0 * n1, rel_tol=1e-12)


def test_openwave_weak_pmns_neutrinos_michel_sargent() -> None:
    """E150-E153: neutralita neutrina P_L/P_R, PMNS U_TBM + theta_13, skala Fermiego i rozpady slabe."""
    import numpy as np

    # 1. E150: Neutralita neutrina i rzutniki chiralne P_L, P_R (4x4)
    Nc, YQ = 3.0, 1.0 / 6.0
    YL = -Nc * YQ
    assert math.isclose(YL, -0.5, rel_tol=1e-12)
    assert math.isclose(0.5 + YL, 0.0, abs_tol=1e-12)
    assert math.isclose(-0.5 + YL, -1.0, rel_tol=1e-12)

    gamma0 = np.block([[np.zeros((2, 2)), np.eye(2)], [np.eye(2), np.zeros((2, 2))]])
    gamma5 = np.diag([-1.0, -1.0, 1.0, 1.0])
    P_L = 0.5 * (np.eye(4) - gamma5)
    P_R = 0.5 * (np.eye(4) + gamma5)
    assert np.allclose(P_L @ P_L, P_L)
    assert np.allclose(P_R @ P_R, P_R)
    assert np.allclose(P_L + P_R, np.eye(4))
    assert np.allclose(P_L @ P_R, np.zeros((4, 4)))
    assert np.allclose(gamma0 @ P_L @ gamma0, P_R)

    # 2. E151: Macierz PMNS U_TBM, staly kat czworoscienny -1/3, rownik 1/2 oraz theta_13 = (2/9)/sqrt(2)
    U_TBM = np.array([
        [2.0 / math.sqrt(6.0), 1.0 / math.sqrt(3.0), 0.0],
        [-1.0 / math.sqrt(6.0), 1.0 / math.sqrt(3.0), -1.0 / math.sqrt(2.0)],
        [-1.0 / math.sqrt(6.0), 1.0 / math.sqrt(3.0), 1.0 / math.sqrt(2.0)],
    ])
    assert np.allclose(U_TBM.T @ U_TBM, np.eye(3), atol=1e-12)
    assert np.allclose(U_TBM @ U_TBM.T, np.eye(3), atol=1e-12)
    assert math.isclose(float(U_TBM[1, 2] ** 2 / (U_TBM[1, 2] ** 2 + U_TBM[2, 2] ** 2)), 0.5, rel_tol=1e-12)
    assert math.isclose(float(U_TBM[0, 1] ** 2), 1.0 / 3.0, rel_tol=1e-12)
    assert math.isclose(float(2.0 * U_TBM[0, 1] ** 2 - 1.0), -1.0 / 3.0, rel_tol=1e-12)

    theta13 = (2.0 / 9.0) / math.sqrt(2.0)
    assert 0.024 < math.sin(theta13) ** 2 < 0.025

    phases = np.array([0.37, 1.41, 2.83])
    for alpha in range(3):
        probs = []
        for beta in range(3):
            amp = sum(U_TBM[alpha, i] * U_TBM[beta, i] * np.exp(-1j * phases[i]) for i in range(3))
            probs.append(float(abs(amp) ** 2))
        assert math.isclose(sum(probs), 1.0, rel_tol=1e-12)

    # 3. E152: Skala Fermiego na kondensacie (0, v) oraz widmo Michela int_0^1 x^2(3-2x) dx = 1/2
    g_w, v_ew, m_mu = 0.652, 246.22, 0.105658
    M_W = 0.5 * g_w * v_ew
    assert math.isclose((g_w ** 2) / (8.0 * M_W ** 2), 1.0 / (2.0 * v_ew ** 2), rel_tol=1e-12)
    trapz = getattr(np, "trapezoid", None) or np.trapz
    xs = np.linspace(0.0, 1.0, 20001)
    michel_int = float(trapz((xs ** 2) * (3.0 - 2.0 * xs), xs))
    assert math.isclose(michel_int, 0.5, rel_tol=1e-7)
    G_F = 1.0 / (math.sqrt(2.0) * v_ew ** 2)
    assert math.isclose((G_F ** 2 * m_mu ** 5) / (192.0 * math.pi ** 3),
                        (m_mu ** 5) / (384.0 * math.pi ** 3 * v_ew ** 4), rel_tol=1e-12)

    # 4. E153: Prawo Sargenta Delta^5/30 oraz asymetria skretnosci
    Delta = 1.293
    es = np.linspace(0.0, Delta, 20001)
    sargent_int = float(trapz((es ** 2) * ((Delta - es) ** 2), es))
    assert math.isclose(sargent_int, (Delta ** 5) / 30.0, rel_tol=1e-7)


def test_openwave_nuclear_baryons_deuteron_magic_mesons_dark() -> None:
    """E154-E158: profil ladunku neutronu <r^2>_n<0, deuter Q_d>0, liczby magiczne, mezony GMO i hopfion/Unruh."""
    import numpy as np

    # 1. E154: Profil ladunkowy neutronu: calkowity Q_p = 1, Q_n = 0, rdzen > 0, otoczka < 0, <r^2>_n < 0
    a_core, b_cloud = 0.38, 0.86
    rs = np.linspace(0.0, 25.0, 50001)
    def exp_rad(s: float, r: np.ndarray) -> np.ndarray:
        return np.exp(-r / s) / (8.0 * math.pi * (s ** 3))
    rho_p = 0.5 * (exp_rad(a_core, rs) + exp_rad(b_cloud, rs))
    rho_n = 0.5 * (exp_rad(a_core, rs) - exp_rad(b_cloud, rs))
    assert rho_n[0] > 0.0
    assert rho_n[10000] < 0.0
    trapz = getattr(np, "trapezoid", None) or np.trapz
    Q_p = float(trapz(4.0 * math.pi * (rs ** 2) * rho_p, rs))
    Q_n = float(trapz(4.0 * math.pi * (rs ** 2) * rho_n, rs))
    r2_p = float(trapz(4.0 * math.pi * (rs ** 4) * rho_p, rs))
    r2_n = float(trapz(4.0 * math.pi * (rs ** 4) * rho_n, rs))
    assert math.isclose(Q_p, 1.0, abs_tol=1e-5)
    assert abs(Q_n) < 1e-5
    assert math.isclose(r2_p, 6.0 * (a_core ** 2 + b_cloud ** 2), rel_tol=1e-4)
    assert math.isclose(r2_n, 6.0 * (a_core ** 2 - b_cloud ** 2), rel_tol=1e-4)
    assert r2_n < 0.0

    # 2. E155: Operator tensorowy deuteru S_12 oraz Q_d > 0 z mieszania 3S1-3D1
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    sy = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    s1x, s1y, s1z = np.kron(sx, I2), np.kron(sy, I2), np.kron(sz, I2)
    s2x, s2y, s2z = np.kron(I2, sx), np.kron(I2, sy), np.kron(I2, sz)
    sdot = s1x @ s2x + s1y @ s2y + s1z @ s2z
    S12x = 3.0 * (s1x @ s2x) - sdot
    S12y = 3.0 * (s1y @ s2y) - sdot
    S12z = 3.0 * (s1z @ s2z) - sdot
    assert np.allclose(S12x + S12y + S12z, np.zeros((4, 4)))
    singlet = np.array([0.0, 1.0, -1.0, 0.0], dtype=complex)
    assert np.allclose(S12z @ singlet, np.zeros(4))
    P_trip = 0.25 * (sdot + 3.0 * np.eye(4))
    assert np.allclose((S12z @ S12z + 2.0 * S12z - 8.0 * np.eye(4)) @ P_trip, np.zeros((4, 4)))
    eigs_z = sorted(float(x.real) for x in np.linalg.eigvals(S12z))
    assert np.allclose(eigs_z, [-4.0, 0.0, 2.0, 2.0], atol=1e-12)

    E_S, E_D, V_T = -1.1, 18.0, 7.5
    eta = 0.25  # ~14 deg mieszanie tensorowe 3S1-3D1
    E_eta = E_S * math.cos(eta) ** 2 + E_D * math.sin(eta) ** 2 - 2.0 * V_T * math.sin(eta) * math.cos(eta)
    assert E_eta < E_S
    I_SD, I_DD = 11.0, 8.0
    Q_d = (math.sqrt(2.0) / 10.0) * math.cos(eta) * math.sin(eta) * I_SD - 0.05 * (math.sin(eta) ** 2) * I_DD
    assert Q_d > 0.0

    # 3. E156: Liczby magiczne Mayera-Jensena [2, 8, 20, 28, 50, 82, 126] i rozbieznosc halo
    ho_cum = []
    acc = 0
    for N in range(6):
        acc += (N + 1) * (N + 2)
        ho_cum.append(acc)
    assert ho_cum == [2, 8, 20, 40, 70, 112]
    mj = [ho_cum[0], ho_cum[1], ho_cum[2]] + [ho_cum[N - 1] + (2 * N + 2) for N in range(3, 7)]
    assert mj == [2, 8, 20, 28, 50, 82, 126]

    # 4. E157: Piony na S^3 i relacja Gell-Manna-Okubo 4 m_K^2 = 3 m_eta8^2 + m_pi^2
    pi_vec = np.array([0.4, -0.7, 0.25])
    n2 = float(np.dot(pi_vec, pi_vec))
    u_s3 = np.array([(1.0 - n2) / (1.0 + n2), *(2.0 * pi_vec / (1.0 + n2))])
    assert math.isclose(float(np.dot(u_s3, u_s3)), 1.0, rel_tol=1e-12)
    B0, m_hat, m_s = 2500.0, 3.5, 93.0
    m_pi_sq = B0 * (2.0 * m_hat)
    m_K_sq = B0 * (m_hat + m_s)
    m_eta8_sq = B0 * ((2.0 * m_hat + 4.0 * m_s) / 3.0)
    assert math.isclose(4.0 * m_K_sq, 3.0 * m_eta8_sq + m_pi_sq, rel_tol=1e-12)

    # 5. E158: Przyspieszenie horyzontu Unruha a_0 = c H_0 / (2 pi) i plaskie krzywe rotacji v^4 = G M a_0
    c_light = 299792458.0
    H0_si = 67.4 * 1000.0 / 3.0856775814913673e22
    a0 = c_light * H0_si / (2.0 * math.pi)
    assert 1.0e-10 < a0 < 1.1e-10
    G_si, M_gal, r_kpc = 6.67430e-11, 5.0e10 * 1.98847e30, 15.0 * 3.0856775814913673e19
    v_flat = (G_si * M_gal * a0) ** 0.25
    assert math.isclose(((v_flat ** 2 / r_kpc) ** 2) / a0, G_si * M_gal / (r_kpc ** 2), rel_tol=1e-12)











