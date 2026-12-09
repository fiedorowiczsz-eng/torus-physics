"""Pokaz symulacyjny wszystkich ośmiu ksiąg Wydania Przyczynowego (`silnik_modulo`).

Uruchamia na żywo w czystym Pythonie + NumPy reprezentatywne eksperymenty z Ksiąg I–VIII
oraz zapisuje odtwarzalne raporty JSON i Markdown w `wydanie-przyczynowe/`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

from silnik_modulo import (
    AtlasDzialan,
    KowariantnySilnikFazowy,
    PasywnyOdplyw,
    SpinorDiraca1D,
    T3CechowanieEM,
    WiezaCRT,
    energia_skalowania_skyrme_3d,
    faza_berry_hopfa,
    lancuch_ksztaltu_wymuszonego_alpha,
    metryka_wykladnicza_i_cien,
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

ROOT = Path(__file__).resolve().parent.parent
WYDANIE_DIR = ROOT / "wydanie-przyczynowe"
OUT_JSON = WYDANIE_DIR / "RAPORT_SYMULACJI_8_KSIAG.json"
OUT_MD = WYDANIE_DIR / "RAPORT_SYMULACJI_8_KSIAG.md"


def uruchom_pokaz() -> dict:
    wyniki: dict[str, dict] = {}

    # Księga I: Solenoid 3D + rura Mandelbrota + ułamek 1/5
    sol_3d = zanurzenie_solenoidu_3d(R=4.0, radii=(0.9, 0.25, 0.05), windings=(3, 7, 11), n_samples=2048)
    mandel = rura_mandelbrota_3d()
    udzial = prog_paczkowania_udzial()
    wyniki["Ksiega_I"] = {
        "tytul": "Narodziny torusa, solenoid 3D (3,7,11) i fraktal Mandelbrota 3D",
        "liczba_pieter_solenoidu": len(sol_3d["statystyki_pieter"]),
        "liczba_zwojow_pietra_3": 3 * 7 * 11,
        "pole_przekroju_ostatniego_pietra": float(sol_3d["pole_przekroju_ostatniego_pietra"]),
        "min_odstep_nierownoleglych": float(sol_3d["statystyki_pieter"][-1]["min_odstep_nierownoleglych"]),
        "max_blad_promienia_rdzenia": float(max(s["odl_od_rdzenia_max_blad"] for s in sol_3d["statystyki_pieter"])),
        "reziduum_punktu_stalego_1_6": float(mandel["galezie"][1.0 / 6.0]["reziduum_punktu_stalego"]),
        "udzial_paczkowania_lambda": float(udzial["udzial"]),
    }

    # Księga II: Wieża CRT i solenoid 17-bitowy
    crt = WiezaCRT((2, 3, 5, 7, 11, 13))
    a, b = 12345, 21987
    suma_ok = crt.dekoduj(crt.dodaj(crt.koduj(a), crt.koduj(b))) == (a + b) % crt.okres_pelny
    iloczyn_ok = crt.dekoduj(crt.pomnoz(crt.koduj(a), crt.koduj(b))) == (a * b) % crt.okres_pelny
    sol_17 = solenoid_binarny(17, phi0_turn=0.123456)
    wyniki["Ksiega_II"] = {
        "tytul": "Arytmetyka CRT bez przeniesień i 17-bitowa wieża solenoidu",
        "okres_pelny_CRT": int(crt.okres_pelny),
        "dodawanie_bez_przeniesien_ok": bool(suma_ok),
        "mnozenie_bez_przeniesien_ok": bool(iloczyn_ok),
        "pojemnosc_17_bitow": int(sol_17["pojemnosc"]),
    }

    # Księga III: Atlas Działań na T^2
    rng = np.random.default_rng(7)
    f = rng.normal(size=32) + 1j * rng.normal(size=32)
    g = rng.normal(size=32) + 1j * rng.normal(size=32)
    blad_splot_fft = float(np.max(np.abs(AtlasDzialan.splot_1d(f, g) - AtlasDzialan.splot_przez_fft(f, g))))
    op = AtlasDzialan.rachunek_operatorowy_t2(N=32, t_cieplo=0.05)
    weyl = AtlasDzialan.relacja_weyla(N=24, a=5, k=7)
    wyniki["Ksiega_III"] = {
        "tytul": "Atlas Działań: splot <-> FFT, √L, równanie ciepła i nieprzemienność Weyla",
        "blad_splot_vs_fft": blad_splot_fft,
        "blad_pierwiastka_L": float(op["blad_pierwiastka_L"]),
        "blad_polgrupy_ciepla": float(op["blad_polgrupy_ciepla"]),
        "blad_relacji_weyla": float(weyl["blad_komutacji"]),
    }

    # Księga IV: Kwantówka, Hopf/Berry 1/8 obrotu -> ½, pasywny odpływ, Dirac 1D
    psi_cliff = np.array([math.cos(2 * math.pi / 8) * np.exp(0.3j), math.sin(2 * math.pi / 8) * np.exp(-0.5j)])
    shift_hopf = float(np.max(np.abs(rzut_hopfa_s2(psi_cliff) - rzut_hopfa_s2(np.exp(1.7j) * psi_cliff))))
    berry = faza_berry_hopfa(chi_turn=1.0 / 8.0, n_steps=4000)
    odp = PasywnyOdplyw(psi0=np.ones((16, 2), dtype=complex), gamma=np.linspace(0.0, 0.3, 16))
    for _ in range(10):
        norma_po, odplyw_akum, bilans_blad = odp.krok_tlumienia(0.1)
    dirac = SpinorDiraca1D(N=20, mu=1.2, c=1.0)
    H_d = dirac.macierz_hamiltonianu()
    norm_u0 = np.ones(40, dtype=complex) / math.sqrt(40)
    norm_u1 = dirac.krok_cayleya(norm_u0, dt=0.05)
    wyniki["Ksiega_IV"] = {
        "tytul": "Sfera Hopfa S³, spin ½ przy χ = ⅛ obrotu, pasywny odpływ i spinor Diraca",
        "niezmienniczosc_s2_wspolnej_fazy": shift_hopf,
        "berry_faza_w_obrotach_dla_chi_1_8": float(berry["geo_turn_zmierzony"]),
        "berry_blad_vs_half": float(berry["blad"]),
        "bilans_odplywu_blad": float(bilans_blad),
        "dirac_hermitowskosc_blad": float(np.max(np.abs(H_d - H_d.conj().T))),
        "dirac_unitarnosc_cayleya_blad": float(abs(np.linalg.norm(norm_u1) - np.linalg.norm(norm_u0))),
    }

    # Księga V: Czasoprzestrzeń, stożek ω² - k² = μ², odwracalność Verleta, SL(2,ℂ), redukcja GPE
    silnik_b = KowariantnySilnikFazowy(N=48, kappa=1.0, mu=1.5, lam=0.35)
    psi_b0 = rng.normal(size=(48, 2)) + 1j * rng.normal(size=(48, 2))
    pi_b0 = rng.normal(size=(48, 2)) + 1j * rng.normal(size=(48, 2))
    p1, q1 = silnik_b.ewoluuj(psi_b0, pi_b0, dt=0.02, kroki=40)
    p2, q2 = silnik_b.ewoluuj(p1, q1, dt=-0.02, kroki=40)
    gpe_red = redukcja_do_gpe(N=64, kappa=1.0, mu=25.0, dt=0.0005, T=1.2)
    M_sl2c = np.array([[math.exp(0.35), 0.0], [0.0, math.exp(-0.35)]], dtype=complex) @ np.array(
        [[math.cos(0.4), 1j * math.sin(0.4)], [1j * math.sin(0.4), math.cos(0.4)]], dtype=complex
    )
    lor = sl2c_dzialanie_na_czterowektor(M_sl2c, np.array([3.5, -1.1, 0.8, 1.9]))
    wyniki["Ksiega_V"] = {
        "tytul": "Odwracalność Warstwy B, redukcja do GPE Warstwy C i SL(2,ℂ) Minkowskiego",
        "verlet_blad_powrotu_psi": float(np.max(np.abs(p2 - psi_b0))),
        "verlet_blad_powrotu_pi": float(np.max(np.abs(q2 - pi_b0))),
        "redukcja_do_gpe_blad_L2": float(gpe_red["blad_wzgledny_L2"]),
        "sl2c_niezmienniczosc_det_X": float(lor["blad_niezmienniczosci"]),
    }

    # Księga VI: Cechowanie U(1), prawo Gaussa 3D, Noether ±Q, Skyrme 3D, kształt wymuszony 1/α
    psi_g = rng.normal(size=(32, 2)) + 1j * rng.normal(size=(32, 2))
    U_g = np.exp(1j * rng.uniform(-math.pi, math.pi, size=32))
    alpha_g = rng.uniform(-math.pi, math.pi, size=32)
    e0_g = T3CechowanieEM.energia_linkow_1d(psi_g, U_g, kappa=0.7)
    psi_gp, U_gp = T3CechowanieEM.transformuj_cechowanie_1d(psi_g, U_g, alpha_g)
    e1_g = T3CechowanieEM.energia_linkow_1d(psi_gp, U_gp, kappa=0.7)
    gauss = T3CechowanieEM.sprawdz_prawo_gaussa_ampere(
        rng.normal(size=(3, 8, 8, 8)),
        rng.normal(size=(3, 8, 8, 8)),
        rng.normal(size=(3, 8, 8, 8)),
        rng.normal(size=(8, 8, 8)),
        dt=0.05,
    )
    silnik_q = KowariantnySilnikFazowy(N=32, kappa=0.6, mu=2.0, lam=0.0)
    _, psi_pos, pi_pos = silnik_q.widmo_dyspersji_swobodnej(2, znak_czestosci=1)
    _, psi_neg, pi_neg = silnik_q.widmo_dyspersji_swobodnej(2, znak_czestosci=-1)
    skyrme = energia_skalowania_skyrme_3d(E2=2.0, E0=0.0, E4=8.0, lam_grid=np.linspace(0.2, 4.0, 2001))
    alpha_chain = lancuch_ksztaltu_wymuszonego_alpha()
    wyniki["Ksiega_VI"] = {
        "tytul": "Cechowanie U(1), prawo Gaussa 3D, dwa znaki ładunku Noether, Skyrme i 1/α",
        "blad_niezmienniczosci_cechowania": float(abs(e1_g - e0_g)),
        "max_dryf_prawa_gaussa_3d": float(gauss["max_dryf_gaussa"]),
        "ladunek_noether_plus_omega": float(silnik_q.ladunek_noether(psi_pos, pi_pos)),
        "ladunek_noether_minus_omega": float(silnik_q.ladunek_noether(psi_neg, pi_neg)),
        "skyrme_promien_min_3d": float(skyrme["lam_min_num"]),
        "ksztalt_wymuszony_y_star": float(alpha_chain["y_star"]),
        "odwrotnosc_stalej_alfa": float(alpha_chain["inv_alpha"]),
        "blad_wzgledny_vs_codata_2022": float(alpha_chain["blad_wzgledny"]),
    }

    # Księga VII: Rzut Focka R^3 -> S^3, harmoniki S^3, cała Tablica Mendelejewa (Z=1..118)
    u_fock = rzut_focka_s3(rng.normal(size=(64, 3)) * 2.5, p0=1.5)
    max_norm_err_s3 = float(np.max(np.abs(np.sum(u_fock ** 2, axis=1) - 1.0)))
    gram_s3 = weryfikuj_ortonormalnosc_s3(n_samples=120000, seed=2026)
    mendelejew = tablica_mendelejewa()
    wyniki["Ksiega_VII"] = {
        "tytul": "Rzut Focka ℝ³ → S³, harmoniki sfery S³ i Tablica Mendelejewa Z = 1..118",
        "max_blad_lezenia_na_S3": max_norm_err_s3,
        "liczba_orbitali_n1_do_n3": int(gram_s3["liczba_orbitali"]),
        "max_blad_ortonormalnosci_S3": float(gram_s3["max_blad_grama"]),
        "dlugosci_okresow": mendelejew["dlugosci_okresow"],
        "gazy_szlachetne": mendelejew["gazy_szlachetne"],
        "liczba_pierwiastkow": len(mendelejew["pierwiastki"]),
    }

    # Księga VIII: Metryka wykładnicza Φ, cień +4.63%, stożki rzeki PG, redshift kosmologiczny
    yilmaz = metryka_wykladnicza_i_cien(np.linspace(0.5, 4.0, 351))
    pg = stozki_rzeki_painleve_gullstrand((10.0, 2.0, 1.0, 0.5))
    z12 = redshift_kosmologiczny(0.12, 0.45)
    z23 = redshift_kosmologiczny(0.45, 0.91)
    z13 = redshift_kosmologiczny(0.12, 0.91)
    wyniki["Ksiega_VIII"] = {
        "tytul": "Metryka wykładnicza Φ, cień czarnej dziury +4,63%, rzeka PG i redshift",
        "b_min_r_over_rs": float(yilmaz["b_min_r_over_rs"]),
        "nadwyzka_cienia_procent": float(yilmaz["nadwyzka_procent"]),
        "ppn_gamma_beta": [float(yilmaz["gamma_ppn"]), float(yilmaz["beta_ppn"])],
        "c_out_na_horyzoncie_rs": float(pg[2]["c_out"]),
        "c_out_pod_horyzontem_05rs": float(pg[3]["c_out"]),
        "blad_multiplikatywnosci_redshiftu": float(abs(z12 * z23 - z13)),
    }

    return wyniki


def zapisz_raporty(wyniki: dict) -> None:
    OUT_JSON.write_text(json.dumps(wyniki, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    md = [
        "# Raport z pokazu na żywo symulacji wszystkich 8 Ksiąg (`silnik_modulo`)",
        "",
        "Wszystkie wielkości w poniższym raporcie pochodzą z pojedynczego uruchomienia pakietu `silnik_modulo` na tym komputerze (czysty Python + NumPy, bez `mlx.core`).",
        "",
    ]
    for klucz, blok in wyniki.items():
        md.append(f"## {klucz.replace('_', ' ')} — {blok['tytul']}")
        md.append("")
        md.append("| Wielkość | Wynik symulacji |")
        md.append("|---|---|")
        for k, v in blok.items():
            if k == "tytul":
                continue
            md.append(f"| `{k}` | `{v}` |")
        md.append("")

    OUT_MD.write_text("\n".join(md), encoding="utf-8")
    print(f"Zapisano raporty: {OUT_JSON} oraz {OUT_MD}")


if __name__ == "__main__":
    dane = uruchom_pokaz()
    zapisz_raporty(dane)
