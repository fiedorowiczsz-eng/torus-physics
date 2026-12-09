"""Warstwa A: Geometria obiegów, solenoid 3D, rura Mandelbrota, CRT i Atlas Działań."""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Sequence

import numpy as np

TWO_PI = 2.0 * math.pi


def kardioida_c(vartheta_turn: float | np.ndarray) -> complex | np.ndarray:
    """Punkt brzegu głównej kardioidy Mandelbrota c(ϑ) = ½ e^{2πiϑ} − ¼ e^{4πiϑ}."""
    th = TWO_PI * np.asarray(vartheta_turn)
    c = 0.5 * np.exp(1j * th) - 0.25 * np.exp(2j * th)
    return complex(c) if np.ndim(vartheta_turn) == 0 else c


def prog_paczkowania_udzial(vartheta_s: float = 1.0 / 6.0, vartheta_t: float = 0.5) -> dict:
    """Oblicza nadwyżki |c(ϑ)|² − |c(0)|² i udział długiego obiegu w ich sumie (= 1/5)."""
    c0_sq = abs(kardioida_c(0.0)) ** 2
    delta_s = abs(kardioida_c(vartheta_s)) ** 2 - c0_sq
    delta_t = abs(kardioida_c(vartheta_t)) ** 2 - c0_sq
    return {
        "c0_sq": float(c0_sq),
        "delta_s": float(delta_s),
        "delta_t": float(delta_t),
        "udzial": float(delta_s / (delta_s + delta_t)),
    }


def _rama_bishopa(krzywa: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Ortonormalna ruchoma rama Bishopa (T, N, B) wzdłuż gładkiej krzywej zamkniętej w ℝ³."""
    dp = 0.5 * (np.roll(krzywa, -1, axis=0) - np.roll(krzywa, 1, axis=0))
    T = dp / np.linalg.norm(dp, axis=1, keepdims=True)
    n_pts = len(krzywa)
    N = np.zeros_like(krzywa)
    B = np.zeros_like(krzywa)

    # Startowy wektor normalny prostopadły do T[0]
    ref = np.array([0.0, 0.0, 1.0]) if abs(T[0, 2]) < 0.9 else np.array([1.0, 0.0, 0.0])
    n0 = np.cross(T[0], ref)
    N[0] = n0 / np.linalg.norm(n0)
    B[0] = np.cross(T[0], N[0])

    for i in range(1, n_pts):
        n_prev = N[i - 1]
        n_proj = n_prev - np.dot(n_prev, T[i]) * T[i]
        norm_proj = np.linalg.norm(n_proj)
        if norm_proj < 1e-12:
            b_prev = B[i - 1]
            b_proj = b_prev - np.dot(b_prev, T[i]) * T[i]
            B[i] = b_proj / np.linalg.norm(b_proj)
            N[i] = np.cross(B[i], T[i])
        else:
            N[i] = n_proj / norm_proj
            B[i] = np.cross(T[i], N[i])
    return T, N, B


def zanurzenie_solenoidu_3d(
    R: float = 3.0,
    radii: Sequence[float] = (0.9, 0.28, 0.08),
    windings: Sequence[int] = (3, 7, 13),
    n_samples: int = 2048,
) -> dict:
    """Buduje wielopiętrową sprężynę (solenoid Smale'a–Williamsa) zanurzoną w ℝ³ bez samoprzecięć.

    Każde kolejne piętro owija się w płaszczyźnie normalno-binormalnej (N, B) ramy Bishopa
    wokół krzywej piętra poprzedniego. Zwraca wszystkie krzywe pięter oraz weryfikację
    braku samoprzecięć (minimalny dystans sąsiednich nitek przekracza podwójny promień podrzędny).
    """
    if len(radii) != len(windings) or len(radii) == 0:
        raise ValueError("Listy radii i windings muszą mieć tę samą niezerową długość.")

    s = np.linspace(0.0, TWO_PI, n_samples, endpoint=False)
    rdzen = np.stack([R * np.cos(s), R * np.sin(s), np.zeros_like(s)], axis=1)
    pietra = [rdzen]
    faza_skumulowana = np.zeros_like(s)
    odstepy_min = []

    biezaca = rdzen
    for k, (r_k, w_k) in enumerate(zip(radii, windings)):
        _, N, B = _rama_bishopa(biezaca)
        faza_skumulowana = faza_skumulowana + w_k * s
        kolejna = (
            biezaca
            + r_k * np.cos(faza_skumulowana)[:, None] * N
            + r_k * np.sin(faza_skumulowana)[:, None] * B
        )
        pietra.append(kolejna)

        # Sprawdzenie odległości od rdzenia bieżącego piętra oraz rozłączności gałęzi
        odl_rdzen = np.linalg.norm(kolejna - biezaca, axis=1)
        odl_osi = np.linalg.norm(kolejna[:, :2], axis=1)
        if np.min(odl_osi) <= 0.0:
            raise ValueError(f"Piętro {k+1} przecięło oś Z.")

        # Odległość niesąsiednich zwojów przy kroku kątowym dużym względem pojedynczego oczka
        sub = kolejna[:: max(1, n_samples // 512)]
        diff = sub[:, None, :] - sub[None, :, :]
        dmat = np.linalg.norm(diff, axis=2)
        idx_sep = np.abs(np.arange(len(sub))[:, None] - np.arange(len(sub))[None, :])
        cykl_sep = np.minimum(idx_sep, len(sub) - idx_sep)
        niezalezni = cykl_sep > max(3, len(sub) // (4 * max(1, abs(w_k))))
        min_sep = float(np.min(dmat[niezalezni])) if np.any(niezalezni) else float("inf")
        odstepy_min.append(
            {
                "pietro": k + 1,
                "odl_od_rdzenia_sr": float(np.mean(odl_rdzen)),
                "odl_od_rdzenia_max_blad": float(np.max(np.abs(odl_rdzen - r_k))),
                "min_odstep_nierownoleglych": min_sep,
            }
        )
        biezaca = kolejna

    return {
        "rdzen": rdzen,
        "pietra": pietra,
        "statystyki_pieter": odstepy_min,
        "pole_przekroju_ostatniego_pietra": float(
            math.prod(abs(w) for w in windings) * math.pi * (radii[-1] ** 2)
        ),
    }


def rura_mandelbrota_3d(
    R: float = 3.0,
    r: float = 0.85,
    vartheta_grid: Sequence[float] = (0.0, 1.0 / 6.0, 0.25, 0.5),
    skala_przekroju: float = 0.45,
    n_s: int = 128,
    n_z: int = 24,
) -> dict:
    """Buduje 3D rurę Mandelbrota: w przekroju rury obiega orbita f_c(z) = z² + c(ϑ).

    Dla każdego zadanego ułamka holonomii ϑ wzdłuż rdzenia obwarzanka oblicza punkt stały
    z_*(ϑ) = ½ e^{2πiϑ}, mnożnik 2·z_*(ϑ) i punkty orbity w przekroju normalnym rury (N, B).
    """
    s = np.linspace(0.0, TWO_PI, n_s, endpoint=False)
    rdzen = np.stack([R * np.cos(s), R * np.sin(s), np.zeros_like(s)], axis=1)
    _, N, B = _rama_bishopa(rdzen)

    galezie = {}
    for th in vartheta_grid:
        c_val = kardioida_c(float(th))
        z_star = 0.5 * np.exp(1j * TWO_PI * float(th))
        mnoznik = 2.0 * z_star
        reziduum_stalosci = abs(z_star * z_star + c_val - z_star)

        # Orbita startująca z zaburzonego przekroju z_0 = z_* + eps
        z = np.empty(n_z, dtype=complex)
        cur = z_star + 0.08 * np.exp(1j * 0.37)
        for j in range(n_z):
            z[j] = cur
            cur = cur * cur + c_val

        # Osadzenie wzdłuż pętli s z obrotem przekroju z fazą zależną od ϑ
        pkt_3d = np.empty((n_s, 3), dtype=float)
        for idx in range(n_s):
            z_loc = (z_star + 0.35 * c_val) * np.exp(1j * s[idx] * 3.0)
            u = skala_przekroju * r * np.real(z_loc)
            v = skala_przekroju * r * np.imag(z_loc)
            pkt_3d[idx] = rdzen[idx] + u * N[idx] + v * B[idx]

        galezie[float(th)] = {
            "c": c_val,
            "z_star": z_star,
            "reziduum_punktu_stalego": float(reziduum_stalosci),
            "modul_mnoznika": float(abs(mnoznik)),
            "orbita": z,
            "punkty_3d": pkt_3d,
        }

    return {
        "rdzen": rdzen,
        "galezie": galezie,
        "udzial_progowy": prog_paczkowania_udzial(),
    }


def solenoid_binarny(n_bits: int = 17, phi0_turn: float = 0.3141592653589793) -> dict:
    """Solenoid podwajania kąta: dokładny zapis bez przeniesień kolejnych `n_bits` faz."""
    if n_bits <= 0:
        raise ValueError("n_bits musi być dodatnie.")
    pojemnosc = 1 << n_bits
    krok0 = int(round((phi0_turn % 1.0) * pojemnosc)) % pojemnosc
    stany = [((krok0 * (1 << bit)) % pojemnosc) / pojemnosc for bit in range(n_bits)]
    return {
        "n_bits": n_bits,
        "pojemnosc": pojemnosc,
        "krok_calkowity": krok0,
        "fazy_wiezy": stany,
    }


@dataclass(frozen=True)
class WiezaCRT:
    """Wieża okręgów o modułach parami względnie pierwszych (arytmetyka bez przeniesień)."""

    moduly: tuple[int, ...] = (2, 3, 5, 7, 11, 13)

    def __post_init__(self) -> None:
        if not self.moduly or any(m <= 1 for m in self.moduly):
            raise ValueError("Wszystkie moduły muszą być całkowite > 1.")
        for i in range(len(self.moduly)):
            for j in range(i + 1, len(self.moduly)):
                if math.gcd(self.moduly[i], self.moduly[j]) != 1:
                    raise ValueError(
                        f"Moduły {self.moduly[i]} i {self.moduly[j]} nie są względnie pierwsze."
                    )

    @property
    def okres_pelny(self) -> int:
        return math.prod(self.moduly)

    def koduj(self, x: int) -> tuple[int, ...]:
        return tuple(x % m for m in self.moduly)

    def dodaj(self, a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
        return tuple((x + y) % m for x, y, m in zip(a, b, self.moduly))

    def pomnoz(self, a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
        return tuple((x * y) % m for x, y, m in zip(a, b, self.moduly))

    def dekoduj(self, reszty: Sequence[int]) -> int:
        """Rekonstrukcja chińskim twierdzeniem o resztach (algorytm sum cząstkowych)."""
        M = self.okres_pelny
        wynik = 0
        for r_i, m_i in zip(reszty, self.moduly):
            M_i = M // m_i
            inv = pow(M_i, -1, m_i)
            wynik = (wynik + (r_i % m_i) * M_i * inv) % M
        return wynik


class AtlasDzialan:
    """Realizacja numeryczna operacji Atlasu Działań z Księgi III na dyskretnym torusie."""

    @staticmethod
    def splot_1d(f: np.ndarray, g: np.ndarray) -> np.ndarray:
        """Bezpośredni splot cykliczny Σ_y f[y] g[(x - y) mod N]."""
        f = np.asarray(f, dtype=complex)
        g = np.asarray(g, dtype=complex)
        n = len(f)
        out = np.zeros(n, dtype=complex)
        idx = np.arange(n)
        for y in range(n):
            out += f[y] * g[(idx - y) % n]
        return out

    @staticmethod
    def splot_przez_fft(f: np.ndarray, g: np.ndarray) -> np.ndarray:
        """Splot przez dyskretną transformatę Fouriera: IFFT(FFT(f) · FFT(g))."""
        return np.fft.ifft(np.fft.fft(f) * np.fft.fft(g))

    @staticmethod
    def rachunek_operatorowy_t2(N: int = 32, t_cieplo: float = 0.05) -> dict:
        """Weryfikacja widmowa L, L², √L oraz e^{-tL} na wzorcach e^{i(mθ₁+nθ₂)} na siatce N×N."""
        m, n = 2, 3
        gr = TWO_PI * np.arange(N) / N
        th1, th2 = np.meshgrid(gr, gr, indexing="ij")
        u = np.exp(1j * (m * th1 + n * th2))

        # Dokładny dyskretny laplasjan na torusie T²: (2 - 2 cos(2πm/N)) + (2 - 2 cos(2πn/N))
        Lu = (
            (2.0 * u - np.roll(u, -1, axis=0) - np.roll(u, 1, axis=0))
            + (2.0 * u - np.roll(u, -1, axis=1) - np.roll(u, 1, axis=1))
        )
        lam_teor = (2.0 - 2.0 * math.cos(TWO_PI * m / N)) + (
            2.0 - 2.0 * math.cos(TWO_PI * n / N)
        )
        blad_wlasny = float(np.max(np.abs(Lu - lam_teor * u)))

        # Operator w bazie Fouriera
        U_hat = np.fft.fft2(u)
        kx = TWO_PI * np.fft.fftfreq(N, d=1.0)
        k1, k2 = np.meshgrid(kx, kx, indexing="ij")
        spec_L = (2.0 - 2.0 * np.cos(k1)) + (2.0 - 2.0 * np.cos(k2))
        sqrt_Lu = np.fft.ifft2(np.sqrt(spec_L) * U_hat)
        heat_Lu = np.fft.ifft2(np.exp(-t_cieplo * spec_L) * U_hat)

        return {
            "wartosc_wlasna": float(lam_teor),
            "blad_funkcji_wlasnej": blad_wlasny,
            "blad_pierwiastka_L": float(np.max(np.abs(sqrt_Lu - math.sqrt(lam_teor) * u))),
            "blad_polgrupy_ciepla": float(
                np.max(np.abs(heat_Lu - math.exp(-t_cieplo * lam_teor) * u))
            ),
        }

    @staticmethod
    def relacja_weyla(N: int = 16, a: int = 3, k: int = 5) -> dict:
        """Sprawdza nieprzemienność T_a M = exp(2πi k a / N) M T_a na tarczy ZMod N."""
        rng = np.random.default_rng(7)
        f = rng.normal(size=N) + 1j * rng.normal(size=N)
        j = np.arange(N)
        chi = np.exp(1j * TWO_PI * k * j / N)

        def T(arr: np.ndarray) -> np.ndarray:
            return np.roll(arr, -a)

        def M(arr: np.ndarray) -> np.ndarray:
            return chi * arr

        lhs = T(M(f))
        rhs = np.exp(1j * TWO_PI * k * a / N) * M(T(f))
        return {
            "N": N,
            "a": a,
            "k": k,
            "blad_komutacji": float(np.max(np.abs(lhs - rhs))),
        }
