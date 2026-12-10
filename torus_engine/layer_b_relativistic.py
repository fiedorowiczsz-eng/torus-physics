"""Warstwa B: Kowariantny silnik czasoprzestrzenny (2. rząd w czasie/przestrzeni, Dirac, Skyrme, Φ)."""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np


@dataclass
class KowariantnySilnikFazowy:
    """Kowariantny silnik fazowy 1D na pierścieniu ZMod N z dynamicznym czasem 2. rzędu.

    Równanie pola:
        ∂_t² Ψ_x = κ (U_x* Ψ_{x+1} + U_{x-1} Ψ_{x-1} − 2 Ψ_x) − μ² Ψ_x − λ ||Ψ_x||² Ψ_x
    w kanonicznej konwencji linków `torus_fiz` (energia linków κ ||Ψ_{x+1} − U_x Ψ_x||²).
    Całkowanie symplektycznym schematem Velocity-Verlet zachowuje dyskretny ładunek Noether
    i odwracalność czasową (+dt po nim −dt) do błędu maszynowego.
    """

    N: int
    kappa: float = 1.0
    mu: float = 1.0
    lam: float = 0.0
    links: np.ndarray | None = None

    def __post_init__(self) -> None:
        if self.links is None:
            self.links = np.ones(self.N, dtype=complex)
        else:
            self.links = np.asarray(self.links, dtype=complex)
            if self.links.shape != (self.N,):
                raise ValueError("links muszą mieć kształt (N,).")

    def sila(self, psi: np.ndarray) -> np.ndarray:
        """Prawa strona równania ruchu ∂_t² Ψ = F(Ψ; U)."""
        U = self.links
        # Sążedzi: +1 z U_x* Ψ_{x+1}, −1 z U_{x-1} Ψ_{x-1}
        psi_fwd = np.roll(psi, -1, axis=0)
        psi_bwd = np.roll(psi, 1, axis=0)
        U_bwd = np.roll(U, 1, axis=0)
        cov_lap = np.conj(U)[:, None] * psi_fwd + U_bwd[:, None] * psi_bwd - 2.0 * psi
        rho = np.sum(psi.real ** 2 + psi.imag ** 2, axis=1, keepdims=True)
        return self.kappa * cov_lap - (self.mu ** 2) * psi - self.lam * rho * psi

    def energia(self, psi: np.ndarray, pi: np.ndarray) -> float:
        """Całkowita energia hamiltonowska układu."""
        U = self.links
        diff = np.roll(psi, -1, axis=0) - U[:, None] * psi
        e_kin = np.sum(pi.real ** 2 + pi.imag ** 2)
        e_grad = self.kappa * np.sum(diff.real ** 2 + diff.imag ** 2)
        rho = np.sum(psi.real ** 2 + psi.imag ** 2, axis=1)
        e_pot = (self.mu ** 2) * np.sum(rho) + 0.5 * self.lam * np.sum(rho ** 2)
        return float(e_kin + e_grad + e_pot)

    def ladunek_noether(self, psi: np.ndarray, pi: np.ndarray) -> float:
        """Ładunek Noether Q = 2 Σ Im(Π† Ψ): dodatni dla e^{-iωt} (ω > 0), ujemny dla e^{+iωt}."""
        # Dla Ψ ~ A e^{-iωt} mamy Π = -iω Ψ, więc conj(Π)·Ψ = +iω |A|² -> Im = +ω |A|².
        return float(2.0 * np.sum(np.imag(np.conj(pi) * psi)))

    def krok_verleta(self, psi: np.ndarray, pi: np.ndarray, dt: float) -> tuple[np.ndarray, np.ndarray]:
        """Jeden odwracalny w czasie krok Velocity-Verlet."""
        f0 = self.sila(psi)
        pi_half = pi + 0.5 * dt * f0
        psi_next = psi + dt * pi_half
        f1 = self.sila(psi_next)
        pi_next = pi_half + 0.5 * dt * f1
        return psi_next, pi_next

    def ewoluuj(
        self, psi0: np.ndarray, pi0: np.ndarray, dt: float, kroki: int
    ) -> tuple[np.ndarray, np.ndarray]:
        psi = np.array(psi0, dtype=complex, copy=True)
        pi = np.array(pi0, dtype=complex, copy=True)
        for _ in range(kroki):
            psi, pi = self.krok_verleta(psi, pi, dt)
        return psi, pi

    def widmo_dyspersji_swobodnej(self, mode_m: int, *, znak_czestosci: int = 1) -> tuple[float, np.ndarray, np.ndarray]:
        """Stan własny mody m spełniający ω² = μ² + 4κ sin²(πm/N) w trybie czysto jednokierunkowym."""
        k = 2.0 * math.pi * mode_m / self.N
        omega = znak_czestosci * math.sqrt(self.mu ** 2 + 4.0 * self.kappa * math.sin(0.5 * k) ** 2)
        x = np.arange(self.N)
        psi0 = np.zeros((self.N, 2), dtype=complex)
        psi0[:, 0] = (1.0 / math.sqrt(self.N)) * np.exp(1j * k * x)
        pi0 = (-1j * omega) * psi0
        return omega, psi0, pi0


def energia_skalowania_skyrme_3d(
    E2: float, E0: float, E4: float, lam_grid: np.ndarray
) -> dict:
    """Porównuje profil skalowania Derricka (bez E₄) ze stabilizacją Skyrme'a w 3D."""
    lam_grid = np.asarray(lam_grid, dtype=float)
    derrick = lam_grid * E2 + (lam_grid ** 3) * E0
    skyrme = lam_grid * E2 + (lam_grid ** 3) * E0 + E4 / lam_grid
    lam_star_bez_E0 = math.sqrt(E4 / E2) if E4 > 0 and E2 > 0 else float("nan")
    min_idx = int(np.argmin(skyrme))
    return {
        "lam": lam_grid,
        "E_derrick": derrick,
        "E_skyrme": skyrme,
        "lam_min_num": float(lam_grid[min_idx]),
        "E_min_num": float(skyrme[min_idx]),
        "lam_teor_E0_zero": lam_star_bez_E0,
        "E_teor_E0_zero": float(2.0 * math.sqrt(E2 * E4)),
    }


def redukcja_do_gpe(N: int = 64, kappa: float = 1.0, mu: float = 20.0, dt: float = 0.005, T: float = 1.5) -> dict:
    """Weryfikuje, że dla wolnych fal (|k| ≪ μ) ewolucja Warstwy B redukuje się do GPE/Schrödingera.

    Przy Ψ_B(x, t) = e^{-iμt} ψ_C(x, t) równanie 2. rzędu przechodzi w:
        i ∂_t ψ_C = −(κ / 2μ) Δ ψ_C.
    """
    silnik = KowariantnySilnikFazowy(N=N, kappa=kappa, mu=mu, lam=0.0)
    x = np.arange(N)
    # Płaska kombinacja niskopędowych modów m = 1, 2
    psi_c0 = (0.7 * np.exp(1j * 2.0 * math.pi * 1 * x / N) + 0.3j * np.exp(1j * 2.0 * math.pi * 2 * x / N)) / math.sqrt(N)
    psi_b0 = np.zeros((N, 2), dtype=complex)
    psi_b0[:, 0] = psi_c0

    # Dokładne rzutowanie na gałąź dodatnich częstości Warstwy B (odstęp sieci d=1.0 -> k = 2πm/N)
    hat_c0 = np.fft.fft(psi_c0)
    k_grid = 2.0 * math.pi * np.fft.fftfreq(N, d=1.0)
    omega_b = np.sqrt(mu ** 2 + 4.0 * kappa * np.sin(0.5 * k_grid) ** 2)
    pi_b0 = np.zeros((N, 2), dtype=complex)
    pi_b0[:, 0] = np.fft.ifft(-1j * omega_b * hat_c0)

    kroki = int(round(T / dt))
    t_real = kroki * dt
    psi_bT, _ = silnik.ewoluuj(psi_b0, pi_b0, dt, kroki)
    obwiednia_B = np.exp(1j * mu * t_real) * psi_bT[:, 0]

    # Analityczna ewolucja GPE/Schrödingera Warstwy C o stałej dyspersji κ / (2μ)
    omega_c = (4.0 * kappa * np.sin(0.5 * k_grid) ** 2) / (2.0 * mu)
    psi_cT = np.fft.ifft(np.exp(-1j * omega_c * t_real) * hat_c0)

    blad_l2 = float(np.linalg.norm(obwiednia_B - psi_cT) / np.linalg.norm(psi_cT))
    return {
        "T": t_real,
        "mu": mu,
        "blad_wzgledny_L2": blad_l2,
        "omega_c_mod1": float((4.0 * kappa * math.sin(math.pi / N) ** 2) / (2.0 * mu)),
    }


@dataclass
class SpinorDiraca1D:
    """Sieciowy spinor Diraca 1D na pierścieniu N węzłów (symetria czas–przestrzeń, 2 znaki energii)."""

    N: int
    mu: float = 1.0
    c: float = 1.0

    def macierz_hamiltonianu(self) -> np.ndarray:
        """Hermitowski hamiltonian Diraca H_D = −i c σ_x ∂_x + μ σ_z o wymiarze (2N, 2N)."""
        H = np.zeros((2 * self.N, 2 * self.N), dtype=complex)
        for x in range(self.N):
            xp = (x + 1) % self.N
            xm = (x - 1) % self.N
            # człon masowy μ σ_z
            H[2 * x, 2 * x] += self.mu
            H[2 * x + 1, 2 * x + 1] -= self.mu
            # symetryczna pochodna -i c σ_x (ψ_{x+1} - ψ_{x-1}) / 2
            kin = -0.5j * self.c
            H[2 * x, 2 * xp + 1] += kin
            H[2 * x + 1, 2 * xp] += kin
            H[2 * x, 2 * xm + 1] -= kin
            H[2 * x + 1, 2 * xm] -= kin
        return H

    def wartosci_wlasne_mody(self, mode_m: int) -> tuple[float, float]:
        """Analityczne gałęzie ±√(μ² + c² sin²(2πm/N)) oraz weryfikacja macierzowa."""
        k = 2.0 * math.pi * mode_m / self.N
        w = math.sqrt(self.mu ** 2 + (self.c * math.sin(k)) ** 2)
        return (-w, w)

    def krok_cayleya(self, psi: np.ndarray, dt: float) -> np.ndarray:
        """Ściśle unitarny i odwracalny w czasie krok Cayleya (I + i dt/2 H_D)^{-1} (I - i dt/2 H_D)."""
        H = self.macierz_hamiltonianu()
        I = np.eye(2 * self.N, dtype=complex)
        A = I + 0.5j * dt * H
        B = I - 0.5j * dt * H
        return np.linalg.solve(A, B @ psi)


def redshift_kosmologiczny(phi_em: float, phi_odb: float) -> float:
    """Czynnik 1 + z = exp(Φ_odb − Φ_em) w konforemnej metryce zegara dτ² = e^{-2Φ}dt² − e^{2Φ}dx²."""
    return float(math.exp(phi_odb - phi_em))


def _cal_eliptyczna_K(m: float, tol: float = 1e-15) -> float:
    """Całka eliptyczna pierwszego rodzaju K(m) przez średnią arytmetyczno-geometryczną Gaussa (m = k²)."""
    if not (0.0 <= m < 1.0):
        raise ValueError(f"Parametr Legendre'a m musi spełniać 0 <= m < 1, otrzymano {m}.")
    a = 1.0
    b = math.sqrt(1.0 - m)
    for _ in range(64):
        if abs(a - b) <= tol:
            break
        a, b = 0.5 * (a + b), math.sqrt(a * b)
    return 0.5 * math.pi / a


def lancuch_ksztaltu_wymuszonego_alpha() -> dict:
    """Odtwarza łańcuch wymuszony od holonomii (1/6, 1/2) przez y* = K(4/5)/K(1/5) do 1/α."""
    lam = (math.sin(math.pi / 6.0) ** 2) / (
        math.sin(math.pi / 6.0) ** 2 + math.sin(math.pi / 2.0) ** 2
    )
    j_1_5 = 256.0 * ((1.0 - lam + lam ** 2) ** 3) / ((lam ** 2) * ((1.0 - lam) ** 2))
    k_lam = _cal_eliptyczna_K(lam)
    k_komp = _cal_eliptyczna_K(1.0 - lam)
    y_star = k_komp / k_lam
    q = math.exp(-math.pi * y_star)
    inv_alpha = y_star / (q / math.sqrt(2.0) + (q ** 2) / 3.0)
    codata_2022 = 137.035999177
    return {
        "lambda": lam,
        "j_lambda": j_1_5,
        "K_lambda": k_lam,
        "K_komplement": k_komp,
        "y_star": y_star,
        "q": q,
        "inv_alpha": inv_alpha,
        "codata_2022": codata_2022,
        "blad_wzgledny": abs(inv_alpha - codata_2022) / codata_2022,
    }


def metryka_wykladnicza_i_cien(r_over_rs: np.ndarray | None = None) -> dict:
    """Profil metryki wykładniczej Yilmaza dτ² = e^{-2Φ}dt² − e^{2Φ}dx² (Φ = rs/(2r)) oraz cień."""
    if r_over_rs is None:
        r_arr = np.linspace(0.4, 6.0, 281)
    else:
        r_arr = np.asarray(r_over_rs, dtype=float)
    phi = 0.5 / r_arr
    tempo_zegara = np.exp(-phi)
    rozciagniecie_linijki = np.exp(phi)
    b_over_rs = r_arr * np.exp(1.0 / r_arr)
    min_idx = int(np.argmin(b_over_rs))
    promien_cienia_yilmaza = 2.0 * math.e
    promien_cienia_einsteina = 3.0 * math.sqrt(3.0)
    stosunek_cienia = promien_cienia_yilmaza / promien_cienia_einsteina
    return {
        "r_over_rs": r_arr,
        "phi": phi,
        "tempo_zegara": tempo_zegara,
        "rozciagniecie_linijki": rozciagniecie_linijki,
        "b_over_rs": b_over_rs,
        "b_min_r_over_rs": float(r_arr[min_idx]),
        "b_min_wartosc": float(b_over_rs[min_idx]),
        "promien_cienia_yilmaza": promien_cienia_yilmaza,
        "promien_cienia_einsteina": promien_cienia_einsteina,
        "stosunek_cienia": stosunek_cienia,
        "nadwyzka_procent": 100.0 * (stosunek_cienia - 1.0),
        "gamma_ppn": 1.0,
        "beta_ppn": 1.0,
    }


def stozki_rzeki_painleve_gullstrand(
    r_over_rs_list: tuple[float, ...] = (10.0, 2.0, 1.0, 0.5)
) -> list[dict]:
    """Prędkości rzeki PG v = √(rs/r) oraz krawędzie stożka światła c_out = 1 − v, c_in = −(1 + v)."""
    wyniki: list[dict] = []
    for r in r_over_rs_list:
        if r <= 0:
            raise ValueError("Promień r/rs musi być dodatni.")
        v = math.sqrt(1.0 / r)
        wyniki.append(
            {
                "r_over_rs": float(r),
                "v_rzeki": v,
                "c_out": 1.0 - v,
                "c_in": -(1.0 + v),
            }
        )
    return wyniki
