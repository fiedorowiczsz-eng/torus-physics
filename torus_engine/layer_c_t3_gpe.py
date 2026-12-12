"""Warstwa C: Sprawdzenia cechowania, prawa Gaussa, SL(2, ℂ) i odpływu. Brak sprzężonej ewolucji Manakov–Maxwell."""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

TWO_PI = 2.0 * math.pi

SX = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
SY = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
SZ = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)


def rzut_hopfa_s2(z: np.ndarray) -> np.ndarray:
    """Rzut Hopfa S³ → S²: n = z† σ z / z† z. Niewrażliwy na wspólną fazę."""
    z = np.asarray(z, dtype=complex)
    nrm = float(np.vdot(z, z).real)
    return np.array([np.vdot(z, S @ z).real for S in (SX, SY, SZ)]) / nrm


def faza_berry_hopfa(chi_turn: float, n_steps: int = 4000) -> dict:
    """Mierzy fazę geometryczną (Aharonowa–Anandana / Berry'ego) na pętli stożka kąta 2χ.

    Dla spinora z kątem mieszania χ obiegnięcie osi z daje dokładnie sin²(π χ_rad?) —
    w konwencji książki χ w ułamkach obrotu daje przesunięcie o dokładnie sin²(2πχ/2)?
    Sprawdźmy: obrót sfery o kąt biegunowy θ = 2·(2πχ_turn):
    kąt bryłowy = 2π(1 − cos θ) = 4π sin²(θ/2); połówka tego w fazie spinora to ½ Ω = 2π sin²(2π χ_turn)
    czyli w UŁAMKACH OBROTU wynosi dokładnie sin²(2π · χ_turn)
    (przy χ_turn = 1/8 obrotu: sin²(π/4) = ½ obrotu = znak minus!).
    """
    chi_rad = TWO_PI * chi_turn
    theta = 2.0 * chi_rad
    dphi = TWO_PI / n_steps

    def stan(phi: float) -> np.ndarray:
        return np.array(
            [math.cos(chi_rad), math.sin(chi_rad) * np.exp(1j * phi)], dtype=complex
        )

    iloczyn = 1.0 + 0.0j
    z0 = stan(0.0)
    prev = z0
    for k in range(1, n_steps + 1):
        cur = stan(k * dphi)
        iloczyn *= np.vdot(prev, cur)
        prev = cur
    # Pętla Pancharatnama–Berry'ego dla zamkniętej orbity
    geo_turn = (np.angle(iloczyn) / TWO_PI) % 1.0
    teor = math.sin(chi_rad) ** 2
    diff = abs(geo_turn - teor)
    return {
        "chi_turn": chi_turn,
        "theta_blocha_rad": theta,
        "geo_turn_zmierzony": float(geo_turn),
        "sin2_chi_teor": float(teor),
        "blad": float(diff),
    }


def wektor_na_hermitowska(x: np.ndarray) -> np.ndarray:
    """Odwzorowanie czterowektora (x₀, x₁, x₂, x₃) w macierz hermitowską X = [[x₀+x₃, x₁−ix₂], [x₁+ix₂, x₀−x₃]]."""
    x0, x1, x2, x3 = float(x[0]), float(x[1]), float(x[2]), float(x[3])
    return np.array(
        [[x0 + x3, x1 - 1j * x2], [x1 + 1j * x2, x0 - x3]],
        dtype=complex,
    )


def hermitowska_na_wektor(X: np.ndarray) -> np.ndarray:
    """Odczyt czterowektora z macierzy hermitowskiej 2×2."""
    x0 = 0.5 * (X[0, 0] + X[1, 1]).real
    x3 = 0.5 * (X[0, 0] - X[1, 1]).real
    x1 = (X[1, 0]).real
    x2 = (X[1, 0]).imag
    return np.array([x0, x1, x2, x3], dtype=float)


def sl2c_dzialanie_na_czterowektor(M: np.ndarray, x: np.ndarray) -> dict:
    """Działa macierzą M ∈ SL(2, ℂ) (det M = 1) na czterowektor X' = M X M†, zachowując metrykę Minkowskiego."""
    M = np.asarray(M, dtype=complex)
    detM = complex(np.linalg.det(M))
    X = wektor_na_hermitowska(x)
    X_prime = M @ X @ M.conj().T
    x_prime = hermitowska_na_wektor(X_prime)
    interval_przed = float(x[0] ** 2 - x[1] ** 2 - x[2] ** 2 - x[3] ** 2)
    interval_po = float(x_prime[0] ** 2 - x_prime[1] ** 2 - x_prime[2] ** 2 - x_prime[3] ** 2)
    return {
        "det_M": detM,
        "x_po": x_prime,
        "interval_przed": interval_przed,
        "interval_po": interval_po,
        "blad_niezmienniczosci": abs(interval_przed - interval_po),
    }


@dataclass
class T3CechowanieEM:
    """Testy energii linków U(1) i pojedynczego kroku Ampère’a z zadanym prądem i ładunkiem."""

    N_1d: int = 32
    kappa: float = 0.5

    @staticmethod
    def transformuj_cechowanie_1d(
        psi: np.ndarray, U: np.ndarray, alpha: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray]:
        """Kanoniczna transformacja cechowania `torus_fiz`: Ψ' = g Ψ, U'_x = g_{x+1} U_x conj(g_x)."""
        g = np.exp(1j * alpha)
        psi_p = g[:, None] * psi
        U_p = np.roll(g, -1) * U * np.conj(g)
        return psi_p, U_p

    @staticmethod
    def energia_linkow_1d(psi: np.ndarray, U: np.ndarray, kappa: float = 1.0) -> float:
        """Energia krawędzi κ Σ_x ||Ψ_{x+1} − U_x Ψ_x||²."""
        diff = np.roll(psi, -1, axis=0) - U[:, None] * psi
        return float(kappa * np.sum(diff.real ** 2 + diff.imag ** 2))

    @staticmethod
    def div_3d(F: np.ndarray) -> np.ndarray:
        """Dyskretna dywergencja wsteczna pola krawędziowego F o kształcie (3, Nx, Ny, Nz)."""
        out = np.zeros(F.shape[1:], dtype=float)
        for mu in range(3):
            out += F[mu] - np.roll(F[mu], 1, axis=mu)
        return out

    @staticmethod
    def plakietki_3d(A: np.ndarray) -> dict[tuple[int, int], np.ndarray]:
        """Pole magnetyczne F_{x,μν} na plakietkach siatki 3D."""
        return {
            (m, n): A[m] + np.roll(A[n], -1, axis=m) - np.roll(A[m], -1, axis=n) - A[n]
            for (m, n) in ((0, 1), (0, 2), (1, 2))
        }

    @staticmethod
    def dHB_3d(A: np.ndarray) -> np.ndarray:
        """Pochodna energii magnetycznej ∂H_B/∂A_{x,μ} = Σ_{ν≠μ} (F_{x,μν} − F_{x−ν,μν})."""
        F = T3CechowanieEM.plakietki_3d(A)
        out = np.zeros_like(A)
        for (m, n), Fmn in F.items():
            out[m] += Fmn - np.roll(Fmn, 1, axis=n)
            out[n] -= Fmn - np.roll(Fmn, 1, axis=m)
        return out

    @staticmethod
    def sprawdz_prawo_gaussa_ampere(
        E: np.ndarray, A: np.ndarray, J: np.ndarray, rho: np.ndarray, dt: float
    ) -> dict:
        """Weryfikuje zachowanie div E − ρ po aktualizacji Ampère'a–Maxwella + ciągłości prądu.

        Uwaga: dywergencja rotacji magnetycznej dHB_3d jest tożsamościowo równa zeru na sieci!
        """
        rotB = T3CechowanieEM.dHB_3d(A)
        div_rotB = T3CechowanieEM.div_3d(rotB)
        E_next = E + dt * (rotB - J)
        rho_next = rho - dt * T3CechowanieEM.div_3d(J)
        g_przed = T3CechowanieEM.div_3d(E) - rho
        g_po = T3CechowanieEM.div_3d(E_next) - rho_next
        return {
            "max_div_rotB": float(np.max(np.abs(div_rotB))),
            "max_dryf_gaussa": float(np.max(np.abs(g_po - g_przed))),
        }


class PasywnyOdplyw:
    """Rejestr pasywnego odpływu (`N(t) + M_odpływ(t) = N(0)`, ΔM ≥ 0)."""

    def __init__(self, psi0: np.ndarray, gamma: np.ndarray) -> None:
        self.psi = np.array(psi0, dtype=complex, copy=True)
        self.gamma = np.asarray(gamma, dtype=float)
        if np.any(self.gamma < 0):
            raise ValueError("Kanał odpływu musi być pasywny (γ ≥ 0).")
        self.norma_startowa = float(np.sum(np.abs(self.psi) ** 2))
        self.odplyw_skumulowany = 0.0

    def krok_tlumienia(self, dt: float) -> tuple[float, float, float]:
        """Dokładne tłumienie bez tworzenia energii z zewnątrz."""
        waga_po = np.exp(-self.gamma * dt)
        norma_przed = float(np.sum(np.abs(self.psi) ** 2))
        self.psi = self.psi * (waga_po if self.psi.ndim == self.gamma.ndim else waga_po[:, None])
        norma_po = float(np.sum(np.abs(self.psi) ** 2))
        delta = norma_przed - norma_po
        self.odplyw_skumulowany += delta
        bilans_blad = abs((norma_po + self.odplyw_skumulowany) - self.norma_startowa)
        return norma_po, self.odplyw_skumulowany, bilans_blad
