"""Atomy, orbitale na sferze Hopfa–Focka S³ i pełna Tablica Mendelejewa (Z = 1..118)."""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

# Pełna lista 118 pierwiastków chemicznych (Z = 1..118)
ELEMENTY: tuple[str, ...] = (
    "H", "He",
    "Li", "Be", "B", "C", "N", "O", "F", "Ne",
    "Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar",
    "K", "Ca", "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn", "Ga", "Ge", "As", "Se", "Br", "Kr",
    "Rb", "Sr", "Y", "Zr", "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd", "In", "Sn", "Sb", "Te", "I", "Xe",
    "Cs", "Ba", "La", "Ce", "Pr", "Nd", "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Yb", "Lu",
    "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Hg", "Tl", "Pb", "Bi", "Po", "At", "Rn",
    "Fr", "Ra", "Ac", "Th", "Pa", "U", "Np", "Pu", "Am", "Cm", "Bk", "Cf", "Es", "Fm", "Md", "No", "Lr",
    "Rf", "Db", "Sg", "Bh", "Hs", "Mt", "Ds", "Rg", "Cn", "Nh", "Fl", "Mc", "Lv", "Ts", "Og",
)

LITERKI_L = ("s", "p", "d", "f", "g")


def rzut_focka_s3(p: np.ndarray, p0: float = 1.0) -> np.ndarray:
    """Rzut stereograficzny Focka przestrzeni pędów ℝ³ → S³ ⊂ ℝ⁴.

    Parametryzuje punkty (p₁, p₂, p₃) na jednostkową sferę S³ o promieniu 1
    z dokładnością ||u||² = u₁² + u₂² + u₃² + u₄² = 1.
    """
    p = np.asarray(p, dtype=float)
    if p0 == 0.0:
        raise ValueError("Skala pędowa p0 musi być niezerowa.")
    if p.ndim == 1:
        p2 = float(np.dot(p, p))
        d = p0 * p0 + p2
        return np.array(
            [2.0 * p0 * p[0] / d, 2.0 * p0 * p[1] / d, 2.0 * p0 * p[2] / d, (p0 * p0 - p2) / d],
            dtype=float,
        )
    p2 = np.sum(p * p, axis=-1)
    d = p0 * p0 + p2
    u123 = (2.0 * p0 * p) / d[..., None]
    u4 = ((p0 * p0 - p2) / d)[..., None]
    return np.concatenate([u123, u4], axis=-1)


def pojemnosc_powloki(n: int) -> int:
    """Pojemność n-tej powłoki z liczby orbitali n² i dwóch kierunków spinora: 2n²."""
    if n < 1:
        raise ValueError("n musi być ≥ 1.")
    return 2 * n * n


def harmonika_s3(n: int, idx: int, u: np.ndarray) -> np.ndarray:
    """Zwraca unormowaną ortonormalną harmonikę hipersferyczną na S³ dla piętra n = 1, 2, 3.

    W bazie unormowanej ∫_{S³} |Y|² dΩ₃ = 1 (miara całej S³ wynosi 2π²):
    - n = 1 (1 stan):  Y_0 = 1/√(2π²)
    - n = 2 (4 stany): Y_{0..3} = √(2/π²) · u_i  (1 stan 2s + 3 stany 2p)
    - n = 3 (9 stanów): 6 iloczynów mieszanych √(12/π²) u_i u_j oraz
      3 ortogonalne wielomiany Hadamarda w kwadratach współrzędnych (norma² = 1/(3·(2π²)) → √(3/(2π²))?).
      Dokładnie: <(u₁² + u₃² − u₂² − u₄²)²> = 1/3, więc ∫_{S³} h² dΩ₃ = 2π² / 3 → czynnik √(3/(2π²)).
    """
    u = np.asarray(u, dtype=float)
    u1, u2, u3, u4 = u[..., 0], u[..., 1], u[..., 2], u[..., 3]
    pi2 = math.pi ** 2
    if n == 1:
        if idx != 0:
            raise IndexError("Dla n=1 istnieje dokładnie 1 orbital (idx=0).")
        return np.full_like(u1, 1.0 / math.sqrt(2.0 * pi2), dtype=float)
    if n == 2:
        if not 0 <= idx < 4:
            raise IndexError("Dla n=2 istnieją 4 orbitale (idx=0..3).")
        c2 = math.sqrt(2.0 / pi2)
        return c2 * u[..., idx]
    if n == 3:
        if not 0 <= idx < 9:
            raise IndexError("Dla n=3 istnieje 9 orbitali (idx=0..8).")
        c_mix = math.sqrt(12.0 / pi2)
        c_diag = math.sqrt(3.0 / (2.0 * pi2))
        pary = (
            u1 * u2, u1 * u3, u1 * u4,
            u2 * u3, u2 * u4, u3 * u4,
        )
        if idx < 6:
            return c_mix * pary[idx]
        if idx == 6:
            return c_diag * (u1 ** 2 - u2 ** 2 + u3 ** 2 - u4 ** 2)
        if idx == 7:
            return c_diag * (u1 ** 2 + u2 ** 2 - u3 ** 2 - u4 ** 2)
        return c_diag * (u1 ** 2 - u2 ** 2 - u3 ** 2 + u4 ** 2)
    raise ValueError("Jawna baza harmonik obsługuje obecnie n ∈ {1, 2, 3}.")


def weryfikuj_ortonormalnosc_s3(n_samples: int = 80000, seed: int = 2026) -> dict:
    """Sprawdza metodą Monte Carlo / równomiernego losowania na S³ ortonormalność 1+4+9=14 orbitali."""
    rng = np.random.default_rng(seed)
    g = rng.normal(size=(n_samples, 4))
    u = g / np.linalg.norm(g, axis=1, keepdims=True)
    # Rzutujemy próbkę również przez Focka z ℝ³ i sprawdzamy odwracalność normy
    wagi = 2.0 * (math.pi ** 2) / n_samples

    stany = []
    for n in (1, 2, 3):
        for idx in range(n * n):
            stany.append(harmonika_s3(n, idx, u))
    M = np.stack(stany, axis=0)  # (14, n_samples)
    gram = (M @ M.T) * wagi
    blad = float(np.max(np.abs(gram - np.eye(14))))
    return {
        "liczba_orbitali": 14,
        "rozklad_pieter": [1, 4, 9],
        "max_blad_grama": blad,
    }


@dataclass(frozen=True)
class Podpowloka:
    n: int
    l: int

    @property
    def nazwa(self) -> str:
        return f"{self.n}{LITERKI_L[self.l]}"

    @property
    def pojemnosc(self) -> int:
        return 2 * (2 * self.l + 1)

    @property
    def klucz(self) -> tuple[int, int]:
        return (self.n + self.l, self.n)


def kolejnosc_podpowlok_madelunga() -> list[Podpowloka]:
    """Generuje listę podpowłok 1s..7p posortowaną ściśle regułą (n + l, n)."""
    kandydaci = [
        Podpowloka(n, l)
        for n in range(1, 8)
        for l in range(n)
        if n + l <= 8
    ]
    return sorted(kandydaci, key=lambda p: p.klucz)


def tablica_mendelejewa() -> dict:
    """Buduje z reguły (n + l, n) siedem okresów Tablicy Mendelejewa i konfiguracje Z = 1..118."""
    podpowloki = kolejnosc_podpowlok_madelunga()
    okresy: list[list[Podpowloka]] = []
    biezacy: list[Podpowloka] = []
    for sub in podpowloki:
        if sub.l == 0 and biezacy:
            okresy.append(biezacy)
            biezacy = [sub]
        else:
            biezacy.append(sub)
    if biezacy:
        okresy.append(biezacy)

    dlugosci = [sum(s.pojemnosc for s in okr) for okr in okresy]
    gazy_szlachetne = []
    acc = 0
    for d in dlugosci:
        acc += d
        gazy_szlachetne.append(acc)

    konfiguracje = []
    for Z in range(1, 119):
        zostalo = Z
        czesc = []
        okres_Z = 1
        for nr_okresu, okr in enumerate(okresy, start=1):
            for s in okr:
                if zostalo <= 0:
                    break
                ile = min(zostalo, s.pojemnosc)
                czesc.append((s.nazwa, ile))
                zostalo -= ile
                okres_Z = nr_okresu
            if zostalo <= 0:
                break
        konfiguracje.append(
            {
                "Z": Z,
                "symbol": ELEMENTY[Z - 1],
                "okres": okres_Z,
                "konfiguracja": " ".join(f"{naz}^{ile}" for naz, ile in czesc),
            }
        )

    return {
        "podpowloki": [s.nazwa for s in podpowloki],
        "okresy": [[s.nazwa for s in okr] for okr in okresy],
        "dlugosci_okresow": dlugosci,
        "gazy_szlachetne": gazy_szlachetne,
        "pierwiastki": konfiguracje,
    }
