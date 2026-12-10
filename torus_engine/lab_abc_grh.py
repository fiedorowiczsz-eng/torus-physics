"""Dwutorowe laboratorium obliczeniowe `abc` i `Dirichlet GRH` (odpowiednik `LabAbcGRH.lean`).

Moduł dostarcza wykonywalnych eksperymentów numerycznych i arytmetycznych towarzyszących
twierdzeniom formalnym z `LekcjaModulo.LabAbcGRH`:

Tor A (`abc` / LTE / zakaz podniesienia unarnego / klin Bézouta):
- `radykal_int` — dokładny radykał liczby całkowitej `rad(n)`,
- `bezout_minimalny_klin` — ograniczony minimalny klin Bézouta `0 ≤ da < a`, `1 ≤ db ≤ b`, `a·db - b·da = 1`,
- `audyt_ekstremalnych_trojek_abc` — audyt rekordowych trójek `abc` (Reyssat, de Weger, Lehmer, Nitaj),
- `audyt_wiezy_eulera_lte` — weryfikacja wieży LTE `p^(k+1) ∥ (1 + x·p^k)^p - 1` przy stałym `rad(p^(k+1)) = p`.

Tor B (`Dirichlet GRH` / pas krytyczny / suma Gaussa `√N` / niestabilność Weila–Li):
- `audyt_sum_gaussa_dirichleta` — dokładne sumy Gaussa `|τ(χ)| = √N` i liczby główne `|W(χ)| = 1`,
- `szufladkowy_powrot_fazy` — zasada szufladkowa Dirichleta `M^d` wymuszająca powrót faz `cos(q·θᵢ) ≥ ½`,
- `analiza_czworki_weila_li` — stabilność Weila–Li na `Re ρ = ½` vs ucieczka poniżej `-B` poza prostą.
"""
from __future__ import annotations

import cmath
import math
from typing import Sequence

import numpy as np


def _egcd(a: int, b: int) -> tuple[int, int, int]:
    """Rozszerzony algorytm Euklidesa zwracający `(g, x, y)` z `a*x + b*y == g`."""
    if b == 0:
        return a, 1, 0
    g, x1, y1 = _egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def radykal_int(n: int) -> int:
    """Iloczyn wszystkich różnych dzielników pierwszych liczby `abs(n)` (`n != 0`)."""
    if n == 0:
        raise ValueError("radykal_int wymaga liczby niezerowej (n != 0).")
    m = abs(n)
    rad = 1
    p = 2
    while p * p <= m:
        if m % p == 0:
            rad *= p
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        rad *= m
    return rad


def _is_prime(n: int) -> bool:
    return n > 1 and radykal_int(n) == n


def bezout_minimalny_klin(a: int, b: int) -> dict[str, int | float]:
    """Wyznacza ograniczony minimalny klin Bézouta dla względnie pierwszej pary `a, b > 0`."""
    if a <= 0 or b <= 0:
        raise ValueError("bezout_minimalny_klin wymaga a > 0 i b > 0.")
    if math.gcd(a, b) != 1:
        raise ValueError("Para (a, b) musi być względnie pierwsza.")
    _, x, y = _egcd(a, b)
    da0 = -y
    db0 = x
    q = da0 // a
    da = da0 % a
    db = db0 - b * q
    c = a + b
    wedge_ab = a * db - b * da
    wedge_ac = a * (da + db) - c * da
    rad_abc = radykal_int(a * b * c)
    return {
        "a": a,
        "b": b,
        "c": c,
        "da": da,
        "db": db,
        "rad": rad_abc,
        "quality": math.log(c) / math.log(rad_abc),
        "wedge_ab": wedge_ab,
        "wedge_ac": wedge_ac,
    }


def audyt_ekstremalnych_trojek_abc() -> list[dict[str, int | float | str | bool]]:
    """Audytuje rekordowe względnie pierwsze trójki `abc` względem `c < rad²`, `q > 1` i klina Bézouta."""
    triples = [
        ("Reyssat (1987)", 2, (3 ** 10) * 109, 23 ** 5),
        ("de Weger", 13 * (19 ** 6), (2 ** 30) * 5, (3 ** 13) * (11 ** 2) * 31),
        ("Lehmer-small", 1, 2 * (3 ** 7), (5 ** 4) * 7),
        ("Nitaj", 11 ** 2, (3 ** 2) * (5 ** 6) * (7 ** 3), (2 ** 21) * 23),
        ("Oesterle-81", 1, (2 ** 4) * 5, 3 ** 4),
    ]
    out: list[dict[str, int | float | str | bool]] = []
    for name, a, b, c in triples:
        assert a > 0 and b > 0 and a + b == c and math.gcd(a, b) == 1
        info = bezout_minimalny_klin(a, b)
        rad_val = int(info["rad"])
        out.append({
            "name": name,
            "a": a,
            "b": b,
            "c": c,
            "rad": rad_val,
            "quality": float(info["quality"]),
            "da": int(info["da"]),
            "db": int(info["db"]),
            "wedge_ab": int(info["wedge_ab"]),
            "wedge_ac": int(info["wedge_ac"]),
            "exceeds_linear_rad": c > rad_val,
            "below_rad_squared": c < rad_val ** 2,
        })
    return out


def audyt_wiezy_eulera_lte(p: int, max_k: int = 5, x: int = 1) -> list[dict[str, int | bool]]:
    """Sprawdza lemat Lifting The Exponent dla nieparzystej liczby pierwszej `p > 2`."""
    if p <= 2 or not _is_prime(p):
        raise ValueError("Wymagana nieparzysta liczba pierwsza p > 2.")
    if x % p == 0:
        raise ValueError("Parametr x nie może być podzielny przez p.")
    if max_k < 1:
        raise ValueError("max_k musi wynosić co najmniej 1.")

    rows: list[dict[str, int | bool]] = []
    for k in range(1, max_k + 1):
        val = (1 + x * (p ** k)) ** p
        step_target = 1 + x * (p ** (k + 1))
        rows.append({
            "p": p,
            "k": k,
            "step_congruent_mod_pk2": (val - step_target) % (p ** (k + 2)) == 0,
            "divisible_by_pk1": (val - 1) % (p ** (k + 1)) == 0,
            "not_divisible_by_pk2": (val - 1) % (p ** (k + 2)) != 0,
            "rad_pk1": radykal_int(p ** (k + 1)),
        })
    return rows


def audyt_sum_gaussa_dirichleta() -> list[dict[str, int | float | str]]:
    """Wyznacza dyskretne sumy Gaussa `τ(χ)` i liczby główne `W(χ)` dla prymitywnych charakterów mod `N`."""
    chars: list[tuple[str, int, bool, dict[int, complex]]] = [
        ("chi_3_quad", 3, False, {0: 0.0, 1: 1.0, 2: -1.0}),
        ("chi_4_odd", 4, False, {0: 0.0, 1: 1.0, 2: 0.0, 3: -1.0}),
        ("chi_5_quartic", 5, False, {0: 0.0, 1: 1.0, 2: 1j, 3: -1j, 4: -1.0}),
        ("chi_5_quad", 5, True, {0: 0.0, 1: 1.0, 2: -1.0, 3: -1.0, 4: 1.0}),
        ("chi_7_quad", 7, False, {0: 0.0, 1: 1.0, 2: 1.0, 3: -1.0, 4: 1.0, 5: -1.0, 6: -1.0}),
        ("chi_8_kronecker", 8, True, {0: 0.0, 1: 1.0, 2: 0.0, 3: -1.0, 4: 0.0, 5: -1.0, 6: 0.0, 7: 1.0}),
    ]
    results: list[dict[str, int | float | str]] = []
    for label, mod_n, is_even, vals in chars:
        # Kontrola multiplikatywności na (Z/NZ)*
        for u in range(mod_n):
            for v in range(mod_n):
                if math.gcd(u, mod_n) == 1 and math.gcd(v, mod_n) == 1:
                    assert abs(vals[(u * v) % mod_n] - vals[u] * vals[v]) < 1e-12
                else:
                    assert abs(vals[(u * v) % mod_n] - vals[u] * vals[v]) < 1e-12

        tau = sum(vals[a] * cmath.exp(2j * math.pi * a / mod_n) for a in range(mod_n))
        root_num = tau / ((1.0 if is_even else 1j) * math.sqrt(mod_n))
        results.append({
            "name": label,
            "N": mod_n,
            "parity": "even" if is_even else "odd",
            "abs_tau": abs(tau),
            "sqrt_N": math.sqrt(mod_n),
            "abs_root_number": abs(root_num),
        })
    return results


def szufladkowy_powrot_fazy(thetas: Sequence[float], res: int = 6) -> dict[str, int | float]:
    """Twierdzenie Dirichleta: zwraca mnożnik `1 ≤ q ≤ res^d` zbliżający wszystkie kąty `q·θᵢ` do `0 mod 2π`."""
    if res < 1:
        raise ValueError("Rozdzielczość szufladki res musi być >= 1.")
    d = len(thetas)
    if d == 0:
        return {"q": 1, "limit": 1, "min_cos": 1.0, "max_phase_err": 0.0}

    alphas = [float(t) / (2.0 * math.pi) for t in thetas]
    limit = res ** d
    buckets: dict[tuple[int, ...], int] = {}
    for k in range(limit + 1):
        box = tuple(min(res - 1, math.floor(res * ((k * a) % 1.0))) for a in alphas)
        if box in buckets:
            k1 = buckets[box]
            q = k - k1
            errs = [abs(q * a - round(q * a)) for a in alphas]
            cosines = [math.cos(q * float(t)) for t in thetas]
            return {
                "q": q,
                "limit": limit,
                "min_cos": float(min(cosines)),
                "max_phase_err": float(max(errs)),
            }
        buckets[box] = k
    raise AssertionError("Zasada szufladkowa Dirichleta nie może zawieść na res^d + 1 punktach.")


def analiza_czworki_weila_li(rho: complex, max_n: int = 200) -> dict[str, float | int | bool]:
    """Bada sparowany wkład Weila–Li w pasie krytycznym `0 < Re ρ < 1` dla `{ρ, 1 - ρ}`."""
    if not (0.0 < rho.real < 1.0):
        raise ValueError("Punkt rho musi leżeć w pasie krytycznym 0 < Re(rho) < 1.")
    if max_n < 1:
        raise ValueError("max_n musi być >= 1.")

    w = 1.0 - 1.0 / rho
    w_sym = 1.0 - 1.0 / (1.0 - rho)
    paired_terms = np.array(
        [((1.0 - (w ** n)) + (1.0 - (w_sym ** n))).real for n in range(1, max_n + 1)],
        dtype=float,
    )
    min_idx = int(np.argmin(paired_terms))
    min_val = float(paired_terms[min_idx])
    return {
        "re_rho": float(rho.real),
        "norm_w": abs(w),
        "norm_w_sym": abs(w_sym),
        "min_paired_li": min_val,
        "argmin_n": min_idx + 1,
        "on_critical_line": abs(rho.real - 0.5) < 1e-12,
        "all_nonnegative": bool(np.all(paired_terms >= -1e-12)),
    }
