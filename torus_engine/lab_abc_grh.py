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


def _pochodna_arytm(n: int) -> int:
    """Arytmetyczna pochodna Leibniza `n'` na `ℕ`."""
    if n <= 1:
        return 0
    m = n
    total = 0
    d = 2
    while d * d <= m:
        while m % d == 0:
            total += n // d
            m //= d
        d += 1
    if m > 1:
        total += n // m
    return total


def audyt_klina_mumforda_noethera_sl2c() -> dict[str, object]:
    """Audyt Fali 1.9: kasowanie węzłów Mumforda–Noethera, infimum klina SL₂(ℂ) oraz 3-drożny defekt Wronskiana."""
    mn_cases: list[dict[str, float | bool]] = []
    for lam1, δ in [(3.5, 1.25), (7.0, 4.5), (12.25, 3.75)]:
        ω_sq = 12.0 * lam1 - δ
        lam2 = 13.0 * lam1 - δ
        mn_cases.append(
            {
                "lam2_minus_lam1_matches": abs((lam2 - lam1) - ω_sq) < 1e-12,
                "delta_recovery_matches": abs(δ - (12.0 * lam2 - 13.0 * ω_sq)) < 1e-12,
            }
        )

    tau = np.array([[2.0, 1.0, 0.0], [1.0, 1.0, 0.0], [3.0, -2.0, 1.0]], dtype=float)
    gamma = np.array([[1.0, 0.0, 2.0], [0.0, 1.0, -1.0], [0.0, 0.0, 1.0]], dtype=float)
    sl3_det_err = abs(float(np.linalg.det(tau @ gamma)) - 1.0)

    u = np.array([1.2 + 0.5j, -0.7 + 1.1j], dtype=complex)
    v = np.array([0.8 - 0.3j, 1.4 + 0.9j], dtype=complex)
    wedge_uv = u[0] * v[1] - u[1] * v[0]
    wedge_sq = abs(wedge_uv) ** 2

    # Jawny ruch ścinający Grama–Schmidta w SL₂(ℂ) osiągający infimum |W|²
    norm_u_sq = float(np.vdot(u, u).real)
    shear_mu = -np.vdot(u, v) / norm_u_sq
    tu = u
    tv = shear_mu * u + v
    gs_inner = abs(np.vdot(tu, tv))
    gs_prod_sq = float(np.vdot(tu, tu).real * np.vdot(tv, tv).real)
    sl2_mat_err = abs(abs(tu[0] * tv[1] - tu[1] * tv[0]) - abs(wedge_uv))

    # Trójdrożna podzielność defektu Wronskiana na trójce Reyssata + bezkwadratowych parach
    a_r, b_r, c_r = 2, (3**10) * 109, 23**5
    W_r = a_r * _pochodna_arytm(b_r) - _pochodna_arytm(a_r) * b_r
    delta_r = _pochodna_arytm(c_r) - (_pochodna_arytm(a_r) + _pochodna_arytm(b_r))
    reyssat_W_ac = W_r + a_r * delta_r
    reyssat_expected = -13 * (23**4)

    squarefree_ok = True
    divisibility_ok = True
    for a, b in [(2, 3), (3, 5), (5, 7), (2, 15), (7, 15)]:
        c = a + b
        if math.gcd(a, b) == 1:
            W_ab = a * _pochodna_arytm(b) - _pochodna_arytm(a) * b
            d_add = _pochodna_arytm(c) - (_pochodna_arytm(a) + _pochodna_arytm(b))
            k_ab = (a * b) // radykal_int(a * b)
            k_ac = (a * c) // radykal_int(a * c)
            k_bc = (b * c) // radykal_int(b * c)
            if (W_ab % k_ab != 0) or ((W_ab + a * d_add) % k_ac != 0) or ((W_ab - b * d_add) % k_bc != 0):
                divisibility_ok = False
            if radykal_int(a) == a and radykal_int(b) == b and not (c < 2 * radykal_int(a * b * c)):
                squarefree_ok = False

    return {
        "mn_cases_ok": all(c["lam2_minus_lam1_matches"] and c["delta_recovery_matches"] for c in mn_cases),
        "sl3_det_err": sl3_det_err,
        "wedge_sq": float(wedge_sq),
        "gs_orthogonality_err": float(gs_inner),
        "gs_infimum_attained_err": float(abs(gs_prod_sq - wedge_sq)),
        "sl2_wedge_preserved_err": float(sl2_mat_err),
        "reyssat_W_ac": int(reyssat_W_ac),
        "reyssat_matches_minus_13_23_4": reyssat_W_ac == reyssat_expected,
        "three_way_divisibility_ok": divisibility_ok,
        "squarefree_linear_abc_ok": squarefree_ok,
    }


def audyt_ataku_eulera_hadamarda_grh() -> dict[str, object]:
    """Audyt Fali 1.9: niezerowość skończonych iloczynów Eulera na Re(s) > 0, Frobenius √p, Hadamard i pakiety Weila–Li."""
    primes = [2, 3, 5, 7, 11]
    min_euler_abs = float("inf")
    for s in [0.15 + 14.13j, 0.5 + 21.02j, 0.85 + 25.01j, 1.2 + 0.0j]:
        for phase in [1.0, -1.0, 1j, np.exp(2j * np.pi / 3.0)]:
            prod_val = 1.0 + 0.0j
            for p in primes:
                prod_val *= 1.0 - phase * (p ** (-s))
            min_euler_abs = min(min_euler_abs, abs(prod_val))

    frob_errs: list[float] = []
    for p in primes:
        for theta in [0.37, 1.25, 2.71]:
            zeta = np.exp(1j * theta)
            alpha = math.sqrt(p) / zeta
            # 1 - zeta * alpha * p^(-s) = 0  <=> p^s = zeta * alpha, |zeta * alpha| = sqrt(p) => Re(s) = 1/2
            s_root = complex(math.log(abs(zeta * alpha)) / math.log(p), np.angle(zeta * alpha) / math.log(p))
            frob_errs.append(abs(s_root.real - 0.5))

    thetas = np.linspace(0.0, 2.0 * np.pi, 361)
    hadamard = 3.0 + 4.0 * np.cos(thetas) + np.cos(2.0 * thetas)
    exact_sq = 2.0 * (1.0 + np.cos(thetas)) ** 2
    hadamard_identity_err = float(np.max(np.abs(hadamard - exact_sq)))
    hadamard_min = float(np.min(hadamard))

    # Dodatnio ważone pakiety falowe Weila–Li dla Re ρ = 1/2 vs Re ρ ≠ 1/2
    weights = np.array([1.0, 0.5, 2.0, 1.5], dtype=float)
    rho_on = 0.5 + 14.134725j
    rho_off = 0.40 + 14.134725j
    on_vals = [
        ((1.0 - (1.0 - 1.0 / rho_on) ** n) + (1.0 - (1.0 - 1.0 / (1.0 - rho_on)) ** n)).real
        for n in range(1, 5)
    ]
    on_packet = float(np.dot(weights, on_vals))

    off_series = np.array(
        [
            ((1.0 - (1.0 - 1.0 / rho_off) ** n) + (1.0 - (1.0 - 1.0 / (1.0 - rho_off)) ** n)).real
            for n in range(1, 201)
        ],
        dtype=float,
    )
    return {
        "min_euler_abs_on_right_halfplane": float(min_euler_abs),
        "max_frobenius_re_err": float(max(frob_errs)),
        "hadamard_identity_err": hadamard_identity_err,
        "hadamard_min": hadamard_min,
        "weil_li_on_line_packet": on_packet,
        "weil_li_off_line_min": float(np.min(off_series)),
    }


def _perm_small(mat: np.ndarray) -> float:
    """Permanent małej macierzy kwadratowej `2×2` lub `3×3`."""
    n = mat.shape[0]
    if n == 2:
        return float(mat[0, 0] * mat[1, 1] + mat[0, 1] * mat[1, 0])
    if n == 3:
        return float(
            mat[0, 0] * mat[1, 1] * mat[2, 2]
            + mat[0, 0] * mat[1, 2] * mat[2, 1]
            + mat[0, 1] * mat[1, 0] * mat[2, 2]
            + mat[0, 1] * mat[1, 2] * mat[2, 0]
            + mat[0, 2] * mat[1, 0] * mat[2, 1]
            + mat[0, 2] * mat[1, 1] * mat[2, 0]
        )
    raise ValueError("Obsługiwane są wymiary 2 i 3.")


def audyt_mostu_posredniego_p_vs_np() -> dict[str, object]:
    """Audyt twierdzenia pośredniego `P vs NP` (`Goal_27`):
    1. Zgodność klina `2×2` (`perm = det(S⊙A)`) vs pełny test przeszkody Pólyi na `512` macierzach znaków `3×3`.
    2. Hipersześcian `2^k` pierwiastków `x²≡1 (mod N)` na wieży CRT (`N = 15, 105, 1155`) + faktoryzacja.
    3. Wykonywalna bisekcja `O(log N)` po progu przeniesień `B` znajdująca minimalne siodło `x₀`.
    """
    max_2x2_err = 0.0
    flip_2x2 = np.array([[1.0, -1.0], [1.0, 1.0]], dtype=float)
    for row in [(2.0, 3.0, 5.0, 7.0), (-1.5, 4.0, 2.5, -3.0), (11.0, 13.0, 17.0, 19.0)]:
        a_mat = np.array([[row[0], row[1]], [row[2], row[3]]], dtype=float)
        p_val = _perm_small(a_mat)
        d_val = float(round(np.linalg.det(flip_2x2 * a_mat), 12))
        max_2x2_err = max(max_2x2_err, abs(p_val - d_val))

    s3_mats = [
        np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=float),
        np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]], dtype=float),
        np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=float),
        np.array([[0, 0, 1], [0, 1, 0], [1, 0, 0]], dtype=float),
        np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], dtype=float),
        np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=float),
    ]
    polya_passing_signs = 0
    for mask in range(1 << 9):
        s_mat = np.array(
            [[1.0 if ((mask >> (3 * i + j)) & 1) == 0 else -1.0 for j in range(3)] for i in range(3)],
            dtype=float,
        )
        ok = True
        for p_mat in s3_mats:
            if abs(_perm_small(p_mat) - float(np.linalg.det(s_mat * p_mat))) > 1e-9:
                ok = False
                break
        if ok:
            polya_passing_signs += 1

    crt_cases: list[dict[str, object]] = []
    for primes in ([3, 5], [3, 5, 7], [3, 5, 7, 11]):
        n_val = 1
        for p in primes:
            n_val *= p
        roots = [x for x in range(n_val) if (x * x) % n_val == 1]
        nontriv = [x for x in roots if 2 <= x <= n_val - 2]
        all_factor = all(1 < math.gcd(x - 1, n_val) < n_val and n_val % math.gcd(x - 1, n_val) == 0 for x in nontriv)

        steps = (n_val - 4).bit_length()
        lo, hi = 2, n_val - 2
        queries = 0
        for _ in range(steps):
            mid = (lo + hi) // 2
            queries += 1
            if any((x * x) % n_val == 1 for x in range(2, mid + 1)):
                hi = mid
            else:
                lo = mid + 1
        x0 = hi
        d_bis = math.gcd(x0 - 1, n_val)
        crt_cases.append(
            {
                "N": n_val,
                "k": len(primes),
                "root_count": len(roots),
                "expected_root_count": 2 ** len(primes),
                "nontriv_count": len(nontriv),
                "all_nontriv_factor": all_factor,
                "bisect_queries": queries,
                "bisect_x0": x0,
                "expected_min_x0": min(nontriv),
                "bisect_divisor": d_bis,
                "bisect_factors_N": 1 < d_bis < n_val and n_val % d_bis == 0,
            }
        )

    return {
        "max_2x2_err": float(max_2x2_err),
        "polya_3x3_total_sign_matrices_checked": 512,
        "polya_3x3_passing_sign_matrices": polya_passing_signs,
        "crt_cases": crt_cases,
    }
