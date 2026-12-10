/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan
import TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors

/-!
# Branch I — Lagarias σ(p^k) & n = 12, Dominant-Root Skolem, PNT ψ(x)/x → 1 & Dirichlet AP

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.MilenijneMosty`).
Proves `Goal_21` divisor & Tijdeman dominoes plus unconditional dominant-root Skolem,
Lagarias (`n = 12` & all `p^k`), Chebyshev PNT, Dirichlet AP & zeta-zero finiteness (`Goal_27`).
-/

set_option autoImplicit false

namespace LekcjaModulo.MilenijneMosty

open Complex Real Finset
open LekcjaModulo

/-! ## 1. Domina Teorii Liczb: Lagarias–Robin, Skolem Wyższego Rzędu (Baker) i Tijdeman–Catalan -/

/-- Suma dzielników liczby naturalnej `σ(n) = ∑_{d | n} d`. -/
def sigmaDiv (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- **Kalibracja i anty-tautologia funkcji dzielników `σ(n)`:**
- `σ(1) = 1`, `σ(6) = 12` (liczba doskonała), `σ(12) = 28 > 24`, co bezwarunkowo obala
  naiwne ograniczenie `∀ n ≥ 1, σ(n) ≤ 2n`;
- Dla każdej liczby pierwszej `p`: `σ(p) = p + 1`. -/
theorem sigmaDiv_kalibracja_i_obalenie_naiwne :
    sigmaDiv 1 = 1 ∧
    sigmaDiv 6 = 12 ∧
    sigmaDiv 12 = 28 ∧
    ¬ (∀ n : ℕ, 1 ≤ n → sigmaDiv n ≤ 2 * n) ∧
    (∀ p : ℕ, p.Prime → sigmaDiv p = p + 1) := by
  have h1 : sigmaDiv 1 = 1 := by decide
  have h6 : sigmaDiv 6 = 12 := by decide
  have h12 : sigmaDiv 12 = 28 := by decide
  have href : ¬ (∀ n : ℕ, 1 ≤ n → sigmaDiv n ≤ 2 * n) := by
    intro hall
    have hbad := hall 12 (by norm_num)
    omega
  refine ⟨h1, h6, h12, href, ?_⟩
  intro p hp
  unfold sigmaDiv
  rw [Nat.Prime.sum_divisors hp]

/-- **Nierówność dzielników dla czystych wież potęg pierwszych (`σ(p^k) < 2 p^k`):**
na pojedynczym zegarze potęgi liczby pierwszej `p^k` (bez interferencji CRT wielu liczb pierwszych)
geometryczna suma dzielników spełnia tożsamość `(p - 1) * σ(p^k) = p^(k+1) - 1` oraz bezwarunkowo
`σ(p^k) < 2 * p^k` — w ostrym kontraście do wielozegarowych iloczynów CRT takich jak `12 = 2² · 3`,
gdzie `σ(12) = 28 > 24 = 2 · 12`. -/
theorem sigmaDiv_potega_pierwszej_mniejsza_niz_2n (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigmaDiv (p ^ k) = p ^ (k + 1) - 1 ∧ sigmaDiv (p ^ k) < 2 * p ^ k := by
  have hsum : sigmaDiv (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigmaDiv
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    rfl
  have hgeom : ∀ m : ℕ, (p - 1) * ∑ i ∈ Finset.range m, p ^ i = p ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      have h2 : 1 ≤ p := hp.one_lt.le
      have hpow1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p hp.pos
      zify [h1, h2, hpow1]
      push_cast
      ring
  have hgid : (p - 1) * sigmaDiv (p ^ k) = p ^ (k + 1) - 1 := by
    rw [hsum, hgeom (k + 1)]
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : (p - 1) * sigmaDiv (p ^ k) < (p - 1) * (2 * p ^ k) := by
    rw [hgid]
    have hpos : 0 < p * p ^ k := mul_pos hp.pos (pow_pos hp.pos k)
    have hlt1 : p ^ (k + 1) - 1 < p * p ^ k := by
      rw [pow_succ']
      exact Nat.sub_lt hpos Nat.one_pos
    have hp_le : p ≤ (p - 1) * 2 := by omega
    calc
      p ^ (k + 1) - 1 < p * p ^ k := hlt1
      _ ≤ ((p - 1) * 2) * p ^ k := Nat.mul_le_mul_right (p ^ k) hp_le
      _ = (p - 1) * (2 * p ^ k) := by ring
  exact ⟨hgid, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- Jawne (niezakładane) kryterium elementarne Lagariasa (2002) równoważne Hipotezie Riemanna. -/
def KryteriumLagariasaRH : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (sigmaDiv n : ℝ) ≤
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

/-- Świadek niepustości przy `n = 1`: nierówność Lagariasa zachodzi tu ze ścisłą równością (`1 ≤ 1 + 0`). -/
theorem kryterium_lagariasa_swiadek_n1 :
    (sigmaDiv 1 : ℝ) ≤
      (harmonic 1 : ℝ) + Real.exp (harmonic 1 : ℝ) * Real.log (harmonic 1 : ℝ) := by
  have hs1 : sigmaDiv 1 = 1 := by decide
  have hh1 : harmonic 1 = 1 := by simp [harmonic]
  rw [hs1, hh1]
  norm_num [Real.log_one]

/-- Predykat równoważności Lagariasa łączący elementarną sumę dzielników z `Mathlib.RiemannHypothesis`. -/
def MostRownowaznosciLagariasa : Prop :=
  KryteriumLagariasaRH ↔ RiemannHypothesis

/-- **Domino 1a (Lagarias → Klasyczna RH):** przy moście Lagariasa elementarna nierówność dla `σ(n)`
daje bezpośrednio oficjalne `Mathlib.RiemannHypothesis`. -/
theorem krawedz_lagarias_do_klasycznej_rh
    (hmost : MostRownowaznosciLagariasa) (hlag : KryteriumLagariasaRH) :
    RiemannHypothesis :=
  hmost.mp hlag

/-- Jawna granica Bakera dla rekurencji liniowej dowolnego rzędu `d ≥ 3` (`u n ≠ 0` dla `n ≥ B`). -/
def GranicaBakeraRekurencji (u : ℕ → ℤ) (B : ℕ) : Prop :=
  ∀ n : ℕ, B ≤ n → u n ≠ 0

/-- Obliczalna pętla rozstrzygająca istnienie zera poniżej efektywnej granicy Bakera `B`. -/
def czyZeroPonizejGranicy (u : ℕ → ℤ) (B : ℕ) : Bool :=
  (List.range B).any (fun n => decide (u n = 0))

/-- **Domino 2 (Skolem wyższego rzędu `d ≥ 3` z granicy Bakera):**
każda efektywna granica `B` wykluczająca zera dla `n ≥ B` sprowadza problem zatrzymania/zera
rekurencji wyższego rzędu do rozstrzygalnej pętli `n < B`. -/
theorem krawedz_baker_skolem_wyzszy_rzad (u : ℕ → ℤ) (B : ℕ)
    (hbaker : GranicaBakeraRekurencji u B) :
    ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0) ∧
    (czyZeroPonizejGranicy u B = true ↔ ∃ n : ℕ, u n = 0) := by
  have hiff : (∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0 := by
    constructor
    · rintro ⟨n, hn⟩
      by_cases hlt : n < B
      · exact ⟨n, Finset.mem_range.mpr hlt, hn⟩
      · exact False.elim (hbaker n (le_of_not_gt hlt) hn)
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩
  refine ⟨hiff, ?_⟩
  rw [hiff]
  unfold czyZeroPonizejGranicy
  simp [List.any_eq_true, Finset.mem_range]

/-- **Domino 3 (Jednostajna granica Tijdemana–Catalana z `abc(11/10)`):**
dla dowolnego równania wykładniczego `x^m + c = z^n` (`m ≥ 2, n ≥ 3, Nat.Coprime (x^m) c`),
efektywna hipoteza `abc(11/10, K)` daje jawne efektywne ograniczenie `z^(5n) < K^60 * c^66`
oraz `x^(5m) < K^60 * c^66`. -/
theorem krawedz_abc_tijdeman_catalan {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 11 10 K)
    (x c z m n : ℕ) (hx : 1 ≤ x) (hc : 1 ≤ c) (hz : 2 ≤ z) (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime (x ^ m) c) (heq : x ^ m + c = z ^ n) :
    (z ^ n) ^ 5 < K ^ 60 * c ^ 66 ∧ (x ^ m) ^ 5 < K ^ 60 * c ^ 66 := by
  have hxm_pos : 0 < x ^ m := pow_pos hx m
  have hz_pos : 0 < z := lt_trans (by norm_num) hz
  have hzn_pos : 0 < z ^ n := pow_pos hz_pos n
  have habc_app := habc (x ^ m) c (z ^ n) hxm_pos hc heq hcop
  have hrad : GrafPokrycWynikan.radykal (x ^ m * c * z ^ n) ≤ x * c * z :=
    GrafPokrycWynikan.radykal_potega_srodek_le (Nat.pos_iff_ne_zero.mp hx)
      (Nat.pos_iff_ne_zero.mp hc) hz_pos.ne'
  have h10 : (z ^ n) ^ 10 < K ^ 10 * (x * c * z) ^ 11 := by
    calc
      (z ^ n) ^ 10 < K ^ 10 * GrafPokrycWynikan.radykal (x ^ m * c * z ^ n) ^ 11 := habc_app
      _ ≤ K ^ 10 * (x * c * z) ^ 11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 11)
  have h60 : ((z ^ n) ^ 10) ^ 6 < (K ^ 10 * (x * c * z) ^ 11) ^ 6 :=
    Nat.pow_lt_pow_left h10 (by norm_num)
  have hxm_lt_zn : x ^ m < z ^ n := by omega
  have hx2_le_xm : x ^ 2 ≤ x ^ m := Nat.pow_le_pow_right hx hm
  have hx66_le : x ^ 66 ≤ z ^ (33 * n) := by
    calc
      x ^ 66 = (x ^ 2) ^ 33 := by ring
      _ ≤ (x ^ m) ^ 33 := Nat.pow_le_pow_left hx2_le_xm 33
      _ ≤ (z ^ n) ^ 33 := Nat.pow_le_pow_left hxm_lt_zn.le 33
      _ = z ^ (33 * n) := by rw [← pow_mul, mul_comm n 33]
  have hz3_le_zn : z ^ 3 ≤ z ^ n := Nat.pow_le_pow_right hz_pos hn
  have hz66_le : z ^ 66 ≤ z ^ (22 * n) := by
    calc
      z ^ 66 = (z ^ 3) ^ 22 := by ring
      _ ≤ (z ^ n) ^ 22 := Nat.pow_le_pow_left hz3_le_zn 22
      _ = z ^ (22 * n) := by rw [← pow_mul, mul_comm n 22]
  have hprod_le : (K ^ 10 * (x * c * z) ^ 11) ^ 6 ≤ (K ^ 60 * c ^ 66) * z ^ (55 * n) := by
    have hmul : x ^ 66 * z ^ 66 ≤ z ^ (33 * n) * z ^ (22 * n) :=
      Nat.mul_le_mul hx66_le hz66_le
    calc
      (K ^ 10 * (x * c * z) ^ 11) ^ 6 = K ^ 60 * c ^ 66 * (x ^ 66 * z ^ 66) := by ring
      _ ≤ K ^ 60 * c ^ 66 * (z ^ (33 * n) * z ^ (22 * n)) := Nat.mul_le_mul_left _ hmul
      _ = (K ^ 60 * c ^ 66) * z ^ (55 * n) := by
        rw [← pow_add, show 33 * n + 22 * n = 55 * n by ring]
  have hsplit : ((z ^ n) ^ 10) ^ 6 = (z ^ n) ^ 5 * z ^ (55 * n) := by
    calc
      ((z ^ n) ^ 10) ^ 6 = z ^ (n * 60) := by
        rw [← pow_mul, ← pow_mul]
      _ = z ^ (n * 5 + 55 * n) := by
        congr 1
        ring
      _ = z ^ (n * 5) * z ^ (55 * n) := pow_add z (n * 5) (55 * n)
      _ = (z ^ n) ^ 5 * z ^ (55 * n) := by rw [← pow_mul]
  have hbound_full : (z ^ n) ^ 5 * z ^ (55 * n) < (K ^ 60 * c ^ 66) * z ^ (55 * n) := by
    rw [← hsplit]
    exact lt_of_lt_of_le h60 hprod_le
  have hz_bound : (z ^ n) ^ 5 < K ^ 60 * c ^ 66 :=
    Nat.lt_of_mul_lt_mul_right hbound_full
  have hx_bound : (x ^ m) ^ 5 < K ^ 60 * c ^ 66 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hxm_lt_zn.le 5) hz_bound
  exact ⟨hz_bound, hx_bound⟩



/-- **Bezwarunkowy Skolem dowolnego rzędu `d ≥ 3` (dominujący pierwiastek charakterystyczny):**
zamiast hipotezy Bakera, jawny próg wykładniczy `(∑ ‖cⱼ‖) · S^B < ‖c₁‖ · ‖r₁‖^B` przy
dominacji `‖rⱼ‖ ≤ S ≤ ‖r₁‖` (a także ścisłej dominacji `S < ‖r₁‖`, dla której `B` istnieje zawsze)
wymusza bezwarunkowo `u(n) ≠ 0` dla każdego `n ≥ B` oraz rozstrzygalną pętlę `n < B`. -/
theorem skolem_dominujacy_pierwiastek_dowolny_rzad_bezwarunkowy :
    (∀ (k : ℕ) (u : ℕ → ℤ) (c₁ r₁ : ℂ) (c_sub r_sub : Fin k → ℂ) (S : ℝ) (B : ℕ),
      (∀ n : ℕ, (u n : ℂ) = c₁ * r₁ ^ n + ∑ j : Fin k, c_sub j * (r_sub j) ^ n) →
      0 ≤ S →
      S ≤ ‖r₁‖ →
      (∀ j : Fin k, ‖r_sub j‖ ≤ S) →
      0 < ‖r₁‖ →
      (∑ j : Fin k, ‖c_sub j‖) * S ^ B < ‖c₁‖ * ‖r₁‖ ^ B →
      GranicaBakeraRekurencji u B ∧
      ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0) ∧
      (czyZeroPonizejGranicy u B = true ↔ ∃ n : ℕ, u n = 0)) ∧
    (∀ (C_sub c_min S R : ℝ),
      0 ≤ C_sub → 0 < c_min → 0 ≤ S → S < R →
      ∃ B : ℕ, C_sub * S ^ B < c_min * R ^ B) := by
  refine ⟨?_, ?_⟩
  · intro k u c₁ r₁ c_sub r_sub S B hexp hS_nn hS_le hr_le hr1_pos hcut
    have hb : GranicaBakeraRekurencji u B := by
      intro n hn hun0
      have hsplit : n = B + (n - B) := (Nat.add_sub_of_le hn).symm
      have hr1_pow_pos : 0 < ‖r₁‖ ^ (n - B) := pow_pos hr1_pos (n - B)
      have hC_nn : 0 ≤ ∑ j : Fin k, ‖c_sub j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hCB_nn : 0 ≤ (∑ j : Fin k, ‖c_sub j‖) * S ^ B := mul_nonneg hC_nn (pow_nonneg hS_nn B)
      have hpow_le : S ^ (n - B) ≤ ‖r₁‖ ^ (n - B) := pow_le_pow_left₀ hS_nn hS_le (n - B)
      have hsub_bound : ‖∑ j : Fin k, c_sub j * (r_sub j) ^ n‖ ≤ (∑ j : Fin k, ‖c_sub j‖) * S ^ n := by
        calc
          ‖∑ j : Fin k, c_sub j * (r_sub j) ^ n‖
              ≤ ∑ j : Fin k, ‖c_sub j * (r_sub j) ^ n‖ := norm_sum_le _ _
          _ = ∑ j : Fin k, ‖c_sub j‖ * ‖r_sub j‖ ^ n := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [norm_mul, norm_pow]
          _ ≤ ∑ j : Fin k, ‖c_sub j‖ * S ^ n := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr_le j) n) (norm_nonneg _)
          _ = (∑ j : Fin k, ‖c_sub j‖) * S ^ n := (Finset.sum_mul _ _ _).symm
      have hstrict : (∑ j : Fin k, ‖c_sub j‖) * S ^ n < ‖c₁ * r₁ ^ n‖ := by
        calc
          (∑ j : Fin k, ‖c_sub j‖) * S ^ n
              = (∑ j : Fin k, ‖c_sub j‖) * (S ^ B * S ^ (n - B)) := by
                  conv_lhs => rw [hsplit, pow_add]
          _ = ((∑ j : Fin k, ‖c_sub j‖) * S ^ B) * S ^ (n - B) := by ring
          _ ≤ ((∑ j : Fin k, ‖c_sub j‖) * S ^ B) * ‖r₁‖ ^ (n - B) :=
              mul_le_mul_of_nonneg_left hpow_le hCB_nn
          _ < (‖c₁‖ * ‖r₁‖ ^ B) * ‖r₁‖ ^ (n - B) := mul_lt_mul_of_pos_right hcut hr1_pow_pos
          _ = ‖c₁‖ * (‖r₁‖ ^ B * ‖r₁‖ ^ (n - B)) := by ring
          _ = ‖c₁‖ * ‖r₁‖ ^ n := by
              congr 1; conv_rhs => rw [hsplit, pow_add]
          _ = ‖c₁ * r₁ ^ n‖ := by rw [norm_mul, norm_pow]
      have hzero : ‖(u n : ℂ)‖ = 0 := by rw [hun0]; simp
      have htri : ‖c₁ * r₁ ^ n‖ - ‖∑ j : Fin k, c_sub j * (r_sub j) ^ n‖ ≤ ‖(u n : ℂ)‖ := by
        rw [hexp n]
        have := norm_sub_norm_le (c₁ * r₁ ^ n) (-(∑ j : Fin k, c_sub j * (r_sub j) ^ n))
        simpa [sub_neg_eq_add, norm_neg] using this
      linarith
    exact ⟨hb, krawedz_baker_skolem_wyzszy_rzad u B hb⟩
  · intro C_sub c_min S R hC_nn hc_pos hS_nn hSR
    have hR_pos : 0 < R := lt_of_le_of_lt hS_nn hSR
    have hdiv_nn : 0 ≤ S / R := div_nonneg hS_nn hR_pos.le
    have hdiv_lt : S / R < 1 := (div_lt_one hR_pos).mpr hSR
    have hC1_pos : 0 < C_sub + 1 := by linarith
    have heps_pos : 0 < c_min / (C_sub + 1) := div_pos hc_pos hC1_pos
    obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one heps_pos hdiv_lt
    refine ⟨B, ?_⟩
    rw [div_pow] at hB
    have hR_pow_pos : 0 < R ^ B := pow_pos hR_pos B
    have hC1_lt : (C_sub + 1) * S ^ B < c_min * R ^ B := by
      have h1 : S ^ B / R ^ B * (C_sub + 1) < c_min := by
        have := mul_lt_mul_of_pos_right hB hC1_pos
        rwa [div_mul_cancel₀ _ hC1_pos.ne'] at this
      have h2 := mul_lt_mul_of_pos_right h1 hR_pow_pos
      have h3 : S ^ B / R ^ B * (C_sub + 1) * R ^ B = (C_sub + 1) * S ^ B := by
        field_simp [hR_pow_pos.ne']
      linarith
    have hS_pow_nn : 0 ≤ S ^ B := pow_nonneg hS_nn B
    nlinarith

private lemma harmonic_real_eq {n a b : ℕ} (hq : harmonic n = (a : ℚ) / (b : ℚ)) :
    (harmonic n : ℝ) = (a : ℝ) / (b : ℝ) := by
  rw [hq]; push_cast; rfl

private lemma harmonic_cast_mono : ∀ {a b : ℕ}, a ≤ b → (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  intro a b hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : (harmonic (a + k) : ℝ) ≤ (harmonic (a + (k + 1)) : ℝ) := by
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      have hq : (harmonic (a + k) : ℚ) ≤ (harmonic ((a + k) + 1) : ℚ) := by
        rw [harmonic_succ]
        have hpos : (0 : ℚ) ≤ ((↑(a + k + 1) : ℚ)⁻¹) := by positivity
        exact le_add_of_nonneg_right hpos
      exact Rat.cast_le.mpr hq
    exact le_trans (ih (Nat.le_add_right a k)) hstep

private lemma exp_upper_via_half {q r : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hbound :
      (∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) +
        (q / 2) ^ 8 * (9 / (40320 * 8))) ^ 2 ≤ r) :
    Real.exp q ≤ r := by
  have hx0 : 0 ≤ q / 2 := by linarith
  have hx1 : q / 2 ≤ 1 := by linarith
  have hxb : |q / 2| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have heb := Real.exp_bound hxb (by norm_num : 0 < 8)
  have hebd : Real.exp (q / 2) - ∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) ≤
      (q / 2) ^ 8 * (9 / (40320 * 8)) := by
    have h1 := le_trans (le_abs_self _) heb
    rw [abs_of_nonneg hx0] at h1
    norm_num [Nat.factorial] at h1 ⊢
    exact h1
  have hle_half :
      Real.exp (q / 2) ≤
        ∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) + (q / 2) ^ 8 * (9 / (40320 * 8)) := by
    linarith
  have hsq : Real.exp q = (Real.exp (q / 2)) ^ 2 := by
    calc
      Real.exp q = Real.exp (q / 2 + q / 2) := by congr 1; ring
      _ = Real.exp (q / 2) * Real.exp (q / 2) := Real.exp_add _ _
      _ = (Real.exp (q / 2)) ^ 2 := (pow_two _).symm
  rw [hsq]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hle_half 2) hbound

private lemma exp_lower_via_half {u r : ℝ} (hu0 : 0 ≤ u)
    (hbound : r ≤ (∑ m ∈ Finset.range 9, (u / 2) ^ m / (m.factorial : ℝ)) ^ 2) :
    r ≤ Real.exp u := by
  have hx0 : 0 ≤ u / 2 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hx0 9
  have hS_nn : 0 ≤ ∑ m ∈ Finset.range 9, (u / 2) ^ m / (m.factorial : ℝ) :=
    Finset.sum_nonneg (fun _ _ => div_nonneg (pow_nonneg hx0 _) (by positivity))
  have hsq : Real.exp u = (Real.exp (u / 2)) ^ 2 := by
    calc
      Real.exp u = Real.exp (u / 2 + u / 2) := by congr 1; ring
      _ = Real.exp (u / 2) * Real.exp (u / 2) := Real.exp_add _ _
      _ = (Real.exp (u / 2)) ^ 2 := (pow_two _).symm
  rw [hsq]
  exact le_trans hbound (pow_le_pow_left₀ hS_nn hsum 2)

private lemma lagarias_eval_le {N : ℕ} {target q r_lo H_lo : ℝ}
    (hH_le : H_lo ≤ (harmonic N : ℝ)) (hH_pos : 0 < H_lo)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hexp_q :
      (∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) +
        (q / 2) ^ 8 * (9 / (40320 * 8))) ^ 2 ≤ H_lo)
    (hexp_H : r_lo ≤ (∑ m ∈ Finset.range 9, (H_lo / 2) ^ m / (m.factorial : ℝ)) ^ 2)
    (hfin : target ≤ H_lo + r_lo * q) :
    target ≤ (harmonic N : ℝ) + Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
  have hHN_pos : 0 < (harmonic N : ℝ) := lt_of_lt_of_le hH_pos hH_le
  have hlog_ge : q ≤ Real.log (harmonic N : ℝ) := by
    rw [Real.le_log_iff_exp_le hHN_pos]
    exact le_trans (exp_upper_via_half hq0 hq2 hexp_q) hH_le
  have hexp_ge : r_lo ≤ Real.exp (harmonic N : ℝ) :=
    le_trans (exp_lower_via_half hH_pos.le hexp_H) (Real.exp_le_exp.mpr hH_le)
  have hprod : r_lo * q ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
    calc
      r_lo * q ≤ Real.exp (harmonic N : ℝ) * q := mul_le_mul_of_nonneg_right hexp_ge hq0
      _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (Real.exp_pos _).le
  linarith

private lemma harmonic_ge_log_plus_half (N : ℕ) (hN : 9 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) + 1 / 2 ≤ (harmonic N : ℝ) ∧
    (211 / 128 : ℝ) * ((N : ℝ) + 1) ≤ Real.exp (harmonic N : ℝ) := by
  have htele : ∀ d : ℕ,
      Real.log ((8 + d + 1 : ℕ) : ℝ) - Real.log (9 : ℝ) ≤
        (harmonic (8 + d) : ℝ) - (harmonic 8 : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc_eq : (harmonic (8 + (d + 1)) : ℝ) =
          (harmonic (8 + d) : ℝ) + 1 / ((8 + d + 1 : ℕ) : ℝ) := by
        rw [show 8 + (d + 1) = (8 + d) + 1 by omega, harmonic_succ]
        push_cast
        rw [one_div]
      have hstep : Real.log ((8 + (d + 1) + 1 : ℕ) : ℝ) - Real.log ((8 + d + 1 : ℕ) : ℝ) ≤
          1 / ((8 + d + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((8 + d + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((8 + (d + 1) + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have hdiff : ((8 + (d + 1) + 1 : ℕ) : ℝ) / ((8 + d + 1 : ℕ) : ℝ) - 1 =
            1 / ((8 + d + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hpos1.ne']
          ring
        linarith
      rw [hsucc_eq]
      linarith
  have hlog9 : Real.log (9 : ℝ) < 11 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hlow : (9 : ℝ) < (∑ m ∈ Finset.range 7, (11 / 10 : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp9 : (∑ m ∈ Finset.range 7, (11 / 10 : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 ≤
        Real.exp (11 / 5 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 7
      have hS_nn : 0 ≤ ∑ m ∈ Finset.range 7, (11 / 10 : ℝ) ^ m / (m.factorial : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      rw [show (11 / 5 : ℝ) = 11 / 10 + 11 / 10 by ring, Real.exp_add, ← pow_two]
      exact pow_le_pow_left₀ hS_nn hsum 2
    linarith
  have h8 : (harmonic 8 : ℝ) = 761 / 280 :=
    harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
  obtain ⟨d, rfl⟩ : ∃ d, N = 8 + d := ⟨N - 8, by omega⟩
  have ht := htele d
  have hlog_main : Real.log ((8 + d + 1 : ℕ) : ℝ) + 1 / 2 ≤ (harmonic (8 + d) : ℝ) := by
    linarith
  refine ⟨hlog_main, ?_⟩
  have hexp_half : (211 / 128 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
    have hval : (∑ m ∈ Finset.range 5, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) = 211 / 128 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hN1_pos : (0 : ℝ) < ((8 + d + 1 : ℕ) : ℝ) := by positivity
  calc
    (211 / 128 : ℝ) * (((8 + d : ℕ) : ℝ) + 1)
        = (211 / 128 : ℝ) * ((8 + d + 1 : ℕ) : ℝ) := by push_cast; ring
    _ = (211 / 128 : ℝ) * Real.exp (Real.log ((8 + d + 1 : ℕ) : ℝ)) := by
        rw [Real.exp_log hN1_pos]
    _ ≤ Real.exp (1 / 2 : ℝ) * Real.exp (Real.log ((8 + d + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
    _ = Real.exp (Real.log ((8 + d + 1 : ℕ) : ℝ) + 1 / 2) := by
        rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (harmonic (8 + d) : ℝ) := Real.exp_le_exp.mpr hlog_main

/-- **Bezwarunkowe Kryterium Lagariasa dla złożonego `n = 12` (`σ(12) = 28 > 24`) oraz dla
wszystkich nieskończenie wielu czystych wież potęg pierwszych `p^k` (`p` pierwsza, `k : ℕ`):**
jedyny potencjalny wróg elementarnej nierówności Lagariasa (`σ(n) > 2n`) występuje na wielokrotnych
zegarach CRT (jak `12 = 2²·3`), ale zarówno `n = 12` jak i każda cała rodzina `p^k` spełniają
nierówność `σ(n) ≤ H_n + exp(H_n) log(H_n)` bez żadnych założeń! -/
theorem lagarias_potega_pierwszej_i_n12_bezwarunkowe :
    ((sigmaDiv 12 : ℝ) ≤
      (harmonic 12 : ℝ) + Real.exp (harmonic 12 : ℝ) * Real.log (harmonic 12 : ℝ)) ∧
    (∀ (p k : ℕ), p.Prime →
      (sigmaDiv (p ^ k) : ℝ) ≤
        (harmonic (p ^ k) : ℝ) +
          Real.exp (harmonic (p ^ k) : ℝ) * Real.log (harmonic (p ^ k) : ℝ)) := by
  have h12 :
      (sigmaDiv 12 : ℝ) ≤
        (harmonic 12 : ℝ) + Real.exp (harmonic 12 : ℝ) * Real.log (harmonic 12 : ℝ) := by
    have hs12 : sigmaDiv 12 = 28 := by decide
    have hh12 : (harmonic 12 : ℝ) = 86021 / 27720 :=
      harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
    rw [hs12]
    exact lagarias_eval_le (N := 12) (target := 28) (q := 28 / 25) (r_lo := 2226 / 100) (H_lo := 86021 / 27720)
      (by rw [hh12]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num)
  refine ⟨h12, ?_⟩
  intro p k hp
  have hlt2n_nat : sigmaDiv (p ^ k) < 2 * (p ^ k) :=
    (sigmaDiv_potega_pierwszej_mniejsza_niz_2n p k hp).2
  have hN_pos : 0 < p ^ k := pow_pos hp.pos k
  generalize p ^ k = N at hlt2n_nat hN_pos ⊢
  have hlt2n : (sigmaDiv N : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hlt2n_nat
  by_cases h1 : N = 1
  · rw [h1]
    exact kryterium_lagariasa_swiadek_n1
  · by_cases hlt9 : N < 9
    · have h2le : 2 ≤ N := by omega
      have hle8 : N ≤ 8 := by omega
      interval_cases N
      · have hs2 : sigmaDiv 2 = 3 := by decide
        have hh2 : (harmonic 2 : ℝ) = 3 / 2 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        rw [hs2]
        exact lagarias_eval_le (N := 2) (target := 3) (q := 39 / 100) (r_lo := 448 / 100) (H_lo := 3 / 2)
          (by rw [hh2]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
      · have hs3 : sigmaDiv 3 = 4 := by decide
        have hh3 : (harmonic 3 : ℝ) = 11 / 6 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        rw [hs3]
        exact lagarias_eval_le (N := 3) (target := 4) (q := 59 / 100) (r_lo := 625 / 100) (H_lo := 11 / 6)
          (by rw [hh3]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
      · have hs4 : sigmaDiv 4 = 7 := by decide
        have hh4 : (harmonic 4 : ℝ) = 25 / 12 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        rw [hs4]
        exact lagarias_eval_le (N := 4) (target := 7) (q := 18 / 25) (r_lo := 803 / 100) (H_lo := 25 / 12)
          (by rw [hh4]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
      · have hh5 : (harmonic 5 : ℝ) = 137 / 60 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h25 := lagarias_eval_le (N := 5) (target := 10) (q := 81 / 100) (r_lo := 980 / 100)
          (H_lo := 137 / 60) (by rw [hh5]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt10 : (sigmaDiv 5 : ℝ) < 10 := by exact_mod_cast hlt2n_nat
        linarith
      · have hh6 : (harmonic 6 : ℝ) = 49 / 20 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h26 := lagarias_eval_le (N := 6) (target := 12) (q := 22 / 25) (r_lo := 1158 / 100)
          (H_lo := 49 / 20) (by rw [hh6]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt12 : (sigmaDiv 6 : ℝ) < 12 := by exact_mod_cast hlt2n_nat
        linarith
      · have hh7 : (harmonic 7 : ℝ) = 363 / 140 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h27 := lagarias_eval_le (N := 7) (target := 14) (q := 47 / 50) (r_lo := 1336 / 100)
          (H_lo := 363 / 140) (by rw [hh7]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt14 : (sigmaDiv 7 : ℝ) < 14 := by exact_mod_cast hlt2n_nat
        linarith
      · have hh8 : (harmonic 8 : ℝ) = 761 / 280 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h28 := lagarias_eval_le (N := 8) (target := 16) (q := 49 / 50) (r_lo := 1514 / 100)
          (H_lo := 761 / 280) (by rw [hh8]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt16 : (sigmaDiv 8 : ℝ) < 16 := by exact_mod_cast hlt2n_nat
        linarith
    · have hge9 : 9 ≤ N := by omega
      have hexp_N : (211 / 128 : ℝ) * ((N : ℝ) + 1) ≤ Real.exp (harmonic N : ℝ) :=
        (harmonic_ge_log_plus_half N hge9).2
      have hH9_val : (harmonic 9 : ℝ) = 7129 / 2520 :=
        harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
      have hH_ge_9 : (7129 / 2520 : ℝ) ≤ (harmonic N : ℝ) := by
        linarith [harmonic_cast_mono hge9, hH9_val]
      have hH_pos : (0 : ℝ) < (harmonic N : ℝ) := by linarith
      by_cases hlt13 : N < 13
      · have hle12 : (N : ℝ) ≤ 12 := by exact_mod_cast (by omega : N ≤ 12)
        have hlog1 : (1 : ℝ) ≤ Real.log (harmonic N : ℝ) := by
          rw [Real.le_log_iff_exp_le hH_pos]
          linarith [Real.exp_one_lt_d9, hH_ge_9]
        have hprod : (211 / 128 : ℝ) * ((N : ℝ) + 1) ≤
            Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
          have hexp_nn : 0 ≤ Real.exp (harmonic N : ℝ) := (Real.exp_pos _).le
          calc
            (211 / 128 : ℝ) * ((N : ℝ) + 1) = ((211 / 128 : ℝ) * ((N : ℝ) + 1)) * 1 := (mul_one _).symm
            _ ≤ Real.exp (harmonic N : ℝ) * 1 := mul_le_mul_of_nonneg_right hexp_N (by norm_num)
            _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
                mul_le_mul_of_nonneg_left hlog1 hexp_nn
        linarith
      · by_cases hlt17 : N < 17
        · have hge13 : 13 ≤ N := by omega
          have hle16 : (N : ℝ) ≤ 16 := by exact_mod_cast (by omega : N ≤ 16)
          have hH13_val : (harmonic 13 : ℝ) = 1145993 / 360360 :=
            harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
          have hH_ge_13 : (1145993 / 360360 : ℝ) ≤ (harmonic N : ℝ) := by
            linarith [harmonic_cast_mono hge13, hH13_val]
          have hlog11 : (11 / 10 : ℝ) ≤ Real.log (harmonic N : ℝ) := by
            rw [Real.le_log_iff_exp_le hH_pos]
            have he11 : Real.exp (11 / 10 : ℝ) ≤ 1145993 / 360360 :=
              exp_upper_via_half (by norm_num) (by norm_num)
                (by norm_num [Finset.sum_range_succ, Nat.factorial])
            linarith
          have hexp_nn : 0 ≤ Real.exp (harmonic N : ℝ) := (Real.exp_pos _).le
          have hprod : (211 / 128 : ℝ) * ((N : ℝ) + 1) * (11 / 10) ≤
              Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
            calc
              (211 / 128 : ℝ) * ((N : ℝ) + 1) * (11 / 10)
                  ≤ Real.exp (harmonic N : ℝ) * (11 / 10) :=
                      mul_le_mul_of_nonneg_right hexp_N (by norm_num)
              _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
                      mul_le_mul_of_nonneg_left hlog11 hexp_nn
          linarith
        · have hge17 : 17 ≤ N := by omega
          have hpk_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hH17_val : (harmonic 17 : ℝ) = 42142223 / 12252240 :=
            harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
          have hH_ge_17 : (42142223 / 12252240 : ℝ) ≤ (harmonic N : ℝ) := by
            linarith [harmonic_cast_mono hge17, hH17_val]
          have hlog123 : (123 / 100 : ℝ) ≤ Real.log (harmonic N : ℝ) := by
            rw [Real.le_log_iff_exp_le hH_pos]
            have he123 : Real.exp (123 / 100 : ℝ) ≤ 42142223 / 12252240 :=
              exp_upper_via_half (by norm_num) (by norm_num)
                (by norm_num [Finset.sum_range_succ, Nat.factorial])
            linarith
          have hexp_nn : 0 ≤ Real.exp (harmonic N : ℝ) := (Real.exp_pos _).le
          have hprod : (211 / 128 : ℝ) * ((N : ℝ) + 1) * (123 / 100) ≤
              Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
            calc
              (211 / 128 : ℝ) * ((N : ℝ) + 1) * (123 / 100)
                  ≤ Real.exp (harmonic N : ℝ) * (123 / 100) :=
                      mul_le_mul_of_nonneg_right hexp_N (by norm_num)
              _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
                      mul_le_mul_of_nonneg_left hlog123 hexp_nn
          nlinarith

/-- **Bezwarunkowe Twierdzenie o Liczbach Pierwszych (PNT), Nieskończoność Pierwszych
Dirichleta w Postępach Arytmetycznych oraz Dyskretność Zer Dzeta Riemanna na Zbiorach Zwartych:**
ekstrakt z jądra Mathlib uzupełniający nasze granice bez żadnych dodatkowych hipotez. -/
theorem pnt_dirichlet_i_dyskretnosc_zer_dzety_bezwarunkowe :
    Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1) ∧
    (∀ (n q a : ℕ), q ≠ 0 → Nat.Coprime a q → ∃ p > n, p.Prime ∧ p ≡ a [MOD q]) ∧
    (∀ (S : Set ℂ), IsCompact S → (S ∩ riemannZetaZeros).Finite) :=
  ⟨Chebyshev.tendsto_psi_div_atTop,
   fun n _ _ hq hcop => Nat.forall_exists_prime_gt_and_modEq n hq hcop,
   fun _ hS => hS.inter_riemannZetaZeros_finite⟩

end LekcjaModulo.MilenijneMosty
