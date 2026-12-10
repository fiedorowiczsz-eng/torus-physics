/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.GaussSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan

/-!
# Dwutorowe Laboratorium Graniczne: `abc` & `Dirichlet GRH` (`0 sorry`, `0` obcych aksjomatów)

Moduł zamyka formalne twierdzenia graniczne i przeszkody strukturalne dla dwóch
otwartych problemów z pasm P5 i P6:

## Tor A (`abc` / Mason–Stothers / LTE / Bézout-klin)
1. **Lemat Lifting The Exponent (LTE) w `ℤ` dla każdej nieparzystej liczby pierwszej `p > 2`:**
   `(p : ℤ) ^ (k + 2) ∣ ((1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1)))`
   oraz dokładna głębokość p-adyczna `p^{k+1} ∥ (1 + x p^k)^p - 1` przy `rad(p^{k+1}) = p`
   (nieograniczony zapad radykału przy wzroście wielokrotności).
2. **Zakaz unarnego podniesienia do Masona–Stothersa w `K[X]`:**
   - podniesienia jednomianowe `a·X^m, b·X^m` mają Wronskian tożsamościowo równy `0`,
   - w charakterystyce `0` wielomian `X^n - 1` jest bezkwadratowy (`IsCoprime (X^n - 1) (X^n - 1)'`),
     podczas gdy nad `ℤ` potęga `(1 + p^k)^p - 1` kumuluje wielokrotność `p^{k+1}`.
3. **Ograniczony klin Bézouta minimalnego obrotu na torusie:**
   dla każdej względnie pierwszej trójki `a + b = c` (`a, b > 0`) istnieje para sąsiadów
   Bézouta `(da, db)` z `0 ≤ da < a`, `1 ≤ db ≤ b`, `a·db - b·da = 1` oraz `a·(da+db) - c·da = 1`.

## Tor B (`Dirichlet GRH` / Pas Krytyczny / Suma Gaussa `√N` / Niestabilność Weila–Li)
1. **Bezwarunkowy pas krytyczny i symetria równania funkcyjnego dla prymitywnych `L(s, χ)`:**
   brak zer dla `Re s ≥ 1` (`LFunction`), pełne uwięzienie zer `completedLFunction χ` w pasie
   `0 < Re s < 1`, symetria `s ↔ 1 - s` wraz z `χ⁻¹` oraz dokładne normy `‖rootNumber χ‖ = 1`
   i `‖gaussSum χ stdAddChar‖ = √N`.
2. **Twierdzenie Dirichleta o równoczesnej aproksymacji diofantycznej (zasada szufladkowa `M^d`):**
   harmoniczny powrót `d` faz na torusie z błędem `< 1/M` oraz koherentny powrót fazy `cos(q·θ_i) ≥ 1/2`.
3. **Ostra niestabilność czwórki Weila–Li poza prostą krytyczną:**
   jeśli `0 < Re ρ < 1` i `Re ρ ≠ 1/2`, to sparowany wkład Weila–Li spada nieograniczenie poniżej `-B`
   dla dowolnego `B : ℝ` (dzięki powrotowi fazy `cos(nθ) ≥ 1/2`).

Zasady bezpieczeństwa: brak `sorry`, brak własnych `axiom`, brak `structure`/`class`/`inductive`
(Bezpiecznik B) oraz wszystkie jawnopomocnicze hipotezy `Prop` realnie użyte w dowodach (Bezpiecznik A).
-/

set_option autoImplicit false

namespace LekcjaModulo.LabAbcGRH

open scoped BigOperators
open Complex Finset

/-! ## Tor A: LTE, zakaz podniesienia unarnego i ograniczony klin Bézouta -/

/-- W `ℕ` radykał dodatniej potęgi liczby pierwszej `p ^ m` (`0 < m`) wynosi dokładnie `p`. -/
theorem radykal_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    GrafPokrycWynikan.radykal (p ^ m) = p := by
  unfold GrafPokrycWynikan.radykal
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]

/-- Pomocniczy krok podzielności dwumianowej: dla liczby pierwszej `p > 2` oraz `k ≥ 1`,
każdy wyraz rozwinięcia `(1 + y)^p` dla `i ≥ 2` dzieli się przez `p^(k + 2)` gdy `y = x * p^k`. -/
private lemma lte_dwumian_reszta_dvd {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k)
    (x : ℤ) :
    (p : ℤ) ^ (k + 2) ∣
      ∑ i ∈ Finset.Icc 2 p,
        ((Nat.choose p i : ℕ) : ℤ) * (x * (p : ℤ) ^ k) ^ i := by
  refine Finset.dvd_sum fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rcases hi with ⟨hi2, hip⟩
  have hmul :
      ((Nat.choose p i : ℕ) : ℤ) * (x * (p : ℤ) ^ k) ^ i =
        (((Nat.choose p i : ℕ) : ℤ) * (p : ℤ) ^ (i * k)) * x ^ i := by
    rw [mul_pow, ← pow_mul]
    ring
  rw [hmul]
  refine dvd_mul_of_dvd_left ?_ (x ^ i)
  by_cases hlt : i < p
  · have hchoose : (p : ℤ) ∣ ((Nat.choose p i : ℕ) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) hlt
    have hexp : k + 1 ≤ i * k := by nlinarith
    have hpow : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (i * k) := pow_dvd_pow (p : ℤ) hexp
    calc
      (p : ℤ) ^ (k + 2) = (p : ℤ) * (p : ℤ) ^ (k + 1) := by
        rw [pow_succ']
      _ ∣ ((Nat.choose p i : ℕ) : ℤ) * (p : ℤ) ^ (i * k) :=
        mul_dvd_mul hchoose hpow
  · have hieq : i = p := by omega
    rw [hieq]
    have hexp : k + 2 ≤ p * k := by nlinarith
    exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hexp) _

/-- **Lemat Lifting The Exponent (LTE) dla nieparzystej liczby pierwszej `p > 2`:**
dla `k ≥ 1` zachodzi dokładna kongruencja podniesienia `(1 + x·p^k)^p ≡ 1 + x·p^(k+1) (mod p^(k+2))`.
Jeżeli ponadto `p ∤ x`, to dokładnie `p^(k+1) ∣ (1 + x·p^k)^p - 1` oraz
`¬ p^(k+2) ∣ (1 + x·p^k)^p - 1`, przy czym radykał tej potęgi pozostaje równy `p`. -/
theorem lte_wieza_poteg_i_radykal {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k)
    (x : ℤ) :
    (p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1)) ∧
    (¬ ((p : ℤ) ∣ x) →
      (p : ℤ) ^ (k + 1) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1 ∧
      ¬ ((p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1) ∧
      GrafPokrycWynikan.radykal (p ^ (k + 1)) = p) := by
  have hexpand :
      (1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1)) =
        ∑ i ∈ Finset.Icc 2 p, ((Nat.choose p i : ℕ) : ℤ) * (x * (p : ℤ) ^ k) ^ i := by
    have hbin :
        (1 + x * (p : ℤ) ^ k) ^ p =
          ∑ i ∈ Finset.range (p + 1),
            ((Nat.choose p i : ℕ) : ℤ) * (x * (p : ℤ) ^ k) ^ i := by
      calc
        (1 + x * (p : ℤ) ^ k) ^ p
          = (x * (p : ℤ) ^ k + 1) ^ p := by rw [add_comm]
        _ = ∑ i ∈ Finset.range (p + 1),
              (x * (p : ℤ) ^ k) ^ i * 1 ^ (p - i) * ((Nat.choose p i : ℕ) : ℤ) :=
            add_pow (x * (p : ℤ) ^ k) 1 p
        _ = ∑ i ∈ Finset.range (p + 1),
              ((Nat.choose p i : ℕ) : ℤ) * (x * (p : ℤ) ^ k) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [one_pow, mul_one]
            ring
    have hrange :
        Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hbin, hrange]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.choose_one_right, pow_one]
    have hlin : (p : ℤ) * (x * (p : ℤ) ^ k) = x * (p : ℤ) ^ (k + 1) := by
      rw [pow_succ']
      ring
    rw [hlin]
    ring
  have hdvd_step :
      (p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1)) := by
    rw [hexpand]
    exact lte_dwumian_reszta_dvd hp hp2 hk x
  refine ⟨hdvd_step, ?_⟩
  intro hndvd
  have hdiff :
      (1 + x * (p : ℤ) ^ k) ^ p - 1 =
        ((1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1))) + x * (p : ℤ) ^ (k + 1) := by
    ring
  have hdvd_k1 : (p : ℤ) ^ (k + 1) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1 := by
    rw [hdiff]
    have hpow_step : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (k + 2) := pow_dvd_pow (p : ℤ) (by omega)
    exact dvd_add (hpow_step.trans hdvd_step) (dvd_mul_left _ _)
  have hnot_k2 : ¬ ((p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1) := by
    intro hfull
    have hterm : (p : ℤ) ^ (k + 2) ∣ x * (p : ℤ) ^ (k + 1) := by
      have heq :
          x * (p : ℤ) ^ (k + 1) =
            ((1 + x * (p : ℤ) ^ k) ^ p - 1) -
              ((1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1))) := by ring
      rw [heq]
      exact dvd_sub hfull hdvd_step
    rcases hterm with ⟨q, hq⟩
    have hpow_ne : (p : ℤ) ^ (k + 1) ≠ 0 := by
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hfact : x * (p : ℤ) ^ (k + 1) = ((p : ℤ) * q) * (p : ℤ) ^ (k + 1) := by
      calc
        x * (p : ℤ) ^ (k + 1) = (p : ℤ) ^ (k + 2) * q := hq
        _ = ((p : ℤ) * q) * (p : ℤ) ^ (k + 1) := by rw [pow_succ']; ring
    have hxq : x = (p : ℤ) * q := mul_right_cancel₀ hpow_ne hfact
    exact hndvd ⟨q, hxq⟩
  exact ⟨hdvd_k1, hnot_k2, radykal_prime_pow hp (by omega)⟩

/-- **Zakaz unarnego podniesienia do twierdzenia Masona–Stothersa:**
1. Każde podniesienie jednorodnomianowe `(C a · X^m, C b · X^m)` nad dowolnym ciałem `K`
   zeruje Wronskian Masona–Stothersa tożsamościowo (`W = 0`).
2. Nad dowolnym ciałem o charakterystyce `0`, wielomian `X^n - 1` (`1 ≤ n`) jest zawsze
   względnie pierwszy ze swoją pochodną (zero wielokrotności / zero zapadu radykału),
   w ostrym kontraście do wieży LTE w `ℤ` (część 1) i trójki Reyssata. -/
theorem zakaz_unarnego_podniesienia_masona_stothersa :
    (∀ (K : Type) [Field K] (a b : K) (m : ℕ),
      let A : Polynomial K := Polynomial.C a * Polynomial.X ^ m
      let B : Polynomial K := Polynomial.C b * Polynomial.X ^ m
      A * Polynomial.derivative B - Polynomial.derivative A * B = 0) ∧
    (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n →
      IsCoprime (Polynomial.X ^ n - 1 : Polynomial K)
        (Polynomial.derivative (Polynomial.X ^ n - 1))) := by
  constructor
  · intro K _ a b m
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    ring
  · intro K _ _ n hn
    have hder :
        Polynomial.derivative (Polynomial.X ^ n - 1 : Polynomial K) =
          Polynomial.C (n : K) * Polynomial.X ^ (n - 1) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨-1, Polynomial.C (n : K)⁻¹ * Polynomial.X, ?_⟩
    rw [hder]
    have hxpow : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X ^ n : Polynomial K) := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    calc
      (-1 : Polynomial K) * (Polynomial.X ^ n - 1) +
          (Polynomial.C (n : K)⁻¹ * Polynomial.X) *
            (Polynomial.C (n : K) * Polynomial.X ^ (n - 1))
        = -Polynomial.X ^ n + 1 +
            (Polynomial.C ((n : K)⁻¹ * (n : K))) *
              (Polynomial.X * Polynomial.X ^ (n - 1)) := by
            rw [map_mul]; ring
      _ = -Polynomial.X ^ n + 1 + 1 * Polynomial.X ^ n := by
            rw [inv_mul_cancel₀ hn_ne, map_one, hxpow]
      _ = 1 := by ring

/-- **Ograniczony minimalny klin Bézouta (indeks obrotu `±1` dla trójki `abc`):**
dla każdej względnie pierwszej trójki `a + b = c` (`a, b > 0`):
1. Istnieją ograniczeni sąsiedzi Bézouta `(da, db : ℤ)` spełniający `0 ≤ da < a`, `1 ≤ db ≤ b`,
   minimalny klin jednostkowy `a · db - b · da = 1` oraz zachowanie klina pod operacją `c = a + b`:
   `a · (da + db) - c · da = 1`.
2. Każdy niezerowy klin kratowy `(x, y)` ma pole co najmniej `1` (kwantyzacja powierzchni). -/
theorem bezout_minimalny_klin_indeks_obrotu (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) :
    (∃ da db : ℤ,
      0 ≤ da ∧ da < (a : ℤ) ∧
      1 ≤ db ∧ db ≤ (b : ℤ) ∧
      (a : ℤ) * db - (b : ℤ) * da = 1 ∧
      (a : ℤ) * (da + db) - (c : ℤ) * da = 1) ∧
    (∀ x y : ℤ, (a : ℤ) * y - (b : ℤ) * x ≠ 0 → 1 ≤ |(a : ℤ) * y - (b : ℤ) * x|) := by
  constructor
  · have hgcd : ((Nat.gcd a b : ℕ) : ℤ) = 1 := by
      exact_mod_cast hcop.gcd_eq_one
    have hbez : (1 : ℤ) = (a : ℤ) * Int.gcdA a b + (b : ℤ) * Int.gcdB a b := by
      simpa [hgcd] using Int.gcd_eq_gcd_ab a b
    let da0 : ℤ := -Int.gcdB a b
    let db0 : ℤ := Int.gcdA a b
    have hwedge0 : (a : ℤ) * db0 - (b : ℤ) * da0 = 1 := by
      dsimp [da0, db0]
      linarith [hbez]
    have haZ : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
    have hbZ : (1 : ℤ) ≤ (b : ℤ) := Int.natCast_pos.mpr hb
    let q : ℤ := da0 / (a : ℤ)
    let da : ℤ := da0 % (a : ℤ)
    let db : ℤ := db0 - (b : ℤ) * q
    have hdecomp : (a : ℤ) * q + da = da0 := Int.mul_ediv_add_emod da0 (a : ℤ)
    have hda_nonneg : 0 ≤ da := Int.emod_nonneg da0 haZ.ne'
    have hda_lt : da < (a : ℤ) := Int.emod_lt_of_pos da0 haZ
    have hwedge : (a : ℤ) * db - (b : ℤ) * da = 1 := by
      calc
        (a : ℤ) * db - (b : ℤ) * da
          = (a : ℤ) * (db0 - (b : ℤ) * q) - (b : ℤ) * (da0 - (a : ℤ) * q) := by
              rw [← hdecomp]; ring
        _ = (a : ℤ) * db0 - (b : ℤ) * da0 := by ring
        _ = 1 := hwedge0
    have ha_db : (a : ℤ) * db = 1 + (b : ℤ) * da := by linarith [hwedge]
    have hdb_pos : 0 < (a : ℤ) * db := by nlinarith
    have hdb_pos' : 0 < db := pos_of_mul_pos_right hdb_pos haZ.le
    have hdb_ge1 : 1 ≤ db := by omega
    have hmul_ub : (a : ℤ) * db ≤ (a : ℤ) * (b : ℤ) := by nlinarith
    have hdb_le_b : db ≤ (b : ℤ) := le_of_mul_le_mul_left hmul_ub haZ
    have hwedge_c : (a : ℤ) * (da + db) - (c : ℤ) * da = 1 := by
      have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
      rw [hcZ]
      linarith [hwedge]
    exact ⟨da, db, hda_nonneg, hda_lt, hdb_ge1, hdb_le_b, hwedge, hwedge_c⟩
  · intro x y hne
    rcases lt_trichotomy ((a : ℤ) * y - (b : ℤ) * x) 0 with hlt | heq | hgt
    · rw [abs_of_neg hlt]; omega
    · exact False.elim (hne heq)
    · rw [abs_of_pos hgt]; omega

/-- Zbiorcze twierdzenie Toru A (`abc` — LTE + zakaz Masona–Stothersa + filtr Reyssata + klin Bézouta). -/
theorem abc_bariera_unarna_zestaw :
    (∀ (p k : ℕ), p.Prime → 2 < p → 1 ≤ k → ∀ x : ℤ,
      (p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1)) ∧
      (¬ ((p : ℤ) ∣ x) →
        (p : ℤ) ^ (k + 1) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1 ∧
        ¬ ((p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1) ∧
        GrafPokrycWynikan.radykal (p ^ (k + 1)) = p)) ∧
    ((∀ (K : Type) [Field K] (a b : K) (m : ℕ),
      let A : Polynomial K := Polynomial.C a * Polynomial.X ^ m
      let B : Polynomial K := Polynomial.C b * Polynomial.X ^ m
      A * Polynomial.derivative B - Polynomial.derivative A * B = 0) ∧
    (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n →
      IsCoprime (Polynomial.X ^ n - 1 : Polynomial K)
        (Polynomial.derivative (Polynomial.X ^ n - 1)))) ∧
    (∀ (a b c : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ∃ da db : ℤ,
        0 ≤ da ∧ da < (a : ℤ) ∧
        1 ≤ db ∧ db ≤ (b : ℤ) ∧
        (a : ℤ) * db - (b : ℤ) * da = 1 ∧
        (a : ℤ) * (da + db) - (c : ℤ) * da = 1) := by
  refine ⟨fun p k hp hp2 hk x => lte_wieza_poteg_i_radykal hp hp2 hk x,
    zakaz_unarnego_podniesienia_masona_stothersa,
    fun a b c ha hb habc hcop => (bezout_minimalny_klin_indeks_obrotu a b c ha hb habc hcop).1⟩

/-! ## Tor B: Pas krytyczny Dirichleta, suma Gaussa `√N`, szufladka i niestabilność Weila–Li -/

/-- **Pas krytyczny i suma Gaussa dla prymitywnych charakterów Dirichleta `L(s, χ)`:**
1. Na prawej półpłaszczyźnie `Re s ≥ 1` funkcja `L(s, χ)` nie zeruje się (poza biegunem `χ = 1, s = 1`).
2. Wszystkie zera uzupełnionej funkcji `completedLFunction χ s` (dla `χ ≠ 1` — wszystkie; dla `χ = 1`
   przy `s ≠ 0, s ≠ 1`) są ściśle uwięzione w pasie krytycznym `0 < Re s < 1`.
3. Równanie funkcyjne ustala ścisłą symetrię zer: `Λ(s, χ) = 0 ↔ Λ(1 - s, χ⁻¹) = 0`.
4. Liczba główna leży dokładnie na okręgu jednostkowym `‖rootNumber χ‖ = 1`, zaś norma sumy Gaussa
   wynosi dokładnie `‖gaussSum χ stdAddChar‖ = √N`. -/
theorem dirichlet_pas_krytyczny_i_suma_gaussa {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    (∀ s : ℂ, 1 ≤ s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ s : ℂ, (χ ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
      DirichletCharacter.completedLFunction χ s = 0 → 0 < s.re ∧ s.re < 1) ∧
    (∀ s : ℂ,
      DirichletCharacter.completedLFunction χ s = 0 ↔
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0) ∧
    ‖DirichletCharacter.rootNumber χ‖ = 1 ∧
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hroot0 : DirichletCharacter.rootNumber χ ≠ 0 :=
    DirichletCharacter.rootNumber_ne_zero hχ
  have hsymm :
      ∀ s : ℂ,
        DirichletCharacter.completedLFunction χ s = 0 ↔
          DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 := by
    intro s
    have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hχ (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [hfe]
    have hpow0 : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
    have hpref0 : (N : ℂ) ^ ((1 - s) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
      mul_ne_zero hpow0 hroot0
    constructor
    · intro hprod
      rcases mul_eq_zero.mp hprod with hpre | hres
      · exact False.elim (hpref0 hpre)
      · exact hres
    · intro hres
      rw [hres, mul_zero]
  refine ⟨fun s hs hχs => χ.LFunction_ne_zero_of_one_le_re hχs hs, ?_, hsymm,
    DirichletCharacter.norm_rootNumber hχ,
    DirichletCharacter.norm_gaussSum_stdAddChar hχ⟩
  intro s hvalid hzero
  have hlt1 : s.re < 1 := by
    by_contra hge
    have hs1 : 1 ≤ s.re := not_lt.mp hge
    have hχs1 : χ ≠ 1 ∨ s ≠ 1 := by
      rcases hvalid with hne | ⟨_, hne1⟩
      · exact Or.inl hne
      · exact Or.inr hne1
    exact χ.completedLFunction_ne_zero_of_one_le_re hχs1 hs1 hzero
  have hgt0 : 0 < s.re := by
    by_contra hle
    have hs0 : s.re ≤ 0 := not_lt.mp hle
    have hs1_re : 1 ≤ (1 - s).re := by
      simp only [sub_re, one_re]
      linarith
    have hχs1_inv : χ⁻¹ ≠ 1 ∨ (1 - s) ≠ 1 := by
      rcases hvalid with hne | ⟨hne0, _⟩
      · exact Or.inl (fun hinv => hne (inv_eq_one.mp hinv))
      · exact Or.inr (fun heq1 => hne0 (by
          have : s = 0 := by
            have := congrArg (fun z : ℂ => 1 - z) heq1
            simpa using this
          exact this))
    have hzero_inv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 :=
      (hsymm s).mp hzero
    exact χ⁻¹.completedLFunction_ne_zero_of_one_le_re hχs1_inv hs1_re hzero_inv
  exact ⟨hgt0, hlt1⟩

/-- **Twierdzenie Dirichleta o równoczesnej aproksymacji diofantycznej (zasada szufladkowa `M^d`):**
dla każdego wymiaru `d`, rozdzielczości `1 ≤ M` i wektora częstości `α : Fin d → ℝ`
istnieje wspólny mnożnik całkowity `1 ≤ q ≤ M ^ d`, przybliżający wszystkie składowe
modulo `1` z błędem ostro mniejszym niż `1 / M`. -/
theorem dirichlet_jednoczesne_przyblizenie (d M : ℕ) (hM : 1 ≤ M) (α : Fin d → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ^ d ∧
      ∀ i : Fin d, ∃ n : ℤ, |(q : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ) := by
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  let box : Fin (M ^ d + 1) → (Fin d → Fin M) := fun k i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((k.val : ℝ) * α i)), by
      have h0 : 0 ≤ (M : ℝ) * Int.fract ((k.val : ℝ) * α i) :=
        mul_nonneg hM_pos.le (Int.fract_nonneg _)
      have hlt : (M : ℝ) * Int.fract ((k.val : ℝ) * α i) < (M : ℝ) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos
      exact (Nat.floor_lt h0).mpr hlt⟩
  have hcard : Fintype.card (Fin d → Fin M) < Fintype.card (Fin (M ^ d + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hdiff_coord : ∀ a b : Fin (M ^ d + 1), box a = box b → a.val < b.val →
      1 ≤ b.val - a.val ∧ b.val - a.val ≤ M ^ d ∧
      ∀ i : Fin d, ∃ n : ℤ, |((b.val - a.val : ℕ) : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ) := by
    intro a b hab halt
    refine ⟨by omega, by omega, fun i => ?_⟩
    let ca : ℕ := Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * α i))
    let cb : ℕ := Nat.floor ((M : ℝ) * Int.fract ((b.val : ℝ) * α i))
    have hcab : ca = cb := by
      have hi := congrFun hab i
      exact congrArg Fin.val hi
    have ha_lo : (ca : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * α i) :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    have ha_hi : (M : ℝ) * Int.fract ((a.val : ℝ) * α i) < (ca : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (cb : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * α i) :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    have hb_hi : (M : ℝ) * Int.fract ((b.val : ℝ) * α i) < (cb : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [← hcab] at hb_lo hb_hi
    have habs_M :
        |(M : ℝ) * Int.fract ((b.val : ℝ) * α i) - (M : ℝ) * Int.fract ((a.val : ℝ) * α i)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_fr :
        |Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i)| < 1 / (M : ℝ) := by
      have heq_f :
          |(M : ℝ) * (Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i))| < 1 := by
        simpa only [mul_sub] using habs_M
      rw [abs_mul, abs_of_pos hM_pos] at heq_f
      exact (lt_div_iff₀' hM_pos).mpr heq_f
    refine ⟨⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋, ?_⟩
    have hcast_q : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
      exact Nat.cast_sub halt.le
    have hident :
        ((b.val - a.val : ℕ) : ℝ) * α i -
          ((⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋ : ℤ) : ℝ) =
        Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i) := by
      rw [hcast_q]
      simp only [Int.fract, Int.cast_sub]
      ring
    rw [hident]
    exact habs_fr
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨k2.val - k1.val, hdiff_coord k1 k2 heq hlt⟩
  · exact ⟨k1.val - k2.val, hdiff_coord k2 k1 heq.symm hgt⟩

/-- **Szufladkowy powrót `d` faz na torusie (`cos(q·θᵢ) ≥ ½`):**
dla dowolnych `d` częstości `θ : Fin d → ℝ` istnieje czas `1 ≤ q ≤ 6^d`, w którym wszystkie
fazy równocześnie wracają do łuku `[-π/3, π/3]`, dając `½ ≤ cos(q · θᵢ)`. -/
theorem szufladkowy_powrot_fazy_cos_polowa (d : ℕ) (θ : Fin d → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 6 ^ d ∧ ∀ i : Fin d, 1 / 2 ≤ Real.cos ((q : ℝ) * θ i) := by
  obtain ⟨q, hq1, hqd, happrox⟩ :=
    dirichlet_jednoczesne_przyblizenie d 6 (by norm_num) (fun i => θ i / (2 * Real.pi))
  refine ⟨q, hq1, hqd, fun i => ?_⟩
  obtain ⟨n, hn⟩ := happrox i
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : |(q : ℝ) * θ i - (n : ℝ) * (2 * Real.pi)| < Real.pi / 3 := by
    have hmul :
        |((q : ℝ) * (θ i / (2 * Real.pi)) - (n : ℝ)) * (2 * Real.pi)| <
          (1 / 6 : ℝ) * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos h2pi_pos]
      exact mul_lt_mul_of_pos_right hn h2pi_pos
    have hid :
        ((q : ℝ) * (θ i / (2 * Real.pi)) - (n : ℝ)) * (2 * Real.pi) =
          (q : ℝ) * θ i - (n : ℝ) * (2 * Real.pi) := by
      field_simp [h2pi_pos.ne']
    rw [hid] at hmul
    linarith [hmul]
  let δ : ℝ := (q : ℝ) * θ i - (n : ℝ) * (2 * Real.pi)
  have hcos_eq : Real.cos ((q : ℝ) * θ i) = Real.cos |δ| := by
    rw [← Real.cos_sub_int_mul_two_pi ((q : ℝ) * θ i) n]
    change Real.cos δ = Real.cos |δ|
    exact (Real.cos_abs δ).symm
  have hmono : Real.cos (Real.pi / 3) ≤ Real.cos |δ| := by
    refine Real.antitoneOn_cos ?_ ?_ (le_of_lt hdiff)
    · exact ⟨abs_nonneg δ, by linarith [Real.pi_pos, hdiff]⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_three] at hmono
  linarith [hcos_eq, hmono]

/-- Sparowany wkład Weila–Li z pary sprzężonej równaniem funkcyjnym `{ρ, 1 - ρ}`. -/
noncomputable def wkladCzworakiLi (ρ : ℂ) (n : ℕ) : ℝ :=
  ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re

/-- Pomocnicze rozwiniecie części rzeczywistej `n`-tej potęgi niezerowej liczby zespolonej
współczynnikowo przez `‖z‖^n * cos(n · arg z)`. -/
private lemma complex_pow_re_eq_norm_mul_cos (z : ℂ) (n : ℕ) :
    (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
  have hpol : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hpow :
      z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpol]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [hpow, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Pomocnicza ucieczka wyrazu `z₁^n` przy `1 < ‖z₁‖` wobec ograniczonego `‖z₂‖ < 1`:
powoduje dowolnie duży spadek poniżej `-B` za pomocą `szufladkowy_powrot_fazy_cos_polowa`. -/
private lemma weil_li_ucieczka_jednostronna {z₁ z₂ : ℂ}
    (hz1 : 1 < ‖z₁‖) (hz2 : ‖z₂‖ ≤ 1) (B : ℝ) :
    ∃ n : ℕ, ((1 - z₁ ^ n) + (1 - z₂ ^ n)).re < -B := by
  have hdelta_pos : 0 < ‖z₁‖ - 1 := sub_pos.mpr hz1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (|B| + 4)) / (‖z₁‖ - 1))
  have hN₀_mul : 2 * (|B| + 4) < (N₀ : ℝ) * (‖z₁‖ - 1) :=
    (div_lt_iff₀ hdelta_pos).mp hN₀
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hcz : N₀ = 0 := by omega
    rw [hcz, Nat.cast_zero, zero_mul] at hN₀_mul
    have habs : 0 ≤ |B| + 4 := by positivity
    linarith
  obtain ⟨q, hq1, _, hcos⟩ :=
    szufladkowy_powrot_fazy_cos_polowa 1 (fun _ => (N₀ : ℝ) * Complex.arg z₁)
  let n : ℕ := q * N₀
  have hn_ge : N₀ ≤ n := by
    dsimp [n]
    exact Nat.le_mul_of_pos_left N₀ (by omega)
  have hcos_n : 1 / 2 ≤ Real.cos ((n : ℝ) * Complex.arg z₁) := by
    have hq := hcos 0
    have heq : (n : ℝ) * Complex.arg z₁ = (q : ℝ) * ((N₀ : ℝ) * Complex.arg z₁) := by
      dsimp [n]
      push_cast
      ring
    simpa only [heq] using hq
  have hbern : 1 + (n : ℝ) * (‖z₁‖ - 1) ≤ ‖z₁‖ ^ n := by
    have hH : (-2 : ℝ) ≤ ‖z₁‖ - 1 := by linarith
    simpa only [add_sub_cancel] using one_add_mul_le_pow hH n
  have hnorm_big : 2 * (|B| + 4) < ‖z₁‖ ^ n := by
    have hn_real : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
    have hmul_le : (N₀ : ℝ) * (‖z₁‖ - 1) ≤ (n : ℝ) * (‖z₁‖ - 1) :=
      mul_le_mul_of_nonneg_right hn_real hdelta_pos.le
    linarith [hN₀_mul, hmul_le, hbern]
  have hz1_re : |B| + 4 < (z₁ ^ n).re := by
    rw [complex_pow_re_eq_norm_mul_cos z₁ n]
    have hhalf : (1 / 2 : ℝ) * ‖z₁‖ ^ n ≤ ‖z₁‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z₁) := by
      nlinarith [pow_pos (by linarith : (0 : ℝ) < ‖z₁‖) n]
    linarith
  have hz2_re : -(z₂ ^ n).re ≤ 1 := by
    have hle1 : ‖z₂ ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z₂) hz2
    have habs : |(z₂ ^ n).re| ≤ ‖z₂ ^ n‖ := Complex.abs_re_le_norm (z₂ ^ n)
    have hlo : -‖z₂ ^ n‖ ≤ (z₂ ^ n).re := (abs_le.mp habs).1
    linarith
  refine ⟨n, ?_⟩
  have hB_le : B ≤ |B| := le_abs_self B
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
  linarith

/-- **Ostra niestabilność kryterium Weila–Li poza prostą krytyczną:**
dla dowolnego punktu `ρ` w pasie krytycznym (`0 < Re ρ < 1`):
1. Jeśli `Re ρ = 1/2`, sparowany wkład `wkladCzworakiLi ρ n` jest nieujemny dla każdego `n`
   (złożone z `RHObwarzanek.norm_one_sub_inv_eq_one_iff`).
2. Jeśli `Re ρ ≠ 1/2`, dla dowolnego `B : ℝ` istnieje `n : ℕ`, dla którego `wkladCzworakiLi ρ n < -B`
   (również przy dowolnie dużym wykładniku, dzięki powrotowi fazy Dirichleta). -/
theorem weil_li_niestabilnosc_poza_prosta (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (ρ.re = 1 / 2 → ∀ n : ℕ, 0 ≤ wkladCzworakiLi ρ n) ∧
    (ρ.re ≠ 1 / 2 → ∀ B : ℝ, ∃ n : ℕ, wkladCzworakiLi ρ n < -B) := by
  have hρ0 : ρ ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  have h1ρ0 : 1 - ρ ≠ 0 := by
    intro hz
    have heq : ρ = 1 := sub_eq_zero.mp hz |>.symm
    rw [heq, Complex.one_re] at h1
    exact lt_irrefl _ h1
  constructor
  · intro hhalf n
    have hnorm1 : ‖1 - 1 / ρ‖ = 1 :=
      (RHObwarzanek.norm_one_sub_inv_eq_one_iff hρ0).mpr hhalf
    have hhalf2 : (1 - ρ).re = 1 / 2 := by
      simp only [sub_re, one_re, hhalf]
      norm_num
    have hnorm2 : ‖1 - 1 / (1 - ρ)‖ = 1 :=
      (RHObwarzanek.norm_one_sub_inv_eq_one_iff h1ρ0).mpr hhalf2
    have ht1 : 0 ≤ (1 - (1 - 1 / ρ) ^ n).re :=
      (RHObwarzanek.pure_rotation hnorm1 n).2
    have ht2 : 0 ≤ (1 - (1 - 1 / (1 - ρ)) ^ n).re :=
      (RHObwarzanek.pure_rotation hnorm2 n).2
    dsimp [wkladCzworakiLi]
    exact add_nonneg ht1 ht2
  · intro hne B
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt1 : 1 < ‖1 - 1 / ρ‖ := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt_n | heq_n
        · have hre_gt := (RHObwarzanek.norm_one_sub_inv_lt_one_iff hρ0).mp hlt_n
          linarith
        · have hre_eq := (RHObwarzanek.norm_one_sub_inv_eq_one_iff hρ0).mp heq_n
          linarith
      have hre_sym : 1 / 2 < (1 - ρ).re := by
        simp only [sub_re, one_re]
        linarith
      have hlt2 : ‖1 - 1 / (1 - ρ)‖ ≤ 1 :=
        ((RHObwarzanek.norm_one_sub_inv_lt_one_iff h1ρ0).mpr hre_sym).le
      exact weil_li_ucieczka_jednostronna hgt1 hlt2 B
    · have hlt1 : ‖1 - 1 / ρ‖ ≤ 1 :=
        ((RHObwarzanek.norm_one_sub_inv_lt_one_iff hρ0).mpr hgt).le
      have hre_sym : (1 - ρ).re < 1 / 2 := by
        simp only [sub_re, one_re]
        linarith
      have hgt2 : 1 < ‖1 - 1 / (1 - ρ)‖ := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt_n | heq_n
        · have hre_gt := (RHObwarzanek.norm_one_sub_inv_lt_one_iff h1ρ0).mp hlt_n
          linarith
        · have hre_eq := (RHObwarzanek.norm_one_sub_inv_eq_one_iff h1ρ0).mp heq_n
          linarith
      obtain ⟨n, hn⟩ := weil_li_ucieczka_jednostronna hgt2 hlt1 B
      refine ⟨n, ?_⟩
      dsimp [wkladCzworakiLi]
      rw [add_comm]
      exact hn

/-- Zbiorcze twierdzenie Toru B (`Dirichlet GRH` — pas krytyczny, suma Gaussa `√N`,
szufladka fazy oraz niestabilność czwórki Weila–Li poza prostą `Re = ½`). -/
theorem dirichlet_grh_czworka_zestaw :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      (∀ s : ℂ, 1 ≤ s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) ∧
      (∀ s : ℂ, (χ ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
        DirichletCharacter.completedLFunction χ s = 0 → 0 < s.re ∧ s.re < 1) ∧
      (∀ s : ℂ,
        DirichletCharacter.completedLFunction χ s = 0 ↔
          DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0) ∧
      ‖DirichletCharacter.rootNumber χ‖ = 1 ∧
      ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N) ∧
    (∀ (d M : ℕ), 1 ≤ M → ∀ (α : Fin d → ℝ),
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ^ d ∧
        ∀ i : Fin d, ∃ n : ℤ, |(q : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ)) ∧
    (∀ (ρ : ℂ), 0 < ρ.re → ρ.re < 1 →
      (ρ.re = 1 / 2 → ∀ n : ℕ,
        0 ≤ ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re) ∧
      (ρ.re ≠ 1 / 2 → ∀ B : ℝ, ∃ n : ℕ,
        ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re < -B)) := by
  refine ⟨fun N _ χ hχ => dirichlet_pas_krytyczny_i_suma_gaussa χ hχ,
    dirichlet_jednoczesne_przyblizenie, ?_⟩
  intro ρ h0 h1
  exact weil_li_niestabilnosc_poza_prosta ρ h0 h1

/-! ## Zderzacz Torusa (Fala 1.8): Pełna ścieżka `abc` (Wronskian arytmetyczny) & `GRH` -/

/-- W dowolnym skończonym zbiorze liczb pierwszych `S` logarytmy `{Real.log p | p ∈ S}`
są liniowo niezależne nad `ℤ` (dowód z `padicValRat` dla nieskończonej wieży zegarów pierwszych). -/
theorem niezaleznosc_liniowa_log_pierwszych
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ℕ → ℤ)
    (hsum : ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) = 0) :
    ∀ p ∈ S, w p = 0 := by
  let q : ℚ := ∏ p ∈ S, (p : ℚ) ^ (w p)
  have hterm_pos : ∀ p ∈ S, (0 : ℝ) < (p : ℝ) ^ (w p) := fun p hp =>
    zpow_pos (Nat.cast_pos.mpr (hS p hp).pos) _
  have hqR_eq : (q : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (w p) := by
    dsimp [q]
    push_cast
    rfl
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by
    rw [hqR_eq]
    exact Finset.prod_pos hterm_pos
  have hlog_q : Real.log (q : ℝ) = 0 := by
    rw [hqR_eq, Real.log_prod (fun p hp => (hterm_pos p hp).ne')]
    calc
      ∑ p ∈ S, Real.log ((p : ℝ) ^ (w p))
        = ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            exact Real.log_zpow (p : ℝ) (w p)
      _ = 0 := hsum
  have hqR_one : (q : ℝ) = 1 := Real.eq_one_of_pos_of_log_eq_zero hqR_pos hlog_q
  have hq_one : q = 1 := by
    have : ((q : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [hqR_one]; simp
    exact_mod_cast this
  have hpadic_prod :
      ∀ (p₀ : ℕ) [Fact p₀.Prime] (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        padicValRat p₀ (∏ p ∈ T, (p : ℚ) ^ (w p)) =
          ∑ p ∈ T, w p * padicValRat p₀ (p : ℚ) := by
    intro p₀ _ T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [padicValRat.one]
    | @insert a T ha ih =>
      intro hT
      have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have ha_prime : a.Prime := hT a (Finset.mem_insert_self a T)
      have ha_ne : (a : ℚ) ^ (w a) ≠ 0 :=
        zpow_ne_zero _ (Nat.cast_ne_zero.mpr ha_prime.ne_zero)
      have hprod_ne : (∏ p ∈ T, (p : ℚ) ^ (w p)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hT' p hp).ne_zero)
      rw [Finset.prod_insert ha, padicValRat.mul ha_ne hprod_ne,
        padicValRat.zpow (a : ℚ), ih hT', Finset.sum_insert ha]
  intro p₀ hp₀
  have hp₀_prime : p₀.Prime := hS p₀ hp₀
  have : Fact p₀.Prime := ⟨hp₀_prime⟩
  have hzero_val : (0 : ℤ) = ∑ p ∈ S, w p * padicValRat p₀ (p : ℚ) := by
    calc
      (0 : ℤ) = padicValRat p₀ (1 : ℚ) := by simp
      _ = padicValRat p₀ q := by rw [hq_one]
      _ = ∑ p ∈ S, w p * padicValRat p₀ (p : ℚ) := hpadic_prod p₀ S hS
  have hsingle :
      ∑ p ∈ S, w p * padicValRat p₀ (p : ℚ) = w p₀ * padicValRat p₀ (p₀ : ℚ) := by
    refine Finset.sum_eq_single p₀ (fun p hp hpne => ?_) (fun hnot => False.elim (hnot hp₀))
    have : Fact p.Prime := ⟨hS p hp⟩
    have hval0 : padicValRat p₀ (p : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_primes hpne.symm, Nat.cast_zero]
    rw [hval0, mul_zero]
  rw [hsingle, padicValRat.self hp₀_prime.one_lt, mul_one] at hzero_val
  exact hzero_val.symm

/-- Radykał każdej liczby naturalnej jest ostro dodatni (nawet dla `0`, iloczyn pusty wynosi `1`). -/
theorem radykal_pos (n : ℕ) : 0 < GrafPokrycWynikan.radykal n := by
  unfold GrafPokrycWynikan.radykal
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Multiplikatywność radykału na względnie pierwszych liczbach naturalnych. -/
theorem radykal_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    GrafPokrycWynikan.radykal (a * b) =
      GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b := by
  unfold GrafPokrycWynikan.radykal
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

/-- Pochodna arytmetyczna dodatniej potęgi liczby pierwszej `(p^k)' = k · p^(k - 1)`. -/
theorem pochodnaArytm_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    GrafPokrycWynikan.pochodnaArytm (p ^ k) = k * p ^ (k - 1) := by
  unfold GrafPokrycWynikan.pochodnaArytm
  have hfac : (p ^ k).factorization = Finsupp.single p k := by
    rw [Nat.factorization_pow, hp.factorization]
    simp [Finsupp.smul_single]
  rw [hfac, Finsupp.sum_single_index (by simp)]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hpow, Nat.mul_div_cancel _ hp.pos]

/-- Własność podzielności pochodnej arytmetycznej: dla każdego `n : ℕ`, `n ∣ rad(n) · n'`. -/
theorem nat_dvd_radykal_mul_pochodnaArytm (n : ℕ) :
    n ∣ GrafPokrycWynikan.radykal n * GrafPokrycWynikan.pochodnaArytm n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [radykal_prime_pow hp hk, pochodnaArytm_prime_pow hp hk]
    have hpow : p * (k * p ^ (k - 1)) = p ^ k * k := by
      have hk1 : p * p ^ (k - 1) = p ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      calc
        p * (k * p ^ (k - 1)) = (p * p ^ (k - 1)) * k := by ring
        _ = p ^ k * k := by rw [hk1]
    rw [hpow]
    exact dvd_mul_right _ _
  | zero =>
    unfold GrafPokrycWynikan.pochodnaArytm
    simp
  | one =>
    exact one_dvd _
  | coprime a b ha1 hb1 hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [radykal_mul_coprime ha0 hb0 hcop, GrafPokrycWynikan.pochodnaArytm_mul ha0 hb0]
    have heq :
        (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b) *
            (GrafPokrycWynikan.pochodnaArytm a * b + a * GrafPokrycWynikan.pochodnaArytm b) =
          (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.pochodnaArytm a) *
              (GrafPokrycWynikan.radykal b * b) +
            (GrafPokrycWynikan.radykal a * a) *
              (GrafPokrycWynikan.radykal b * GrafPokrycWynikan.pochodnaArytm b) := by
      ring
    rw [heq]
    exact dvd_add
      (mul_dvd_mul iha (dvd_mul_left b _))
      (mul_dvd_mul (dvd_mul_left a _) ihb)

/-- Każda wielokrotność bezradykalna `n / rad(n)` dzieli pochodną arytmetyczną `n'`. -/
theorem quot_radykal_dvd_pochodnaArytm (n : ℕ) :
    n / GrafPokrycWynikan.radykal n ∣ GrafPokrycWynikan.pochodnaArytm n := by
  have hdvd := nat_dvd_radykal_mul_pochodnaArytm n
  have hmul : GrafPokrycWynikan.radykal n * (n / GrafPokrycWynikan.radykal n) = n :=
    Nat.mul_div_cancel' (GrafPokrycWynikan.radykal_dvd n)
  conv_lhs at hdvd => rw [← hmul]
  exact Nat.dvd_of_mul_dvd_mul_left (radykal_pos n) hdvd

private lemma div_radykal_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    (a * b) / GrafPokrycWynikan.radykal (a * b) =
      (a / GrafPokrycWynikan.radykal a) * (b / GrafPokrycWynikan.radykal b) := by
  have hra : 0 < GrafPokrycWynikan.radykal a := radykal_pos a
  have hrb : 0 < GrafPokrycWynikan.radykal b := radykal_pos b
  have hrab : 0 < GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b := mul_pos hra hrb
  have hmul_eq :
      a * b =
        ((a / GrafPokrycWynikan.radykal a) * (b / GrafPokrycWynikan.radykal b)) *
          (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b) := by
    have ha_eq : (a / GrafPokrycWynikan.radykal a) * GrafPokrycWynikan.radykal a = a :=
      Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd a)
    have hb_eq : (b / GrafPokrycWynikan.radykal b) * GrafPokrycWynikan.radykal b = b :=
      Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd b)
    calc
      a * b =
          ((a / GrafPokrycWynikan.radykal a) * GrafPokrycWynikan.radykal a) *
            ((b / GrafPokrycWynikan.radykal b) * GrafPokrycWynikan.radykal b) := by
            rw [ha_eq, hb_eq]
      _ = ((a / GrafPokrycWynikan.radykal a) * (b / GrafPokrycWynikan.radykal b)) *
            (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b) := by ring
  rw [radykal_mul_coprime ha hb hcop, hmul_eq, Nat.mul_div_left _ hrab]

/-- **Bezwarunkowa multiplikatywna połowa Masona–Stothersa nad `ℤ`:**
dla każdej względnie pierwszej pary `a, b > 0` bezwarunkowo zachodzi podzielność
`((a * b) / rad(a * b)) ∣ (a · b' - a' · b)` w Wronskianie arytmetycznym. -/
theorem wronskian_arytmetyczny_podzielnosc_ab {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (((a * b) / GrafPokrycWynikan.radykal (a * b) : ℕ) : ℤ) ∣
      ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)) := by
  let ga : ℕ := a / GrafPokrycWynikan.radykal a
  let gb : ℕ := b / GrafPokrycWynikan.radykal b
  let W : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
    (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
  have hga_a : ga ∣ a := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd a)
  have hgb_b : gb ∣ b := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd b)
  have hga_da : ga ∣ GrafPokrycWynikan.pochodnaArytm a := quot_radykal_dvd_pochodnaArytm a
  have hgb_db : gb ∣ GrafPokrycWynikan.pochodnaArytm b := quot_radykal_dvd_pochodnaArytm b
  have hgaW : (ga : ℤ) ∣ W := by
    dsimp [W]
    exact dvd_sub
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hga_a) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hga_da) _)
  have hgbW : (gb : ℤ) ∣ W := by
    dsimp [W]
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgb_db) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgb_b) _)
  have hcop_g : IsCoprime (ga : ℤ) (gb : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hcop.coprime_dvd_left hga_a).coprime_dvd_right hgb_b)
  rw [div_radykal_mul_coprime ha.ne' hb.ne' hcop, Nat.cast_mul]
  exact hcop_g.mul_dvd hgaW hgbW

/-- **Warunkowe domknięcie `abc` przy zerowym defekcie addytywności `c' = a' + b'`:**
pokazuje dokładnie, że jedyną brakującą przeszkodą między wielomianowym `Mason–Stothers` a `abc`
jest defekt addytywności pochodnej arytmetycznej nad `ℕ` (wraz z trywialnym oszacowaniem `|W| < K·ab`). -/
theorem wronskian_arytmetyczny_domyka_abc_gdy_addytywna {a b c K : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hadd : GrafPokrycWynikan.pochodnaArytm c =
      GrafPokrycWynikan.pochodnaArytm a + GrafPokrycWynikan.pochodnaArytm b)
    (hW0 : (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
      (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ) ≠ 0)
    (hWbd : ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
      (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)).natAbs < K * a * b) :
    c < K * GrafPokrycWynikan.radykal (a * b * c) := by
  have hc_pos : 0 < c := by omega
  let W : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
    (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
  have hW_c :
      W = (c : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm c : ℤ) * (b : ℤ) := by
    have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
    have hdcZ :
        (GrafPokrycWynikan.pochodnaArytm c : ℤ) =
          (GrafPokrycWynikan.pochodnaArytm a : ℤ) + (GrafPokrycWynikan.pochodnaArytm b : ℤ) := by
      exact_mod_cast hadd
    dsimp [W]
    rw [hcZ, hdcZ]
    ring
  let gab : ℕ := (a * b) / GrafPokrycWynikan.radykal (a * b)
  let gc : ℕ := c / GrafPokrycWynikan.radykal c
  have hgab_W : (gab : ℤ) ∣ W := wronskian_arytmetyczny_podzielnosc_ab ha hb hcop
  have hgc_c : gc ∣ c := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd c)
  have hgc_dc : gc ∣ GrafPokrycWynikan.pochodnaArytm c := quot_radykal_dvd_pochodnaArytm c
  have hgc_W : (gc : ℤ) ∣ W := by
    rw [hW_c]
    exact dvd_sub
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgc_c) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgc_dc) _)
  have hcop_ac : Nat.Coprime a c := by
    rw [← habc, add_comm a b]
    exact Nat.coprime_add_self_right.mpr hcop
  have hcop_bc : Nat.Coprime b c := by
    rw [← habc]
    exact Nat.coprime_add_self_right.mpr hcop.symm
  have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
  have hgab_ab : gab ∣ a * b := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd (a * b))
  have hcop_gg : IsCoprime (gab : ℤ) (gc : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hcop_abc.coprime_dvd_left hgab_ab).coprime_dvd_right hgc_c)
  have hdvd_full : ((gab * gc : ℕ) : ℤ) ∣ W := by
    rw [Nat.cast_mul]
    exact hcop_gg.mul_dvd hgab_W hgc_W
  have hdvd_nat : gab * gc ∣ W.natAbs := Int.natCast_dvd.mp hdvd_full
  have hle_W : gab * gc ≤ W.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hW0) hdvd_nat
  have hlt_K : gab * gc < K * a * b := lt_of_le_of_lt hle_W hWbd
  have hdiv_mul_eq : gab * gc = (a * b * c) / GrafPokrycWynikan.radykal (a * b * c) :=
    (div_radykal_mul_coprime (mul_ne_zero ha.ne' hb.ne') hc_pos.ne' hcop_abc).symm
  rw [hdiv_mul_eq] at hlt_K
  have hr_pos : 0 < GrafPokrycWynikan.radykal (a * b * c) :=
    radykal_pos (a * b * c)
  have hmul_lt :
      ((a * b * c) / GrafPokrycWynikan.radykal (a * b * c)) *
          GrafPokrycWynikan.radykal (a * b * c) <
        (K * a * b) * GrafPokrycWynikan.radykal (a * b * c) :=
    Nat.mul_lt_mul_of_pos_right hlt_K hr_pos
  have hdiv_cancel :
      ((a * b * c) / GrafPokrycWynikan.radykal (a * b * c)) *
          GrafPokrycWynikan.radykal (a * b * c) =
        a * b * c :=
    Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd (a * b * c))
  rw [hdiv_cancel] at hmul_lt
  have hreord : a * b * c < (a * b) * (K * GrafPokrycWynikan.radykal (a * b * c)) := by
    calc
      a * b * c < K * a * b * GrafPokrycWynikan.radykal (a * b * c) := hmul_lt
      _ = (a * b) * (K * GrafPokrycWynikan.radykal (a * b * c)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hreord

/-- **Ściana Wronskiana na trójce Reyssata (`2 + 3¹⁰·109 = 23⁵`):**
część bezwielokrotna `ab/rad(ab) = 3⁹` bezwarunkowo dzieli Wronskian `W`, ale defekt addytywności
`c' ≠ a' + b'` sprawia, że czynnik `c/rad(c) = 23⁴` nie dzieli już `W` (oraz `b' > b`). -/
theorem reyssat_wronskian_bariera_addytywna :
    let a : ℕ := 2
    let b : ℕ := 3 ^ 10 * 109
    let c : ℕ := 23 ^ 5
    let W : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
      (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
    GrafPokrycWynikan.pochodnaArytm a = 1 ∧
    GrafPokrycWynikan.pochodnaArytm b = 21513519 ∧
    GrafPokrycWynikan.pochodnaArytm c = 1399205 ∧
    GrafPokrycWynikan.pochodnaArytm c ≠
      GrafPokrycWynikan.pochodnaArytm a + GrafPokrycWynikan.pochodnaArytm b ∧
    b < GrafPokrycWynikan.pochodnaArytm b ∧
    ((3 ^ 9 : ℕ) : ℤ) ∣ W ∧
    ¬ (((23 ^ 4 : ℕ) : ℤ) ∣ W) := by
  have h2p : Nat.Prime 2 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h109p : Nat.Prime 109 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have hda : GrafPokrycWynikan.pochodnaArytm 2 = 1 :=
    GrafPokrycWynikan.pochodnaArytm_prime h2p
  have hd3p : GrafPokrycWynikan.pochodnaArytm (3 ^ 10) = 10 * 3 ^ 9 :=
    pochodnaArytm_prime_pow h3p (by norm_num)
  have hd109 : GrafPokrycWynikan.pochodnaArytm 109 = 1 :=
    GrafPokrycWynikan.pochodnaArytm_prime h109p
  have hdb : GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) = 21513519 := by
    rw [GrafPokrycWynikan.pochodnaArytm_mul (by norm_num) (by norm_num), hd3p, hd109]
    norm_num
  have hdc : GrafPokrycWynikan.pochodnaArytm (23 ^ 5) = 1399205 := by
    rw [pochodnaArytm_prime_pow h23p (by norm_num)]
    norm_num
  refine ⟨hda, hdb, hdc, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hda, hdb]
    norm_num
  · rw [hda, hdb]
    norm_num

/-- **Bezwarunkowe uwięzienie wszystkich nietrywialnych zer `L(s, χ)` w pasie `0 < Re s < 1`:**
dla każdego prymitywnego charakteru `χ : DirichletCharacter ℂ N` warunki wykluczające zera trywialne
i bieguny wymuszają ściśle `0 < s.re ∧ s.re < 1` z samej `LFunction χ s = 0` (`0 sorry`). -/
theorem dirichlet_lfunction_nietrywialne_zera_w_pasie {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (s : ℂ)
    (hL : DirichletCharacter.LFunction χ s = 0)
    (htriv_even : ¬ ∃ n : ℕ, s = -2 * (n + 1))
    (htriv_odd : N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1)
    (hne0 : N ≠ 1 → s ≠ 0)
    (hne1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra hge
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hne1) (not_lt.mp hge) hL
  have hgt0 : 0 < s.re := by
    by_contra hle
    have hs0 : s.re ≤ 0 := not_lt.mp hle
    have hcond := (DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hχ hs0).mp hL
    rcases hcond with ⟨hgam, hN_or_s⟩
    rcases χ.even_or_odd with hev | hodd
    · rcases (DirichletCharacter.gammaFactor_eq_zero_iff_of_even hev).mp hgam with ⟨n, hn⟩
      rcases n with _ | m
      · have hs_zero : s = 0 := by simpa using hn
        rcases hN_or_s with hN1 | hs_ne
        · exact hne0 hN1 hs_zero
        · exact hs_ne hs_zero
      · refine htriv_even ⟨m, ?_⟩
        rw [hn]
        push_cast
        ring
    · have hN1 : N ≠ 1 := by
        intro hEq1
        subst hEq1
        have heven1 : (χ : DirichletCharacter ℂ 1).Even := by
          unfold DirichletCharacter.Even
          have hm1 : (-1 : ZMod 1) = 1 := by decide
          rw [hm1, map_one]
        have heq_neg : (1 : ℂ) = -1 := by
          calc
            (1 : ℂ) = χ (-1) := heven1.symm
            _ = -1 := hodd
        norm_num at heq_neg
      rcases (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd).mp hgam with ⟨n, hn⟩
      refine htriv_odd hN1 ⟨n, ?_⟩
      linear_combination hn
  exact ⟨hgt0, hlt1⟩

/-- **Dokładna równoważność dwustronna (`↔`) dla prymitywnej `DirichletGRH`:**
prymitywna hipoteza Riemanna dla wszystkich `L(s, χ)` zachodzi wtedy i tylko wtedy, gdy na każdym
nietrywialnym zerze `s` pary Weila–Li pozostają nieujemne dla wszystkich `n`. -/
theorem dirichlet_grh_iff_weil_li_dodatniosc :
    GrafPokrycWynikan.UogolnionaHipotezaRiemannaDirichlet ↔
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive →
        ∀ (s : ℂ),
          DirichletCharacter.LFunction χ s = 0 →
          (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
          (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
          (N ≠ 1 → s ≠ 0) →
          s ≠ 1 →
          ∀ n : ℕ, 0 ≤ wkladCzworakiLi s n) := by
  constructor
  · intro hgrh N _ χ hχ s hL hte hto hne0 hne1 n
    have hstrip := dirichlet_lfunction_nietrywialne_zera_w_pasie χ hχ s hL hte hto hne0 hne1
    have hhalf := hgrh N χ hχ s hL hte hto hne0 hne1
    exact (weil_li_niestabilnosc_poza_prosta s hstrip.1 hstrip.2).1 hhalf n
  · intro hli N _ χ hχ s hL hte hto hne0 hne1
    have hstrip := dirichlet_lfunction_nietrywialne_zera_w_pasie χ hχ s hL hte hto hne0 hne1
    by_contra hne_half
    obtain ⟨n, hneg⟩ := (weil_li_niestabilnosc_poza_prosta s hstrip.1 hstrip.2).2 hne_half 0
    have hpos := hli N χ hχ s hL hte hto hne0 hne1 n
    linarith

/-- **Twierdzenie rozgraniczające (dlaczego sama symetria lustra i pas `0 < Re < 1` nie wystarczają):**
istnieje funkcja analityczna `P : ℂ → ℂ` spełniająca dokładnie równanie funkcyjne `P(1 - s) = P(s)`,
rzeczywistość typu Hardy'ego `Z(t)` na prostej `Re s = ½` (`Im(P(½ + it)) = 0`) oraz ścisłe uwięzienie
wszystkich zer w pasie krytycznym `0 < Re s < 1`, która mimo to posiada zera poza prostą `Re s ≠ ½`. -/
theorem lustro_i_pas_krytyczny_nie_wymuszaja_prostej :
    ∃ P : ℂ → ℂ,
      (∀ s : ℂ, P (1 - s) = P s) ∧
      (∀ t : ℝ, (P (1 / 2 + (t : ℂ) * Complex.I)).im = 0) ∧
      (∀ s : ℂ, P s = 0 → 0 < s.re ∧ s.re < 1) ∧
      (∃ s : ℂ, P s = 0 ∧ s.re ≠ 1 / 2) := by
  let ρ0 : ℂ := 1 / 4 + Complex.I
  let ρ1 : ℂ := 1 / 4 - Complex.I
  let P : ℂ → ℂ := fun s =>
    (s - ρ0) * ((1 - s) - ρ0) * (s - ρ1) * ((1 - s) - ρ1)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro s
    dsimp [P]
    rw [sub_sub_cancel]
    ring
  · intro t
    dsimp [P, ρ0, ρ1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    ring
  · intro s hs
    dsimp [P] at hs
    rcases mul_eq_zero.mp hs with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have heq : s = ρ0 := sub_eq_zero.mp h1
          rw [heq]
          dsimp [ρ0]
          norm_num
        · have heq : 1 - s = ρ0 := sub_eq_zero.mp h2
          have hsre : s.re = 1 - ρ0.re := by
            have := congrArg Complex.re heq
            simp only [sub_re, one_re] at this
            linarith
          have hr0 : ρ0.re = 1 / 4 := by dsimp [ρ0]; norm_num
          rw [hsre, hr0]
          norm_num
      · have heq : s = ρ1 := sub_eq_zero.mp h3
        rw [heq]
        dsimp [ρ1]
        norm_num
    · have heq : 1 - s = ρ1 := sub_eq_zero.mp h4
      have hsre : s.re = 1 - ρ1.re := by
        have := congrArg Complex.re heq
        simp only [sub_re, one_re] at this
        linarith
      have hr1 : ρ1.re = 1 / 4 := by dsimp [ρ1]; norm_num
      rw [hsre, hr1]
      norm_num
  · refine ⟨ρ0, ?_, ?_⟩
    · dsimp [P]
      simp
    · dsimp [ρ0]
      norm_num

/-- **Zbiorczy Zderzacz Torusa (`Goal_25` — pełna ścieżka `abc` + `Dirichlet GRH`):**
łączy bezwarunkową multiplikatywną podzielność Wronskiana `W_ℤ(a,b)` i warunkowe domknięcie `abc`
przy zerowym defekcie `c'=a'+b'`, ścianę Reyssata, liniową niezależność `{log p}` dla dowolnego
zbioru liczb pierwszych, dokładną równoważność `UogolnionaHipotezaRiemannaDirichlet ↔ Weil–Li ≥ 0`
oraz analityczny kontrprzykład wykluczający zamknięcie samej symetrii lustra bez iloczynu Eulera. -/
theorem zderzacz_torusa_abc_i_grh_zestaw :
    (∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
      (((a * b) / GrafPokrycWynikan.radykal (a * b) : ℕ) : ℤ) ∣
        ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
          (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ))) ∧
    (∀ (a b c K : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      GrafPokrycWynikan.pochodnaArytm c =
        GrafPokrycWynikan.pochodnaArytm a + GrafPokrycWynikan.pochodnaArytm b →
      (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ) ≠ 0 →
      ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)).natAbs < K * a * b →
      c < K * GrafPokrycWynikan.radykal (a * b * c)) ∧
    (GrafPokrycWynikan.pochodnaArytm (23 ^ 5) ≠
      GrafPokrycWynikan.pochodnaArytm 2 + GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109)) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (w : ℕ → ℤ),
      ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) = 0 → ∀ p ∈ S, w p = 0) ∧
    (GrafPokrycWynikan.UogolnionaHipotezaRiemannaDirichlet ↔
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive →
        ∀ (s : ℂ),
          DirichletCharacter.LFunction χ s = 0 →
          (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
          (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
          (N ≠ 1 → s ≠ 0) →
          s ≠ 1 →
          ∀ n : ℕ, 0 ≤ ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re)) ∧
    (∃ P : ℂ → ℂ,
      (∀ s : ℂ, P (1 - s) = P s) ∧
      (∀ t : ℝ, (P (1 / 2 + (t : ℂ) * Complex.I)).im = 0) ∧
      (∀ s : ℂ, P s = 0 → 0 < s.re ∧ s.re < 1) ∧
      (∃ s : ℂ, P s = 0 ∧ s.re ≠ 1 / 2)) := by
  refine ⟨fun a b ha hb hcop => wronskian_arytmetyczny_podzielnosc_ab ha hb hcop,
    fun a b c K ha hb habc hcop hadd hW0 hWbd =>
      wronskian_arytmetyczny_domyka_abc_gdy_addytywna ha hb habc hcop hadd hW0 hWbd,
    reyssat_wronskian_bariera_addytywna.2.2.2.1,
    niezaleznosc_liniowa_log_pierwszych,
    dirichlet_grh_iff_weil_li_dodatniosc,
    lustro_i_pas_krytyczny_nie_wymuszaja_prostej⟩

#print axioms niezaleznosc_liniowa_log_pierwszych
#print axioms nat_dvd_radykal_mul_pochodnaArytm
#print axioms wronskian_arytmetyczny_podzielnosc_ab
#print axioms wronskian_arytmetyczny_domyka_abc_gdy_addytywna
#print axioms reyssat_wronskian_bariera_addytywna
#print axioms dirichlet_lfunction_nietrywialne_zera_w_pasie
#print axioms dirichlet_grh_iff_weil_li_dodatniosc
#print axioms lustro_i_pas_krytyczny_nie_wymuszaja_prostej
#print axioms zderzacz_torusa_abc_i_grh_zestaw

#print axioms lte_wieza_poteg_i_radykal
#print axioms zakaz_unarnego_podniesienia_masona_stothersa
#print axioms bezout_minimalny_klin_indeks_obrotu
#print axioms abc_bariera_unarna_zestaw
#print axioms dirichlet_pas_krytyczny_i_suma_gaussa
#print axioms dirichlet_jednoczesne_przyblizenie
#print axioms szufladkowy_powrot_fazy_cos_polowa
#print axioms weil_li_niestabilnosc_poza_prosta
#print axioms dirichlet_grh_czworka_zestaw

end LekcjaModulo.LabAbcGRH
