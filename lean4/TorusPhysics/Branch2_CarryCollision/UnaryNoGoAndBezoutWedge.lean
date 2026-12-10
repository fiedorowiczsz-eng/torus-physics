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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan

/-!
# Branch II — Track A: Odd-Prime LTE Tower, Monomial-Lift No-Go & Bounded Bézout Wedge

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.LabAbcGRH`).
Proves `Goal_23` (`abc` Track A frontier obstructions and minimal Bézout torus wedge).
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

end LekcjaModulo.LabAbcGRH
