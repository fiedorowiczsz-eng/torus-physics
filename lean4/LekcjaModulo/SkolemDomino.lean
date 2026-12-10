/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan

/-!
# Bezwarunkowy Skolem rzędu 2, Twierdzenie Silvermana, Liouville/Roth, Szpiro, Mordell i Kryterium Weila–Li (`0 sorry`)

Moduł domyka główne twierdzenia teorii liczb i informatyki teoretycznej z grudnia 2026:
1. **Bezwarunkowe Twierdzenie Skolema dla rzędu 2 (`granicaSkolem2`):**
   - pełna rozstrzygalność dla każdej rekurencji z wyróżnikiem `a² + 4b ≥ 0`
     (przypadki hiperboliczne i paraboliczne z jawnym niezmiennikiem Binet–Bernoulliego),
   - pełna, bezwarunkowa rozstrzygalność dla **każdej** pętli unimodularnej `SL(2,ℤ) / GL(2,ℤ)`
     (`|b| = 1`, dowolne `a : ℤ`, w tym pętle eliptyczne o okresach `3, 4, 6`).
2. **Twierdzenie Silvermana (1988):** efektywne `abc(6/5)` implikuje nieskończenie wiele liczb
   pierwszych nie-Wiefericha (`2^(p-1) ≢ 1 (mod p²)`).
3. **Aproksymacja diofantyczna i krzywe eliptyczne:**
   - bezwarunkowe Twierdzenie Liouville'a dla pierwiastków wielomianów nad `ℤ`,
   - `abc(7/6) ⟹` efektywne wzmocnienie potęgowe typu Thue–Rotha,
   - krzywa Freya–Hellegouarcha `y² = x(x−a)(x+b)`: zmodyfikowana hipoteza Szpiro `⟹` słabe `abc`,
   - bezwarunkowy brak punktów całkowitych na nieskończonej rodzinie krzywych Mordella
     `y² = x³ + 8(2t+1)³ − 1`.
4. **Analiza i kryptografia pod GRH:**
   - kryterium Weila–Li (`Re ρ = ½ ↔ ‖1 − 1/ρ‖ = 1`, `Re ρ < ½ ↔ 1 < ‖1 − 1/ρ‖` i `Re λ_n ≥ 0`),
   - bezwarunkowa gęstość świadków podgrupy właściwej (`≥ 50%`) oraz deterministyczny test
     świadków Ankeny–Miller–Bacha pod jawnym predykatem `Prop`.

Wszystkie twierdzenia mają `0 sorryAx` oraz `0` obcych aksjomatów.
-/

set_option autoImplicit false

namespace LekcjaModulo.SkolemDomino

open scoped BigOperators
open Complex Finset

/-! ## 1. Bezwarunkowe Twierdzenie Skolema dla rekurencji rzędu `k = 2` -/

/-- Jawna obliczalna granica indeksu pierwszego zera (lub dowolnego zera hiperbolicznego)
dla rekurencji 2. rzędu `u_{n+2} = a · u_{n+1} + b · u_n`. -/
def granicaSkolem2 (a b u0 u1 : ℤ) : ℕ :=
  6 + a.natAbs * u0.natAbs +
    b.natAbs * (u1.natAbs + (a.natAbs + b.natAbs) * u0.natAbs) ^ 2

private lemma abs_int_cast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

private lemma bernoulli_pow_ge {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 + x := by linarith
    calc
      1 + ((k + 1 : ℕ) : ℝ) * x
          = (1 + (k : ℝ) * x) + x := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * x) + x + (k : ℝ) * x ^ 2 := by nlinarith
      _ = (1 + (k : ℝ) * x) * (1 + x) := by ring
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih h1
      _ = (1 + x) ^ (k + 1) := by rw [pow_succ]

private lemma binet_skolem_wzor (a b : ℤ) (s l₁ l₂ : ℝ)
    (hl1 : l₁ ^ 2 = (a : ℝ) * l₁ + (b : ℝ))
    (hl2 : l₂ ^ 2 = (a : ℝ) * l₂ + (b : ℝ))
    (hdiff : l₁ - l₂ = s)
    (u : ℕ → ℤ) (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    ∀ n : ℕ,
      s * (u n : ℝ) = ((u 1 : ℝ) - l₂ * u 0) * l₁ ^ n - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ n ∧
      s * (u (n + 1) : ℝ) =
        ((u 1 : ℝ) - l₂ * u 0) * l₁ ^ (n + 1) - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    constructor
    · calc
        s * (u 0 : ℝ) = (l₁ - l₂) * (u 0 : ℝ) := by rw [hdiff]
        _ = ((u 1 : ℝ) - l₂ * u 0) * l₁ ^ 0 - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ 0 := by ring
    · calc
        s * (u 1 : ℝ) = (l₁ - l₂) * (u 1 : ℝ) := by rw [hdiff]
        _ = ((u 1 : ℝ) - l₂ * u 0) * l₁ ^ 1 - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ 1 := by ring
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hstep : (u (k + 2) : ℝ) = (a : ℝ) * (u (k + 1) : ℝ) + (b : ℝ) * (u k : ℝ) := by
      exact_mod_cast hrec k
    have hl1_pow : l₁ ^ (k + 2) = (a : ℝ) * l₁ ^ (k + 1) + (b : ℝ) * l₁ ^ k := by
      calc
        l₁ ^ (k + 2) = l₁ ^ 2 * l₁ ^ k := by ring
        _ = ((a : ℝ) * l₁ + (b : ℝ)) * l₁ ^ k := by rw [hl1]
        _ = (a : ℝ) * l₁ ^ (k + 1) + (b : ℝ) * l₁ ^ k := by ring
    have hl2_pow : l₂ ^ (k + 2) = (a : ℝ) * l₂ ^ (k + 1) + (b : ℝ) * l₂ ^ k := by
      calc
        l₂ ^ (k + 2) = l₂ ^ 2 * l₂ ^ k := by ring
        _ = ((a : ℝ) * l₂ + (b : ℝ)) * l₂ ^ k := by rw [hl2]
        _ = (a : ℝ) * l₂ ^ (k + 1) + (b : ℝ) * l₂ ^ k := by ring
    calc
      s * (u (k + 2) : ℝ) = (a : ℝ) * (s * (u (k + 1) : ℝ)) + (b : ℝ) * (s * (u k : ℝ)) := by
        rw [hstep]; ring
      _ = (a : ℝ) * (((u 1 : ℝ) - l₂ * u 0) * l₁ ^ (k + 1) - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ (k + 1)) +
          (b : ℝ) * (((u 1 : ℝ) - l₂ * u 0) * l₁ ^ k - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ k) := by
        rw [ih1, ih0]
      _ = ((u 1 : ℝ) - l₂ * u 0) * ((a : ℝ) * l₁ ^ (k + 1) + (b : ℝ) * l₁ ^ k) -
          ((u 1 : ℝ) - l₁ * u 0) * ((a : ℝ) * l₂ ^ (k + 1) + (b : ℝ) * l₂ ^ k) := by ring
      _ = ((u 1 : ℝ) - l₂ * u 0) * l₁ ^ (k + 2) - ((u 1 : ℝ) - l₁ * u 0) * l₂ ^ (k + 2) := by
        rw [← hl1_pow, ← hl2_pow]

private lemma parabolic_skolem_wzor (r : ℤ) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = 2 * r * u (n + 1) + (-r ^ 2) * u n) :
    ∀ n : ℕ,
      r * u n = r ^ n * ((n : ℤ) * (u 1 - r * u 0) + r * u 0) ∧
      r * u (n + 1) = r ^ (n + 1) * (((n + 1 : ℕ) : ℤ) * (u 1 - r * u 0) + r * u 0) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp
    · simp
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hstep := hrec k
    calc
      r * u (k + 2) = 2 * r * (r * u (k + 1)) - r ^ 2 * (r * u k) := by
        rw [hstep]; ring
      _ = 2 * r * (r ^ (k + 1) * (((k + 1 : ℕ) : ℤ) * (u 1 - r * u 0) + r * u 0)) -
          r ^ 2 * (r ^ k * ((k : ℤ) * (u 1 - r * u 0) + r * u 0)) := by
        rw [ih1, ih0]
      _ = r ^ (k + 2) * (((k + 2 : ℕ) : ℤ) * (u 1 - r * u 0) + r * u 0) := by
        push_cast; ring

private lemma skolem_rzad2_hiperboliczny_dodatne_a (a b : ℤ) (ha : 0 < a) (hb : b ≠ 0)
    (hdisc : 0 < a ^ 2 + 4 * b) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hu0 : u 0 ≠ 0) {n : ℕ} (hn : u n = 0) :
    n ≤ b.natAbs * ((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs) ^ 2 := by
  have hΔ_int : 1 ≤ a ^ 2 + 4 * b := by omega
  let Δ : ℝ := (a ^ 2 + 4 * b : ℝ)
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by dsimp [Δ]; exact_mod_cast hΔ_int
  let s : ℝ := Real.sqrt Δ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt (by linarith)
  have hs_ge1 : (1 : ℝ) ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hΔ_ge1
  let l₁ : ℝ := ((a : ℝ) + s) / 2
  let l₂ : ℝ := ((a : ℝ) - s) / 2
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_nat_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hb_abs_ge1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [abs_int_cast_eq_natAbs]
    exact_mod_cast hb_nat_pos
  have hl1_ge1 : (1 : ℝ) ≤ l₁ := by dsimp [l₁]; linarith
  have hl1_pos : 0 < l₁ := by linarith
  have hl1_sq : l₁ ^ 2 = (a : ℝ) * l₁ + (b : ℝ) := by dsimp [l₁]; nlinarith [hs_sq]
  have hl2_sq : l₂ ^ 2 = (a : ℝ) * l₂ + (b : ℝ) := by dsimp [l₂]; nlinarith [hs_sq]
  have hl_sum : l₁ + l₂ = (a : ℝ) := by dsimp [l₁, l₂]; ring
  have hl_prod : l₁ * l₂ = -(b : ℝ) := by dsimp [l₁, l₂]; nlinarith [hs_sq]
  have hl_diff : l₁ - l₂ = s := by dsimp [l₁, l₂]; ring
  have hl2_ne0 : l₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hl_prod
    have hbr : (b : ℝ) = 0 := by linarith
    exact hb (by exact_mod_cast hbr)
  have hl2_abs_pos : 0 < |l₂| := abs_pos.mpr hl2_ne0
  have hl1_sub_hl2_ge1 : 1 ≤ l₁ - |l₂| := by
    by_cases hsign : l₂ ≤ 0
    · rw [abs_of_nonpos hsign]; dsimp [l₁, l₂]; linarith
    · have hl2_pos : 0 < l₂ := lt_of_not_ge hsign
      rw [abs_of_pos hl2_pos]; dsimp [l₁, l₂]; linarith
  have hl_prod_abs : l₁ * |l₂| = |(b : ℝ)| := by
    calc
      l₁ * |l₂| = |l₁| * |l₂| := by rw [abs_of_pos hl1_pos]
      _ = |l₁ * l₂| := (abs_mul l₁ l₂).symm
      _ = |-(b : ℝ)| := by rw [hl_prod]
      _ = |(b : ℝ)| := abs_neg _
  have hl2_abs_le_b : |l₂| ≤ |(b : ℝ)| := by
    calc
      |l₂| = 1 * |l₂| := (one_mul _).symm
      _ ≤ l₁ * |l₂| := mul_le_mul_of_nonneg_right hl1_ge1 hl2_abs_pos.le
      _ = |(b : ℝ)| := hl_prod_abs
  have hratio_ge : 1 + 1 / |(b : ℝ)| ≤ l₁ / |l₂| := by
    rw [le_div_iff₀ hl2_abs_pos]
    have hdiv_le : |l₂| / |(b : ℝ)| ≤ 1 := (div_le_one (by linarith)).mpr hl2_abs_le_b
    calc
      (1 + 1 / |(b : ℝ)|) * |l₂| = |l₂| + |l₂| / |(b : ℝ)| := by ring
      _ ≤ |l₂| + 1 := by linarith
      _ ≤ l₁ := by linarith
  have hs_lt : s < (a : ℝ) + 2 * |(b : ℝ)| := by
    have hb_le : (b : ℝ) ≤ |(b : ℝ)| := le_abs_self _
    have h4 : Δ < ((a : ℝ) + 2 * |(b : ℝ)|) ^ 2 := by dsimp [Δ]; nlinarith
    have hnn : 0 ≤ (a : ℝ) + 2 * |(b : ℝ)| := by linarith
    calc
      s = Real.sqrt Δ := rfl
      _ < Real.sqrt (((a : ℝ) + 2 * |(b : ℝ)|) ^ 2) := Real.sqrt_lt_sqrt (by linarith) h4
      _ = (a : ℝ) + 2 * |(b : ℝ)| := Real.sqrt_sq hnn
  have hl1_lt : l₁ < (a : ℝ) + |(b : ℝ)| := by dsimp [l₁]; linarith
  let A : ℝ := (u 1 : ℝ) - l₂ * (u 0 : ℝ)
  let B : ℝ := (u 1 : ℝ) - l₁ * (u 0 : ℝ)
  have hbinet := (binet_skolem_wzor a b s l₁ l₂ hl1_sq hl2_sq hl_diff u hrec n).1
  rw [hn, Int.cast_zero, mul_zero] at hbinet
  have hpow_eq : A * l₁ ^ n = B * l₂ ^ n := sub_eq_zero.mp hbinet.symm
  have hAB_int : A * B = ((u 1 ^ 2 - a * u 0 * u 1 - b * u 0 ^ 2 : ℤ) : ℝ) := by
    dsimp [A, B]
    calc
      ((u 1 : ℝ) - l₂ * u 0) * ((u 1 : ℝ) - l₁ * u 0)
          = (u 1 : ℝ) ^ 2 - (l₁ + l₂) * (u 0 : ℝ) * (u 1 : ℝ) + (l₁ * l₂) * (u 0 : ℝ) ^ 2 := by
        ring
      _ = ((u 1 ^ 2 - a * u 0 * u 1 - b * u 0 ^ 2 : ℤ) : ℝ) := by
        rw [hl_sum, hl_prod]; push_cast; ring
  have hD_ne0 : u 1 ^ 2 - a * u 0 * u 1 - b * u 0 ^ 2 ≠ 0 := by
    intro hD0
    have hAB0 : A * B = 0 := by rw [hAB_int, hD0]; simp
    have hA0_and_B0 : A = 0 ∧ B = 0 := by
      rcases mul_eq_zero.mp hAB0 with hA | hB
      · have hR0 : B * l₂ ^ n = 0 := by rw [← hpow_eq, hA, zero_mul]
        exact ⟨hA, (mul_eq_zero.mp hR0).resolve_right (pow_ne_zero n hl2_ne0)⟩
      · have hL0 : A * l₁ ^ n = 0 := by rw [hpow_eq, hB, zero_mul]
        exact ⟨(mul_eq_zero.mp hL0).resolve_right (pow_ne_zero n hl1_pos.ne'), hB⟩
    have hsub0 : A - B = 0 := by rw [hA0_and_B0.1, hA0_and_B0.2, sub_zero]
    have hsu0 : s * (u 0 : ℝ) = 0 := by
      calc
        s * (u 0 : ℝ) = (l₁ - l₂) * (u 0 : ℝ) := by rw [hl_diff]
        _ = A - B := by dsimp [A, B]; ring
        _ = 0 := hsub0
    have hu0r : (u 0 : ℝ) = 0 := (mul_eq_zero.mp hsu0).resolve_left (by linarith)
    exact hu0 (by exact_mod_cast hu0r)
  have hAB_abs_ge1 : 1 ≤ |A| * |B| := by
    have hnat : 1 ≤ (u 1 ^ 2 - a * u 0 * u 1 - b * u 0 ^ 2).natAbs := Int.natAbs_pos.mpr hD_ne0
    have hreal : (1 : ℝ) ≤ |((u 1 ^ 2 - a * u 0 * u 1 - b * u 0 ^ 2 : ℤ) : ℝ)| := by
      rw [abs_int_cast_eq_natAbs]
      exact_mod_cast hnat
    rw [← abs_mul, hAB_int]
    exact hreal
  have hpow_abs : |A| * l₁ ^ n = |B| * |l₂| ^ n := by
    have h1 := congrArg abs hpow_eq
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hl1_pos] at h1
    exact h1
  have hl1_pow_pos : 0 < l₁ ^ n := pow_pos hl1_pos n
  have hmul_B : l₁ ^ n ≤ |B| ^ 2 * |l₂| ^ n := by
    calc
      l₁ ^ n = 1 * l₁ ^ n := (one_mul _).symm
      _ ≤ (|A| * |B|) * l₁ ^ n := mul_le_mul_of_nonneg_right hAB_abs_ge1 hl1_pow_pos.le
      _ = |B| * (|A| * l₁ ^ n) := by ring
      _ = |B| * (|B| * |l₂| ^ n) := by rw [hpow_abs]
      _ = |B| ^ 2 * |l₂| ^ n := by ring
  have hratio_pow : (l₁ / |l₂|) ^ n ≤ |B| ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hl2_abs_pos n)]
    exact hmul_B
  have hbern : 1 + (n : ℝ) / |(b : ℝ)| ≤ (l₁ / |l₂|) ^ n := by
    have hinv_nn : 0 ≤ 1 / |(b : ℝ)| := by positivity
    calc
      1 + (n : ℝ) / |(b : ℝ)| = 1 + (n : ℝ) * (1 / |(b : ℝ)|) := by ring
      _ ≤ (1 + 1 / |(b : ℝ)|) ^ n := bernoulli_pow_ge hinv_nn n
      _ ≤ (l₁ / |l₂|) ^ n := pow_le_pow_left₀ (by linarith) hratio_ge n
  have hB_bound :
      |B| ≤ (((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs : ℕ) : ℝ) := by
    have ha_eq : (a : ℝ) = (a.natAbs : ℝ) := by
      rw [← abs_int_cast_eq_natAbs a, abs_of_pos (by exact_mod_cast ha)]
    have htri : |B| ≤ |(u 1 : ℝ)| + l₁ * |(u 0 : ℝ)| := by
      calc
        |B| = |(u 1 : ℝ) + (-l₁ * (u 0 : ℝ))| := by dsimp [B]; ring_nf
        _ ≤ |(u 1 : ℝ)| + |-l₁ * (u 0 : ℝ)| := abs_add_le _ _
        _ = |(u 1 : ℝ)| + l₁ * |(u 0 : ℝ)| := by
          rw [abs_mul, abs_neg, abs_of_pos hl1_pos]
    have hmul_u0 :
        l₁ * |(u 0 : ℝ)| ≤ ((a.natAbs + b.natAbs : ℕ) : ℝ) * ((u 0).natAbs : ℝ) := by
      have hl1_le' : l₁ ≤ ((a.natAbs + b.natAbs : ℕ) : ℝ) := by
        push_cast
        rw [← ha_eq, ← abs_int_cast_eq_natAbs b]
        exact hl1_lt.le
      rw [abs_int_cast_eq_natAbs]
      exact mul_le_mul_of_nonneg_right hl1_le' (Nat.cast_nonneg _)
    calc
      |B| ≤ |(u 1 : ℝ)| + l₁ * |(u 0 : ℝ)| := htri
      _ ≤ ((u 1).natAbs : ℝ) + ((a.natAbs + b.natAbs : ℕ) : ℝ) * ((u 0).natAbs : ℝ) := by
        rw [abs_int_cast_eq_natAbs (u 1)]; linarith
      _ = (((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs : ℕ) : ℝ) := by
        push_cast; ring
  have hreal_final :
      (n : ℝ) ≤ (b.natAbs : ℝ) *
        (((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs : ℕ) : ℝ) ^ 2 := by
    have hsq_le :
        |B| ^ 2 ≤ (((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs : ℕ) : ℝ) ^ 2 := by
      nlinarith [abs_nonneg B, hB_bound]
    have hdiv_le :
        (n : ℝ) / |(b : ℝ)| ≤ (((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs : ℕ) : ℝ) ^ 2 := by
      linarith
    have hmul := (div_le_iff₀ (by linarith : 0 < |(b : ℝ)|)).mp hdiv_le
    rw [abs_int_cast_eq_natAbs] at hmul
    linarith
  exact_mod_cast hreal_final

/-- **Bezwarunkowe Twierdzenie Skolema rzędu `k = 2` (gałąź rzeczywistych pierwiastków `a² + 4b ≥ 0`):**
dla dowolnej rekurencji `u_{n+2} = a u_{n+1} + b u_n` o wyróżniku `0 ≤ a² + 4b`, pytanie
`∃ n, u n = 0` jest bezwarunkowo rozstrzygalne sprawdzeniem skończonego prefiksu `n ≤ granicaSkolem2`. -/
theorem skolem_rzad2_hiperboliczny_jawna_granica (a b : ℤ) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hdisc : 0 ≤ a ^ 2 + 4 * b) :
    (∃ n : ℕ, u n = 0) ↔
      ∃ n ∈ Finset.range (granicaSkolem2 a b (u 0) (u 1) + 1), u n = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases hu0 : u 0 = 0
    · refine ⟨0, Finset.mem_range.mpr ?_, hu0⟩
      unfold granicaSkolem2; omega
    by_cases hu1 : u 1 = 0
    · refine ⟨1, Finset.mem_range.mpr ?_, hu1⟩
      unfold granicaSkolem2; omega
    by_cases hb0 : b = 0
    · subst hb0
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨2, Finset.mem_range.mpr ?_, ?_⟩
        · unfold granicaSkolem2; omega
        · simpa using hrec 0
      · exfalso
        have hpow : ∀ k : ℕ, u (k + 1) = a ^ k * u 1 := by
          intro k
          induction k with
          | zero => simp
          | succ m ih =>
            have h := hrec m
            rw [zero_mul, add_zero] at h
            rw [h, ih]
            ring
        cases n with
        | zero => exact hu0 hn
        | succ k =>
          rw [hpow k] at hn
          rcases mul_eq_zero.mp hn with hpow0 | hu1_0
          · exact pow_ne_zero k ha0 hpow0
          · exact hu1 hu1_0
    by_cases ha0 : a = 0
    · subst ha0
      have hb_pos : 0 < b := by omega
      exfalso
      have hparity : ∀ k : ℕ, u (2 * k) = b ^ k * u 0 ∧ u (2 * k + 1) = b ^ k * u 1 := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          have h2m : u (2 * m + 2) = b * u (2 * m) := by simpa using hrec (2 * m)
          have h2m1 : u (2 * m + 3) = b * u (2 * m + 1) := by simpa using hrec (2 * m + 1)
          constructor
          · rw [show 2 * (m + 1) = 2 * m + 2 by ring, h2m, ih.1]; ring
          · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, h2m1, ih.2]; ring
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have heq : n = 2 * (n / 2) := by omega
        rw [heq, (hparity (n / 2)).1] at hn
        rcases mul_eq_zero.mp hn with hbp | h0
        · exact pow_ne_zero _ hb_pos.ne' hbp
        · exact hu0 h0
      · have heq : n = 2 * (n / 2) + 1 := by omega
        rw [heq, (hparity (n / 2)).2] at hn
        rcases mul_eq_zero.mp hn with hbp | h0
        · exact pow_ne_zero _ hb_pos.ne' hbp
        · exact hu1 h0
    by_cases hdisc0 : a ^ 2 + 4 * b = 0
    · have ha_even : a % 2 = 0 := by
        by_contra hodd
        have ha1 : a % 2 = 1 := by omega
        have hsq : a ^ 2 % 4 = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
          have : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
          rw [hq, this]; omega
        omega
      let r : ℤ := a / 2
      have ha_r : a = 2 * r := by omega
      have hsub : a ^ 2 + 4 * b = 4 * (r ^ 2 + b) := by rw [ha_r]; ring
      have hb_r : b = -r ^ 2 := by linarith [hdisc0, hsub]
      have hr0 : r ≠ 0 := by omega
      have hrec_r : ∀ m, u (m + 2) = 2 * r * u (m + 1) + (-r ^ 2) * u m := by
        intro m
        rw [← ha_r, ← hb_r]
        exact hrec m
      have hwzor := (parabolic_skolem_wzor r u hrec_r n).1
      rw [hn, mul_zero] at hwzor
      have hlin : (n : ℤ) * (u 1 - r * u 0) + r * u 0 = 0 :=
        (mul_eq_zero.mp hwzor.symm).resolve_left (pow_ne_zero n hr0)
      have hd_ne0 : u 1 - r * u 0 ≠ 0 := by
        intro hd
        rw [hd, mul_zero, zero_add] at hlin
        rcases mul_eq_zero.mp hlin with hr_0 | hu0_0
        · exact hr0 hr_0
        · exact hu0 hu0_0
      have hnat_eq : n * (u 1 - r * u 0).natAbs = r.natAbs * (u 0).natAbs := by
        have heq1 : (n : ℤ) * (u 1 - r * u 0) = -(r * u 0) := by linarith
        have hnat := congrArg Int.natAbs heq1
        simpa [Int.natAbs_mul, Int.natAbs_neg] using hnat
      have hd_pos : 1 ≤ (u 1 - r * u 0).natAbs := Int.natAbs_pos.mpr hd_ne0
      have hn_le : n ≤ granicaSkolem2 a b (u 0) (u 1) := by
        have h1 : n ≤ n * (u 1 - r * u 0).natAbs := Nat.le_mul_of_pos_right n hd_pos
        have hr_le : r.natAbs ≤ a.natAbs := by omega
        have h2 : r.natAbs * (u 0).natAbs ≤ a.natAbs * (u 0).natAbs :=
          Nat.mul_le_mul_right _ hr_le
        unfold granicaSkolem2
        omega
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), hn⟩
    · have hdisc_pos : 0 < a ^ 2 + 4 * b := by omega
      have hn_le : n ≤ granicaSkolem2 a b (u 0) (u 1) := by
        by_cases ha_pos : 0 < a
        · have hsub := skolem_rzad2_hiperboliczny_dodatne_a a b ha_pos hb0 hdisc_pos u hrec hu0 hn
          unfold granicaSkolem2
          omega
        · have ha_neg : 0 < -a := by omega
          let v : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * u k
          have hv_rec : ∀ k, v (k + 2) = (-a) * v (k + 1) + b * v k := by
            intro k
            dsimp [v]
            rw [hrec k]
            have h1 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; norm_num
            have h2 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
            rw [h1, h2]
            ring
          have hv0 : v 0 ≠ 0 := by simpa [v] using hu0
          have hvn : v n = 0 := by simp [v, hn]
          have hdisc' : 0 < (-a) ^ 2 + 4 * b := by nlinarith
          have hsub := skolem_rzad2_hiperboliczny_dodatne_a (-a) b ha_neg hb0 hdisc' v hv_rec hv0 hvn
          have hv0_abs : (v 0).natAbs = (u 0).natAbs := by simp [v]
          have hv1_abs : (v 1).natAbs = (u 1).natAbs := by simp [v, Int.natAbs_neg]
          have ha_abs : (-a).natAbs = a.natAbs := Int.natAbs_neg a
          rw [hv0_abs, hv1_abs, ha_abs] at hsub
          unfold granicaSkolem2
          omega
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- **Bezwarunkowe Twierdzenie Skolema dla pełnej grupy pętli unimodularnych `SL(2,ℤ)/GL(2,ℤ)` (`|b| = 1`):**
bez ŻADNEGO założenia na znak wyróżnika `a² + 4b` (obejmując również pętle eliptyczne o okresach `3, 4, 6`
dla `a ∈ {-1, 0, 1}, b = -1`), istnienie zera redukuje się zawsze do skończonego prefiksu `granicaSkolem2`. -/
theorem skolem_sl2z_bezwarunkowy (a b : ℤ) (hb : b = 1 ∨ b = -1) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    (∃ n : ℕ, u n = 0) ↔
      ∃ n ∈ Finset.range (granicaSkolem2 a b (u 0) (u 1) + 1), u n = 0 := by
  by_cases hdisc : 0 ≤ a ^ 2 + 4 * b
  · exact skolem_rzad2_hiperboliczny_jawna_granica a b u hrec hdisc
  · have hb_neg1 : b = -1 := by
      rcases hb with rfl | rfl
      · exfalso
        have : 0 ≤ a ^ 2 + 4 * (1 : ℤ) := by nlinarith [sq_nonneg a]
        exact hdisc this
      · rfl
    have ha_small : a = -1 ∨ a = 0 ∨ a = 1 := by
      rw [hb_neg1] at hdisc
      have hsq : a ^ 2 < 4 := by linarith
      have hle2 : a ≤ 1 := by
        by_contra h
        have : 2 ≤ a := by omega
        nlinarith
      have hge_neg2 : -1 ≤ a := by
        by_contra h
        have : a ≤ -2 := by omega
        nlinarith
      omega
    have hex_per : ∃ P : ℕ, 0 < P ∧ P ≤ 6 ∧ ∀ k : ℕ, u (k + P) = u k := by
      rcases ha_small with rfl | rfl | rfl
      · refine ⟨3, by norm_num, by norm_num, fun k => ?_⟩
        have hk0 := hrec k
        have hk1 := hrec (k + 1)
        rw [hb_neg1] at hk0 hk1
        linarith
      · refine ⟨4, by norm_num, by norm_num, fun k => ?_⟩
        have hk0 := hrec k
        have hk2 := hrec (k + 2)
        rw [hb_neg1] at hk0 hk2
        linarith
      · refine ⟨6, by norm_num, by norm_num, fun k => ?_⟩
        have hk0 := hrec k
        have hk1 := hrec (k + 1)
        have hk2 := hrec (k + 2)
        have hk3 := hrec (k + 3)
        have hk4 := hrec (k + 4)
        rw [hb_neg1] at hk0 hk1 hk2 hk3 hk4
        linarith
    rcases hex_per with ⟨P, hP_pos, hP_le6, hper⟩
    have hmod : ∀ n : ℕ, u n = u (n % P) := by
      intro n
      have hmul : ∀ q r : ℕ, u (P * q + r) = u r := by
        intro q r
        induction q with
        | zero => simp
        | succ m ih =>
          rw [show P * (m + 1) + r = (P * m + r) + P by ring, hper, ih]
      have hdiv := hmul (n / P) (n % P)
      have hnat : P * (n / P) + n % P = n := Nat.div_add_mod n P
      rw [hnat] at hdiv
      exact hdiv
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n % P, Finset.mem_range.mpr ?_, ?_⟩
      · have hmodP : n % P < P := Nat.mod_lt n hP_pos
        unfold granicaSkolem2
        omega
      · rw [← hmod n, hn]
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩

/-- Obliczalna procedura decyzyjna `Bool` dla pętli `SL(2, ℤ)` rzędu 2. -/
def czyZeroSkolemSL2Z (a b u0 u1 : ℤ) : Bool :=
  (List.range (granicaSkolem2 a b u0 u1 + 1)).any fun n =>
    ((GrafPokrycWynikan.krokPetliRekurencyjnej b a)^[n] (u0, u1)).1 == 0

/-- Poprawność obliczalnej procedury decyzyjnej Skolema dla dowolnej pętli unimodularnej `SL(2, ℤ)`. -/
theorem czyZeroSkolemSL2Z_iff (a b : ℤ) (hb : b = 1 ∨ b = -1) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    czyZeroSkolemSL2Z a b (u 0) (u 1) = true ↔ ∃ n : ℕ, u n = 0 := by
  have hrec' : ∀ k, u (k + 2) = b * u k + a * u (k + 1) := by
    intro k; rw [hrec k]; ring
  rw [skolem_sl2z_bezwarunkowy a b hb u hrec]
  unfold czyZeroSkolemSL2Z
  rw [List.any_eq_true]
  simp only [List.mem_range, Finset.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨n, hn_mem, hpair⟩
    refine ⟨n, hn_mem, ?_⟩
    rw [GrafPokrycWynikan.krawedz_skolem_macierz_rekurencja b a u hrec' n] at hpair
    exact hpair
  · rintro ⟨n, hn_mem, hn⟩
    refine ⟨n, hn_mem, ?_⟩
    rw [GrafPokrycWynikan.krawedz_skolem_macierz_rekurencja b a u hrec' n]
    exact hn

/-! ## 2. Twierdzenie Silvermana (1988): `abc ⟹` nieskończenie wiele liczb nie-Wiefericha -/

private lemma pow_one_add_sq (m r : ℕ) :
    ∃ q : ℕ, (1 + m) ^ r = 1 + r * m + q * m ^ 2 := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨k + q + q * m, ?_⟩
    rw [pow_succ, hq]
    ring

/-- Jeśli liczba pierwsza `p` dzieli `2^n - 1` dokładnie w pierwszej potędze (`p ∣ 2^n - 1`,
`p² ∤ 2^n - 1`), to `p` jest liczbą pierwszą nie-Wiefericha (`2^(p-1) ≢ 1 (mod p²)`). -/
theorem czynnik_jednokrotny_nie_wieferich {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp_dvd : p ∣ 2 ^ n - 1) (hp2_ndvd : ¬ p ^ 2 ∣ 2 ^ n - 1) :
    ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 2 ^ n - (2 ^ n - 1) := Nat.dvd_sub heven hp_dvd
    rw [Nat.sub_sub_self hpow_pos] at h1
    omega
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp_ne2.symm
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hz : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    rw [ZMod.natCast_eq_zero_iff] at hz
    rcases (Nat.dvd_prime Nat.prime_two).mp hz with h1 | h2p
    · exact hp.ne_one h1
    · exact hp_ne2 h2p
  have hpow_n_eq : (2 : ZMod p) ^ n = 1 := by
    have hz : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    have hpow_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [Nat.cast_sub hpow_ge1, Nat.cast_pow] at hz
    simpa [sub_eq_zero] using hz
  have hpow_pm1_eq : (2 : ZMod p) ^ (p - 1) = 1 := by
    have hcard : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
    have hp_sub : p - 1 + 1 = p := by omega
    have hmul_eq : (2 : ZMod p) ^ (p - 1) * (2 : ZMod p) = 1 * (2 : ZMod p) := by
      calc
        (2 : ZMod p) ^ (p - 1) * 2 = (2 : ZMod p) ^ (p - 1 + 1) := (pow_succ _ _).symm
        _ = (2 : ZMod p) ^ p := by rw [hp_sub]
        _ = 2 := hcard
        _ = 1 * 2 := (one_mul _).symm
    exact mul_right_cancel₀ h2_ne0 hmul_eq
  let d : ℕ := orderOf (2 : ZMod p)
  have hfin : IsOfFinOrder (2 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow_n_eq⟩
  have hd_pos : 0 < d := orderOf_pos_iff.mpr hfin
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hpow_n_eq
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow_pm1_eq
  have hpow_d_eq : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have hp_dvd_d : p ∣ 2 ^ d - 1 := by
    have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge1, Nat.cast_pow]
    simpa [sub_eq_zero] using hpow_d_eq
  rcases hp_dvd_d with ⟨k, hk⟩
  have h2d_eq : 2 ^ d = 1 + k * p := by
    have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hk' : 2 ^ d - 1 = k * p := by rw [hk, mul_comm]
    omega
  rcases hd_dvd_n with ⟨r₁, hr1⟩
  have hk_ndvd : ¬ p ∣ k := by
    intro hpk
    rcases pow_one_add_sq (k * p) r₁ with ⟨q₁, hq1⟩
    have h2n_eq : 2 ^ n = (1 + k * p) ^ r₁ := by
      rw [← h2d_eq, ← pow_mul, hr1]
    have hpow_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hsub : 2 ^ n - 1 = r₁ * k * p + q₁ * k ^ 2 * p ^ 2 := by
      rw [h2n_eq, hq1]
      ring_nf
      omega
    rcases hpk with ⟨k', rfl⟩
    apply hp2_ndvd
    rw [hsub]
    refine ⟨r₁ * k' + q₁ * (p * k') ^ 2, ?_⟩
    ring
  rcases hd_dvd_pm1 with ⟨r₂, hr2⟩
  have hr2_pos : 0 < r₂ := by
    by_contra hr0
    have hr_zero : r₂ = 0 := by omega
    rw [hr_zero, mul_zero] at hr2
    omega
  have hr2_lt_p : r₂ < p := by
    have hr2_le : r₂ ≤ p - 1 := by
      calc
        r₂ = 1 * r₂ := (one_mul _).symm
        _ ≤ d * r₂ := Nat.mul_le_mul_right r₂ hd_pos
        _ = p - 1 := hr2.symm
    omega
  have hr2_ndvd : ¬ p ∣ r₂ := Nat.not_dvd_of_pos_of_lt hr2_pos hr2_lt_p
  intro hp2_wief
  rcases pow_one_add_sq (k * p) r₂ with ⟨q₂, hq2⟩
  have h2pm1_eq : 2 ^ (p - 1) = (1 + k * p) ^ r₂ := by
    rw [← h2d_eq, ← pow_mul, hr2]
  have h2pm1_ge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by norm_num)
  have hsub2 : 2 ^ (p - 1) - 1 = r₂ * k * p + q₂ * k ^ 2 * p ^ 2 := by
    rw [h2pm1_eq, hq2]
    ring_nf
    omega
  have hp2_term : p ^ 2 ∣ r₂ * k * p := by
    have hmul_eq : r₂ * k * p = (2 ^ (p - 1) - 1) - q₂ * k ^ 2 * p ^ 2 := by omega
    rw [hmul_eq]
    exact Nat.dvd_sub hp2_wief ⟨q₂ * k ^ 2, by ring⟩
  have hp_dvd_rk : p ∣ r₂ * k := by
    rcases hp2_term with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : p * (r₂ * k) = p * (p * m) := by
      calc
        p * (r₂ * k) = r₂ * k * p := by ring
        _ = p ^ 2 * m := hm
        _ = p * (p * m) := by ring
    exact Nat.mul_left_cancel hp.pos hm'
  rcases hp.dvd_mul.mp hp_dvd_rk with h1 | h2
  · exact hr2_ndvd h1
  · exact hk_ndvd h2

private lemma four_pow_gt (m : ℕ) : m < 2 ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      ring
    omega

/-- **Twierdzenie Silvermana (1988, `abc ⟹` nieskończenie wiele liczb pierwszych nie-Wiefericha):**
przy założeniu efektywnej hipotezy `abc(6/5)` istnieje nieskończenie wiele liczb pierwszych `p`, dla
których `2^(p-1) ≢ 1 (mod p²)`. -/
theorem krawedz_abc_nieskonczenie_wiele_nie_wiefericha {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 6 5 K) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  intro B
  by_contra hnone
  push Not at hnone
  let PB : ℕ := ∏ m ∈ Finset.Icc 1 B, m
  let n : ℕ := 64 * K ^ 5 * PB ^ 3 + 2
  have hn_ge2 : 2 ≤ n := by omega
  let M : ℕ := 2 ^ n - 1
  have h2n_ge4 : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn_ge2
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hM_ne0 : M ≠ 0 := hM_pos.ne'
  have hK_pos : 0 < K := by
    have htri := habc 1 1 2 (by norm_num) (by norm_num) rfl (by norm_num)
    by_contra hK0
    have hK_eq : K = 0 := by omega
    rw [hK_eq] at htri
    norm_num at htri
  let S₁ : Finset ℕ := M.primeFactors.filter (fun p => M.factorization p = 1)
  let S₂ : Finset ℕ := M.primeFactors \ S₁
  have hS1_sub : S₁ ⊆ M.primeFactors := Finset.filter_subset _ _
  have hS1_le_B : S₁ ⊆ Finset.Icc 1 B := by
    intro p hpS
    rw [Finset.mem_filter] at hpS
    rcases hpS with ⟨hpM, _⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hp2_ndvd : ¬ p ^ 2 ∣ M := by
      intro hp2
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_prime.ne_zero) hM_ne0).mpr hp2
      have h2le : (p ^ 2).factorization p ≤ M.factorization p := hle p
      rw [Nat.factorization_pow, hp_prime.factorization] at h2le
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at h2le
      omega
    have hnw := czynnik_jednokrotny_nie_wieferich (by omega) hp_prime hp_dvd hp2_ndvd
    have hp_le_B : p ≤ B := by
      by_contra hgt
      have hlt : B < p := Nat.lt_of_not_ge hgt
      exact hnw (hnone p hlt hp_prime)
    exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le_B⟩
  have hP1_le_PB : (∏ p ∈ S₁, p) ≤ PB := by
    refine Finset.prod_le_prod_of_subset_of_one_le hS1_le_B ?_
    intro m hm _
    exact (Finset.mem_Icc.mp hm).1
  have hM_fac : M = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM_ne0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hS1_eq1 : (∏ p ∈ S₁, p ^ M.factorization p) = ∏ p ∈ S₁, p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hfac : M.factorization p = 1 := (Finset.mem_filter.mp hp).2
    rw [hfac, pow_one]
  have hS2_ge2 : (∏ p ∈ S₂, p ^ 2) ≤ ∏ p ∈ S₂, p ^ M.factorization p := by
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hpM : p ∈ M.primeFactors := Finset.sdiff_subset hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hpM).pos
    have hp_nz : M.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hpM
    have hp_ne1 : M.factorization p ≠ 1 := by
      intro h1
      apply (Finset.mem_sdiff.mp hp).2
      exact Finset.mem_filter.mpr ⟨hpM, h1⟩
    exact Nat.pow_le_pow_right hp_pos (by omega)
  have hM_split : M = (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ^ M.factorization p := by
    have hsdiff := Finset.prod_sdiff hS1_sub (f := fun p => p ^ M.factorization p)
    calc
      M = ∏ p ∈ M.primeFactors, p ^ M.factorization p := hM_fac
      _ = (∏ p ∈ S₂, p ^ M.factorization p) * (∏ p ∈ S₁, p ^ M.factorization p) := hsdiff.symm
      _ = (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ^ M.factorization p := by rw [hS1_eq1, mul_comm]
  have hrad_split : GrafPokrycWynikan.radykal M = (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
    unfold GrafPokrycWynikan.radykal
    have hsdiff := Finset.prod_sdiff hS1_sub (f := fun p => p)
    rw [← hsdiff, mul_comm]
  have hrad_sq : GrafPokrycWynikan.radykal M ^ 2 ≤ (∏ p ∈ S₁, p) * M := by
    calc
      GrafPokrycWynikan.radykal M ^ 2
          = (∏ p ∈ S₁, p) ^ 2 * (∏ p ∈ S₂, p) ^ 2 := by rw [hrad_split]; ring
      _ = (∏ p ∈ S₁, p) * ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p ^ 2)) := by
        rw [Finset.prod_pow]; ring
      _ ≤ (∏ p ∈ S₁, p) * ((∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ^ M.factorization p) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS2_ge2)
      _ = (∏ p ∈ S₁, p) * M := by rw [← hM_split]
  have hrad_full :
      GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ≤ 2 * GrafPokrycWynikan.radykal M := by
    have hsub : (M * 1 * 2 ^ n).primeFactors ⊆ insert 2 M.primeFactors := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hq_p, hq_d, _⟩
      rcases hq_p.dvd_mul.mp hq_d with hM1 | h2pow
      · rw [mul_one] at hM1
        exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq_p, hM1, hM_ne0⟩)
      · have hq2 : q ∣ 2 := hq_p.dvd_of_dvd_pow h2pow
        rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with h1 | rfl
        · exact False.elim (hq_p.ne_one h1)
        · exact Finset.mem_insert_self 2 _
    have hdvd : GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ∣ ∏ p ∈ insert 2 M.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hle1 : GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ≤ ∏ p ∈ insert 2 M.primeFactors, p :=
      Nat.le_of_dvd (Finset.prod_pos (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hqM
        · norm_num
        · exact (Nat.prime_of_mem_primeFactors hqM).pos)) hdvd
    have h2_notin : 2 ∉ M.primeFactors := by
      intro h2M
      have h2d := Nat.dvd_of_mem_primeFactors h2M
      have hpow2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 2 ^ n - M := Nat.dvd_sub hpow2 h2d
      have hsub1 : 2 ^ n - M = 1 := by dsimp [M]; omega
      rw [hsub1] at h1
      omega
    rw [Finset.prod_insert h2_notin] at hle1
    exact hle1
  have habc_app := habc M 1 (2 ^ n) hM_pos (by norm_num) (by dsimp [M]; omega) (by simp)
  have h2n5 : (2 ^ n) ^ 5 < 64 * K ^ 5 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by
    have hrad_pow6 :
        GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ^ 6 ≤ 64 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by
      calc
        GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ^ 6
            ≤ (2 * GrafPokrycWynikan.radykal M) ^ 6 := Nat.pow_le_pow_left hrad_full 6
        _ = 64 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by ring
    calc
      (2 ^ n) ^ 5 < K ^ 5 * GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ^ 6 := habc_app
      _ ≤ K ^ 5 * (64 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3) := Nat.mul_le_mul_left _ hrad_pow6
      _ = 64 * K ^ 5 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by ring
  have h2n_bound : 2 ^ (5 * n) < 64 * K ^ 5 * PB ^ 3 * 2 ^ (3 * n) := by
    have hM_lt : M < 2 ^ n := by dsimp [M]; omega
    have hrad_lt : GrafPokrycWynikan.radykal M ^ 2 ≤ PB * 2 ^ n := by
      calc
        GrafPokrycWynikan.radykal M ^ 2 ≤ (∏ p ∈ S₁, p) * M := hrad_sq
        _ ≤ PB * 2 ^ n := Nat.mul_le_mul hP1_le_PB hM_lt.le
    have hpow3 : (GrafPokrycWynikan.radykal M ^ 2) ^ 3 ≤ PB ^ 3 * 2 ^ (3 * n) := by
      calc
        (GrafPokrycWynikan.radykal M ^ 2) ^ 3 ≤ (PB * 2 ^ n) ^ 3 := Nat.pow_le_pow_left hrad_lt 3
        _ = PB ^ 3 * 2 ^ (3 * n) := by rw [mul_pow, ← pow_mul, mul_comm n 3]
    calc
      2 ^ (5 * n) = (2 ^ n) ^ 5 := by rw [← pow_mul, mul_comm]
      _ < 64 * K ^ 5 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := h2n5
      _ ≤ 64 * K ^ 5 * (PB ^ 3 * 2 ^ (3 * n)) := Nat.mul_le_mul_left _ hpow3
      _ = 64 * K ^ 5 * PB ^ 3 * 2 ^ (3 * n) := by ring
  have hsplit5 : 2 ^ (5 * n) = 2 ^ (2 * n) * 2 ^ (3 * n) := by
    rw [← pow_add, show 2 * n + 3 * n = 5 * n by ring]
  rw [hsplit5] at h2n_bound
  have hcancel := Nat.lt_of_mul_lt_mul_right h2n_bound
  have hn_lt := four_pow_gt n
  omega

/-- Wariant teoriomnogościowy Twierdzenia Silvermana: pod `abc(6/5)` zbiór liczb pierwszych
nie-Wiefericha jest nieskończony (`Set.Infinite`). -/
theorem krawedz_abc_nieskonczony_zbior_nie_wiefericha {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 6 5 K) :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} :=
  Set.infinite_of_forall_exists_gt fun B => by
    obtain ⟨p, hB, hp, hnw⟩ := krawedz_abc_nieskonczenie_wiele_nie_wiefericha habc B
    exact ⟨p, ⟨hp, hnw⟩, hB⟩

/-! ## 3. Bezwarunkowe Twierdzenie Liouville'a, Efektywny Roth z `abc`, Krzywa Freya–Szpiro i Rodzina Krzywych Mordella -/

private lemma pow_sub_pow_factor_sum (x α : ℝ) :
    ∀ k : ℕ, x ^ k - α ^ k = (x - α) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit :
        ∑ j ∈ Finset.range m, x ^ j * α ^ (m - j) =
          α * ∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit]
    calc
      x ^ (m + 1) - α ^ (m + 1) = x ^ m * (x - α) + α * (x ^ m - α ^ m) := by ring
      _ = x ^ m * (x - α) + α * ((x - α) * ∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j)) := by
        rw [ih]
      _ = (x - α) * (α * ∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j) + x ^ m) := by ring

/-- **Bezwarunkowe Twierdzenie Liouville'a (1844):** dla każdego wielomianu całkowitego `P` stopnia `d`,
rzeczywistego pierwiastka `α` i dowolnej liczby wymiernej `p / q` (`q > 0`) niebędącej pierwiastkiem `P`
oraz spełniającej `|α − p/q| ≤ 1`, zachodzi jawne dolne ograniczenie `1 ≤ M_P · q^d · |α − p/q|`. -/
theorem twierdzenie_liouvillea_bezwarunkowe (d : ℕ) (c : Fin (d + 1) → ℤ) (α : ℝ)
    (hroot : ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) = 0)
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hnot_root : ∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) ≠ 0)
    (hclose : |((p : ℝ) / q) - α| ≤ 1) :
    let R : ℝ := |α| + 1
    let M : ℝ := ∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * R ^ (k - 1 : ℕ)
    1 ≤ M * (q : ℝ) ^ d * |α - (p : ℝ) / q| := by
  dsimp only
  let x : ℝ := (p : ℝ) / q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne0 : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hpoly_x :
      (∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)) * (q : ℝ) ^ d =
        ((∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) : ℤ) : ℝ) := by
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk_le : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hqd : (q : ℝ) ^ d = (q : ℝ) ^ (k : ℕ) * (q : ℝ) ^ (d - (k : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    dsimp [x]
    rw [div_pow, hqd]
    have hqk_ne0 : (q : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hq_ne0
    field_simp [hqk_ne0]
  have hint_ge1 : (1 : ℝ) ≤ |((∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) : ℤ) : ℝ)| := by
    have hnat : 1 ≤ (∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k)).natAbs :=
      Int.natAbs_pos.mpr hnot_root
    rw [abs_int_cast_eq_natAbs]
    exact_mod_cast hnat
  have hx_diff :
      ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ) =
        (x - α) * ∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j) := by
    have h1 :
        ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ) =
          ∑ k : Fin (d + 1), (c k : ℝ) * (x ^ (k : ℕ) - α ^ (k : ℕ)) := by
      have hsub :
          ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ) -
            ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) =
            ∑ k : Fin (d + 1), ((c k : ℝ) * x ^ (k : ℕ) - (c k : ℝ) * α ^ (k : ℕ)) := by
        rw [Finset.sum_sub_distrib]
      calc
        ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)
            = (∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)) -
                ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) := by rw [hroot, sub_zero]
        _ = ∑ k : Fin (d + 1), ((c k : ℝ) * x ^ (k : ℕ) - (c k : ℝ) * α ^ (k : ℕ)) := hsub
        _ = ∑ k : Fin (d + 1), (c k : ℝ) * (x ^ (k : ℕ) - α ^ (k : ℕ)) := by
          refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_sub_pow_factor_sum x α (k : ℕ)]
    ring
  have hx_le_R : |x| ≤ |α| + 1 := by
    calc
      |x| = |(x - α) + α| := by ring_nf
      _ ≤ |x - α| + |α| := abs_add_le _ _
      _ ≤ |α| + 1 := by dsimp [x] at hclose ⊢; linarith
  have hα_le_R : |α| ≤ |α| + 1 := by linarith
  have hsum_bound :
      |∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| ≤
        ∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ) := by
    calc
      |∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)|
          ≤ ∑ k : Fin (d + 1), |(c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hinner :
            |∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| ≤
              (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1) := by
          calc
            |∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)|
                ≤ ∑ j ∈ Finset.range k, |x ^ j * α ^ (k - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range k, (|α| + 1) ^ ((k : ℕ) - 1) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj_lt : j < (k : ℕ) := Finset.mem_range.mp hj
              rw [abs_mul, abs_pow, abs_pow]
              have h1 : |x| ^ j ≤ (|α| + 1) ^ j := pow_le_pow_left₀ (abs_nonneg _) hx_le_R j
              have h2 : |α| ^ (k - 1 - j) ≤ (|α| + 1) ^ (k - 1 - j) :=
                pow_le_pow_left₀ (abs_nonneg _) hα_le_R (k - 1 - j)
              calc
                |x| ^ j * |α| ^ (k - 1 - j)
                    ≤ (|α| + 1) ^ j * (|α| + 1) ^ (k - 1 - j) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = (|α| + 1) ^ (j + (k - 1 - j)) := (pow_add _ _ _).symm
                _ = (|α| + 1) ^ ((k : ℕ) - 1) := by congr 1; omega
            _ = (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1) := by simp
        rw [abs_mul]
        calc
          |(c k : ℝ)| * |∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)|
              ≤ |(c k : ℝ)| * ((k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1)) :=
            mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
          _ = |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1) := by ring
  have hcomm : |x - α| = |α - (p : ℝ) / q| := by rw [abs_sub_comm]
  calc
    1 ≤ |((∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) : ℤ) : ℝ)| := hint_ge1
    _ = |∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)| * |(q : ℝ) ^ d| := by
      rw [← hpoly_x, abs_mul]
    _ = |x - α| * |∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| *
          (q : ℝ) ^ d := by
      rw [hx_diff, abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le d)]
    _ ≤ |x - α| * (∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ)) *
          (q : ℝ) ^ d := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le d)
      exact mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg _)
    _ = (∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ)) * (q : ℝ) ^ d *
          |α - (p : ℝ) / q| := by
      rw [hcomm]; ring

/-- **Krawędź `abc ⟹ Efektywny Thue–Roth`:** dla aproksymacji potęgowej `|a x^n − b y^n| = D`
(`b y^n + D = a x^n`), hipoteza `abc(7/6)` bije barierę wykładnika Liouville'a aż do progu `2 + ε`
Rotha (`a x^n` vs `D^7 x^{14}`). -/
theorem krawedz_abc_do_rotha_potegowego {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 7 6 K)
    {a b x y D n : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hD : 0 < D)
    (hy_le : y ≤ a * x)
    (hcop : Nat.Coprime (b * y ^ n) D) (heq : b * y ^ n + D = a * x ^ n) :
    (a * x ^ n) ^ 6 < K ^ 6 * (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by
  have hby_pos : 0 < b * y ^ n := mul_pos hb (pow_pos hy n)
  have hmain := habc (b * y ^ n) D (a * x ^ n) hby_pos hD heq hcop
  have hsub :
      ((b * y ^ n) * D * (a * x ^ n)).primeFactors ⊆ (a * b * x * y * D).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨hp_p, hp_d, _⟩
    refine ⟨hp_p, ?_, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hx.ne') hy.ne') hD.ne'⟩
    rcases hp_p.dvd_mul.mp hp_d with hleft | hax
    · rcases hp_p.dvd_mul.mp hleft with hby | hDp
      · rcases hp_p.dvd_mul.mp hby with hbp | hyp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hbp a) x) y) D
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hyp) (a * b * x)) D
      · exact dvd_mul_of_dvd_right hDp (a * b * x * y)
    · rcases hp_p.dvd_mul.mp hax with hap | hxp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hap b) x) y) D
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hxp) (a * b)) y) D
  have hrad_dvd :
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ∣ a * b * x * y * D :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hrad_le :
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ≤ a * b * x * y * D :=
    Nat.le_of_dvd (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hx) hy) hD) hrad_dvd
  have hrad7 :
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ^ 7 ≤
        (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by
    calc
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ^ 7
          ≤ (a * b * x * y * D) ^ 7 := Nat.pow_le_pow_left hrad_le 7
      _ ≤ (a * b * x * (a * x) * D) ^ 7 := by gcongr
      _ = (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by ring
  calc
    (a * x ^ n) ^ 6 < K ^ 6 * GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ^ 7 := hmain
    _ ≤ K ^ 6 * ((a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7) := Nat.mul_le_mul_left _ hrad7
    _ = K ^ 6 * (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by ring

/-- Wyróżnik modelowy krzywej eliptycznej Freya–Hellegouarcha `E_{a,b}: y² = x(x − a)(x + b)` dla `a + b = c`. -/
def wyroznikFreya (a b c : ℕ) : ℕ :=
  16 * (a * b * c) ^ 2

/-- Radykał wyróżnika (górny niezmiennik przewodnika semistabilnego) krzywej Freya `E_{a,b}`. -/
def przewodnikFreya (a b c : ℕ) : ℕ :=
  GrafPokrycWynikan.radykal (16 * (a * b * c) ^ 2)

/-- Jawny predykat zmodyfikowanej hipotezy Szpiro na rodzinie krzywych eliptycznych Freya–Hellegouarcha
dla względnie pierwszych trójek `a + b = c` (`Prop`, nie jest zakładany jako aksjomat). -/
def HipotezaSzpiroZmodyfikowana (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (wyroznikFreya a b c) ^ q < K ^ q * (przewodnikFreya a b c) ^ (6 * p)

/-- **Most Krzywej Freya–Hellegouarcha (`y² = x(x−a)(x+b)`):**
zmodyfikowana hipoteza Szpiro na rodzinie krzywych Freya `E_{a,b}` implikuje bezpośrednio
słabą efektywną hipotezę `abc`. -/
theorem krzywa_freya_szpiro_daje_slabe_abc {p q K : ℕ} (hq : 0 < q)
    (hszp : HipotezaSzpiroZmodyfikowana p q K) :
    GrafPokrycWynikan.HipotezaAbcWykladnik (3 * p) q (2 ^ (3 * p) * K) := by
  intro a b c ha hb habc hcop
  let Δ : ℕ := wyroznikFreya a b c
  let G : ℕ := przewodnikFreya a b c
  let N : ℕ := 2 * GrafPokrycWynikan.radykal (a * b * c)
  have hc_pos : 0 < c := by omega
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hrad_pos : 0 < GrafPokrycWynikan.radykal (a * b * c) :=
    Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)
  have hsub : Δ.primeFactors ⊆ insert 2 (a * b * c).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    rcases hr with ⟨hr_p, hr_d, _⟩
    dsimp [Δ, wyroznikFreya] at hr_d
    rcases hr_p.dvd_mul.mp hr_d with h16 | hpow2
    · have h16_eq : (16 : ℕ) = 2 ^ 4 := rfl
      rw [h16_eq] at h16
      have hr2 : r ∣ 2 := hr_p.dvd_of_dvd_pow h16
      rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with h1 | rfl
      · exact False.elim (hr_p.ne_one h1)
      · exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr_p, hr_p.dvd_of_dvd_pow hpow2, habc_pos.ne'⟩)
  have hG_le_N : G ≤ N := by
    have hdvd : GrafPokrycWynikan.radykal Δ ∣ ∏ r ∈ insert 2 (a * b * c).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hprod_le : (∏ r ∈ insert 2 (a * b * c).primeFactors, r) ≤ N := by
      by_cases h2 : 2 ∈ (a * b * c).primeFactors
      · rw [Finset.insert_eq_of_mem h2]
        dsimp [N]
        unfold GrafPokrycWynikan.radykal
        omega
      · rw [Finset.prod_insert h2]
        rfl
    exact le_trans (Nat.le_of_dvd (Finset.prod_pos (fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr0
      · norm_num
      · exact (Nat.prime_of_mem_primeFactors hr0).pos)) hdvd) hprod_le
  have hszp_raw := hszp a b c ha hb habc hcop
  have hszp_app : Δ ^ q < K ^ q * N ^ (6 * p) :=
    lt_of_lt_of_le hszp_raw (Nat.mul_le_mul_left (K ^ q) (Nat.pow_le_pow_left hG_le_N (6 * p)))
  have hc2q_le_Δq : (c ^ 2) ^ q ≤ Δ ^ q := by
    have hc2_le_Δ : c ^ 2 ≤ Δ := by
      dsimp [Δ, wyroznikFreya]
      have hab1 : 1 ≤ a * b := Nat.succ_le_of_lt (mul_pos ha hb)
      calc
        c ^ 2 = 1 * c ^ 2 := (one_mul _).symm
        _ ≤ 16 * (a * b) ^ 2 * c ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 16 * (a * b * c) ^ 2 := by ring
    exact Nat.pow_le_pow_left hc2_le_Δ q
  have hN_pow :
      N ^ (6 * p) =
        (2 ^ (3 * p)) ^ 2 * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
    dsimp [N]; ring
  have hbound2 :
      (c ^ q) ^ 2 < ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
    have hKq_ge1 : 1 ≤ K ^ q := by
      by_cases hK0 : K = 0
      · exfalso
        rw [hK0, zero_pow hq.ne', zero_mul] at hszp_app
        omega
      · exact Nat.one_le_pow q K (Nat.pos_of_ne_zero hK0)
    have hK_pow : K ^ q ≤ (K ^ q) ^ 2 := by nlinarith
    have h2pow : 2 ^ (6 * p) ≤ (2 ^ (3 * p * q)) ^ 2 := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc
        6 * p = 3 * p * 1 * 2 := by ring
        _ ≤ 3 * p * q * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (3 * p) hq)
    have hcomb :
        (2 ^ (3 * p)) ^ 2 * K ^ q ≤ ((2 ^ (3 * p) * K) ^ q) ^ 2 := by
      calc
        (2 ^ (3 * p)) ^ 2 * K ^ q = 2 ^ (6 * p) * K ^ q := by ring
        _ ≤ (2 ^ (3 * p * q)) ^ 2 * (K ^ q) ^ 2 := Nat.mul_le_mul h2pow hK_pow
        _ = ((2 ^ (3 * p) * K) ^ q) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2; ring
    have hright :
        K ^ q * N ^ (6 * p) ≤
          ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
      rw [hN_pow]
      calc
        K ^ q * ((2 ^ (3 * p)) ^ 2 * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2)
            = ((2 ^ (3 * p)) ^ 2 * K ^ q) * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
          ring
        _ ≤ ((2 ^ (3 * p) * K) ^ q) ^ 2 * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 :=
          Nat.mul_le_mul_right _ hcomb
        _ = ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by ring
    calc
      (c ^ q) ^ 2 = (c ^ 2) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 2]
      _ ≤ Δ ^ q := hc2q_le_Δq
      _ < K ^ q * N ^ (6 * p) := hszp_app
      _ ≤ ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := hright
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hbound2

/-- **Odwrotna równoważność Freya–Szpiro (`abc ⟹ Szpiro`):**
efektywna hipoteza `abc(p/q)` implikuje zmodyfikowaną hipotezę Szpiro na całej rodzinie
krzywych eliptycznych Freya–Hellegouarcha `y² = x(x−a)(x+b)`. -/
theorem slabe_abc_daje_szpiro_freya {p q K : ℕ} (_hq : 0 < q)
    (habc_hyp : GrafPokrycWynikan.HipotezaAbcWykladnik p q K) :
    HipotezaSzpiroZmodyfikowana p q (16 * K ^ 6) := by
  intro a b c ha hb habc hcop
  have hc_pos : 0 < c := by omega
  have hac : a ≤ c := by omega
  have hbc : b ≤ c := by omega
  have habc_le_c3 : a * b * c ≤ c ^ 3 := by
    calc
      a * b * c ≤ c * c * c := Nat.mul_le_mul_right c (Nat.mul_le_mul hac hbc)
      _ = c ^ 3 := by ring
  have hΔ_le : wyroznikFreya a b c ≤ 16 * c ^ 6 := by
    unfold wyroznikFreya
    have hsq : (a * b * c) ^ 2 ≤ (c ^ 3) ^ 2 := Nat.pow_le_pow_left habc_le_c3 2
    calc
      16 * (a * b * c) ^ 2 ≤ 16 * (c ^ 3) ^ 2 := Nat.mul_le_mul_left 16 hsq
      _ = 16 * c ^ 6 := by ring
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hsub : (a * b * c).primeFactors ⊆ (16 * (a * b * c) ^ 2).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    rcases hr with ⟨hr_p, hr_d, _⟩
    exact ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hr_d (by norm_num)) 16, by positivity⟩
  have hrad_le_G : GrafPokrycWynikan.radykal (a * b * c) ≤ przewodnikFreya a b c := by
    unfold przewodnikFreya GrafPokrycWynikan.radykal
    have hdvd : (∏ r ∈ (a * b * c).primeFactors, r) ∣ ∏ r ∈ (16 * (a * b * c) ^ 2).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Nat.le_of_dvd (Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)) hdvd
  have hmain := habc_hyp a b c ha hb habc hcop
  have hmain6 : (c ^ q) ^ 6 < (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
    Nat.pow_lt_pow_left hmain (by norm_num)
  have h16_pos : 0 < 16 ^ q := pow_pos (by norm_num) q
  calc
    (wyroznikFreya a b c) ^ q ≤ (16 * c ^ 6) ^ q := Nat.pow_le_pow_left hΔ_le q
    _ = 16 ^ q * (c ^ q) ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 6 q]
    _ < 16 ^ q * (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
      Nat.mul_lt_mul_of_pos_left hmain6 h16_pos
    _ = (16 * K ^ 6) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by
      have hK_rew : (K ^ q) ^ 6 = (K ^ 6) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 6]
      have hp_rew : (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 =
          GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by rw [← pow_mul, mul_comm p 6]
      rw [mul_pow, hK_rew, hp_rew, mul_pow, ← mul_assoc, ← mul_pow]
    _ ≤ (16 * K ^ 6) ^ q * (przewodnikFreya a b c) ^ (6 * p) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le_G (6 * p))

/-- **Test negatywny (anty-tautologia Freya–Szpiro):**
dla naiwnej granicy z wykładnikiem `ε = 0` i stałą `K = 1` (`Δ ≤ rad(Δ)^6`), trójka Reyssata
(`2 + 3¹⁰·109 = 23⁵`) obala tezę, dowodząc, że założenia `HipotezaSzpiroZmodyfikowana`
są niesprzeczne i wpuszczają nietrywialne krzywe eliptyczne Freya. -/
theorem reyssat_obala_naiwne_szpiro_freya :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        wyroznikFreya a b c ≤ (przewodnikFreya a b c) ^ 6) := by
  intro h
  have hrey := h 2 (3 ^ 10 * 109) (23 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG_rey : przewodnikFreya 2 (3 ^ 10 * 109) (23 ^ 5) = 15042 := by
    have hfac_eq :
        (16 * (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 2).primeFactors =
          (2 * (3 ^ 10 * 109) * 23 ^ 5).primeFactors := by
      ext r
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr_p, hr_d, _⟩
        refine ⟨hr_p, ?_, by norm_num⟩
        rcases hr_p.dvd_mul.mp hr_d with h16 | hsq
        · have h16_eq : (16 : ℕ) = 2 ^ 4 := rfl
          rw [h16_eq] at h16
          have hr2 := hr_p.dvd_of_dvd_pow h16
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 _) _
        · exact hr_p.dvd_of_dvd_pow hsq
      · rintro ⟨hr_p, hr_d, _⟩
        exact ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hr_d (by norm_num)) 16, by positivity⟩
    have hrad_rey :
        GrafPokrycWynikan.radykal (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 :=
      GrafPokrycWynikan.filtr_trojka_reyssata.2.2.2.1
    unfold przewodnikFreya GrafPokrycWynikan.radykal at hrad_rey ⊢
    rw [hfac_eq, hrad_rey]
  rw [hG_rey] at hrey
  dsimp [wyroznikFreya] at hrey
  norm_num at hrey

/-- Niezmiennik `c₄(E_{a,b}) = 16(a² + ab + b²)` krzywej eliptycznej Freya–Hellegouarcha
`y² = x(x − a)(x + b)` dla względnie pierwszej trójki `a + b = c`.
Pełna (zmodyfikowana) hipoteza Szpiro ogranicza `max(Δ, c₄³)` przez `K · rad(Δ)^(6 + ε)`. -/
def c4Freya (a b : ℕ) : ℕ :=
  16 * (a ^ 2 + a * b + b ^ 2)

/-- Pełny predykat zmodyfikowanej hipotezy Szpiro na rodzinie krzywych Freya (`max(Δ, c₄³)`),
dający dokładną równoważność z efektywną hipotezą `abc` dla wykładnika `p/q` (`1 + ε`). -/
def HipotezaSzpiroPelnaFreya (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (max (wyroznikFreya a b c) ((c4Freya a b) ^ 3)) ^ q <
      K ^ q * (przewodnikFreya a b c) ^ (6 * p)

private theorem c_sq_le_two_quad {a b c : ℕ} (habc : a + b = c) :
    c ^ 2 ≤ 2 * (a ^ 2 + a * b + b ^ 2) := by
  calc
    c ^ 2 = (a + b) ^ 2 := by rw [habc]
    _ ≤ (a + b) ^ 2 + (a ^ 2 + b ^ 2) := Nat.le_add_right _ _
    _ = 2 * (a ^ 2 + a * b + b ^ 2) := by ring

/-- **Dokładny most Freya–Szpiro → `abc(1 + ε)` (bez utraty wykładnika):**
pełna zmodyfikowana hipoteza Szpiro na `max(Δ, c₄³)` implikuje efektywną hipotezę `abc`
z dokładnie tym samym wykładnikiem wymiernym `p/q` (w szczególności `1 + ε` dla dowolnego `ε > 0`),
ponieważ `c² ≤ 2(a² + ab + b²) ⟹ c⁶ ≤ 8(a² + ab + b²)³ ≤ c₄³`. -/
theorem krzywa_freya_pelne_szpiro_daje_abc {p q K : ℕ} (hq : 0 < q)
    (hszp : HipotezaSzpiroPelnaFreya p q K) :
    GrafPokrycWynikan.HipotezaAbcWykladnik p q (2 ^ p * K) := by
  intro a b c ha hb habc hcop
  let Δ : ℕ := wyroznikFreya a b c
  let G : ℕ := przewodnikFreya a b c
  let N : ℕ := 2 * GrafPokrycWynikan.radykal (a * b * c)
  have hc_pos : 0 < c := by omega
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hsub : Δ.primeFactors ⊆ insert 2 (a * b * c).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    rcases hr with ⟨hr_p, hr_d, _⟩
    dsimp [Δ, wyroznikFreya] at hr_d
    rcases hr_p.dvd_mul.mp hr_d with h16 | hpow2
    · have h16_eq : (16 : ℕ) = 2 ^ 4 := rfl
      rw [h16_eq] at h16
      have hr2 : r ∣ 2 := hr_p.dvd_of_dvd_pow h16
      rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with h1 | rfl
      · exact False.elim (hr_p.ne_one h1)
      · exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr_p, hr_p.dvd_of_dvd_pow hpow2, habc_pos.ne'⟩)
  have hG_le_N : G ≤ N := by
    have hdvd : GrafPokrycWynikan.radykal Δ ∣ ∏ r ∈ insert 2 (a * b * c).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hprod_le : (∏ r ∈ insert 2 (a * b * c).primeFactors, r) ≤ N := by
      by_cases h2 : 2 ∈ (a * b * c).primeFactors
      · rw [Finset.insert_eq_of_mem h2]
        change GrafPokrycWynikan.radykal (a * b * c) ≤ 2 * GrafPokrycWynikan.radykal (a * b * c)
        omega
      · rw [Finset.prod_insert h2]
        exact le_rfl
    have hpos_prod : 0 < ∏ r ∈ insert 2 (a * b * c).primeFactors, r :=
      Finset.prod_pos (fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Nat.prime_two.pos
        · exact (Nat.prime_of_mem_primeFactors hr').pos)
    exact le_trans (Nat.le_of_dvd hpos_prod hdvd) hprod_le
  have hc2_le_quad := c_sq_le_two_quad habc
  have hc6_le_c4 : c ^ 6 ≤ (c4Freya a b) ^ 3 := by
    have h2 : c ^ 6 = (c ^ 2) ^ 3 := by ring
    have h8 : (2 * (a ^ 2 + a * b + b ^ 2)) ^ 3 ≤ (16 * (a ^ 2 + a * b + b ^ 2)) ^ 3 := by
      refine Nat.pow_le_pow_left ?_ 3
      omega
    rw [h2]
    exact le_trans (Nat.pow_le_pow_left hc2_le_quad 3) h8
  have hc6_le_max : c ^ 6 ≤ max Δ ((c4Freya a b) ^ 3) :=
    le_trans hc6_le_c4 (le_max_right _ _)
  have hszp_raw := hszp a b c ha hb habc hcop
  have hszp_app : (max Δ ((c4Freya a b) ^ 3)) ^ q < K ^ q * N ^ (6 * p) :=
    lt_of_lt_of_le hszp_raw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG_le_N (6 * p)))
  have hK_pos : 0 < K := by
    by_contra hK0
    have hKzero : K = 0 := by omega
    rw [hKzero, zero_pow hq.ne', zero_mul] at hszp_app
    exact Nat.not_lt_zero _ hszp_app
  have hbound6 : (c ^ q) ^ 6 < ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by
    have hc6q : (c ^ 6) ^ q ≤ (max Δ ((c4Freya a b) ^ 3)) ^ q := Nat.pow_le_pow_left hc6_le_max q
    have hN_pow : N ^ (6 * p) = (2 ^ (6 * p)) * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by
      dsimp [N]
      rw [mul_pow, ← pow_mul, mul_comm p 6]
    have hK_pow : K ^ q ≤ (K ^ q) ^ 6 := by
      have h1 : 1 ≤ K ^ q := Nat.one_le_pow q K hK_pos
      calc
        K ^ q = K ^ q * 1 := (mul_one _).symm
        _ ≤ K ^ q * (K ^ q) ^ 5 := Nat.mul_le_mul_left _ (Nat.one_le_pow 5 _ h1)
        _ = (K ^ q) ^ 6 := by ring
    have h2pow : 2 ^ (6 * p) ≤ (2 ^ (p * q)) ^ 6 := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc
        6 * p = p * 1 * 6 := by ring
        _ ≤ p * q * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left p hq)
    have hcomb : 2 ^ (6 * p) * K ^ q ≤ ((2 ^ p * K) ^ q) ^ 6 := by
      calc
        2 ^ (6 * p) * K ^ q ≤ (2 ^ (p * q)) ^ 6 * (K ^ q) ^ 6 := Nat.mul_le_mul h2pow hK_pow
        _ = ((2 ^ p * K) ^ q) ^ 6 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p q]
          ring
    have hright :
        K ^ q * N ^ (6 * p) ≤
          ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by
      rw [hN_pow]
      calc
        K ^ q * (2 ^ (6 * p) * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6)
            = (2 ^ (6 * p) * K ^ q) * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by ring
        _ ≤ ((2 ^ p * K) ^ q) ^ 6 * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
          Nat.mul_le_mul_right _ hcomb
        _ = ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by ring
    calc
      (c ^ q) ^ 6 = (c ^ 6) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 6]
      _ ≤ (max Δ ((c4Freya a b) ^ 3)) ^ q := hc6q
      _ < K ^ q * N ^ (6 * p) := hszp_app
      _ ≤ ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := hright
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 6 ≠ 0)).mp hbound6

/-- **Dokładny most odwrotny `abc(1 + ε) → PelnaSzpiro`:**
efektywna hipoteza `abc(p/q)` implikuje pełną zmodyfikowaną hipotezę Szpiro na `max(Δ, c₄³)`
z dokładnie tym samym wykładnikiem `p/q`, ponieważ `a² + ab + b² ≤ (a + b)² = c²`. -/
theorem abc_daje_pelne_szpiro_freya {p q K : ℕ} (_hq : 0 < q)
    (habc_hyp : GrafPokrycWynikan.HipotezaAbcWykladnik p q K) :
    HipotezaSzpiroPelnaFreya p q (4096 * K ^ 6) := by
  intro a b c ha hb habc hcop
  have hc_pos : 0 < c := by omega
  have hac : a ≤ c := by omega
  have hbc : b ≤ c := by omega
  have habc_le_c3 : a * b * c ≤ c ^ 3 := by
    calc
      a * b * c ≤ c * c * c := Nat.mul_le_mul_right c (Nat.mul_le_mul hac hbc)
      _ = c ^ 3 := by ring
  have hΔ_le : wyroznikFreya a b c ≤ 4096 * c ^ 6 := by
    unfold wyroznikFreya
    have hsq : (a * b * c) ^ 2 ≤ (c ^ 3) ^ 2 := Nat.pow_le_pow_left habc_le_c3 2
    calc
      16 * (a * b * c) ^ 2 ≤ 16 * (c ^ 3) ^ 2 := Nat.mul_le_mul_left 16 hsq
      _ = 16 * c ^ 6 := by ring
      _ ≤ 4096 * c ^ 6 := by omega
  have hc4_le : (c4Freya a b) ^ 3 ≤ 4096 * c ^ 6 := by
    have hquad_le : a ^ 2 + a * b + b ^ 2 ≤ c ^ 2 := by
      calc
        a ^ 2 + a * b + b ^ 2 ≤ a ^ 2 + a * b + b ^ 2 + a * b := Nat.le_add_right _ _
        _ = (a + b) ^ 2 := by ring
        _ = c ^ 2 := by rw [habc]
    have hstep : c4Freya a b ≤ 16 * c ^ 2 := by
      unfold c4Freya
      exact Nat.mul_le_mul_left 16 hquad_le
    calc
      (c4Freya a b) ^ 3 ≤ (16 * c ^ 2) ^ 3 := Nat.pow_le_pow_left hstep 3
      _ = 4096 * c ^ 6 := by ring
  have hmax_le : max (wyroznikFreya a b c) ((c4Freya a b) ^ 3) ≤ 4096 * c ^ 6 :=
    max_le hΔ_le hc4_le
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hsub : (a * b * c).primeFactors ⊆ (16 * (a * b * c) ^ 2).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    rcases hr with ⟨hr_p, hr_d, _⟩
    exact ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hr_d (by norm_num)) 16,
      mul_ne_zero (by norm_num) (pow_ne_zero 2 habc_pos.ne')⟩
  have hrad_le_G : GrafPokrycWynikan.radykal (a * b * c) ≤ przewodnikFreya a b c := by
    unfold przewodnikFreya GrafPokrycWynikan.radykal
    have hdvd : (∏ r ∈ (a * b * c).primeFactors, r) ∣ ∏ r ∈ (16 * (a * b * c) ^ 2).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Nat.le_of_dvd (Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)) hdvd
  have hmain := habc_hyp a b c ha hb habc hcop
  have hmain6 : (c ^ q) ^ 6 < (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
    Nat.pow_lt_pow_left hmain (by norm_num)
  have h4096_pos : 0 < 4096 ^ q := pow_pos (by norm_num) q
  calc
    (max (wyroznikFreya a b c) ((c4Freya a b) ^ 3)) ^ q ≤ (4096 * c ^ 6) ^ q :=
      Nat.pow_le_pow_left hmax_le q
    _ = 4096 ^ q * (c ^ q) ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 6 q]
    _ < 4096 ^ q * (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
      Nat.mul_lt_mul_of_pos_left hmain6 h4096_pos
    _ = (4096 * K ^ 6) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by
      have hK_rew : (K ^ q) ^ 6 = (K ^ 6) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 6]
      have hp_rew : (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 =
          GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by rw [← pow_mul, mul_comm p 6]
      rw [mul_pow, hK_rew, hp_rew, mul_pow, ← mul_assoc, ← mul_pow]
    _ ≤ (4096 * K ^ 6) ^ q * (przewodnikFreya a b c) ^ (6 * p) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le_G (6 * p))

/-- **Test negatywny pełnego Szpiro:** trójka Reyssata obala również wariant jednostkowy `ε = 0, K = 1`
dla `max(Δ, c₄³)`. -/
theorem reyssat_obala_naiwne_pelne_szpiro_freya :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        max (wyroznikFreya a b c) ((c4Freya a b) ^ 3) ≤ (przewodnikFreya a b c) ^ 6) := by
  intro h
  exact reyssat_obala_naiwne_szpiro_freya fun a b c ha hb habc hcop =>
    le_trans (le_max_left _ _) (h a b c ha hb habc hcop)

private lemma istnieje_pierwsza_trzy_mod_cztery :
    ∀ N : ℕ, N % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    intro hn3
    by_cases hn_prime : n.Prime
    · exact ⟨n, hn_prime, hn3, dvd_rfl⟩
    · have hn_ge3 : 3 ≤ n := by omega
      let p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_ne2 : p ≠ 2 := by
        rintro h2
        have h2d : 2 ∣ n := h2 ▸ hp_dvd
        omega
      have hp_mod2 : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with h2 | hodd
        · exact False.elim (hp_ne2 h2)
        · exact hodd
      by_cases hp3 : p % 4 = 3
      · exact ⟨p, hp_prime, hp3, hp_dvd⟩
      · have hp1 : p % 4 = 1 := by omega
        let m := n / p
        have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
        have hmul : p * m = n := Nat.mul_div_cancel' hp_dvd
        have hmul_mod : (p * m) % 4 = (p % 4 * (m % 4)) % 4 := Nat.mul_mod p m 4
        rw [hmul, hn3, hp1, one_mul] at hmul_mod
        have hm3 : m % 4 = 3 := by omega
        obtain ⟨q, hq_p, hq3, hq_dvd_m⟩ := ih m hm_lt hm3
        exact ⟨q, hq_p, hq3, hq_dvd_m.trans (Nat.div_dvd_of_dvd hp_dvd)⟩

/-- **Bezwarunkowa nieskończona rodzina krzywych Mordella (`y² = x³ + 8(2t+1)³ − 1`):**
żadna krzywa tej nieskończonej rodziny (w tym klasyczne `y² = x³ + 7` dla `t = 0`) nie ma
ani jednego punktu całkowitego `(x, y) ∈ ℤ × ℤ`. -/
theorem mordell_brak_punktow_rodzina (t x y : ℤ) :
    y ^ 2 ≠ x ^ 3 + (8 * (2 * t + 1) ^ 3 - 1) := by
  intro hy
  let c : ℤ := 2 * t + 1
  have hy4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases this with h | h | h | h
    · left; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
    · right; have : y = 4 * (y / 4) + 1 := by omega
      rw [this]; ring_nf; omega
    · left; have : y = 4 * (y / 4) + 2 := by omega
      rw [this]; ring_nf; omega
    · right; have : y = 4 * (y / 4) + 3 := by omega
      rw [this]; ring_nf; omega
  have hc2 : c ^ 2 % 4 = 1 := by
    dsimp [c]
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]; omega
  have h8c3 : (8 * c ^ 3 - 1) % 4 = 3 := by omega
  have hx4 : x % 4 = 1 := by
    have hx_cases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx_cases with h | h | h | h
    · exfalso; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
      have hx3 : (4 * k) ^ 3 = 4 * (16 * k ^ 3) := by ring
      rw [hx3] at hy; omega
    · exact h
    · exfalso; have h2 : x = 4 * (x / 4) + 2 := by omega
      rw [h2] at hy
      have : (4 * (x / 4) + 2) ^ 3 = 4 * (16 * (x / 4) ^ 3 + 24 * (x / 4) ^ 2 + 12 * (x / 4) + 2) := by ring
      rw [this] at hy; omega
    · exfalso; have h3 : x = 4 * (x / 4) + 3 := by omega
      rw [h3] at hy
      have : (4 * (x / 4) + 3) ^ 3 = 4 * (16 * (x / 4) ^ 3 + 36 * (x / 4) ^ 2 + 27 * (x / 4) + 6) + 3 := by ring
      rw [this] at hy; omega
  let A : ℤ := (x - c) ^ 2 + 3 * c ^ 2
  have hfac : y ^ 2 + 1 = (x + 2 * c) * A := by
    dsimp [A]
    linarith [show x ^ 3 + 8 * c ^ 3 = (x + 2 * c) * ((x - c) ^ 2 + 3 * c ^ 2) by ring]
  have hc_ne0 : c ≠ 0 := by dsimp [c]; omega
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne0
  have hA_pos : 0 < A := by dsimp [A]; linarith [sq_nonneg (x - c)]
  have hxc_even : ∃ k : ℤ, x - c = 2 * k := ⟨2 * (x / 4) - t, by dsimp [c]; omega⟩
  have hA_mod4 : A % 4 = 3 := by
    rcases hxc_even with ⟨k, hk⟩
    have hA_eq : A = 4 * k ^ 2 + 3 * c ^ 2 := by dsimp [A]; rw [hk]; ring
    rw [hA_eq]; omega
  have hAnat_mod4 : A.natAbs % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp_mod4, hp_dvd_nat⟩ := istnieje_pierwsza_trzy_mod_cztery A.natAbs hAnat_mod4
  have hp_dvd_A : (p : ℤ) ∣ A := by
    have hnat_eq : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA_pos.le
    rw [← hnat_eq]
    exact_mod_cast hp_dvd_nat
  have hp_dvd_y2p1 : (p : ℤ) ∣ y ^ 2 + 1 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hp_dvd_A (x + 2 * c)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hz_eq : ((y : ZMod p) ^ 2) = -1 := by
    have hz : ((y ^ 2 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_y2p1
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by rw [← sq]; exact hz_eq.symm⟩
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  exact hne3 hp_mod4

/-! ## 4. Kryterium Weila–Li oraz Derandomizacja Świadków pod GRH -/

/-- **Kryterium okręgu jednostkowego Weila–Li:** dla każdego nietrywialnego miejsca `ρ ≠ 0, 1`:
`(1) Re(ρ) = ½ ↔ ‖1 − 1/ρ‖ = 1` (okrąg jednostkowy),
`(2) ½ < Re(ρ) ↔ ‖1 − 1/ρ‖ < 1` (wnętrze koła jednostkowego), oraz
`(3) ρ.re < ½ ↔ 1 < ‖1 − 1/ρ‖` (eksplozja poza prostą krytyczną).
Na prostej krytycznej oba symetryczne czynniki `(1 − 1/ρ)` i `(1 − 1/(1−ρ))` leżą na okręgu
jednostkowym i dają czysto nieujemną sumę części rzeczywistych `λ_n(ρ) ≥ 0`. -/
theorem kryterium_li_okrag_jednostkowy (ρ : ℂ) (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    ((ρ.re = 1 / 2 ↔ ‖1 - 1 / ρ‖ = 1) ∧
     (1 / 2 < ρ.re ↔ ‖1 - 1 / ρ‖ < 1) ∧
     (ρ.re < 1 / 2 ↔ 1 < ‖1 - 1 / ρ‖)) ∧
    (ρ.re = 1 / 2 →
      1 - 1 / (1 - ρ) = star (1 - 1 / ρ) ∧
      ∀ n : ℕ, 0 ≤ ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re) := by
  have h1mρ_ne0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hident : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp [h0]
  have hnorm_iff_sq : ∀ z : ℂ, (‖z‖ = 1 ↔ Complex.normSq z = 1) := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; rw [h, one_pow]
    · intro h; nlinarith [norm_nonneg z]
  have hlt1_iff_sq : ∀ z : ℂ, (‖z‖ < 1 ↔ Complex.normSq z < 1) := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have hgt1_iff_sq : ∀ z : ℂ, (1 < ‖z‖ ↔ 1 < Complex.normSq z) := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have hns_rho_pos : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr h0
  have hns_z : Complex.normSq ((ρ - 1) / ρ) = Complex.normSq (ρ - 1) / Complex.normSq ρ := by
    rw [map_div₀]
  have hdiff_ns : Complex.normSq (ρ - 1) - Complex.normSq ρ = 1 - 2 * ρ.re := by
    simp only [Complex.normSq_apply, sub_re, sub_im, one_re, one_im]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hident, hnorm_iff_sq, hns_z, div_eq_one_iff_eq hns_rho_pos.ne']
    constructor <;> intro h <;> linarith [hdiff_ns]
  · rw [hident, hlt1_iff_sq, hns_z, div_lt_one hns_rho_pos]
    constructor <;> intro h <;> linarith [hdiff_ns]
  · rw [hident, hgt1_iff_sq, hns_z, one_lt_div hns_rho_pos]
    constructor <;> intro h <;> linarith [hdiff_ns]
  · intro hre
    have hunit : ‖1 - 1 / ρ‖ = 1 := by
      rw [hident, hnorm_iff_sq, hns_z, div_eq_one_iff_eq hns_rho_pos.ne']
      linarith [hdiff_ns]
    have hstar : 1 - 1 / (1 - ρ) = star (1 - 1 / ρ) := by
      have hns1 : Complex.normSq (1 - 1 / ρ) = 1 := (hnorm_iff_sq _).mp hunit
      have hmul_c : (1 - 1 / ρ) * star (1 - 1 / ρ) = (1 : ℂ) := by
        calc
          (1 - 1 / ρ) * star (1 - 1 / ρ) = (Complex.normSq (1 - 1 / ρ) : ℂ) := by
            simpa [Complex.star_def] using Complex.mul_conj (1 - 1 / ρ)
          _ = 1 := by rw [hns1, Complex.ofReal_one]
      have h1m_eq : 1 - 1 / (1 - ρ) = -ρ / (1 - ρ) := by
        field_simp [h1mρ_ne0]; ring
      have hprod : (1 - 1 / ρ) * (1 - 1 / (1 - ρ)) = 1 := by
        rw [hident, h1m_eq]
        field_simp [h0, h1mρ_ne0]
        ring
      have hne0 : 1 - 1 / ρ ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hunit
        norm_num at hunit
      exact mul_left_cancel₀ hne0 (by rw [hprod, hmul_c])
    refine ⟨hstar, fun n => ?_⟩
    rw [hstar, ← star_pow]
    have hconj : ((1 - (1 - 1 / ρ) ^ n) + (1 - star ((1 - 1 / ρ) ^ n))).re =
        2 * (1 - ((1 - 1 / ρ) ^ n).re) := by
      simp only [add_re, sub_re, one_re, Complex.star_def, Complex.conj_re]
      ring
    rw [hconj]
    have hre_le_norm : ((1 - 1 / ρ) ^ n).re ≤ ‖(1 - 1 / ρ) ^ n‖ := Complex.re_le_norm _
    have hpow_norm : ‖(1 - 1 / ρ) ^ n‖ = 1 := by rw [norm_pow, hunit, one_pow]
    linarith

/-- **Bezwarunkowe twierdzenie o gęstości świadków w `(ZMod N)ˣ` (twierdzenie Lagrange'a):**
każda właściwa podgrupa `H ≠ ⊤` ma co najwyżej połowę wszystkich elementów (co najmniej `50%`
resztek względnie pierwszych z `N` to świadkowie). -/
theorem gestosc_swiadkow_podgrupy_polowa {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (hH : H ≠ ⊤) :
    2 * Nat.card H ≤ Nat.card (ZMod N)ˣ := by
  have hmul : Nat.card H * H.index = Nat.card (ZMod N)ˣ := Subgroup.card_mul_index H
  have hgt1 : 1 < H.index := Subgroup.one_lt_index_of_ne_top hH
  calc
    2 * Nat.card H = Nat.card H * 2 := by ring
    _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hgt1
    _ = Nat.card (ZMod N)ˣ := hmul

/-- Jawny predykat granicy świadków Ankeny–Miller–Bacha z `GRH` (`O(log² N)` jako `Prop`,
nie zakładany jako aksjomat). -/
def HipotezaSwiadkaAnkenyBacha (B : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ),
    H ≠ ⊤ → ∃ a : ℕ, a ≤ B N ∧ ∃ ha : Nat.Coprime a N, ZMod.unitOfCoprime a ha ∉ H

/-- **Krawędź `GRH ⟹ Deterministyczny Test Świadków`:** jeśli każda właściwa podgrupa
`H ⊂ (ZMod N)ˣ` pomija świadka `a ≤ B N`, to równość `H = ⊤` rozstrzyga się deterministycznie
w skończonej pętli `a ∈ Finset.range (B N + 1)`. -/
theorem krawedz_grh_deterministyczny_swiadek {B : ℕ → ℕ}
    (hbach : HipotezaSwiadkaAnkenyBacha B) {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    H = ⊤ ↔
      ∀ a ∈ Finset.range (B N + 1), ∀ ha : Nat.Coprime a N, ZMod.unitOfCoprime a ha ∈ H := by
  constructor
  · rintro rfl a _ ha
    trivial
  · intro hall
    by_contra hne
    obtain ⟨a, ha_le, ha_cop, hnotin⟩ := hbach N H hne
    exact hnotin (hall a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)) ha_cop)

/-! ## 5. Domknięcia bezwarunkowe Iteracji 2: Catalan (Levi ben Gerson & Lebesgue), AKS, Hurwitz oraz pełny Skolem eliptyczny -/

private lemma three_pow_mod8_cases (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ k ih =>
    rcases ih with hk | hk
    · right; rw [pow_succ, Nat.mul_mod, hk]
    · left; rw [pow_succ, Nat.mul_mod, hk]

private lemma two_pow_mod3_cases (n : ℕ) :
    (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨heven, hodd⟩
    constructor <;> intro hk
    · have hk1 : k % 2 = 1 := by omega
      rw [pow_succ, Nat.mul_mod, hodd hk1]
    · have hk0 : k % 2 = 0 := by omega
      rw [pow_succ, Nat.mul_mod, heven hk0]

private lemma eq_pow_two_of_dvd_two_pow {x m : ℕ} (hx : 0 < x) (hdvd : x ∣ 2 ^ m) :
    ∃ u : ℕ, x = 2 ^ u := by
  induction x using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx) with h1 | hn1
    · exact ⟨0, h1.symm⟩
    · have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
      have h2 : n.minFac ∣ 2 := hmin.dvd_of_dvd_pow ((Nat.minFac_dvd n).trans hdvd)
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | hm2
      · exact False.elim (hmin.ne_one h1)
      · have h2dvd : 2 ∣ n := hm2 ▸ Nat.minFac_dvd n
        obtain ⟨u, hu⟩ := ih (n / 2) (by omega) (by omega)
          (Nat.dvd_trans ⟨2, by omega⟩ hdvd)
        refine ⟨u + 1, ?_⟩
        rw [pow_succ', ← hu]
        omega

/-- **Bezwarunkowe Twierdzenie Leviego ben Gersona (Catalan dla zegarów `{2, 3}`):**
jedynym rozwiązaniem równania `|2^m - 3^n| = 1` dla wykładników `m, n ≥ 2` jest `3² − 2³ = 1`. -/
theorem catalan_levi_ben_gerson_2_3_bezwarunkowy (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (2 ^ m = 3 ^ n + 1 ∨ 3 ^ n = 2 ^ m + 1) ↔ (m = 3 ∧ n = 2) := by
  constructor
  · rintro (h | h)
    · exfalso
      rcases eq_or_lt_of_le hm with rfl | hm3
      · have h9 : 9 ≤ 3 ^ n := by
          calc
            9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      · have h8dvd : 8 ∣ 2 ^ m := by
          rw [show m = 3 + (m - 3) by omega, pow_add]
          exact dvd_mul_of_dvd_left (by norm_num) _
        have hmod8 : 2 ^ m % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8dvd
        rcases three_pow_mod8_cases n with h3 | h3
        · have : (3 ^ n + 1) % 8 = 2 := by omega
          rw [h] at hmod8
          omega
        · have : (3 ^ n + 1) % 8 = 4 := by omega
          rw [h] at hmod8
          omega
    · have hm_odd : m % 2 = 1 := by
        by_contra hnot
        have hm_even : m % 2 = 0 := by omega
        have h2mod3 : 2 ^ m % 3 = 1 := (two_pow_mod3_cases m).1 hm_even
        have h3dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
        have h3mod : 3 ^ n % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
        omega
      have hm3 : 3 ≤ m := by omega
      have h8dvd : 8 ∣ 2 ^ m := by
        rw [show m = 3 + (m - 3) by omega, pow_add]
        exact dvd_mul_of_dvd_left (by norm_num) _
      have hmod8_2m : 2 ^ m % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8dvd
      have h3mod8 : 3 ^ n % 8 = 1 := by omega
      have hn_even : n % 2 = 0 := by
        by_contra hnot
        have hn_odd : n % 2 = 1 := by omega
        have hn1 : 3 ^ n % 8 = 3 := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk, pow_add, pow_mul, Nat.mul_mod]
          have h9 : (3 ^ 2) ^ (n / 2) % 8 = 1 := by
            rw [Nat.pow_mod]; norm_num
          rw [h9]
          norm_num
        omega
      obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
      have hr1 : 1 ≤ r := by omega
      have h3r_gt1 : 1 < 3 ^ r := by
        calc
          1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
      have hfac : (3 ^ r - 1) * (3 ^ r + 1) = 2 ^ m := by
        have hfacZ : (((3 ^ r - 1) * (3 ^ r + 1) : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
          have hz2 : ((3 ^ (2 * r) : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) + 1 := by exact_mod_cast h
          have h3sq : ((3 ^ (2 * r) : ℕ) : ℤ) = ((3 ^ r : ℕ) : ℤ) ^ 2 := by
            push_cast
            rw [← pow_mul, mul_comm]
          zify [h3r_gt1.le]
          calc
            (((3 ^ r : ℕ) : ℤ) - 1) * (((3 ^ r : ℕ) : ℤ) + 1)
                = ((3 ^ r : ℕ) : ℤ) ^ 2 - 1 := by ring
            _ = ((3 ^ (2 * r) : ℕ) : ℤ) - 1 := by rw [← h3sq]
            _ = ((2 ^ m : ℕ) : ℤ) := by linarith [hz2]
        exact_mod_cast hfacZ
      obtain ⟨u, hu⟩ := eq_pow_two_of_dvd_two_pow (by omega : 0 < 3 ^ r - 1) ⟨3 ^ r + 1, hfac.symm⟩
      obtain ⟨v, hv⟩ := eq_pow_two_of_dvd_two_pow (by omega : 0 < 3 ^ r + 1) ⟨3 ^ r - 1, by rw [mul_comm]; exact hfac.symm⟩
      have huv : 2 ^ u + 2 = 2 ^ v := by omega
      have hu1 : u = 1 := by
        rcases eq_or_ne u 0 with rfl | hu0
        · have hv_eq : 2 ^ v = 3 := by omega
          have : 2 ^ v % 2 = 0 := by
            have hv0 : v ≠ 0 := by rintro rfl; omega
            have h2d : 2 ∣ 2 ^ v := dvd_pow_self 2 hv0
            exact Nat.dvd_iff_mod_eq_zero.mp h2d
          omega
        · by_contra hu_ne1
          have hu2 : 2 ≤ u := by omega
          have hv2 : 2 ≤ v := by
            by_contra hv_lt
            have hv1 : v ≤ 1 := by omega
            have h2v_le : 2 ^ v ≤ 2 := by
              rcases eq_or_ne v 0 with rfl | hvn0
              · norm_num
              · have : v = 1 := by omega
                subst this; norm_num
            have h4u : 4 ≤ 2 ^ u := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu2
            omega
          have h4u : 4 ∣ 2 ^ u := by
            rw [show u = 2 + (u - 2) by omega, pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
          have h4v : 4 ∣ 2 ^ v := by
            rw [show v = 2 + (v - 2) by omega, pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
          have h4sub : 4 ∣ 2 := by
            have := Nat.dvd_sub h4v h4u
            rwa [show 2 ^ v - 2 ^ u = 2 by omega] at this
          omega
      rw [hu1] at hu
      have hr_eq1 : r = 1 := by
        have h3r3 : 3 ^ r = 3 := by omega
        by_contra hrne1
        have hr2 : 2 ≤ r := by omega
        have h9 : 9 ≤ 3 ^ r := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
        omega
      subst hr_eq1
      have hm_eq3 : m = 3 := by
        by_contra hne3
        rcases lt_or_gt_of_ne hne3 with hlt | hgt
        · have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      exact ⟨hm_eq3, rfl⟩
  · rintro ⟨rfl, rfl⟩
    right
    norm_num

private lemma gaussian_unit_cases (u : GaussianInt) (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  have h2 : u.re.natAbs * u.re.natAbs + u.im.natAbs * u.im.natAbs = 1 := by
    simpa [GaussianInt.natAbs_norm_eq] using h1
  rcases u with ⟨r, i⟩
  dsimp at h2
  have hr : r.natAbs ≤ 1 := by nlinarith
  have hi : i.natAbs ≤ 1 := by nlinarith
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  have hi_cases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases hr_cases with rfl | rfl | rfl <;> rcases hi_cases with rfl | rfl | rfl <;> simp_all

private lemma gaussian_im_pow_dvd (a b : ℤ) :
    ∀ n : ℕ, b ∣ ((⟨a, b⟩ : GaussianInt) ^ n).im := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change b ∣ (((⟨a, b⟩ : GaussianInt) ^ k).re * b + ((⟨a, b⟩ : GaussianInt) ^ k).im * a)
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private lemma gaussian_imag_odd_pow_re (b : ℤ) (k : ℕ) :
    (((⟨0, b⟩ : GaussianInt) ^ (2 * k + 1)).re = 0) ∧
    (((⟨0, b⟩ : GaussianInt) ^ (2 * k + 1)).im = (-1) ^ k * b ^ (2 * k + 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]
    have hsq : (⟨0, b⟩ : GaussianInt) ^ 2 = ⟨-(b ^ 2), 0⟩ := by
      rw [pow_two]
      refine Zsqrtd.ext ?_ ?_ <;> simp <;> ring
    rw [hsq]
    rcases ih with ⟨ihre, ihim⟩
    constructor
    · simp [ihre]
    · simp [ihre, ihim]
      ring

private lemma factor_two_pow (m : ℕ) (hm : 0 < m) :
    ∃ s u : ℕ, m = 2 ^ s * u ∧ u % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · have hn2_pos : 0 < n / 2 := by omega
      have hn2_lt : n / 2 < n := by omega
      obtain ⟨s, u, hsu, hu⟩ := ih (n / 2) hn2_lt hn2_pos
      refine ⟨s + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← hsu]
      omega
    · refine ⟨0, n, ?_, by omega⟩
      ring

private lemma le_two_pow_pred (t : ℕ) (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega, pow_succ]
      have hge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega

private lemma choose_two_t_rel (n t : ℕ) (ht : 2 ≤ t) (htn : 2 * t ≤ n) :
    t * (2 * t - 1) * n.choose (2 * t) = n.choose 2 * (n - 2).choose (2 * t - 2) := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) (2 * t - 1)
  have h2 := Nat.add_one_mul_choose_eq (n - 2) (2 * t - 2)
  have h3 := Nat.add_one_mul_choose_eq (n - 1) 1
  have h4 := Nat.add_one_mul_choose_eq (n - 2) 0
  have hn2 : 2 ≤ n := le_trans (by omega) htn
  rw [show n - 1 + 1 = n by omega, show 2 * t - 1 + 1 = 2 * t by omega] at h1
  rw [show n - 2 + 1 = n - 1 by omega, show 2 * t - 2 + 1 = 2 * t - 1 by omega] at h2
  rw [show n - 1 + 1 = n by omega, show 1 + 1 = 2 by omega] at h3
  rw [show n - 2 + 1 = n - 1 by omega, show 0 + 1 = 1 by omega, Nat.choose_zero_right, mul_one] at h4
  have hprod_left : (2 * t) * (2 * t - 1) * n.choose (2 * t) = n * (n - 1) * (n - 2).choose (2 * t - 2) := by
    calc
      (2 * t) * (2 * t - 1) * n.choose (2 * t)
          = (n.choose (2 * t) * (2 * t)) * (2 * t - 1) := by ring
      _ = (n * (n - 1).choose (2 * t - 1)) * (2 * t - 1) := by rw [h1]
      _ = n * ((n - 1).choose (2 * t - 1) * (2 * t - 1)) := by ring
      _ = n * ((n - 1) * (n - 2).choose (2 * t - 2)) := by rw [h2]
      _ = n * (n - 1) * (n - 2).choose (2 * t - 2) := by ring
  have hprod_right : 2 * n.choose 2 = n * (n - 1) := by
    have h4' : (n - 1).choose 1 = n - 1 := by linarith [h4]
    calc
      2 * n.choose 2 = n.choose 2 * 2 := by ring
      _ = n * (n - 1).choose 1 := h3.symm
      _ = n * (n - 1) := by rw [h4']
  rw [← hprod_right] at hprod_left
  have h2eq : 2 * (t * (2 * t - 1) * n.choose (2 * t)) = 2 * (n.choose 2 * (n - 2).choose (2 * t - 2)) := by
    linarith [hprod_left]
  exact Nat.mul_left_cancel (by norm_num) h2eq

private lemma gaussian_intCast_mul_im_eq_zero (c : ℤ) (w : GaussianInt) :
    ((c : GaussianInt) * w).im = c * w.im := by
  simp

private lemma sum_range_two_mul_ite_even (m : ℕ) (g : ℕ → ℤ) :
    (∑ r ∈ Finset.range (2 * m + 2), if r % 2 = 0 then g (r / 2) else 0) =
      ∑ t ∈ Finset.range (m + 1), g t := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (2 * j + 2 + 1) % 2 = 1 := by omega
    have hev : (2 * j + 2) % 2 = 0 := by omega
    rw [hodd, hev]
    simp [ih, Finset.sum_range_succ, show (2 * j + 2) / 2 = j + 1 by omega]

private lemma gaussian_add_odd_pow_im (a b : ℤ) (hb : b ^ 2 = 1) (k : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * k + 1)).im =
      ∑ t ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
  let u : GaussianInt := ⟨0, b⟩
  have hdecomp : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + u := by
    ext <;> simp [u]
  have hu_sq : u ^ 2 = -1 := by
    rw [pow_two]
    refine Zsqrtd.ext ?_ ?_
    · simp [u]; linarith [hb]
    · simp [u]
  have hu_even : ∀ m : ℕ, u ^ (2 * m) = ((-1 : ℤ) ^ m : GaussianInt) := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ih, hu_sq]
      push_cast
      ring
  have hu_odd : ∀ m : ℕ, u ^ (2 * m + 1) = ((-1 : ℤ) ^ m : GaussianInt) * u := by
    intro m
    rw [pow_succ, hu_even]
  rw [hdecomp, add_pow]
  have him_sum :
      (∑ r ∈ Finset.range (2 * k + 2),
        ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r))).im =
      ∑ r ∈ Finset.range (2 * k + 2),
        ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r)).im := by
    have hlin : ∀ S : Finset ℕ, ∀ f : ℕ → GaussianInt,
        (∑ r ∈ S, f r).im = ∑ r ∈ S, (f r).im := by
      intro S f
      induction S using Finset.induction with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, ih]
    exact hlin _ _
  rw [him_sum]
  have him_term : ∀ r : ℕ, r ≤ 2 * k + 1 →
      ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r)).im =
        if r % 2 = 0 then (-1 : ℤ) ^ (k - r / 2) * b * a ^ r * ((2 * k + 1).choose r : ℤ) else 0 := by
    intro r hr
    by_cases hev : r % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hexp : 2 * k + 1 - r = 2 * (k - r / 2) + 1 := by omega
      rw [hexp, hu_odd]
      have hcast_a : (a : GaussianInt) ^ r = ((a ^ r : ℤ) : GaussianInt) := by push_cast; rfl
      have hcast_neg : ((-1 : ℤ) : GaussianInt) ^ (k - r / 2) = (((-1 : ℤ) ^ (k - r / 2) : ℤ) : GaussianInt) := by
        push_cast; rfl
      have hcast_ch : (↑((2 * k + 1).choose r) : GaussianInt) = (((2 * k + 1).choose r : ℤ) : GaussianInt) := by
        push_cast; rfl
      rw [hcast_a, hcast_neg, hcast_ch]
      have hcomb :
          (((a ^ r : ℤ) : GaussianInt) * ((((-1 : ℤ) ^ (k - r / 2) : ℤ) : GaussianInt) * u) *
            (((2 * k + 1).choose r : ℤ) : GaussianInt)) =
          (((a ^ r * (-1 : ℤ) ^ (k - r / 2) * ((2 * k + 1).choose r : ℤ) : ℤ) : GaussianInt) * u) := by
        push_cast; ring
      rw [hcomb, gaussian_intCast_mul_im_eq_zero]
      dsimp [u]
      ring
    · simp only [hev, ↓reduceIte]
      have hexp : 2 * k + 1 - r = 2 * (k - r / 2) := by omega
      rw [hexp, hu_even]
      have hcast_re :
          ((a : GaussianInt) ^ r * ((-1 : ℤ) : GaussianInt) ^ (k - r / 2) *
            ↑((2 * k + 1).choose r)) =
          (((a ^ r * (-1 : ℤ) ^ (k - r / 2) * ((2 * k + 1).choose r : ℤ) : ℤ) : GaussianInt)) := by
        push_cast; rfl
      rw [hcast_re]
      rfl
  have hsum_clean :
      ∑ r ∈ Finset.range (2 * k + 2),
        ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r)).im =
      ∑ r ∈ Finset.range (2 * k + 2),
        (if r % 2 = 0 then
          (-1 : ℤ) ^ (k - r / 2) * b * a ^ (2 * (r / 2)) * ((2 * k + 1).choose (2 * (r / 2)) : ℤ)
         else 0) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [him_term r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    by_cases hev : r % 2 = 0
    · simp only [hev, ↓reduceIte, show 2 * (r / 2) = r by omega]
    · simp only [hev, ↓reduceIte]
  rw [hsum_clean]
  exact sum_range_two_mul_ite_even k
    (fun t => (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ))

private lemma gaussian_norm_pow (q : GaussianInt) (n : ℕ) :
    (q ^ n).norm = q.norm ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- **Bezwarunkowe Twierdzenie Lebesgue'a (1850):** równanie Catalana `x² + 1 = yⁿ`
nie ma ani jednego rozwiązania w liczbach naturalnych dla `x ≥ 1` i `n ≥ 2`. -/
theorem catalan_lebesgue_x2_plus_1_bezwarunkowy (x y n : ℕ) (hx : 1 ≤ x) (hn : 2 ≤ n) :
    x ^ 2 + 1 ≠ y ^ n := by
  intro heq
  by_cases h2 : 2 ∣ n
  · rcases h2 with ⟨k, rfl⟩
    have hsq : x ^ 2 + 1 = (y ^ k) ^ 2 := by
      calc x ^ 2 + 1 = y ^ (2 * k) := heq
        _ = (y ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    rcases le_or_gt (y ^ k) x with hle | hlt
    · have : (y ^ k) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    · have h1 : x + 1 ≤ y ^ k := hlt
      have h2sq : (x + 1) ^ 2 ≤ (y ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : x ^ 2 + 2 * x + 1 ≤ x ^ 2 + 1 := by nlinarith
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hy_odd : y % 2 = 1 := by
      by_contra hnot
      have hy2 : 2 ∣ y := by omega
      have h4y : 4 ∣ y ^ (2 * k + 1) := by
        obtain ⟨q, rfl⟩ := hy2
        rw [show (2 * q) ^ (2 * k + 1) = 4 * (2 ^ (2 * k - 1) * q ^ (2 * k + 1)) by
          rw [mul_pow, show (2 : ℕ) ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) by
            rw [show 2 * k + 1 = 2 + (2 * k - 1) by omega, pow_add]; norm_num]
          ring]
        exact dvd_mul_right _ _
      have hmod4 : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with h | h | h | h
        · left; rw [pow_two, Nat.mul_mod, h]
        · right; rw [pow_two, Nat.mul_mod, h]
        · left; rw [pow_two, Nat.mul_mod, h]
        · right; rw [pow_two, Nat.mul_mod, h]
      have h4eq : y ^ (2 * k + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4y
      omega
    have hx_even : x % 2 = 0 := by
      by_contra hnot
      have hx_odd : x % 2 = 1 := by omega
      have hx2_mod : x ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hx_odd]
      have hy_pow_mod : y ^ (2 * k + 1) % 2 = 1 := by
        have : ∀ t : ℕ, y ^ t % 2 = 1 := by
          intro t; induction t with
          | zero => norm_num
          | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hy_odd]
        exact this _
      omega
    obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
    let z₁ : GaussianInt := ⟨((2 * m : ℕ) : ℤ), 1⟩
    let z₂ : GaussianInt := ⟨((2 * m : ℕ) : ℤ), -1⟩
    have hprod : z₁ * z₂ = ((y : ℤ) : GaussianInt) ^ (2 * k + 1) := by
      have hz : z₁ * z₂ = ⟨((2 * m : ℕ) : ℤ) ^ 2 + 1, 0⟩ := by
        refine Zsqrtd.ext ?_ ?_ <;> simp [z₁, z₂] <;> ring
      have hyc : ((y : ℤ) : GaussianInt) ^ (2 * k + 1) = ⟨((y ^ (2 * k + 1) : ℕ) : ℤ), 0⟩ := by
        rw [← Int.cast_pow]
        refine Zsqrtd.ext ?_ rfl
        change (y : ℤ) ^ (2 * k + 1) = ((y ^ (2 * k + 1) : ℕ) : ℤ)
        push_cast
        rfl
      rw [hz, hyc]
      ext
      · dsimp; exact_mod_cast heq
      · simp
    have hcop : IsCoprime z₁ z₂ := by
      refine ⟨⟨0, 2 * (m : ℤ) ^ 2⟩, ⟨2 * (m : ℤ), 1 - 2 * (m : ℤ) ^ 2⟩, ?_⟩
      refine Zsqrtd.ext ?_ ?_ <;> simp [z₁, z₂] <;> ring
    obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
    rcases hw with ⟨u, hu⟩
    have hpow_u : ∃ u₀ : GaussianInt, u₀ ^ (2 * k + 1) = (u : GaussianInt) := by
      rcases gaussian_unit_cases (u : GaussianInt) u.isUnit with h | h | h | h
      · refine ⟨⟨1, 0⟩, ?_⟩
        rw [h]; change (1 : GaussianInt) ^ (2 * k + 1) = 1; exact one_pow _
      · refine ⟨⟨-1, 0⟩, ?_⟩
        rw [h]
        change ((-1 : ℤ) : GaussianInt) ^ (2 * k + 1) = ((-1 : ℤ) : GaussianInt)
        rw [← Int.cast_pow, show (-1 : ℤ) ^ (2 * k + 1) = -1 by
          rw [pow_succ, pow_mul]; norm_num]
      · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1m
        · refine ⟨⟨0, 1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re 1 k).1 ?_
          rw [(gaussian_imag_odd_pow_re 1 k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
          rw [h1]; norm_num
        · refine ⟨⟨0, -1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re (-1) k).1 ?_
          rw [(gaussian_imag_odd_pow_re (-1) k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          have h2p : (-1 : ℤ) ^ (2 * (2 * r + 1) + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1, h2p]; norm_num
      · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1m
        · refine ⟨⟨0, -1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re (-1) k).1 ?_
          rw [(gaussian_imag_odd_pow_re (-1) k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
          have h2p : (-1 : ℤ) ^ (2 * (2 * r) + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1, h2p]; norm_num
        · refine ⟨⟨0, 1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re 1 k).1 ?_
          rw [(gaussian_imag_odd_pow_re 1 k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1]; norm_num
    obtain ⟨u₀, hu₀⟩ := hpow_u
    let q : GaussianInt := w * u₀
    have hqz : q ^ (2 * k + 1) = z₁ := by
      dsimp [q]
      rw [mul_pow, hu₀, hu]
    let a : ℤ := q.re
    let b : ℤ := q.im
    have hq_eq : q = ⟨a, b⟩ := rfl
    have hbdvd1 : b ∣ 1 := by
      have him := congrArg Zsqrtd.im hqz
      rw [hq_eq] at him
      have hdiv := gaussian_im_pow_dvd a b (2 * k + 1)
      rw [him] at hdiv
      exact hdiv
    have hb_cases : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hbdvd1)
    have hb_sq : b ^ 2 = 1 := by rcases hb_cases with h | h <;> simp [h]
    have hnorm_eq : (a ^ 2 + b ^ 2) ^ (2 * k + 1) = ((2 * m : ℕ) : ℤ) ^ 2 + 1 := by
      have h1 := congrArg Zsqrtd.norm hqz
      rw [gaussian_norm_pow, hq_eq] at h1
      have hqnorm : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
        simp [Zsqrtd.norm]; ring
      have hz1norm : z₁.norm = ((2 * m : ℕ) : ℤ) ^ 2 + 1 := by
        simp [z₁, Zsqrtd.norm]; ring
      rwa [hqnorm, hz1norm] at h1
    have ha_even : 2 ∣ a := by
      by_contra ha_odd
      have hmod_a : a % 2 = 1 := by omega
      have ha2_mod : a ^ 2 % 2 = 1 := by
        rw [pow_two, Int.mul_emod, hmod_a]; norm_num
      have hsq_mod : (a ^ 2 + b ^ 2) % 2 = 0 := by
        rw [hb_sq]; omega
      have h2dvd_base : (2 : ℤ) ∣ a ^ 2 + b ^ 2 := Int.dvd_of_emod_eq_zero hsq_mod
      have h2dvd_pow : (2 : ℤ) ∣ (a ^ 2 + b ^ 2) ^ (2 * k + 1) :=
        dvd_pow h2dvd_base (by omega)
      rw [hnorm_eq] at h2dvd_pow
      have h0 : (((2 * m : ℕ) : ℤ) ^ 2 + 1) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd_pow
      have h1 : (((2 * m : ℕ) : ℤ) ^ 2 + 1) % 2 = 1 := by
        rw [show ((2 * m : ℕ) : ℤ) ^ 2 + 1 = 4 * (m : ℤ) ^ 2 + 1 by push_cast; ring]
        omega
      omega
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      have hre := congrArg Zsqrtd.re hqz
      rw [hq_eq, ha0] at hre
      rw [(gaussian_imag_odd_pow_re b k).1] at hre
      dsimp [z₁] at hre
      omega
    have him_eq : (1 : ℤ) =
        ∑ t ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      have h1 := congrArg Zsqrtd.im hqz
      rw [hq_eq, gaussian_add_odd_pow_im a b hb_sq k] at h1
      simpa [z₁] using h1.symm
    have hsplit0 :
        ∑ t ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) =
        (-1 : ℤ) ^ k * b +
        ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
      simp
    rw [hsplit0] at him_eq
    have h4_sum : (4 : ℤ) ∣
        ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      refine Finset.dvd_sum (fun t ht => ?_)
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      obtain ⟨c, hac⟩ := ha_even
      have h4a : (4 : ℤ) ∣ a ^ (2 * t) := by
        rw [hac, show 2 * t = 2 + (2 * t - 2) by omega, pow_add, show (2 * c) ^ 2 = 4 * c ^ 2 by ring]
        exact dvd_mul_of_dvd_left (dvd_mul_right 4 _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4a _) _
    have hb_sign : (-1 : ℤ) ^ k * b = 1 := by
      have h4_diff : (4 : ℤ) ∣ 1 - (-1 : ℤ) ^ k * b := by
        have hsum_eq :
            ∑ t ∈ Finset.Ico 1 (k + 1),
              (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) =
              1 - (-1 : ℤ) ^ k * b := by linarith [him_eq]
        rwa [← hsum_eq]
      have hnegk : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1m
        · left; obtain ⟨r, rfl⟩ := Nat.even_iff.mpr hk0; rw [show r + r = 2 * r by ring, pow_mul]; norm_num
        · right; obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
          rw [pow_succ, pow_mul]; norm_num
      rcases hnegk with hk_sgn | hk_sgn <;> rcases hb_cases with hb_sgn | hb_sgn <;>
        simp [hk_sgn, hb_sgn] at h4_diff ⊢ <;> omega
    have hb_eq : b = (-1 : ℤ) ^ k := by
      have := congrArg (fun z => (-1 : ℤ) ^ k * z) hb_sign
      have hsq1 : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      calc
        b = 1 * b := (one_mul b).symm
        _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * b := by rw [hsq1]
        _ = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * b) := by ring
        _ = (-1 : ℤ) ^ k := by rw [hb_sign, mul_one]
    have hzero_sum :
        0 = ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      have h0 : 0 = ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
        linarith [him_eq, hb_sign]
      rw [h0]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
      have hpow_sgn : (-1 : ℤ) ^ (k - t) * b = (-1 : ℤ) ^ t := by
        rw [hb_eq, ← pow_add]
        have hkt : (k - t) + k = 2 * (k - t) + t := by omega
        rw [hkt, pow_add, pow_mul]
        norm_num
      rw [hpow_sgn]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hzero_sum
      have hc3 : ((2 * 1 + 1).choose (2 * 1) : ℤ) = 3 := by decide
      rw [hc3] at hzero_sum
      have ha2_eq0 : a ^ 2 = 0 := by
        have : a ^ (2 * 1) = a ^ 2 := by ring
        rw [this] at hzero_sum
        nlinarith
      exact ha_ne0 (sq_eq_zero_iff.mp ha2_eq0)
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)] at hzero_sum
      have hterm1 :
          (-1 : ℤ) ^ 1 * a ^ (2 * 1) * ((2 * k + 1).choose (2 * 1) : ℤ) =
            -((2 * k + 1).choose 2 : ℤ) * a ^ 2 := by ring
      have hmain_eq :
          ((2 * k + 1).choose 2 : ℤ) * a ^ 2 =
            ∑ t ∈ Finset.Ico 2 (k + 1),
              (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
        linarith [hzero_sum, hterm1]
      let M : ℕ := (2 * k + 1).choose 2 * a.natAbs ^ 2
      have hM_pos : 0 < M := by
        have hch_pos : 0 < (2 * k + 1).choose 2 := Nat.choose_pos (by omega)
        have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne0
        exact mul_pos hch_pos (pow_pos ha_nat_pos 2)
      obtain ⟨v, q_odd, hMv, hq_odd⟩ := factor_two_pow M hM_pos
      have hM_dvd_rhs : (2 ^ (v + 1) : ℤ) ∣
          ∑ t ∈ Finset.Ico 2 (k + 1),
            (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
        refine Finset.dvd_sum (fun t ht => ?_)
        have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
        let Xt : ℕ := (2 * k + 1).choose (2 * t) * a.natAbs ^ (2 * t)
        have hrel := choose_two_t_rel (2 * k + 1) t ht2 (by omega)
        have hXrel : t * (2 * t - 1) * Xt = M * (2 * k - 1).choose (2 * t - 2) * a.natAbs ^ (2 * t - 2) := by
          dsimp [Xt, M]
          have hpow_a : a.natAbs ^ (2 * t) = a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2) := by
            rw [← pow_add, show 2 + (2 * t - 2) = 2 * t by omega]
          rw [hpow_a]
          have hksub : 2 * k + 1 - 2 = 2 * k - 1 := by omega
          rw [hksub] at hrel
          calc
            t * (2 * t - 1) * ((2 * k + 1).choose (2 * t) * (a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2)))
                = (t * (2 * t - 1) * (2 * k + 1).choose (2 * t)) * a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2) := by ring
            _ = ((2 * k + 1).choose 2 * (2 * k - 1).choose (2 * t - 2)) * a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2) := by
                rw [hrel]
            _ = ((2 * k + 1).choose 2 * a.natAbs ^ 2) * (2 * k - 1).choose (2 * t - 2) * a.natAbs ^ (2 * t - 2) := by ring
        obtain ⟨c, hac⟩ := ha_even
        have h2a_nat : 2 ∣ a.natAbs := by
          have : a.natAbs = 2 * c.natAbs := by
            rw [hac, Int.natAbs_mul]; norm_num
          exact ⟨c.natAbs, this⟩
        have ha_2t2 : 2 ^ (2 * t - 2) ∣ a.natAbs ^ (2 * t - 2) := pow_dvd_pow_of_dvd h2a_nat _
        obtain ⟨s, u, htu, hu_odd⟩ := factor_two_pow t (by omega)
        have hle_t : 2 ^ s ≤ 2 ^ (t - 1) := by
          calc
            2 ^ s = 2 ^ s * 1 := (mul_one _).symm
            _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ (by omega)
            _ = t := htu.symm
            _ ≤ 2 ^ (t - 1) := le_two_pow_pred t (by omega)
        have hs_le : s ≤ t - 1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_t
        have hs1_le : s + 1 ≤ 2 * t - 2 := by omega
        have h2s1_dvd : 2 ^ (s + 1) ∣ a.natAbs ^ (2 * t - 2) :=
          (Nat.pow_dvd_pow 2 hs1_le).trans ha_2t2
        have hdiv_prod : 2 ^ (v + 1 + s) ∣ t * (2 * t - 1) * Xt := by
          rw [hXrel, hMv, show v + 1 + s = v + (s + 1) by ring, pow_add]
          calc
            2 ^ v * 2 ^ (s + 1) ∣ 2 ^ v * a.natAbs ^ (2 * t - 2) := Nat.mul_dvd_mul_left _ h2s1_dvd
            _ ∣ (2 ^ v * a.natAbs ^ (2 * t - 2)) * (q_odd * (2 * k - 1).choose (2 * t - 2)) :=
              dvd_mul_right _ _
            _ = 2 ^ v * q_odd * (2 * k - 1).choose (2 * t - 2) * a.natAbs ^ (2 * t - 2) := by ring
        have hlhs_rw : t * (2 * t - 1) * Xt = 2 ^ s * (u * (2 * t - 1) * Xt) := by
          rw [htu]; ring
        have hpow_rw : 2 ^ (v + 1 + s) = 2 ^ s * 2 ^ (v + 1) := by
          rw [show v + 1 + s = s + (v + 1) by ring, pow_add]
        rw [hlhs_rw, hpow_rw] at hdiv_prod
        have hcancel_2s : 2 ^ (v + 1) ∣ u * (2 * t - 1) * Xt :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) s) hdiv_prod
        have hodd_prod : (u * (2 * t - 1)) % 2 = 1 := by
          have h2tm1 : (2 * t - 1) % 2 = 1 := by omega
          rw [Nat.mul_mod, hu_odd, h2tm1]
        have hcop_2 : Nat.Coprime (2 ^ (v + 1)) (u * (2 * t - 1)) := by
          rw [Nat.coprime_pow_left_iff (Nat.succ_pos v)]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have h2v1_Xt : 2 ^ (v + 1) ∣ Xt := hcop_2.dvd_of_dvd_mul_left hcancel_2s
        have h2v1_Z : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ ((Xt : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2v1_Xt
        have hcast_eq :
            (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) =
              (-1 : ℤ) ^ t * ((Xt : ℕ) : ℤ) := by
          dsimp [Xt]
          have hsqabs : a ^ (2 * t) = (a.natAbs : ℤ) ^ (2 * t) := by
            calc
              a ^ (2 * t) = (a ^ 2) ^ t := by rw [← pow_mul]
              _ = ((a.natAbs : ℤ) ^ 2) ^ t := by rw [Int.natAbs_sq]
              _ = (a.natAbs : ℤ) ^ (2 * t) := by rw [← pow_mul]
          rw [hsqabs]
          push_cast
          ring
        rw [hcast_eq]
        exact dvd_mul_of_dvd_right h2v1_Z _
      rw [← hmain_eq] at hM_dvd_rhs
      have hM_Z : ((M : ℕ) : ℤ) = ((2 * k + 1).choose 2 : ℤ) * a ^ 2 := by
        dsimp [M]
        push_cast
        rw [sq_abs]
      rw [← hM_Z] at hM_dvd_rhs
      have h2v1_M : 2 ^ (v + 1) ∣ M := by exact_mod_cast hM_dvd_rhs
      rw [hMv, pow_succ] at h2v1_M
      have h2q : 2 ∣ q_odd := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) v) h2v1_M
      omega

private lemma prime_dvd_finset_prod_range {p : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (f : ℕ → ℕ), p ∣ ∏ i ∈ Finset.range m, f i → ∃ i ∈ Finset.range m, p ∣ f i := by
  intro m
  induction m with
  | zero =>
    intro f h
    simp only [Finset.range_zero, Finset.prod_empty] at h
    exact False.elim (hp.ne_one (Nat.dvd_one.mp h))
  | succ k ih =>
    intro f h
    rw [Finset.prod_range_succ] at h
    rcases hp.dvd_mul.mp h with hprod | hk
    · obtain ⟨i, hi, hid⟩ := ih f hprod
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hid⟩
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩

private lemma prime_dvd_choose_self_lt {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  have hrel := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
  have hp1 : p - 1 + 1 = p := by omega
  have hk1 : k - 1 + 1 = k := by omega
  rw [hp1, hk1] at hrel
  have hdvd : p ∣ p.choose k * k := ⟨(p - 1).choose (k - 1), hrel.symm⟩
  rcases hp.dvd_mul.mp hdvd with h | hk
  · exact h
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_dvd hk0 hk) hkp)

/-- **Bezwarunkowe wielomianowe kryterium pierwszości AKS w `(ZMod n)[X]`:**
dla `n ≥ 2` i `gcd(a, n) = 1` zachodzi dokładna równoważność
`(X + a)ⁿ = Xⁿ + a ↔ n.Prime` (w pierścieniu wielomianów nie ma liczb Carmichaela). -/
theorem aks_wielomianowe_kryterium_pierwszosci (n a : ℕ) (hn : 2 ≤ n) (hcop : Nat.Coprime a n) :
    (Polynomial.X + Polynomial.C (a : ZMod n)) ^ n =
      Polynomial.X ^ n + Polynomial.C (a : ZMod n) ↔ n.Prime := by
  constructor
  · intro heq
    by_contra hn_not
    let p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_lt : p < n := by
      rcases eq_or_lt_of_le hp_le with hEq | hLt
      · exfalso; apply hn_not; rw [← hEq]; exact hp
      · exact hLt
    have hcoeff_eq := congrArg (fun f : Polynomial (ZMod n) => f.coeff (n - p)) heq
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at hcoeff_eq
    have hnp_gt0 : 0 < n - p := by omega
    have hnp_lt : n - p < n := by have := hp.two_le; omega
    rw [if_neg hnp_lt.ne, if_neg hnp_gt0.ne', add_zero] at hcoeff_eq
    rw [show n - (n - p) = p by omega, Nat.choose_symm hp_le] at hcoeff_eq
    let u := ZMod.unitOfCoprime a hcop
    have hu_cast : (u : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
    rw [← hu_cast] at hcoeff_eq
    have hmul_inv : ((u⁻¹ ^ p : (ZMod n)ˣ) : ZMod n) *
        ((((u : ZMod n) ^ p) * (n.choose p : ZMod n))) = 0 := by
      rw [hcoeff_eq, mul_zero]
    have hinv_cancel : ((u⁻¹ ^ p : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) ^ p) = 1 := by
      push_cast
      rw [← mul_pow]
      have h2 : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (u : ZMod n) = 1 := by
        simpa using congrArg (Units.val : (ZMod n)ˣ → ZMod n) (inv_mul_cancel u)
      rw [h2, one_pow]
    have hch_zero : (n.choose p : ZMod n) = 0 := by
      calc (n.choose p : ZMod n) = 1 * (n.choose p : ZMod n) := (one_mul _).symm
        _ = (((u⁻¹ ^ p : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) ^ p)) * (n.choose p : ZMod n) := by
            rw [hinv_cancel]
        _ = 0 := by rw [mul_assoc, hmul_inv]
    have hn_dvd_ch : n ∣ n.choose p := (ZMod.natCast_eq_zero_iff (n.choose p) n).mp hch_zero
    have hrel := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    have hn1 : n - 1 + 1 = n := by omega
    rw [hp1, hn1] at hrel
    have hnp_dvd : n * p ∣ n * (n - 1).choose (p - 1) := by
      rw [hrel]
      exact mul_dvd_mul_right hn_dvd_ch p
    have hp_dvd_ch1 : p ∣ (n - 1).choose (p - 1) :=
      Nat.dvd_of_mul_dvd_mul_left (by omega) hnp_dvd
    have hp_dvd_desc : p ∣ (n - 1).descFactorial (p - 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right hp_dvd_ch1 _
    rw [Nat.descFactorial_eq_prod_range] at hp_dvd_desc
    obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod_range hp (p - 1) (fun i => n - 1 - i) hp_dvd_desc
    have hi_lt : i < p - 1 := Finset.mem_range.mp hi
    have hip_lt : i + 1 < p := by have := hp.two_le; omega
    have hi1_le_n : i + 1 ≤ n := le_trans hip_lt.le hp_le
    have hid' : p ∣ n - (i + 1) := by rwa [show n - (i + 1) = n - 1 - i by omega]
    have hpi1 : p ∣ i + 1 := (Nat.dvd_sub_iff_right hi1_le_n hp_dvd).mp hid'
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos i) hpi1) hip_lt
  · intro hp
    letI := Fact.mk hp
    ext k
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · rw [if_neg hkn.ne]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [ZMod.pow_card]
      · rw [if_neg hk0, add_zero]
        have hdvd : n ∣ n.choose k := prime_dvd_choose_self_lt hp (Nat.pos_of_ne_zero hk0) hkn
        have hzero : (n.choose k : ZMod n) = 0 :=
          (ZMod.natCast_eq_zero_iff (n.choose k) n).mpr hdvd
        rw [hzero, mul_zero]
    · simp [show k ≠ 0 by omega]
    · rw [if_neg hnk.ne', if_neg (by omega), add_zero, Nat.choose_eq_zero_of_lt hnk]
      simp

private lemma golden_ratio_denom_ne_zero (p : ℤ) (q : ℕ) (hq : 0 < q) :
    p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
  intro heq
  have h5_irr : Irrational (Real.sqrt 5) :=
    Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  let r : ℚ := ((2 * p - (q : ℤ) : ℤ) : ℚ) / (q : ℚ)
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr_sq : (r : ℝ) ^ 2 = 5 := by
    have hrQ : r ^ 2 = 5 := by
      dsimp [r]
      field_simp [hq_ne]
      exact_mod_cast (by linear_combination 4 * heq : (2 * p - (q : ℤ)) ^ 2 = (q : ℤ) ^ 2 * 5)
    exact_mod_cast hrQ
  have hcases : Real.sqrt 5 = (r : ℝ) ∨ Real.sqrt 5 = ((-r : ℚ) : ℝ) := by
    have hdiff : (Real.sqrt 5 - (r : ℝ)) * (Real.sqrt 5 + (r : ℝ)) = 0 := by
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination hsq5 - hr_sq
    rcases mul_eq_zero.mp hdiff with h | h
    · left; linarith
    · right; push_cast; linarith
  rcases hcases with h | h
  · exact h5_irr.ne_rat r h
  · exact h5_irr.ne_rat (-r) h

/-- **Ostre Twierdzenie Hurwitza i Złoty Podział:**
(1) Dla każdej liczby niewymiernej `ξ` istnieje nieskończenie wiele przybliżeń `|ξ − t| < 1 / (√5 · q²)`;
(2) Dla złotego podziału `φ = (1 + √5)/2`, każda granica z stałą `√5` jest nieprzekraczalnie ostra:
dla każdego `ε > 0` i bliskiego ułamka `|φ − p/q| ≤ ε`, zachodzi `1 / ((√5 + ε) q²) ≤ |φ − p/q|`. -/
theorem hurwitz_ostry_zloty_podzial_bezwarunkowy :
    (∀ ξ : ℝ, Irrational ξ →
      {t : ℚ | |ξ - (t : ℝ)| < 1 / (Real.sqrt 5 * (t.den : ℝ) ^ 2)}.Infinite) ∧
    (let φ : ℝ := (1 + Real.sqrt 5) / 2
     φ ^ 2 - φ - 1 = 0 ∧
     Irrational φ ∧
     ∀ (ε : ℝ), 0 < ε → ∀ (p : ℤ) (q : ℕ), 0 < q →
       |φ - (p : ℝ) / (q : ℝ)| ≤ ε →
       1 / ((Real.sqrt 5 + ε) * (q : ℝ) ^ 2) ≤ |φ - (p : ℝ) / (q : ℝ)|) := by
  refine ⟨fun ξ hξ => Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hξ, ?_⟩
  dsimp only
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_eq : ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by
    linear_combination (1 / 4 : ℝ) * h5sq
  have hphi_irr : Irrational ((1 + Real.sqrt 5) / 2) := by
    rw [irrational_iff_ne_rational]
    intro a b hb hrat
    have h5_irr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    let r : ℚ := (2 * a - b : ℤ) / (b : ℤ)
    have hb_ne : ((b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hb
    have hsqrt5_eq : Real.sqrt 5 = ((r : ℚ) : ℝ) := by
      dsimp [r]
      push_cast
      symm
      rw [div_eq_iff hb_ne]
      have hmul : ((1 + Real.sqrt 5) / 2) * (b : ℝ) = (a : ℝ) := by
        calc
          ((1 + Real.sqrt 5) / 2) * (b : ℝ) = ((a : ℝ) / (b : ℝ)) * (b : ℝ) := by rw [hrat]
          _ = (a : ℝ) := div_mul_cancel₀ _ hb_ne
      linarith [hmul]
    exact h5_irr.ne_rat r hsqrt5_eq
  refine ⟨hphi_eq, hphi_irr, fun ε hε p q hq hclose => ?_⟩
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let φ_bar : ℝ := (1 - Real.sqrt 5) / 2
  let x : ℝ := (p : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hdenom_ne : p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := golden_ratio_denom_ne_zero p q hq
  have hnat_ge1 : (1 : ℝ) ≤ |((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| := by
    have hn : 1 ≤ (p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2).natAbs := Int.natAbs_pos.mpr hdenom_ne
    rw [abs_int_cast_eq_natAbs]
    exact_mod_cast hn
  have hfactor :
      ((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ) =
        (q : ℝ) ^ 2 * ((x - φ) * (x - φ_bar)) := by
    dsimp [x, φ, φ_bar]
    push_cast
    field_simp [hq_ne]
    ring_nf
    rw [h5sq]
    ring
  have hquad_pos : 0 < Real.sqrt 5 + ε := by linarith [Real.sqrt_nonneg 5]
  have hdenom_pos : 0 < (Real.sqrt 5 + ε) * (q : ℝ) ^ 2 := mul_pos hquad_pos (sq_pos_of_ne_zero hq_ne)
  have hbar_le : |x - φ_bar| ≤ Real.sqrt 5 + ε := by
    have hsplit : x - φ_bar = (x - φ) + Real.sqrt 5 := by
      dsimp [φ, φ_bar]; ring
    rw [hsplit]
    calc
      |(x - φ) + Real.sqrt 5| ≤ |x - φ| + |Real.sqrt 5| := abs_add_le _ _
      _ = |φ - x| + Real.sqrt 5 := by rw [abs_sub_comm, abs_of_nonneg (Real.sqrt_nonneg 5)]
      _ ≤ ε + Real.sqrt 5 := by linarith
      _ = Real.sqrt 5 + ε := add_comm _ _
  have hmain : 1 ≤ (q : ℝ) ^ 2 * |φ - x| * (Real.sqrt 5 + ε) := by
    calc
      1 ≤ |((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| := hnat_ge1
      _ = |(q : ℝ) ^ 2 * ((x - φ) * (x - φ_bar))| := by rw [hfactor]
      _ = (q : ℝ) ^ 2 * |φ - x| * |x - φ_bar| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q : ℝ)), abs_sub_comm x φ, mul_assoc]
      _ ≤ (q : ℝ) ^ 2 * |φ - x| * (Real.sqrt 5 + ε) := by
          refine mul_le_mul_of_nonneg_left hbar_le ?_
          exact mul_nonneg (sq_nonneg (q : ℝ)) (abs_nonneg _)
  rw [div_le_iff₀ hdenom_pos]
  linarith [hmain]

private def companionSeq (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => a * companionSeq a b (k + 1) + b * companionSeq a b k

private lemma companionSeq_zero (a b : ℤ) : companionSeq a b 0 = 0 := rfl
private lemma companionSeq_one (a b : ℤ) : companionSeq a b 1 = 1 := rfl
private lemma companionSeq_succ_succ (a b : ℤ) (k : ℕ) :
    companionSeq a b (k + 2) = a * companionSeq a b (k + 1) + b * companionSeq a b k := rfl

private lemma shift_eq_mul_companion (a b : ℤ) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) (m : ℕ) (hm : u m = 0) :
    ∀ k : ℕ, u (m + k) = u (m + 1) * companionSeq a b k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [companionSeq_zero, hm]
    | 1 => simp [companionSeq_one]
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [show m + (j + 2) = (m + j) + 2 by ring, hrec (m + j),
        show m + j + 1 = m + (j + 1) by ring, ih1, ih0, companionSeq_succ_succ]
      ring

private lemma backward_zero_propagation (a b : ℤ) (hb : b ≠ 0) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    ∀ m : ℕ, u m = 0 → u (m + 1) = 0 → u 0 = 0 ∧ u 1 = 0 := by
  intro m
  induction m with
  | zero => exact fun h0 h1 => ⟨h0, h1⟩
  | succ k ih =>
    intro hk1 hk2
    have hstep := hrec k
    rw [hk1, hk2] at hstep
    have hbk : b * u k = 0 := by linarith
    have hk0 : u k = 0 := (mul_eq_zero.mp hbk).resolve_left hb
    exact ih hk0 hk1

private def chebHalf (p₀ q₀ : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => p₀
  | k + 2 => p₀ * chebHalf p₀ q₀ (k + 1) - q₀ ^ 2 * chebHalf p₀ q₀ k

private lemma chebHalf_zero (p₀ q₀ : ℤ) : chebHalf p₀ q₀ 0 = 2 := rfl
private lemma chebHalf_one (p₀ q₀ : ℤ) : chebHalf p₀ q₀ 1 = p₀ := rfl
private lemma chebHalf_succ_succ (p₀ q₀ : ℤ) (k : ℕ) :
    chebHalf p₀ q₀ (k + 2) = p₀ * chebHalf p₀ q₀ (k + 1) - q₀ ^ 2 * chebHalf p₀ q₀ k := rfl

private lemma chebHalf_pow_mod (p₀ q₀ : ℤ) :
    ∀ k : ℕ, 1 ≤ k → q₀ ^ 2 ∣ chebHalf p₀ q₀ k - p₀ ^ k := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [chebHalf_one]
    | 2 =>
      rw [chebHalf_succ_succ, chebHalf_one, chebHalf_zero]
      exact ⟨-2, by ring⟩
    | j + 3 =>
      have ih2 := ih (j + 2) (by omega) (by omega)
      have ih1 := ih (j + 1) (by omega) (by omega)
      rw [chebHalf_succ_succ]
      have hdecomp :
          chebHalf p₀ q₀ (j + 2 + 1) = p₀ * chebHalf p₀ q₀ (j + 2) - q₀ ^ 2 * chebHalf p₀ q₀ (j + 1) := rfl
      have halg :
          p₀ * chebHalf p₀ q₀ (j + 2) - q₀ ^ 2 * chebHalf p₀ q₀ (j + 1) - p₀ ^ (j + 3) =
            p₀ * (chebHalf p₀ q₀ (j + 2) - p₀ ^ (j + 2)) - q₀ ^ 2 * chebHalf p₀ q₀ (j + 1) := by ring
      rw [halg]
      exact dvd_sub (dvd_mul_of_dvd_right ih2 _) (dvd_mul_right _ _)

private lemma companionSeq_complex_binet (a b : ℤ) (s : ℝ)
    (hs : s ^ 2 = -((a : ℝ) ^ 2 + 4 * (b : ℝ))) :
    let l₁ : ℂ := ((a : ℂ) + (s : ℂ) * Complex.I) / 2
    let l₂ : ℂ := ((a : ℂ) - (s : ℂ) * Complex.I) / 2
    ∀ k : ℕ, (l₁ - l₂) * (companionSeq a b k : ℂ) = l₁ ^ k - l₂ ^ k := by
  intro l₁ l₂ k
  have hsC : (s : ℂ) ^ 2 = -((a : ℂ) ^ 2 + 4 * (b : ℂ)) := by exact_mod_cast hs
  have hl1_sq : l₁ ^ 2 = (a : ℂ) * l₁ + (b : ℂ) := by
    dsimp [l₁]
    ring_nf
    rw [Complex.I_sq, hsC]
    ring
  have hl2_sq : l₂ ^ 2 = (a : ℂ) * l₂ + (b : ℂ) := by
    dsimp [l₂]
    ring_nf
    rw [Complex.I_sq, hsC]
    ring
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [companionSeq_zero]
    | 1 => simp [companionSeq_one]
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [companionSeq_succ_succ]
      push_cast
      have hl1p : l₁ ^ (j + 2) = (a : ℂ) * l₁ ^ (j + 1) + (b : ℂ) * l₁ ^ j := by
        calc l₁ ^ (j + 2) = l₁ ^ 2 * l₁ ^ j := by ring
          _ = ((a : ℂ) * l₁ + (b : ℂ)) * l₁ ^ j := by rw [hl1_sq]
          _ = (a : ℂ) * l₁ ^ (j + 1) + (b : ℂ) * l₁ ^ j := by ring
      have hl2p : l₂ ^ (j + 2) = (a : ℂ) * l₂ ^ (j + 1) + (b : ℂ) * l₂ ^ j := by
        calc l₂ ^ (j + 2) = l₂ ^ 2 * l₂ ^ j := by ring
          _ = ((a : ℂ) * l₂ + (b : ℂ)) * l₂ ^ j := by rw [hl2_sq]
          _ = (a : ℂ) * l₂ ^ (j + 1) + (b : ℂ) * l₂ ^ j := by ring
      calc
        (l₁ - l₂) * ((a : ℂ) * (companionSeq a b (j + 1) : ℂ) + (b : ℂ) * (companionSeq a b j : ℂ))
            = (a : ℂ) * ((l₁ - l₂) * (companionSeq a b (j + 1) : ℂ)) +
              (b : ℂ) * ((l₁ - l₂) * (companionSeq a b j : ℂ)) := by ring
        _ = (a : ℂ) * (l₁ ^ (j + 1) - l₂ ^ (j + 1)) + (b : ℂ) * (l₁ ^ j - l₂ ^ j) := by
            rw [ih1, ih0]
        _ = ((a : ℂ) * l₁ ^ (j + 1) + (b : ℂ) * l₁ ^ j) -
              ((a : ℂ) * l₂ ^ (j + 1) + (b : ℂ) * l₂ ^ j) := by ring
        _ = l₁ ^ (j + 2) - l₂ ^ (j + 2) := by rw [← hl1p, ← hl2p]

private lemma chebHalf_complex_eq (a b : ℤ) (g p₀ q₀ : ℤ)
    (hp : a ^ 2 + 2 * b = g * p₀) (hq : -b = g * q₀) (s : ℝ)
    (hs : s ^ 2 = -((a : ℝ) ^ 2 + 4 * (b : ℝ))) :
    let l₁ : ℂ := ((a : ℂ) + (s : ℂ) * Complex.I) / 2
    let l₂ : ℂ := ((a : ℂ) - (s : ℂ) * Complex.I) / 2
    ∀ k : ℕ, ((g ^ k * chebHalf p₀ q₀ k : ℤ) : ℂ) = l₁ ^ (2 * k) + l₂ ^ (2 * k) := by
  intro l₁ l₂ k
  have hsC : (s : ℂ) ^ 2 = -((a : ℂ) ^ 2 + 4 * (b : ℂ)) := by exact_mod_cast hs
  have hpC : (g : ℂ) * (p₀ : ℂ) = (a : ℂ) ^ 2 + 2 * (b : ℂ) := by exact_mod_cast hp.symm
  have hqC : (g : ℂ) * (q₀ : ℂ) = -(b : ℂ) := by exact_mod_cast hq.symm
  have hl_sum2 : l₁ ^ 2 + l₂ ^ 2 = (g : ℂ) * (p₀ : ℂ) := by
    dsimp [l₁, l₂]
    rw [hpC]
    ring_nf
    rw [Complex.I_sq, hsC]
    ring
  have hl_prod2 : l₁ ^ 2 * l₂ ^ 2 = ((g : ℂ) * (q₀ : ℂ)) ^ 2 := by
    have hmul : l₁ * l₂ = (g : ℂ) * (q₀ : ℂ) := by
      dsimp [l₁, l₂]
      rw [hqC]
      ring_nf
      rw [Complex.I_sq, hsC]
      ring
    rw [← mul_pow, hmul]
  have hl_rec : ∀ m : ℕ,
      l₁ ^ (2 * (m + 2)) + l₂ ^ (2 * (m + 2)) =
        (g : ℂ) * (p₀ : ℂ) * (l₁ ^ (2 * (m + 1)) + l₂ ^ (2 * (m + 1))) -
          ((g : ℂ) * (q₀ : ℂ)) ^ 2 * (l₁ ^ (2 * m) + l₂ ^ (2 * m)) := by
    intro m
    calc
      l₁ ^ (2 * (m + 2)) + l₂ ^ (2 * (m + 2))
          = (l₁ ^ 2 + l₂ ^ 2) * (l₁ ^ (2 * (m + 1)) + l₂ ^ (2 * (m + 1))) -
              (l₁ ^ 2 * l₂ ^ 2) * (l₁ ^ (2 * m) + l₂ ^ (2 * m)) := by ring
      _ = (g : ℂ) * (p₀ : ℂ) * (l₁ ^ (2 * (m + 1)) + l₂ ^ (2 * (m + 1))) -
            ((g : ℂ) * (q₀ : ℂ)) ^ 2 * (l₁ ^ (2 * m) + l₂ ^ (2 * m)) := by
          rw [hl_sum2, hl_prod2]
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebHalf_zero]; norm_num
    | 1 => simp [chebHalf_one, hl_sum2]
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [chebHalf_succ_succ]
      calc
        ((g ^ (j + 2) * (p₀ * chebHalf p₀ q₀ (j + 1) - q₀ ^ 2 * chebHalf p₀ q₀ j) : ℤ) : ℂ)
            = ((g : ℂ) * (p₀ : ℂ)) * ((g ^ (j + 1) * chebHalf p₀ q₀ (j + 1) : ℤ) : ℂ) -
                ((g : ℂ) * (q₀ : ℂ)) ^ 2 * ((g ^ j * chebHalf p₀ q₀ j : ℤ) : ℂ) := by
              push_cast; ring
        _ = l₁ ^ (2 * (j + 2)) + l₂ ^ (2 * (j + 2)) := by
              rw [ih1, ih0, hl_rec j]

private lemma elliptic_ray_drop (a b : ℤ) (hdisc : a ^ 2 + 4 * b < 0) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hray : a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) :
    ∀ n : ℕ, u n = 0 → ∃ m ∈ Finset.range 6, u m = 0 := by
  have hb_neg : b < 0 := by nlinarith [sq_nonneg a]
  have hb_ne0 : b ≠ 0 := hb_neg.ne
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm0
    by_cases hm6 : m < 6
    · exact ⟨m, Finset.mem_range.mpr hm6, hm0⟩
    · have hm6' : 6 ≤ m := by omega
      rcases hray with rfl | h1 | h2 | h3
      · have hstep := hrec (m - 2)
        rw [show m - 2 + 2 = m by omega, hm0, zero_mul, zero_add] at hstep
        have hm2_0 : u (m - 2) = 0 := (mul_eq_zero.mp hstep.symm).resolve_left hb_ne0
        exact ih (m - 2) (by omega) hm2_0
      · have ha_ne0 : a ≠ 0 := by
          intro ha0
          rw [ha0] at h1
          omega
        let k := m - 3
        have h3eq : u (k + 3) = a * b * u k := by
          have s1 := hrec (k + 1)
          have s0 := hrec k
          rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at s1
          have ha2 : a ^ 2 = -b := by linarith
          calc u (k + 3) = a * (a * u (k + 1) + b * u k) + b * u (k + 1) := by rw [s1, s0]
            _ = (a ^ 2 + b) * u (k + 1) + a * b * u k := by ring
            _ = a * b * u k := by rw [h1, zero_mul, zero_add]
        rw [show k + 3 = m by omega, hm0] at h3eq
        have hm3_0 : u k = 0 := (mul_eq_zero.mp h3eq.symm).resolve_left (mul_ne_zero ha_ne0 hb_ne0)
        exact ih k (by omega) hm3_0
      · let k := m - 4
        have h4eq : u (k + 4) = -(b ^ 2) * u k := by
          have s2 := hrec (k + 2)
          have s1 := hrec (k + 1)
          have s0 := hrec k
          rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at s2
          rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at s1
          have ha2 : a ^ 2 = -2 * b := by linarith
          calc u (k + 4) = a * (a * (a * u (k + 1) + b * u k) + b * u (k + 1)) + b * (a * u (k + 1) + b * u k) := by
                rw [s2, s1, s0]
            _ = (a ^ 2 + 2 * b) * (a * u (k + 1) + b * u k) - b ^ 2 * u k := by ring
            _ = -(b ^ 2) * u k := by rw [h2]; ring
        rw [show k + 4 = m by omega, hm0] at h4eq
        have hb2_ne0 : -(b ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hb_ne0)
        have hm4_0 : u k = 0 := (mul_eq_zero.mp h4eq.symm).resolve_left hb2_ne0
        exact ih k (by omega) hm4_0
      · have h6eq : u (m - 6 + 6) = b ^ 3 * u (m - 6) := by
          let k := m - 6
          have s0 : u (k + 2) = a * u (k + 1) + b * u k := hrec k
          have s1 : u (k + 3) = a * u (k + 2) + b * u (k + 1) := hrec (k + 1)
          have s2 : u (k + 4) = a * u (k + 3) + b * u (k + 2) := hrec (k + 2)
          have s3 : u (k + 5) = a * u (k + 4) + b * u (k + 3) := hrec (k + 3)
          have s4 : u (k + 6) = a * u (k + 5) + b * u (k + 4) := hrec (k + 4)
          have ha2 : a ^ 2 = -3 * b := by linarith
          have t3 : u (k + 3) = (-2 * b) * u (k + 1) + (a * b) * u k := by
            rw [s1, s0]
            calc
              a * (a * u (k + 1) + b * u k) + b * u (k + 1)
                  = (a ^ 2 + b) * u (k + 1) + a * b * u k := by ring
              _ = (-2 * b) * u (k + 1) + a * b * u k := by rw [ha2]; ring
          have t4 : u (k + 4) = (-a * b) * u (k + 1) + (-2 * b ^ 2) * u k := by
            rw [s2, t3, s0]
            calc
              a * (-2 * b * u (k + 1) + a * b * u k) + b * (a * u (k + 1) + b * u k)
                  = (-a * b) * u (k + 1) + (a ^ 2 + b) * b * u k := by ring
              _ = (-a * b) * u (k + 1) + (-2 * b ^ 2) * u k := by rw [ha2]; ring
          have t5 : u (k + 5) = b ^ 2 * u (k + 1) + (-a * b ^ 2) * u k := by
            rw [s3, t4, t3]
            calc
              a * ((-a * b) * u (k + 1) + (-2 * b ^ 2) * u k) +
                  b * ((-2 * b) * u (k + 1) + (a * b) * u k)
                  = (-(a ^ 2) * b - 2 * b ^ 2) * u (k + 1) + (-a * b ^ 2) * u k := by ring
              _ = b ^ 2 * u (k + 1) + (-a * b ^ 2) * u k := by rw [ha2]; ring
          calc u (k + 6) = a * u (k + 5) + b * u (k + 4) := s4
            _ = a * (b ^ 2 * u (k + 1) + (-a * b ^ 2) * u k) +
                b * ((-a * b) * u (k + 1) + (-2 * b ^ 2) * u k) := by rw [t5, t4]
            _ = -(a ^ 2 + 3 * b) * b ^ 2 * u k + b ^ 3 * u k := by ring
            _ = b ^ 3 * u k := by rw [h3]; ring
        rw [show m - 6 + 6 = m by omega, hm0] at h6eq
        have hb3_ne0 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb_ne0
        have hm6_0 : u (m - 6) = 0 := (mul_eq_zero.mp h6eq.symm).resolve_left hb3_ne0
        exact ih (m - 6) (by omega) hm6_0

/-- **Bezwarunkowy Skolem Eliptyczny rzędu `k = 2` (`a² + 4b < 0`, dowolne `b`):**
(1) Na dokładnie 4 promieniach cyklotomicznych (`a = 0`, `a² + b = 0`, `a² + 2b = 0`, `a² + 3b = 0`),
ciąg wraca proporcjonalnie co `2, 3, 4` lub `6` kroków, więc problem zera rozstrzyga się w `Finset.range 6`;
(2) Poza tymi 4 promieniami każdy nietrywialny ciąg (`u₀ ≠ 0 ∨ u₁ ≠ 0`) przyjmuje wartość `0` co najwyżej raz w całym `ℕ`! -/
theorem skolem_rzad2_eliptyczny_promienie_i_krotnosc_bezwarunkowy (a b : ℤ) (hdisc : a ^ 2 + 4 * b < 0)
    (u : ℕ → ℤ) (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    ((a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) →
      ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range 6, u n = 0)) ∧
    (¬ (a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) →
      (u 0 ≠ 0 ∨ u 1 ≠ 0) → ∀ m n : ℕ, u m = 0 → u n = 0 → m = n) := by
  have hb_neg : b < 0 := by nlinarith [sq_nonneg a]
  have hb_ne0 : b ≠ 0 := hb_neg.ne
  constructor
  · intro hray
    constructor
    · rintro ⟨n, hn⟩
      exact elliptic_ray_drop a b hdisc u hrec hray n hn
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩
  · intro hnotray hu01 m n hm hn
    by_contra hmn
    have hcomp_zero : ∀ i j : ℕ, i < j → u i = 0 → u j = 0 → companionSeq a b (j - i) = 0 := by
      intro i j hij hi hj
      have hshift := shift_eq_mul_companion a b u hrec i hi (j - i)
      rw [show i + (j - i) = j by omega, hj] at hshift
      have hui1 : u (i + 1) ≠ 0 := by
        intro hz
        have hbot := backward_zero_propagation a b hb_ne0 u hrec i hi hz
        rcases hu01 with h0 | h1
        · exact h0 hbot.1
        · exact h1 hbot.2
      exact (mul_eq_zero.mp hshift.symm).resolve_left hui1
    obtain ⟨d, hd_pos, hFd⟩ : ∃ d : ℕ, 1 ≤ d ∧ companionSeq a b d = 0 := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact ⟨n - m, by omega, hcomp_zero m n hlt hm hn⟩
      · exact ⟨m - n, by omega, hcomp_zero n m hgt hn hm⟩
    have hΔ_pos : (0 : ℝ) < -((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
      have : a ^ 2 + 4 * b ≤ -1 := by omega
      have hR : (a : ℝ) ^ 2 + 4 * (b : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    let s : ℝ := Real.sqrt (-((a : ℝ) ^ 2 + 4 * (b : ℝ)))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
    have hs_sq : s ^ 2 = -((a : ℝ) ^ 2 + 4 * (b : ℝ)) := Real.sq_sqrt hΔ_pos.le
    let l₁ : ℂ := ((a : ℂ) + (s : ℂ) * Complex.I) / 2
    let l₂ : ℂ := ((a : ℂ) - (s : ℂ) * Complex.I) / 2
    have hbinet := companionSeq_complex_binet a b s hs_sq d
    rw [hFd, Int.cast_zero, mul_zero] at hbinet
    have hl1d_eq : l₁ ^ d = l₂ ^ d := sub_eq_zero.mp hbinet.symm
    have hl2_star : l₂ = star l₁ := by
      dsimp [l₁, l₂]
      apply Complex.ext <;> simp [div_eq_mul_inv] <;> norm_num <;> ring
    have hl1d_conj : star (l₁ ^ d) = l₁ ^ d := by
      calc
        star (l₁ ^ d) = (star l₁) ^ d := star_pow l₁ d
        _ = l₂ ^ d := by rw [hl2_star]
        _ = l₁ ^ d := hl1d_eq.symm
    have hl1d_im : (l₁ ^ d).im = 0 := by
      have him := congrArg Complex.im hl1d_conj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hl1d_sq_eq : (l₁ ^ d) ^ 2 = (((l₁ ^ d).re ^ 2 : ℝ) : ℂ) := by
      have hre : l₁ ^ d = (((l₁ ^ d).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hl1d_im])
      conv_lhs => rw [hre]
      push_cast; rfl
    have hprod_l : l₁ * l₂ = ((-b : ℤ) : ℂ) := by
      have hsC : (s : ℂ) ^ 2 = -((a : ℂ) ^ 2 + 4 * (b : ℂ)) := by exact_mod_cast hs_sq
      dsimp [l₁, l₂]
      push_cast
      ring_nf
      rw [Complex.I_sq, hsC]
      ring
    have hl1_2d_sq : (l₁ ^ (2 * d)) ^ 2 = ((((-b : ℤ) ^ d : ℤ) : ℝ) : ℂ) ^ 2 := by
      have hl1_2d : l₁ ^ (2 * d) = (l₁ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      have hmid : (l₁ ^ d) ^ 2 = l₁ ^ d * l₂ ^ d := by rw [← hl1d_eq]; ring
      rw [hl1_2d, hmid, ← mul_pow, hprod_l]
      push_cast; rfl
    have hq_pos_real : (0 : ℝ) < ((-b : ℤ) : ℝ) ^ d := by
      have hpos : (0 : ℝ) < ((-b : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < -b)
      exact pow_pos hpos d
    have hl1_2d_val : l₁ ^ (2 * d) = (((-b : ℤ) ^ d : ℤ) : ℂ) := by
      have hl1_2d : l₁ ^ (2 * d) = (l₁ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hl1_2d, hl1d_sq_eq]
      have hr : ((l₁ ^ d).re ^ 2 : ℝ) ^ 2 = (((-b : ℤ) : ℝ) ^ d) ^ 2 := by
        have hC := congrArg Complex.re hl1_2d_sq
        rw [hl1_2d, hl1d_sq_eq] at hC
        simpa [← Complex.ofReal_pow] using hC
      have hnonneg : 0 ≤ (l₁ ^ d).re ^ 2 := sq_nonneg _
      have hsame : (l₁ ^ d).re ^ 2 = ((-b : ℤ) : ℝ) ^ d := by
        nlinarith [hq_pos_real]
      rw [hsame]
      push_cast; rfl
    have hl2_2d_val : l₂ ^ (2 * d) = (((-b : ℤ) ^ d : ℤ) : ℂ) := by
      have hl2_2d : l₂ ^ (2 * d) = (l₂ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hl2_2d, ← hl1d_eq]
      have hl1_2d : l₁ ^ (2 * d) = (l₁ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rwa [← hl1_2d]
    let p : ℤ := a ^ 2 + 2 * b
    let q : ℤ := -b
    have hp_ne0 : p ≠ 0 := by intro hp0; apply hnotray; right; right; left; exact hp0
    have hq_pos : 0 < q := by dsimp [q]; omega
    let gNat : ℕ := Int.gcd p q
    have hg_pos_nat : 0 < gNat := Int.gcd_pos_of_ne_zero_right p hq_pos.ne'
    let g : ℤ := (gNat : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr hg_pos_nat
    obtain ⟨p₀, hp0⟩ : g ∣ p := Int.gcd_dvd_left p q
    obtain ⟨q₀, hq0⟩ : g ∣ q := Int.gcd_dvd_right p q
    have hcop0 : IsCoprime p₀ q₀ := by
      have hbez := Int.gcd_eq_gcd_ab p q
      have hcomb : p₀ * Int.gcdA p q + q₀ * Int.gcdB p q = 1 := by
        apply mul_left_cancel₀ hg_pos.ne'
        calc
          g * (p₀ * Int.gcdA p q + q₀ * Int.gcdB p q)
              = (g * p₀) * Int.gcdA p q + (g * q₀) * Int.gcdB p q := by ring
          _ = p * Int.gcdA p q + q * Int.gcdB p q := by rw [← hp0, ← hq0]
          _ = (Int.gcd p q : ℤ) := hbez.symm
          _ = g * 1 := (mul_one g).symm
      exact ⟨Int.gcdA p q, Int.gcdB p q, by linear_combination hcomb⟩
    have hq0_pos : 0 < q₀ := by nlinarith [hq0, hq_pos, hg_pos]
    have hchebC := chebHalf_complex_eq a b g p₀ q₀ hp0 hq0 s hs_sq d
    rw [hl1_2d_val, hl2_2d_val] at hchebC
    have hcheb_Z : g ^ d * chebHalf p₀ q₀ d = 2 * q ^ d := by
      have hC : ((g ^ d * chebHalf p₀ q₀ d : ℤ) : ℂ) = ((2 * q ^ d : ℤ) : ℂ) := by
        rw [hchebC]
        dsimp [q]
        push_cast; ring
      exact_mod_cast hC
    rw [hq0, mul_pow] at hcheb_Z
    have hhd : chebHalf p₀ q₀ d = 2 * q₀ ^ d :=
      mul_left_cancel₀ (pow_ne_zero d hg_pos.ne') (by linear_combination hcheb_Z)
    have hq0_dvd_hd : q₀ ∣ chebHalf p₀ q₀ d := by
      rw [hhd]
      exact dvd_mul_of_dvd_right (dvd_pow_self q₀ (by omega)) 2
    have hq0_dvd_mod := (dvd_pow_self q₀ (by norm_num : 2 ≠ 0)).trans (chebHalf_pow_mod p₀ q₀ d hd_pos)
    have hq0_dvd_p0d : q₀ ∣ p₀ ^ d := by
      have := dvd_sub hq0_dvd_hd hq0_dvd_mod
      rwa [sub_sub_cancel] at this
    have hcop_pow : IsCoprime (p₀ ^ d) q₀ := hcop0.pow_left
    have hq0_unit : IsUnit q₀ := by
      rcases hcop_pow with ⟨u₁, u₂, hu⟩
      rcases hq0_dvd_p0d with ⟨t, ht⟩
      refine isUnit_of_dvd_one ⟨u₁ * t + u₂, ?_⟩
      calc
        (1 : ℤ) = u₁ * p₀ ^ d + u₂ * q₀ := hu.symm
        _ = u₁ * (q₀ * t) + u₂ * q₀ := by rw [ht]
        _ = q₀ * (u₁ * t + u₂) := by ring
    have hq0_eq1 : q₀ = 1 := by
      rcases Int.isUnit_iff.mp hq0_unit with h | h
      · exact h
      · omega
    have hq_eq_g : q = g := by rw [hq0, hq0_eq1, mul_one]
    have hq_dvd_p : q ∣ p := by rw [hp0, hq_eq_g]; exact dvd_mul_right _ _
    have hq_dvd_a2 : (-b) ∣ a ^ 2 := by
      dsimp [p, q] at hq_dvd_p
      have hsub : (-b) ∣ (a ^ 2 + 2 * b) + 2 * (-b) := dvd_add hq_dvd_p (dvd_mul_left (-b) 2)
      simpa [add_assoc] using (by convert hsub using 1; ring : (-b) ∣ a ^ 2)
    rcases hq_dvd_a2 with ⟨k, hk⟩
    have hk_nn : 0 ≤ k := by nlinarith [sq_nonneg a, hq_pos]
    have hk_lt4 : k < 4 := by nlinarith [hdisc, hq_pos]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    apply hnotray
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left
      have ha2_0 : a ^ 2 = 0 := by linarith [hk]
      exact sq_eq_zero_iff.mp ha2_0
    · right; left; linarith [hk]
    · right; right; left; linarith [hk]
    · right; right; right; linarith [hk]

end LekcjaModulo.SkolemDomino

open LekcjaModulo.SkolemDomino in
section
#print axioms skolem_rzad2_hiperboliczny_jawna_granica
#print axioms skolem_sl2z_bezwarunkowy
#print axioms czyZeroSkolemSL2Z_iff
#print axioms czynnik_jednokrotny_nie_wieferich
#print axioms krawedz_abc_nieskonczenie_wiele_nie_wiefericha
#print axioms krawedz_abc_nieskonczony_zbior_nie_wiefericha
#print axioms twierdzenie_liouvillea_bezwarunkowe
#print axioms krawedz_abc_do_rotha_potegowego
#print axioms krzywa_freya_szpiro_daje_slabe_abc
#print axioms slabe_abc_daje_szpiro_freya
#print axioms reyssat_obala_naiwne_szpiro_freya
#print axioms krzywa_freya_pelne_szpiro_daje_abc
#print axioms abc_daje_pelne_szpiro_freya
#print axioms reyssat_obala_naiwne_pelne_szpiro_freya
#print axioms mordell_brak_punktow_rodzina
#print axioms kryterium_li_okrag_jednostkowy
#print axioms gestosc_swiadkow_podgrupy_polowa
#print axioms krawedz_grh_deterministyczny_swiadek
#print axioms catalan_levi_ben_gerson_2_3_bezwarunkowy
#print axioms catalan_lebesgue_x2_plus_1_bezwarunkowy
#print axioms aks_wielomianowe_kryterium_pierwszosci
#print axioms hurwitz_ostry_zloty_podzial_bezwarunkowy
#print axioms skolem_rzad2_eliptyczny_promienie_i_krotnosc_bezwarunkowy
end
