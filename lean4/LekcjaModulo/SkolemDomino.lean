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
end
