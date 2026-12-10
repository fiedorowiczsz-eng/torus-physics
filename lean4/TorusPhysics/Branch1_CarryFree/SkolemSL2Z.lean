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
# Branch I — Unconditional Order-2 & Full SL(2,ℤ) Decidable Skolem–Mahler–Lech

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.SkolemDomino`).
Proves `Goal_01`: computable zero-index cutoff & decidable procedure `czyZeroSkolemSL2Z`.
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

/-- Jednoprzebiegowy skaner stanu rekurencji `ℤ × ℤ` (bez konstruowania `List.range` ani
kwadratowego powtarzania iteracji od początku): sprawdza co najwyżej `n` stanów z wczesnym
zatrzymaniem przy trafieniu w `z.1 = 0`. -/
def zeroPrzedKrokami (krok : ℤ × ℤ → ℤ × ℤ) : ℕ → ℤ × ℤ → Bool
  | 0, _ => false
  | n + 1, z => if z.1 = 0 then true else zeroPrzedKrokami krok n (krok z)

/-- Dokładna specyfikacja jednoprzebiegowego skanera `zeroPrzedKrokami` jako istnienia
indeksu `i < n`, w którym pierwsza współrzędna iterowanego stanu wynosi `0`. -/
theorem zeroPrzedKrokami_iff (krok : ℤ × ℤ → ℤ × ℤ) (n : ℕ) (z : ℤ × ℤ) :
    zeroPrzedKrokami krok n z = true ↔ ∃ i < n, ((krok^[i]) z).1 = 0 := by
  induction n generalizing z with
  | zero => simp [zeroPrzedKrokami]
  | succ n ih =>
    by_cases hz : z.1 = 0
    · simp only [zeroPrzedKrokami, hz, ↓reduceIte, true_iff]
      exact ⟨0, Nat.zero_lt_succ _, hz⟩
    · simp only [zeroPrzedKrokami, hz, ↓reduceIte, ih]
      constructor
      · rintro ⟨i, hi, hzero⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using hzero⟩
      · rintro ⟨i, hi, hzero⟩
        cases i with
        | zero => exact (hz hzero).elim
        | succ i =>
          exact ⟨i, Nat.lt_of_succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using hzero⟩

/-- Jednoprzebiegowa (`O(B)` aktualizacji pary) funkcja decyzyjna dla pętli unimodularnej rzędu 2. -/
def czyZeroSkolemJednoPrzejscie (a b u0 u1 : ℤ) : Bool :=
  zeroPrzedKrokami (GrafPokrycWynikan.krokPetliRekurencyjnej b a)
    (granicaSkolem2 a b u0 u1 + 1) (u0, u1)

/-- Jednoprzebiegowa procedura zwraca dokładnie tę samą odpowiedź co `czyZeroSkolemSL2Z`
dla wszystkich danych całkowitych `(a, b, u0, u1)`. -/
theorem czyZeroSkolemJednoPrzejscie_eq_SL2Z (a b u0 u1 : ℤ) :
    czyZeroSkolemJednoPrzejscie a b u0 u1 = czyZeroSkolemSL2Z a b u0 u1 := by
  apply Bool.eq_iff_iff.mpr
  rw [czyZeroSkolemJednoPrzejscie, zeroPrzedKrokami_iff, czyZeroSkolemSL2Z, List.any_eq_true]
  simp only [List.mem_range, beq_iff_eq]

/-- Pełna poprawność jednoprzebiegowej procedury decyzyjnej Skolema dla dowolnej rekurencji
unimodularnej rzędu 2 (`b = ±1`, tzn. `det ∈ {±1}` w `GL(2, ℤ)`). -/
theorem czyZeroSkolemJednoPrzejscie_iff (a b : ℤ) (hb : b = 1 ∨ b = -1) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    czyZeroSkolemJednoPrzejscie a b (u 0) (u 1) = true ↔ ∃ n : ℕ, u n = 0 := by
  rw [czyZeroSkolemJednoPrzejscie_eq_SL2Z]
  exact czyZeroSkolemSL2Z_iff a b hb u hrec

/-- Wykładnicze ograniczenie wzrostu współrzędnych stanu (i długości bitowej) wzdłuż `n`
kroków jednoprzebiegowego skanera `krokPetliRekurencyjnej`. -/
theorem skolem_wzrost_stanu_jednego_przebiegu (a b u0 u1 : ℤ) (n : ℕ) :
    let z := (GrafPokrycWynikan.krokPetliRekurencyjnej b a)^[n] (u0, u1)
    max |z.1| |z.2| ≤ (1 + |a| + |b|) ^ n * max |u0| |u1| := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    set z := (GrafPokrycWynikan.krokPetliRekurencyjnej b a)^[n] (u0, u1)
    change max |z.2| |b * z.1 + a * z.2| ≤ (1 + |a| + |b|) ^ (n + 1) * max |u0| |u1|
    have hm_nn : 0 ≤ max |u0| |u1| := le_trans (abs_nonneg u0) (le_max_left _ _)
    have hc_ge1 : (1 : ℤ) ≤ 1 + |a| + |b| := by
      have ha : 0 ≤ |a| := abs_nonneg a
      have hb : 0 ≤ |b| := abs_nonneg b
      linarith
    have hc_pow_pos : 0 ≤ (1 + |a| + |b|) ^ n := pow_nonneg (by linarith) n
    have h1 : |z.2| ≤ (1 + |a| + |b|) ^ (n + 1) * max |u0| |u1| := by
      have hz2 : |z.2| ≤ (1 + |a| + |b|) ^ n * max |u0| |u1| := le_trans (le_max_right _ _) ih
      have hmul : (1 + |a| + |b|) ^ n * max |u0| |u1| ≤
          (1 + |a| + |b|) * ((1 + |a| + |b|) ^ n * max |u0| |u1|) := by
        nlinarith [mul_nonneg hc_pow_pos hm_nn]
      have hpow : (1 + |a| + |b|) * ((1 + |a| + |b|) ^ n * max |u0| |u1|) =
          (1 + |a| + |b|) ^ (n + 1) * max |u0| |u1| := by
        rw [pow_succ']
        ring
      linarith
    have h2 : |b * z.1 + a * z.2| ≤ (1 + |a| + |b|) ^ (n + 1) * max |u0| |u1| := by
      have htri : |b * z.1 + a * z.2| ≤ |b| * |z.1| + |a| * |z.2| := by
        calc
          |b * z.1 + a * z.2| ≤ |b * z.1| + |a * z.2| := abs_add_le _ _
          _ = |b| * |z.1| + |a| * |z.2| := by rw [abs_mul, abs_mul]
      have hz1 : |z.1| ≤ (1 + |a| + |b|) ^ n * max |u0| |u1| := le_trans (le_max_left _ _) ih
      have hz2 : |z.2| ≤ (1 + |a| + |b|) ^ n * max |u0| |u1| := le_trans (le_max_right _ _) ih
      have hba : |b| * |z.1| + |a| * |z.2| ≤
          (|a| + |b|) * ((1 + |a| + |b|) ^ n * max |u0| |u1|) := by
        have h_b : |b| * |z.1| ≤ |b| * ((1 + |a| + |b|) ^ n * max |u0| |u1|) :=
          mul_le_mul_of_nonneg_left hz1 (abs_nonneg b)
        have h_a : |a| * |z.2| ≤ |a| * ((1 + |a| + |b|) ^ n * max |u0| |u1|) :=
          mul_le_mul_of_nonneg_left hz2 (abs_nonneg a)
        linarith
      have hle_step : (|a| + |b|) * ((1 + |a| + |b|) ^ n * max |u0| |u1|) ≤
          (1 + |a| + |b|) * ((1 + |a| + |b|) ^ n * max |u0| |u1|) := by
        nlinarith [mul_nonneg hc_pow_pos hm_nn]
      have hpow : (1 + |a| + |b|) * ((1 + |a| + |b|) ^ n * max |u0| |u1|) =
          (1 + |a| + |b|) ^ (n + 1) * max |u0| |u1| := by
        rw [pow_succ']
        ring
      linarith
    exact max_le h1 h2

end LekcjaModulo.SkolemDomino
