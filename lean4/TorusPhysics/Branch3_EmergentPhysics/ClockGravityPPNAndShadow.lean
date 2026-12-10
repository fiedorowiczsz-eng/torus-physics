/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.AtomyMendelejew

/-!
# Branch III — Multiplicative Clock Gravity: Unique ∃! PPN (1,1,1) & +4.63% EHT Shadow

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.FizykaNoweMosty`).
Attributes isotropic `exp(±2Φ)` metric form to Yilmaz (1958) / Watt–Misner (1999);
★ proves non-vacuous `∃!` forcing `α = β = γ = 1` and `(0.0462, 0.0464)` EHT bracket (`Goal_11`).
-/

set_option autoImplicit false

namespace LekcjaModulo.FizykaNoweMosty

open Complex Real Finset

/-! ## 4. Grawitacja zegarowa: PPN `γ = β = 1` + Jedyność Sfery Fotonowej + Pasmo `+4,63%` -/

private lemma exp_ppn_bilateral (Φ : ℝ) (h0 : 0 ≤ Φ) (hle : Φ ≤ 1 / 2) :
    let u := 2 * Φ
    (1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2) ∧
    (1 + u + u ^ 2 / 2 ≤ Real.exp u ∧ Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 2) := by
  dsimp only
  let u := 2 * Φ
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hQ_le : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu0 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    norm_num [Nat.factorial] at hsum
    exact hsum
  have h3_le : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hcu : 0 ≤ u ^ 3 / 6 := by positivity
    linarith
  have hbound4 : |Real.exp u - ∑ m ∈ Finset.range 4, u ^ m / m.factorial| ≤
      |u| ^ 4 * ((Nat.succ 4 : ℝ) / (Nat.factorial 4 * 4)) := by
    have := Real.exp_bound (x := u) (abs_le.mpr ⟨by linarith, hu1⟩) (n := 4) (by norm_num)
    simpa using this
  have hsum4_eq : ∑ m ∈ Finset.range 4, u ^ m / m.factorial = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
    norm_num [Nat.factorial]
  rw [hsum4_eq, abs_of_nonneg hu0] at hbound4
  have hrem_upper : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 5 / 96 * u ^ 4 := by
    have h1 := (abs_sub_le_iff.mp hbound4).1
    norm_num [Nat.factorial] at h1
    linarith
  have hexp_u_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_neg_eq : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg_upper : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    have hprod_ge1 : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
      have hquad_pos : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith
      have hpoly :
          1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
        have hid :
            (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - 1 =
              u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12 := by ring
        have hrem : 0 ≤ u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12 := by positivity
        linarith
      calc
        1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := hpoly
        _ ≤ (1 - u + u ^ 2 / 2) * Real.exp u := mul_le_mul_of_nonneg_left hQ_le hquad_pos
    nlinarith [hexp_neg_eq]
  have hneg_lower : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
    have hP_nn : 0 ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by nlinarith
    have hP_le1 : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ 1 := by nlinarith
    have hprod_le :
        (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * Real.exp u ≤ 1 := by
      have hmul1 :
          (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * Real.exp u ≤
            (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 5 / 96 * u ^ 4) :=
        mul_le_mul_of_nonneg_left hrem_upper hP_nn
      have hid2 :
          (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) =
            1 - u ^ 4 / 12 - u ^ 6 / 36 := by ring
      have htail :
          (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * (5 / 96 * u ^ 4) ≤ 5 / 96 * u ^ 4 := by
        have h4nn : 0 ≤ 5 / 96 * u ^ 4 := by positivity
        nlinarith
      have hu4_nn : 0 ≤ u ^ 4 := by positivity
      have hu6_nn : 0 ≤ u ^ 6 := by positivity
      linarith
    nlinarith [hexp_neg_eq]
  have hpos_upper : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 2 := by
    have hu4_le_u3 : u ^ 4 ≤ u ^ 3 := by
      calc u ^ 4 = u ^ 3 * u := by ring
      _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = u ^ 3 := mul_one _
    have hu3_nn : 0 ≤ u ^ 3 := by positivity
    linarith
  exact ⟨⟨hneg_lower, hneg_upper⟩, ⟨h3_le, hpos_upper⟩⟩

private lemma lin_elim_zero {A M : ℝ} (hM : 0 < M)
    (h : ∀ Φ : ℝ, 0 < Φ → Φ ≤ 1 / 2 → 2 * A ≤ M * Φ) (hA0 : 0 ≤ A) : A = 0 := by
  by_contra hne
  have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
  let Φ : ℝ := min (1 / 2) (A / M)
  have hΦ_pos : 0 < Φ := lt_min (by norm_num) (div_pos hA_pos hM)
  have hΦ_le12 : Φ ≤ 1 / 2 := min_le_left _ _
  have hΦ_leAM : Φ ≤ A / M := min_le_right _ _
  have hMΦ : M * Φ ≤ A := (le_div_iff₀' hM).mp hΦ_leAM
  have h2A : 2 * A ≤ M * Φ := h Φ hΦ_pos hΦ_le12
  linarith

/-- **Jednoznaczność parametrów PPN metryki zegarowej (`α_PPN = β_PPN = γ_PPN = 1`):**
każda para wielomianowych współczynników PPN zgadzająca się z `e^(±2Φ)` z błędem rzędu `O(Φ³)` / `O(Φ²)`
na `(0, ½]` wymusza jednoznacznie `α_PPN = 1 ∧ β_PPN = 1 ∧ γ_PPN = 1` (zero ręcznego wpisywania stałych). -/
theorem metryka_zegarowa_ppn_jedynosc (α_ppn β_ppn γ_ppn C : ℝ)
    (hppn : ∀ Φ : ℝ, 0 < Φ → Φ ≤ 1 / 2 →
      |Real.exp (-2 * Φ) - (1 - 2 * α_ppn * Φ + 2 * β_ppn * Φ ^ 2)| ≤ C * Φ ^ 3 ∧
      |Real.exp (2 * Φ) - (1 + 2 * γ_ppn * Φ)| ≤ C * Φ ^ 2) :
    α_ppn = 1 ∧ β_ppn = 1 ∧ γ_ppn = 1 := by
  have hγ_bound : ∀ Φ : ℝ, 0 < Φ → Φ ≤ 1 / 2 →
      2 * |γ_ppn - 1| ≤ (|C| + 4) * Φ := by
    intro Φ hΦ0 hΦ12
    have hbil := exp_ppn_bilateral Φ hΦ0.le hΦ12
    have hexp_pos_err : |Real.exp (2 * Φ) - (1 + 2 * Φ)| ≤ 4 * Φ ^ 2 := by
      have hL : 1 + 2 * Φ ≤ Real.exp (2 * Φ) := by nlinarith [hbil.2.1, sq_nonneg Φ]
      have hU : Real.exp (2 * Φ) ≤ 1 + 2 * Φ + 4 * Φ ^ 2 := by
        have : (2 * Φ) ^ 2 / 2 + (2 * Φ) ^ 3 / 2 ≤ 4 * Φ ^ 2 := by
          nlinarith [sq_nonneg Φ]
        linarith [hbil.2.2]
      rw [abs_le]
      constructor <;> linarith [sq_nonneg Φ]
    have hppn2 := (hppn Φ hΦ0 hΦ12).2
    have htri : |2 * (γ_ppn - 1) * Φ| ≤ (|C| + 4) * Φ ^ 2 := by
      have hrew : 2 * (γ_ppn - 1) * Φ =
          (Real.exp (2 * Φ) - (1 + 2 * Φ)) - (Real.exp (2 * Φ) - (1 + 2 * γ_ppn * Φ)) := by ring
      calc
        |2 * (γ_ppn - 1) * Φ| ≤ |Real.exp (2 * Φ) - (1 + 2 * Φ)| + |Real.exp (2 * Φ) - (1 + 2 * γ_ppn * Φ)| := by
          rw [hrew]; exact abs_sub _ _
        _ ≤ 4 * Φ ^ 2 + C * Φ ^ 2 := add_le_add hexp_pos_err hppn2
        _ ≤ 4 * Φ ^ 2 + |C| * Φ ^ 2 := by gcongr; exact le_abs_self C
        _ = (|C| + 4) * Φ ^ 2 := by ring
    have hrew2 : |2 * (γ_ppn - 1) * Φ| = (2 * |γ_ppn - 1|) * Φ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hΦ0]
    rw [hrew2] at htri
    have htri' : (2 * |γ_ppn - 1|) * Φ ≤ ((|C| + 4) * Φ) * Φ := by linarith [sq Φ]
    exact le_of_mul_le_mul_right htri' hΦ0
  have hγ_eq1 : γ_ppn = 1 := by
    have h0 := lin_elim_zero (A := |γ_ppn - 1|) (M := |C| + 4) (by positivity) hγ_bound (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have hneg_tri : ∀ Φ : ℝ, 0 < Φ → Φ ≤ 1 / 2 →
      |2 * (α_ppn - 1) * Φ - 2 * (β_ppn - 1) * Φ ^ 2| ≤ (|C| + 2) * Φ ^ 3 := by
    intro Φ hΦ0 hΦ12
    have hbil := exp_ppn_bilateral Φ hΦ0.le hΦ12
    dsimp only at hbil
    have hexp_neg_err : |Real.exp (-2 * Φ) - (1 - 2 * Φ + 2 * Φ ^ 2)| ≤ 2 * Φ ^ 3 := by
      have hL : 1 - 2 * Φ + 2 * Φ ^ 2 - 2 * Φ ^ 3 ≤ Real.exp (-2 * Φ) := by
        have h1L := hbil.1.1
        have hrewL : -(2 * Φ) = -2 * Φ := by ring
        have hpow2 : (2 * Φ) ^ 2 / 2 = 2 * Φ ^ 2 := by ring
        have hpow3 : (2 * Φ) ^ 3 / 6 ≤ 2 * Φ ^ 3 := by
          have : 0 ≤ Φ ^ 3 := by positivity
          nlinarith
        rw [hrewL, hpow2] at h1L
        linarith [h1L, hpow3]
      have hU : Real.exp (-2 * Φ) ≤ 1 - 2 * Φ + 2 * Φ ^ 2 := by
        have h1U := hbil.1.2
        have hrewL : -(2 * Φ) = -2 * Φ := by ring
        have hpow2 : (2 * Φ) ^ 2 / 2 = 2 * Φ ^ 2 := by ring
        rw [hrewL, hpow2] at h1U
        linarith [h1U]
      rw [abs_le]
      constructor <;> linarith
    have hppn1 := (hppn Φ hΦ0 hΦ12).1
    have hrew : 2 * (α_ppn - 1) * Φ - 2 * (β_ppn - 1) * Φ ^ 2 =
        (Real.exp (-2 * Φ) - (1 - 2 * α_ppn * Φ + 2 * β_ppn * Φ ^ 2)) -
          (Real.exp (-2 * Φ) - (1 - 2 * Φ + 2 * Φ ^ 2)) := by ring
    calc
      |2 * (α_ppn - 1) * Φ - 2 * (β_ppn - 1) * Φ ^ 2|
          ≤ |Real.exp (-2 * Φ) - (1 - 2 * α_ppn * Φ + 2 * β_ppn * Φ ^ 2)| +
            |Real.exp (-2 * Φ) - (1 - 2 * Φ + 2 * Φ ^ 2)| := by
        rw [hrew]; exact abs_sub _ _
      _ ≤ C * Φ ^ 3 + 2 * Φ ^ 3 := add_le_add hppn1 hexp_neg_err
      _ ≤ |C| * Φ ^ 3 + 2 * Φ ^ 3 := by gcongr; exact le_abs_self C
      _ = (|C| + 2) * Φ ^ 3 := by ring
  have hα_bound : ∀ Φ : ℝ, 0 < Φ → Φ ≤ 1 / 2 →
      2 * |α_ppn - 1| ≤ (|C| + 2 + 2 * |β_ppn - 1|) * Φ := by
    intro Φ hΦ0 hΦ12
    have h1 := hneg_tri Φ hΦ0 hΦ12
    have htri2 : |2 * (α_ppn - 1) * Φ| ≤ (|C| + 2) * Φ ^ 3 + |2 * (β_ppn - 1) * Φ ^ 2| := by
      have hid : |2 * (α_ppn - 1) * Φ| =
          |(2 * (α_ppn - 1) * Φ - 2 * (β_ppn - 1) * Φ ^ 2) + 2 * (β_ppn - 1) * Φ ^ 2| := by
        congr 1; ring
      calc
        |2 * (α_ppn - 1) * Φ|
            = |(2 * (α_ppn - 1) * Φ - 2 * (β_ppn - 1) * Φ ^ 2) + 2 * (β_ppn - 1) * Φ ^ 2| := hid
        _ ≤ |2 * (α_ppn - 1) * Φ - 2 * (β_ppn - 1) * Φ ^ 2| + |2 * (β_ppn - 1) * Φ ^ 2| :=
          abs_add_le _ _
        _ ≤ (|C| + 2) * Φ ^ 3 + |2 * (β_ppn - 1) * Φ ^ 2| := add_le_add h1 le_rfl
    have hΦ3_le_Φ2 : Φ ^ 3 ≤ Φ ^ 2 := by
      have hsqnn : 0 ≤ Φ ^ 2 := sq_nonneg Φ
      nlinarith
    have hpow_le : (|C| + 2) * Φ ^ 3 ≤ (|C| + 2) * Φ ^ 2 := by
      have hCn : 0 ≤ |C| + 2 := by positivity
      exact mul_le_mul_of_nonneg_left hΦ3_le_Φ2 hCn
    have hbeta_abs : |2 * (β_ppn - 1) * Φ ^ 2| = 2 * |β_ppn - 1| * Φ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg Φ)]
    have hrewL : |2 * (α_ppn - 1) * Φ| = (2 * |α_ppn - 1|) * Φ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hΦ0]
    have htot : (2 * |α_ppn - 1|) * Φ ≤ ((|C| + 2 + 2 * |β_ppn - 1|) * Φ) * Φ := by
      calc
        (2 * |α_ppn - 1|) * Φ = |2 * (α_ppn - 1) * Φ| := hrewL.symm
        _ ≤ (|C| + 2) * Φ ^ 3 + |2 * (β_ppn - 1) * Φ ^ 2| := htri2
        _ ≤ (|C| + 2) * Φ ^ 2 + 2 * |β_ppn - 1| * Φ ^ 2 := add_le_add hpow_le hbeta_abs.le
        _ = ((|C| + 2 + 2 * |β_ppn - 1|) * Φ) * Φ := by ring
    exact le_of_mul_le_mul_right htot hΦ0
  have hα_eq1 : α_ppn = 1 := by
    have h0 := lin_elim_zero (A := |α_ppn - 1|) (M := |C| + 2 + 2 * |β_ppn - 1|)
      (by positivity) hα_bound (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have hβ_bound : ∀ Φ : ℝ, 0 < Φ → Φ ≤ 1 / 2 →
      2 * |β_ppn - 1| ≤ (|C| + 2) * Φ := by
    intro Φ hΦ0 hΦ12
    have h1 := hneg_tri Φ hΦ0 hΦ12
    rw [hα_eq1, sub_self, mul_zero, zero_mul, zero_sub, abs_neg] at h1
    have hrew : |2 * (β_ppn - 1) * Φ ^ 2| = (2 * |β_ppn - 1|) * Φ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg Φ)]
    have hrwR : (|C| + 2) * Φ ^ 3 = ((|C| + 2) * Φ) * Φ ^ 2 := by ring
    rw [hrew, hrwR] at h1
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hΦ0)
  have hβ_eq1 : β_ppn = 1 := by
    have h0 := lin_elim_zero (A := |β_ppn - 1|) (M := |C| + 2) (by positivity) hβ_bound (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  exact ⟨hα_eq1, hβ_eq1, hγ_eq1⟩

/-- **Zgodność i jednoznaczność PPN 2. rzędu metryki zegarowej `dτ² = e^(−2Φ)dt² − e^(2Φ)dx²`
ze wszystkimi testami Einsteina w Układzie Słonecznym (`γ_PPN = β_PPN = 1`):**
(1–2) dwustronne widełki Taylora dla obu składników metryki na `[0, ½]`,
(3) ścisła jednoznaczność: każda para parametrów PPN aproksymująca `e^(±2Φ)` z błędem kubicznym
wymusza `α_PPN = 1 ∧ β_PPN = 1 ∧ γ_PPN = 1`. -/
theorem metryka_zegarowa_ppn_gamma_beta_jeden (Φ : ℝ) (h0 : 0 ≤ Φ) (hle : Φ ≤ 1 / 2) :
    let u := 2 * Φ
    (1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2) ∧
    (1 + u + u ^ 2 / 2 ≤ Real.exp u ∧ Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 2) ∧
    (∀ α_ppn β_ppn γ_ppn C : ℝ,
      (∀ Φ' : ℝ, 0 < Φ' → Φ' ≤ 1 / 2 →
        |Real.exp (-2 * Φ') - (1 - 2 * α_ppn * Φ' + 2 * β_ppn * Φ' ^ 2)| ≤ C * Φ' ^ 3 ∧
        |Real.exp (2 * Φ') - (1 + 2 * γ_ppn * Φ')| ≤ C * Φ' ^ 2) →
      α_ppn = 1 ∧ β_ppn = 1 ∧ γ_ppn = 1) := by
  exact ⟨(exp_ppn_bilateral Φ h0 hle).1, (exp_ppn_bilateral Φ h0 hle).2,
    fun α β γ C hppn => metryka_zegarowa_ppn_jedynosc α β γ C hppn⟩

/-- Predykat dopasowania PPN metryki wykładniczej na `[0, ½]`
(z właściwym rzędem reszty `O(Φ³)` w czasie i `O(Φ²)` w przestrzeni, bez ryzyka Vacuous Truth). -/
def DopasowaniePPNMetrykiZegarowej (α_ppn β_ppn γ_ppn : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ Φ : ℝ, 0 ≤ Φ → Φ ≤ 1 / 2 →
      |Real.exp (-2 * Φ) - (1 - 2 * α_ppn * Φ + 2 * β_ppn * Φ ^ 2)| ≤ C * Φ ^ 3 ∧
      |Real.exp (2 * Φ) - (1 + 2 * γ_ppn * Φ)| ≤ C * Φ ^ 2

/-- **Pełne `∃!` (istnienie świadka + ścisła jednoznaczność + separacja 2. rzędu od Schwarzschilda):**
1. Metryka zegarowa spełnia `DopasowaniePPNMetrykiZegarowej 1 1 1` ze świadkiem `C = 4` (gwarancja braku prawdy pustej).
2. Każda trójka `(α, β, γ)` spełniająca `DopasowaniePPNMetrykiZegarowej α β γ` musi spełniać `α = 1 ∧ β = 1 ∧ γ = 1`.
3. Składnik przestrzenny 2. rzędu ma dokładny współczynnik `2 · Φ²` (w porównaniu do `3/2 · Φ²` Schwarzschilda: `δ_exp = 1 ≠ 3/4`). -/
theorem metryka_zegarowa_ppn_istnienie_i_jedynosc :
    DopasowaniePPNMetrykiZegarowej 1 1 1 ∧
    (∀ α_ppn β_ppn γ_ppn : ℝ,
      DopasowaniePPNMetrykiZegarowej α_ppn β_ppn γ_ppn →
      α_ppn = 1 ∧ β_ppn = 1 ∧ γ_ppn = 1) ∧
    (∀ Φ : ℝ, 0 ≤ Φ → Φ ≤ 1 / 2 →
      |Real.exp (2 * Φ) - (1 + 2 * Φ + 2 * Φ ^ 2)| ≤ 4 * Φ ^ 3) ∧
    (1 : ℝ) ≠ 3 / 4 := by
  refine ⟨⟨4, by norm_num, ?_⟩, ?_, ?_, by norm_num⟩
  · intro Φ h0 hle
    have hbil := exp_ppn_bilateral Φ h0 hle
    dsimp only at hbil
    have hrewL : -(2 * Φ) = -2 * Φ := by ring
    have hpow2 : (2 * Φ) ^ 2 / 2 = 2 * Φ ^ 2 := by ring
    have h1L := hbil.1.1
    have h1U := hbil.1.2
    rw [hrewL, hpow2] at h1L h1U
    have hΦ3_nonneg : 0 ≤ Φ ^ 3 := pow_nonneg h0 3
    have hpow3 : (2 * Φ) ^ 3 / 6 ≤ 4 * Φ ^ 3 := by
      calc
        (2 * Φ) ^ 3 / 6 = (4 / 3 : ℝ) * Φ ^ 3 := by ring
        _ ≤ 4 * Φ ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) hΦ3_nonneg
    have hneg_abs : |Real.exp (-2 * Φ) - (1 - 2 * 1 * Φ + 2 * 1 * Φ ^ 2)| ≤ 4 * Φ ^ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h2L := hbil.2.1
    have h2U := hbil.2.2
    rw [hpow2] at h2L h2U
    have h2pow3 : (2 * Φ) ^ 3 / 2 = 4 * Φ ^ 3 := by ring
    rw [h2pow3] at h2U
    have hΦsq_nonneg : 0 ≤ Φ ^ 2 := sq_nonneg Φ
    have hΦ3_le : 4 * Φ ^ 3 ≤ 2 * Φ ^ 2 := by
      calc
        4 * Φ ^ 3 = (4 * Φ) * Φ ^ 2 := by ring
        _ ≤ (4 * (1 / 2 : ℝ)) * Φ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hΦsq_nonneg
        _ = 2 * Φ ^ 2 := by ring
    have hpos_abs : |Real.exp (2 * Φ) - (1 + 2 * 1 * Φ)| ≤ 4 * Φ ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hneg_abs, hpos_abs⟩
  · intro α_ppn β_ppn γ_ppn ⟨C, _hCpos, hbound⟩
    exact metryka_zegarowa_ppn_jedynosc α_ppn β_ppn γ_ppn C
      (fun Φ hΦ0 hΦ12 => hbound Φ hΦ0.le hΦ12)
  · intro Φ h0 hle
    have hbil := exp_ppn_bilateral Φ h0 hle
    dsimp only at hbil
    have h2L := hbil.2.1
    have h2U := hbil.2.2
    have hpow2 : (2 * Φ) ^ 2 / 2 = 2 * Φ ^ 2 := by ring
    have h2pow3 : (2 * Φ) ^ 3 / 2 = 4 * Φ ^ 3 := by ring
    rw [hpow2] at h2L h2U
    rw [h2pow3] at h2U
    have hΦ3_nonneg : 0 ≤ Φ ^ 3 := pow_nonneg h0 3
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Brak horyzontu osobliwych zer oraz ścisła jedyność sfery fotonowej (`r = r_s`):**
(1) Oba składniki metryki wykładniczej `e^(−rs/r)` i `e^(rs/r)` są ściśle dodatnie dla każdego `r > 0`,
(2) Parametr zderzenia wynosi dokładnie `r · exp(rs / r)` i przyjmuje minimum `e · rs` wyłącznie w `r = rs`. -/
theorem metryka_zegarowa_brak_horyzontu_i_sfera_fotonowa (rs r : ℝ) (hrs : 0 < rs) (hr : 0 < r) :
    0 < Real.exp (-rs / r) ∧
    0 < Real.exp (rs / r) ∧
    Real.sqrt ((r ^ 2 * Real.exp (rs / r)) / Real.exp (-rs / r)) =
      SilnikFizyczny.parametrZderzeniaYilmaza rs r ∧
    (SilnikFizyczny.parametrZderzeniaYilmaza rs r = Real.exp 1 * rs ↔ r = rs) := by
  refine ⟨Real.exp_pos _, Real.exp_pos _, ?_, ?_⟩
  · unfold SilnikFizyczny.parametrZderzeniaYilmaza
    have hdiv : Real.exp (rs / r) / Real.exp (-rs / r) = Real.exp (rs / r) ^ 2 := by
      rw [show -rs / r = -(rs / r) by ring, Real.exp_neg, div_inv_eq_mul, sq]
    rw [show (r ^ 2 * Real.exp (rs / r)) / Real.exp (-rs / r) =
        r ^ 2 * (Real.exp (rs / r) / Real.exp (-rs / r)) by ring, hdiv,
      ← mul_pow, Real.sqrt_sq (mul_nonneg hr.le (Real.exp_pos _).le)]
  · constructor
    · intro heq
      by_contra hne
      have harg_ne : rs / r - 1 ≠ 0 := by
        intro hz
        have h1 : rs / r = 1 := by linarith
        exact hne ((div_eq_one_iff_eq hr.ne').mp h1).symm
      have hstrict : rs / r < Real.exp (rs / r - 1) := by
        linarith [Real.add_one_lt_exp harg_ne]
      have hexp : Real.exp (rs / r) = Real.exp 1 * Real.exp (rs / r - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlt : Real.exp 1 * rs < SilnikFizyczny.parametrZderzeniaYilmaza rs r := by
        unfold SilnikFizyczny.parametrZderzeniaYilmaza
        rw [hexp]
        have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
        calc
          Real.exp 1 * rs = r * (Real.exp 1 * (rs / r)) := by field_simp [hr.ne']
          _ < r * (Real.exp 1 * Real.exp (rs / r - 1)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstrict he1_pos) hr
          _ = r * (Real.exp 1 * Real.exp (rs / r - 1)) := rfl
      linarith
    · rintro rfl
      unfold SilnikFizyczny.parametrZderzeniaYilmaza
      rw [div_self hr.ne']
      ring

/-- **Falsyfikowalne pasmo `+4,63%` cienia czarnej dziury (teleskop EHT):**
rygorystyczne oszacowanie wymierne nadwyżki bezwymiarowej promienia cienia `2e` wobec
Schwarzschilda `3√3`: `4,62% < (2e − 3√3) / (3√3) < 4,64%`. -/
theorem cien_yilmaza_pasmo_procentowe_463 :
    (462 / 10000 : ℝ) < (2 * Real.exp 1 - 3 * Real.sqrt 3) / (3 * Real.sqrt 3) ∧
    (2 * Real.exp 1 - 3 * Real.sqrt 3) / (3 * Real.sqrt 3) < (464 / 10000 : ℝ) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden_pos : 0 < 3 * Real.sqrt 3 := by positivity
  have hs3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
    have h1 : (1.7320508 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith
  have hs3_hi : Real.sqrt 3 < (1.7320509 : ℝ) := by
    have h1 : Real.sqrt 3 ^ 2 < (1.7320509 : ℝ) ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith
  constructor
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

end LekcjaModulo.FizykaNoweMosty
