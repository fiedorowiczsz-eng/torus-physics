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
# Branch III — Finite-Dimensional Matrix Hilbert Algebra, Landau Identity & Operator Tsirelson Bound

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.FizykaNoweMosty`).
Proves `Goal_07` (Landau CHSH commutator identity) and `Goal_08` (SOS operator Tsirelson `2√2`).
-/

set_option autoImplicit false

namespace LekcjaModulo.FizykaNoweMosty

open Complex Real Finset

/-! ## 1. Operatorowe Twierdzenie Cirelsona (Algebra Nieprzemienna + Hilbert `ℂⁿ`) -/

/-- Kwadrat macierzy / obserwabli na skończenie wymiarowej przestrzeni Hilberta `ℂⁿ`. -/
abbrev MacierzC (n : ℕ) := Fin n → Fin n → ℂ

/-- Macierz jednostkowa `I_n`. -/
def idM (n : ℕ) : MacierzC n := fun i j => if i = j then 1 else 0

/-- Suma macierzy. -/
def addM {n : ℕ} (A B : MacierzC n) : MacierzC n := fun i j => A i j + B i j

/-- Różnica macierzy. -/
def subM {n : ℕ} (A B : MacierzC n) : MacierzC n := fun i j => A i j - B i j

/-- Mnożenie macierzy przez skalar zespolony. -/
def smulM {n : ℕ} (c : ℂ) (A : MacierzC n) : MacierzC n := fun i j => c * A i j

/-- Iloczyn macierzy. -/
def mulM {n : ℕ} (A B : MacierzC n) : MacierzC n :=
  fun i k => ∑ j : Fin n, A i j * B j k

/-- Sprzężenie hermitowskie `A†`. -/
def dagM {n : ℕ} (A : MacierzC n) : MacierzC n := fun i j => star (A j i)

/-- Ślad macierzy `Tr(A)`. -/
def trM {n : ℕ} (A : MacierzC n) : ℂ := ∑ i : Fin n, A i i

/-- Działanie operatora na wektor stanu `ψ ∈ ℂⁿ`. -/
def wektorDzialaj {n : ℕ} (A : MacierzC n) (ψ : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, A i j * ψ j

/-- Iloczyn skalarny Hilberta `⟨φ, ψ⟩ = ∑ conj(φ_i) · ψ_i`. -/
def iloczynSkalarnyC {n : ℕ} (φ ψ : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (φ i) * ψ i

@[ext]
private lemma macierzC_ext {n : ℕ} {A B : MacierzC n} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

lemma mulM_assoc {n : ℕ} (A B C : MacierzC n) :
    mulM (mulM A B) C = mulM A (mulM B C) := by
  ext i l
  dsimp [mulM]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma mulM_id_left {n : ℕ} (A : MacierzC n) : mulM (idM n) A = A := by
  ext i k
  dsimp [mulM, idM]
  simp

lemma mulM_id_right {n : ℕ} (A : MacierzC n) : mulM A (idM n) = A := by
  ext i k
  dsimp [mulM, idM]
  simp

lemma mulM_add_left {n : ℕ} (A B C : MacierzC n) :
    mulM (addM A B) C = addM (mulM A C) (mulM B C) := by
  ext i k
  dsimp [mulM, addM]
  simp only [add_mul, Finset.sum_add_distrib]

lemma mulM_add_right {n : ℕ} (A B C : MacierzC n) :
    mulM A (addM B C) = addM (mulM A B) (mulM A C) := by
  ext i k
  dsimp [mulM, addM]
  simp only [mul_add, Finset.sum_add_distrib]

lemma mulM_sub_left {n : ℕ} (A B C : MacierzC n) :
    mulM (subM A B) C = subM (mulM A C) (mulM B C) := by
  ext i k
  dsimp [mulM, subM]
  simp only [sub_mul, Finset.sum_sub_distrib]

lemma mulM_sub_right {n : ℕ} (A B C : MacierzC n) :
    mulM A (subM B C) = subM (mulM A B) (mulM A C) := by
  ext i k
  dsimp [mulM, subM]
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma dagM_add {n : ℕ} (A B : MacierzC n) :
    dagM (addM A B) = addM (dagM A) (dagM B) := by
  ext i j; simp [dagM, addM]

lemma dagM_sub {n : ℕ} (A B : MacierzC n) :
    dagM (subM A B) = subM (dagM A) (dagM B) := by
  ext i j; simp [dagM, subM]

lemma dagM_smul_real {n : ℕ} (r : ℝ) (A : MacierzC n) :
    dagM (smulM (r : ℂ) A) = smulM (r : ℂ) (dagM A) := by
  ext i j
  simp [dagM, smulM, Complex.conj_ofReal]

lemma dagM_mul {n : ℕ} (A B : MacierzC n) :
    dagM (mulM A B) = mulM (dagM B) (dagM A) := by
  ext i k
  dsimp [dagM, mulM]
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma trM_mul_comm {n : ℕ} (A B : MacierzC n) :
    trM (mulM A B) = trM (mulM B A) := by
  dsimp [trM, mulM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => mul_comm _ _))

lemma wektorDzialaj_add {n : ℕ} (A B : MacierzC n) (ψ : Fin n → ℂ) :
    wektorDzialaj (addM A B) ψ = fun i => wektorDzialaj A ψ i + wektorDzialaj B ψ i := by
  funext i; dsimp [wektorDzialaj, addM]; simp only [add_mul, Finset.sum_add_distrib]

lemma wektorDzialaj_sub {n : ℕ} (A B : MacierzC n) (ψ : Fin n → ℂ) :
    wektorDzialaj (subM A B) ψ = fun i => wektorDzialaj A ψ i - wektorDzialaj B ψ i := by
  funext i; dsimp [wektorDzialaj, subM]; simp only [sub_mul, Finset.sum_sub_distrib]

lemma wektorDzialaj_smul {n : ℕ} (c : ℂ) (A : MacierzC n) (ψ : Fin n → ℂ) :
    wektorDzialaj (smulM c A) ψ = fun i => c * wektorDzialaj A ψ i := by
  funext i; dsimp [wektorDzialaj, smulM]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)

lemma wektorDzialaj_id {n : ℕ} (ψ : Fin n → ℂ) :
    wektorDzialaj (idM n) ψ = ψ := by
  funext i; dsimp [wektorDzialaj, idM]; simp

lemma wektorDzialaj_mul {n : ℕ} (A B : MacierzC n) (ψ : Fin n → ℂ) :
    wektorDzialaj (mulM A B) ψ = wektorDzialaj A (wektorDzialaj B ψ) := by
  funext i
  dsimp [wektorDzialaj, mulM]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma iloczynSkalarnyC_add_right {n : ℕ} (φ ψ₁ ψ₂ : Fin n → ℂ) :
    iloczynSkalarnyC φ (fun i => ψ₁ i + ψ₂ i) = iloczynSkalarnyC φ ψ₁ + iloczynSkalarnyC φ ψ₂ := by
  dsimp [iloczynSkalarnyC]
  simp only [mul_add, Finset.sum_add_distrib]

lemma iloczynSkalarnyC_sub_right {n : ℕ} (φ ψ₁ ψ₂ : Fin n → ℂ) :
    iloczynSkalarnyC φ (fun i => ψ₁ i - ψ₂ i) = iloczynSkalarnyC φ ψ₁ - iloczynSkalarnyC φ ψ₂ := by
  dsimp [iloczynSkalarnyC]
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma iloczynSkalarnyC_smul_right {n : ℕ} (c : ℂ) (φ ψ : Fin n → ℂ) :
    iloczynSkalarnyC φ (fun i => c * ψ i) = c * iloczynSkalarnyC φ ψ := by
  dsimp [iloczynSkalarnyC]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma iloczynSkalarnyC_self {n : ℕ} (ψ : Fin n → ℂ) :
    iloczynSkalarnyC ψ ψ = ((∑ i : Fin n, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  dsimp [iloczynSkalarnyC]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma iloczynSkalarnyC_adjoint {n : ℕ} (X : MacierzC n) (φ ψ : Fin n → ℂ) :
    iloczynSkalarnyC φ (wektorDzialaj (dagM X) ψ) = iloczynSkalarnyC (wektorDzialaj X φ) ψ := by
  dsimp [iloczynSkalarnyC, wektorDzialaj, dagM]
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma mul_star_self_C (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma star_mul_self_C (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  exact mul_star_self_C z

lemma iloczynSkalarnyC_conj_symm {n : ℕ} (u v : Fin n → ℂ) :
    star (iloczynSkalarnyC u v) = iloczynSkalarnyC v u := by
  dsimp [iloczynSkalarnyC]
  simp only [map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma iloczynSkalarnyC_smul_left {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    iloczynSkalarnyC (fun i => c * u i) v = star c * iloczynSkalarnyC u v := by
  dsimp [iloczynSkalarnyC]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [map_mul]
  ring

lemma iloczynSkalarnyC_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    iloczynSkalarnyC (fun i => u₁ i + u₂ i) v =
      iloczynSkalarnyC u₁ v + iloczynSkalarnyC u₂ v := by
  dsimp [iloczynSkalarnyC]
  simp only [map_add, add_mul, Finset.sum_add_distrib]

lemma iloczynSkalarnyC_sub_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    iloczynSkalarnyC (fun i => u₁ i - u₂ i) v =
      iloczynSkalarnyC u₁ v - iloczynSkalarnyC u₂ v := by
  dsimp [iloczynSkalarnyC]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]

lemma mulM_smul_left {n : ℕ} (c : ℂ) (A B : MacierzC n) :
    mulM (smulM c A) B = smulM c (mulM A B) := by
  funext i k; dsimp [mulM, smulM]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)

lemma mulM_smul_right {n : ℕ} (c : ℂ) (A B : MacierzC n) :
    mulM A (smulM c B) = smulM c (mulM A B) := by
  funext i k; dsimp [mulM, smulM]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)

lemma dagM_dagM {n : ℕ} (A : MacierzC n) : dagM (dagM A) = A := by
  funext i j; dsimp [dagM]; simp only [Complex.conj_conj]

lemma iloczynSkalarnyC_dagM {n : ℕ} (A : MacierzC n) (u v : Fin n → ℂ) :
    iloczynSkalarnyC (wektorDzialaj A u) v = iloczynSkalarnyC u (wektorDzialaj (dagM A) v) := by
  dsimp [iloczynSkalarnyC, wektorDzialaj, dagM]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

private lemma iloczynSkalarnyC_hermitian_sq {n : ℕ} (X : MacierzC n) (hX : dagM X = X) (ψ : Fin n → ℂ) :
    iloczynSkalarnyC ψ (wektorDzialaj (mulM X X) ψ) =
      ((∑ i : Fin n, ‖wektorDzialaj X ψ i‖ ^ 2 : ℝ) : ℂ) := by
  rw [wektorDzialaj_mul]
  conv_lhs => rw [← hX]
  rw [iloczynSkalarnyC_adjoint X ψ (wektorDzialaj (dagM X) ψ), hX, iloczynSkalarnyC_self]

/-- **Tożsamość Landaua (1987) w dowolnym pierścieniu nieprzemiennym:**
dla dowolnych obserwabli dychotomicznych `A₀² = A₁² = B₀² = B₁² = 1` o przemiennych pomiarach
`[Aᵢ, Bⱼ] = 0`, kwadrat operatora CHSH wynosi `S² = 4 − [A₀, A₁]·[B₀, B₁]`. -/
theorem cirelson_landau_kwadrat_komutatora {R : Type*} [Ring R]
    (A0 A1 B0 B1 : R)
    (hA0 : A0 * A0 = 1) (hA1 : A1 * A1 = 1)
    (hB0 : B0 * B0 = 1) (hB1 : B1 * B1 = 1)
    (h00 : A0 * B0 = B0 * A0) (h01 : A0 * B1 = B1 * A0)
    (h10 : A1 * B0 = B0 * A1) (h11 : A1 * B1 = B1 * A1) :
    let S : R := A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1
    S * S = 4 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) := by
  dsimp only
  have m00 : (A0 * B0) * (A0 * B0) = 1 := by
    calc (A0 * B0) * (A0 * B0) = A0 * (B0 * A0) * B0 := by simp [mul_assoc]
    _ = A0 * (A0 * B0) * B0 := by rw [← h00]
    _ = (A0 * A0) * (B0 * B0) := by simp [mul_assoc]
    _ = 1 := by rw [hA0, hB0, one_mul]
  have m01 : (A0 * B1) * (A0 * B1) = 1 := by
    calc (A0 * B1) * (A0 * B1) = A0 * (B1 * A0) * B1 := by simp [mul_assoc]
    _ = A0 * (A0 * B1) * B1 := by rw [← h01]
    _ = (A0 * A0) * (B1 * B1) := by simp [mul_assoc]
    _ = 1 := by rw [hA0, hB1, one_mul]
  have m10 : (A1 * B0) * (A1 * B0) = 1 := by
    calc (A1 * B0) * (A1 * B0) = A1 * (B0 * A1) * B0 := by simp [mul_assoc]
    _ = A1 * (A1 * B0) * B0 := by rw [← h10]
    _ = (A1 * A1) * (B0 * B0) := by simp [mul_assoc]
    _ = 1 := by rw [hA1, hB0, one_mul]
  have m11 : (A1 * B1) * (A1 * B1) = 1 := by
    calc (A1 * B1) * (A1 * B1) = A1 * (B1 * A1) * B1 := by simp [mul_assoc]
    _ = A1 * (A1 * B1) * B1 := by rw [← h11]
    _ = (A1 * A1) * (B1 * B1) := by simp [mul_assoc]
    _ = 1 := by rw [hA1, hB1, one_mul]
  have cA0B : (A0 * B0) * (A0 * B1) + (A0 * B1) * (A0 * B0) = B0 * B1 + B1 * B0 := by
    have h1 : (A0 * B0) * (A0 * B1) = B0 * B1 := by
      calc (A0 * B0) * (A0 * B1) = A0 * (B0 * A0) * B1 := by simp [mul_assoc]
      _ = (A0 * A0) * (B0 * B1) := by rw [← h00]; simp [mul_assoc]
      _ = B0 * B1 := by rw [hA0, one_mul]
    have h2 : (A0 * B1) * (A0 * B0) = B1 * B0 := by
      calc (A0 * B1) * (A0 * B0) = A0 * (B1 * A0) * B0 := by simp [mul_assoc]
      _ = (A0 * A0) * (B1 * B0) := by rw [← h01]; simp [mul_assoc]
      _ = B1 * B0 := by rw [hA0, one_mul]
    rw [h1, h2]
  have cA1B : (A1 * B0) * (A1 * B1) + (A1 * B1) * (A1 * B0) = B0 * B1 + B1 * B0 := by
    have h1 : (A1 * B0) * (A1 * B1) = B0 * B1 := by
      calc (A1 * B0) * (A1 * B1) = A1 * (B0 * A1) * B1 := by simp [mul_assoc]
      _ = (A1 * A1) * (B0 * B1) := by rw [← h10]; simp [mul_assoc]
      _ = B0 * B1 := by rw [hA1, one_mul]
    have h2 : (A1 * B1) * (A1 * B0) = B1 * B0 := by
      calc (A1 * B1) * (A1 * B0) = A1 * (B1 * A1) * B0 := by simp [mul_assoc]
      _ = (A1 * A1) * (B1 * B0) := by rw [← h11]; simp [mul_assoc]
      _ = B1 * B0 := by rw [hA1, one_mul]
    rw [h1, h2]
  have d00_10 : (A0 * B0) * (A1 * B0) + (A1 * B0) * (A0 * B0) = A0 * A1 + A1 * A0 := by
    have h1 : (A0 * B0) * (A1 * B0) = A0 * A1 := by
      calc (A0 * B0) * (A1 * B0) = A0 * (B0 * A1) * B0 := by simp [mul_assoc]
      _ = A0 * A1 * (B0 * B0) := by rw [← h10]; simp [mul_assoc]
      _ = A0 * A1 := by rw [hB0, mul_one]
    have h2 : (A1 * B0) * (A0 * B0) = A1 * A0 := by
      calc (A1 * B0) * (A0 * B0) = A1 * (B0 * A0) * B0 := by simp [mul_assoc]
      _ = A1 * A0 * (B0 * B0) := by rw [← h00]; simp [mul_assoc]
      _ = A1 * A0 := by rw [hB0, mul_one]
    rw [h1, h2]
  have d01_11 : (A0 * B1) * (A1 * B1) + (A1 * B1) * (A0 * B1) = A0 * A1 + A1 * A0 := by
    have h1 : (A0 * B1) * (A1 * B1) = A0 * A1 := by
      calc (A0 * B1) * (A1 * B1) = A0 * (B1 * A1) * B1 := by simp [mul_assoc]
      _ = A0 * A1 * (B1 * B1) := by rw [← h11]; simp [mul_assoc]
      _ = A0 * A1 := by rw [hB1, mul_one]
    have h2 : (A1 * B1) * (A0 * B1) = A1 * A0 := by
      calc (A1 * B1) * (A0 * B1) = A1 * (B1 * A0) * B1 := by simp [mul_assoc]
      _ = A1 * A0 * (B1 * B1) := by rw [← h01]; simp [mul_assoc]
      _ = A1 * A0 := by rw [hB1, mul_one]
    rw [h1, h2]
  have x1 : (A0 * B0) * (A1 * B1) = A0 * A1 * (B0 * B1) := by
    calc (A0 * B0) * (A1 * B1) = A0 * (B0 * A1) * B1 := by simp [mul_assoc]
    _ = A0 * A1 * (B0 * B1) := by rw [← h10]; simp [mul_assoc]
  have x2 : (A1 * B1) * (A0 * B0) = A1 * A0 * (B1 * B0) := by
    calc (A1 * B1) * (A0 * B0) = A1 * (B1 * A0) * B0 := by simp [mul_assoc]
    _ = A1 * A0 * (B1 * B0) := by rw [← h01]; simp [mul_assoc]
  have x3 : (A0 * B1) * (A1 * B0) = A0 * A1 * (B1 * B0) := by
    calc (A0 * B1) * (A1 * B0) = A0 * (B1 * A1) * B0 := by simp [mul_assoc]
    _ = A0 * A1 * (B1 * B0) := by rw [← h11]; simp [mul_assoc]
  have x4 : (A1 * B0) * (A0 * B1) = A1 * A0 * (B0 * B1) := by
    calc (A1 * B0) * (A0 * B1) = A1 * (B0 * A0) * B1 := by simp [mul_assoc]
    _ = A1 * A0 * (B0 * B1) := by rw [← h00]; simp [mul_assoc]
  have hexp :
      (A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1) * (A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1) =
        ((A0 * B0) * (A0 * B0) + (A0 * B1) * (A0 * B1) +
          (A1 * B0) * (A1 * B0) + (A1 * B1) * (A1 * B1)) +
        ((A0 * B0) * (A0 * B1) + (A0 * B1) * (A0 * B0)) -
        ((A1 * B0) * (A1 * B1) + (A1 * B1) * (A1 * B0)) +
        ((A0 * B0) * (A1 * B0) + (A1 * B0) * (A0 * B0)) -
        ((A0 * B1) * (A1 * B1) + (A1 * B1) * (A0 * B1)) -
        ((A0 * B0) * (A1 * B1) + (A1 * B1) * (A0 * B0) -
          ((A0 * B1) * (A1 * B0) + (A1 * B0) * (A0 * B1))) := by
    noncomm_ring
  rw [hexp, m00, m01, m10, m11, cA0B, cA1B, d00_10, d01_11, x1, x2, x3, x4]
  have h4 : (1 : R) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4, add_sub_cancel_right, add_sub_cancel_right]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- **Pełne operatorowe Twierdzenie Cirelsona (`‖S‖ ≤ 2√2`):**
w dowolnej skończenie wymiarowej przestrzeni Hilberta `ℂⁿ` i dla dowolnych czterech obserwabli
hermitowskich `Aᵢ² = Bⱼ² = I` o przemiennych pomiarach `[Aᵢ, Bⱼ] = 0`:
1. Dokładna tożsamość Sum-of-Squares: `X₁² + X₂² = 8I − 2√2 · S` i `Y₁² + Y₂² = 8I + 2√2 · S`.
2. Uniwersalne ograniczenie wartości oczekiwanej dla dowolnego stanu `ψ`:
   `|⟨ψ, S ψ⟩.re| ≤ 2√2 · ‖ψ‖²` oraz `(⟨ψ, S ψ⟩).im = 0`.
3. Osiągnięcie sufitu `+2√2` zachodzi wtedy i tylko wtedy, gdy `X₁ ψ = 0 ∧ X₂ ψ = 0`. -/
theorem twierdzenie_cirelsona_operatorowe {n : ℕ}
    (A0 A1 B0 B1 : MacierzC n)
    (hAd0 : dagM A0 = A0) (hAd1 : dagM A1 = A1)
    (hBd0 : dagM B0 = B0) (hBd1 : dagM B1 = B1)
    (hA0 : mulM A0 A0 = idM n) (hA1 : mulM A1 A1 = idM n)
    (hB0 : mulM B0 B0 = idM n) (hB1 : mulM B1 B1 = idM n)
    (h00 : mulM A0 B0 = mulM B0 A0) (h01 : mulM A0 B1 = mulM B1 A0)
    (h10 : mulM A1 B0 = mulM B0 A1) (h11 : mulM A1 B1 = mulM B1 A1)
    (ψ : Fin n → ℂ) :
    let S := subM (addM (addM (mulM A0 B0) (mulM A0 B1)) (mulM A1 B0)) (mulM A1 B1)
    let r2 : ℂ := (Real.sqrt 2 : ℂ)
    let X1 := subM (addM A0 A1) (smulM r2 B0)
    let X2 := subM (subM A0 A1) (smulM r2 B1)
    let Y1 := addM (addM A0 A1) (smulM r2 B0)
    let Y2 := addM (subM A0 A1) (smulM r2 B1)
    let normSqPsi : ℝ := ∑ i : Fin n, ‖ψ i‖ ^ 2
    addM (mulM X1 X1) (mulM X2 X2) = subM (smulM (8 : ℂ) (idM n)) (smulM (2 * r2) S) ∧
    addM (mulM Y1 Y1) (mulM Y2 Y2) = addM (smulM (8 : ℂ) (idM n)) (smulM (2 * r2) S) ∧
    (iloczynSkalarnyC ψ (wektorDzialaj S ψ)).im = 0 ∧
    |(iloczynSkalarnyC ψ (wektorDzialaj S ψ)).re| ≤ 2 * Real.sqrt 2 * normSqPsi ∧
    ((iloczynSkalarnyC ψ (wektorDzialaj S ψ)).re = 2 * Real.sqrt 2 * normSqPsi ↔
      wektorDzialaj X1 ψ = 0 ∧ wektorDzialaj X2 ψ = 0) := by
  dsimp only
  let S := subM (addM (addM (mulM A0 B0) (mulM A0 B1)) (mulM A1 B0)) (mulM A1 B1)
  let r2 : ℂ := (Real.sqrt 2 : ℂ)
  let X1 := subM (addM A0 A1) (smulM r2 B0)
  let X2 := subM (subM A0 A1) (smulM r2 B1)
  let Y1 := addM (addM A0 A1) (smulM r2 B0)
  let Y2 := addM (subM A0 A1) (smulM r2 B1)
  have hr2_sq : r2 * r2 = (2 : ℂ) := by
    dsimp [r2]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hSOS_entry : ∀ (sgn : ℂ), sgn * sgn = 1 →
      ∀ i k : Fin n,
        let Z1 := addM (addM A0 A1) (smulM (sgn * r2) B0)
        let Z2 := addM (subM A0 A1) (smulM (sgn * r2) B1)
        addM (mulM Z1 Z1) (mulM Z2 Z2) i k =
          addM (smulM (8 : ℂ) (idM n)) (smulM (2 * sgn * r2) S) i k := by
    intro sgn hsgn i k Z1 Z2
    have hZ1 :
        mulM Z1 Z1 =
          addM
            (addM (addM (idM n) (idM n)) (addM (mulM A0 A1) (mulM A1 A0)))
            (addM (smulM (2 * sgn * r2) (addM (mulM A0 B0) (mulM A1 B0)))
              (smulM (2 : ℂ) (idM n))) := by
      ext a b
      have hB0s : mulM (addM A0 A1) B0 = addM (mulM A0 B0) (mulM A1 B0) := mulM_add_left _ _ _
      have hsB0 : mulM B0 (addM A0 A1) = addM (mulM B0 A0) (mulM B0 A1) := mulM_add_right _ _ _
      have hcomm1 : mulM B0 (addM A0 A1) = mulM (addM A0 A1) B0 := by
        rw [hsB0, ← h00, ← h10, ← hB0s]
      dsimp [Z1, mulM, addM, smulM, idM]
      have hid0 := congrFun (congrFun hA0 a) b
      have hid1 := congrFun (congrFun hA1 a) b
      have hib0 := congrFun (congrFun hB0 a) b
      have hcm := congrFun (congrFun hcomm1 a) b
      dsimp [mulM, addM, idM] at hid0 hid1 hib0 hcm
      have hs2 : (sgn * r2) * (sgn * r2) = (2 : ℂ) := by
        calc (sgn * r2) * (sgn * r2) = (sgn * sgn) * (r2 * r2) := by ring
        _ = 1 * 2 := by rw [hsgn, hr2_sq]
        _ = 2 := one_mul 2
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      have hf1 : ∑ j, sgn * r2 * B0 a j * A0 j b = sgn * r2 * ∑ j, B0 a j * A0 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf2 : ∑ j, sgn * r2 * B0 a j * A1 j b = sgn * r2 * ∑ j, B0 a j * A1 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf3 : ∑ j, A0 a j * (sgn * r2 * B0 j b) = sgn * r2 * ∑ j, A0 a j * B0 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf4 : ∑ j, A1 a j * (sgn * r2 * B0 j b) = sgn * r2 * ∑ j, A1 a j * B0 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf5 : ∑ j, sgn * r2 * B0 a j * (sgn * r2 * B0 j b) =
          (sgn * r2) * (sgn * r2) * ∑ j, B0 a j * B0 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hf1, hf2, hf3, hf4, hf5, hs2]
      simp only [mul_add, add_mul, Finset.sum_add_distrib] at hcm
      rw [hid0, hid1, hib0]
      linear_combination (sgn * r2) * hcm
    have hZ2 :
        mulM Z2 Z2 =
          addM
            (subM (addM (idM n) (idM n)) (addM (mulM A0 A1) (mulM A1 A0)))
            (addM (smulM (2 * sgn * r2) (subM (mulM A0 B1) (mulM A1 B1)))
              (smulM (2 : ℂ) (idM n))) := by
      ext a b
      have hB1s : mulM (subM A0 A1) B1 = subM (mulM A0 B1) (mulM A1 B1) := mulM_sub_left _ _ _
      have hsB1 : mulM B1 (subM A0 A1) = subM (mulM B1 A0) (mulM B1 A1) := mulM_sub_right _ _ _
      have hcomm2 : mulM B1 (subM A0 A1) = mulM (subM A0 A1) B1 := by
        rw [hsB1, ← h01, ← h11, ← hB1s]
      dsimp [Z2, mulM, addM, subM, smulM, idM]
      have hid0 := congrFun (congrFun hA0 a) b
      have hid1 := congrFun (congrFun hA1 a) b
      have hib1 := congrFun (congrFun hB1 a) b
      have hcm := congrFun (congrFun hcomm2 a) b
      dsimp [mulM, subM, idM] at hid0 hid1 hib1 hcm
      have hs2 : (sgn * r2) * (sgn * r2) = (2 : ℂ) := by
        calc (sgn * r2) * (sgn * r2) = (sgn * sgn) * (r2 * r2) := by ring
        _ = 1 * 2 := by rw [hsgn, hr2_sq]
        _ = 2 := one_mul 2
      simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hf1 : ∑ j, sgn * r2 * B1 a j * A0 j b = sgn * r2 * ∑ j, B1 a j * A0 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf2 : ∑ j, sgn * r2 * B1 a j * A1 j b = sgn * r2 * ∑ j, B1 a j * A1 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf3 : ∑ j, A0 a j * (sgn * r2 * B1 j b) = sgn * r2 * ∑ j, A0 a j * B1 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf4 : ∑ j, A1 a j * (sgn * r2 * B1 j b) = sgn * r2 * ∑ j, A1 a j * B1 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have hf5 : ∑ j, sgn * r2 * B1 a j * (sgn * r2 * B1 j b) =
          (sgn * r2) * (sgn * r2) * ∑ j, B1 a j * B1 j b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hf1, hf2, hf3, hf4, hf5, hs2]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at hcm
      rw [hid0, hid1, hib1]
      linear_combination (sgn * r2) * hcm
    have h1ik := congrFun (congrFun hZ1 i) k
    have h2ik := congrFun (congrFun hZ2 i) k
    dsimp [addM, subM, smulM] at h1ik h2ik ⊢
    dsimp [S, subM, addM, smulM]
    rw [h1ik, h2ik]
    ring
  have hSOS_sub :
      addM (mulM X1 X1) (mulM X2 X2) = subM (smulM (8 : ℂ) (idM n)) (smulM (2 * r2) S) := by
    ext i k
    have hentry := hSOS_entry (-1) (by ring) i k
    have hX1_eq : X1 = addM (addM A0 A1) (smulM ((-1 : ℂ) * r2) B0) := by
      ext a b; simp [X1, subM, addM, smulM]; ring
    have hX2_eq : X2 = addM (subM A0 A1) (smulM ((-1 : ℂ) * r2) B1) := by
      ext a b; simp [X2, subM, addM, smulM]; ring
    rw [← hX1_eq, ← hX2_eq] at hentry
    rw [hentry]
    simp [addM, subM, smulM, S]
    ring
  have hSOS_add :
      addM (mulM Y1 Y1) (mulM Y2 Y2) = addM (smulM (8 : ℂ) (idM n)) (smulM (2 * r2) S) := by
    ext i k
    have hentry := hSOS_entry 1 (by ring) i k
    have hY1_eq : Y1 = addM (addM A0 A1) (smulM ((1 : ℂ) * r2) B0) := by
      ext a b; simp [Y1, addM, smulM]
    have hY2_eq : Y2 = addM (subM A0 A1) (smulM ((1 : ℂ) * r2) B1) := by
      ext a b; simp [Y2, addM, subM, smulM]
    rw [← hY1_eq, ← hY2_eq] at hentry
    rw [hentry]
    simp [addM, smulM, S]
  have hdag_S : dagM S = S := by
    dsimp [S]
    rw [dagM_sub, dagM_add, dagM_add, dagM_mul, dagM_mul, dagM_mul, dagM_mul]
    rw [hAd0, hAd1, hBd0, hBd1, ← h00, ← h01, ← h10, ← h11]
  have hdag_X1 : dagM X1 = X1 := by
    dsimp [X1, r2]; rw [dagM_sub, dagM_add, dagM_smul_real, hAd0, hAd1, hBd0]
  have hdag_X2 : dagM X2 = X2 := by
    dsimp [X2, r2]; rw [dagM_sub, dagM_sub, dagM_smul_real, hAd0, hAd1, hBd1]
  have hdag_Y1 : dagM Y1 = Y1 := by
    dsimp [Y1, r2]; rw [dagM_add, dagM_add, dagM_smul_real, hAd0, hAd1, hBd0]
  have hdag_Y2 : dagM Y2 = Y2 := by
    dsimp [Y2, r2]; rw [dagM_add, dagM_sub, dagM_smul_real, hAd0, hAd1, hBd1]
  have hexp_im : (iloczynSkalarnyC ψ (wektorDzialaj S ψ)).im = 0 := by
    have hconj : star (iloczynSkalarnyC ψ (wektorDzialaj S ψ)) =
        iloczynSkalarnyC ψ (wektorDzialaj S ψ) := by
      have h1 : iloczynSkalarnyC (wektorDzialaj S ψ) ψ = iloczynSkalarnyC ψ (wektorDzialaj S ψ) := by
        conv_lhs => rw [← iloczynSkalarnyC_adjoint S ψ ψ, hdag_S]
      calc
        star (iloczynSkalarnyC ψ (wektorDzialaj S ψ))
            = iloczynSkalarnyC (wektorDzialaj S ψ) ψ := by
          dsimp [iloczynSkalarnyC]
          simp only [map_sum, map_mul, Complex.conj_conj]
          refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        _ = iloczynSkalarnyC ψ (wektorDzialaj S ψ) := h1
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hre_minus :
      8 * (∑ i : Fin n, ‖ψ i‖ ^ 2) - 2 * Real.sqrt 2 * (iloczynSkalarnyC ψ (wektorDzialaj S ψ)).re =
        (∑ i : Fin n, ‖wektorDzialaj X1 ψ i‖ ^ 2) + (∑ i : Fin n, ‖wektorDzialaj X2 ψ i‖ ^ 2) := by
    have hlhs :
        iloczynSkalarnyC ψ (wektorDzialaj (addM (mulM X1 X1) (mulM X2 X2)) ψ) =
          ((8 : ℂ) * iloczynSkalarnyC ψ ψ - (2 * r2) * iloczynSkalarnyC ψ (wektorDzialaj S ψ)) := by
      rw [hSOS_sub, wektorDzialaj_sub, wektorDzialaj_smul, wektorDzialaj_smul, wektorDzialaj_id,
        iloczynSkalarnyC_sub_right, iloczynSkalarnyC_smul_right, iloczynSkalarnyC_smul_right]
    have hrhs :
        iloczynSkalarnyC ψ (wektorDzialaj (addM (mulM X1 X1) (mulM X2 X2)) ψ) =
          (((∑ i : Fin n, ‖wektorDzialaj X1 ψ i‖ ^ 2) +
            (∑ i : Fin n, ‖wektorDzialaj X2 ψ i‖ ^ 2) : ℝ) : ℂ) := by
      rw [wektorDzialaj_add, iloczynSkalarnyC_add_right,
        iloczynSkalarnyC_hermitian_sq X1 hdag_X1 ψ, iloczynSkalarnyC_hermitian_sq X2 hdag_X2 ψ,
        ← Complex.ofReal_add]
    have heq := congrArg Complex.re (hlhs.symm.trans hrhs)
    rw [iloczynSkalarnyC_self] at heq
    simp only [sub_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
      r2] at heq
    norm_num at heq ⊢
    linarith
  have hre_plus :
      8 * (∑ i : Fin n, ‖ψ i‖ ^ 2) + 2 * Real.sqrt 2 * (iloczynSkalarnyC ψ (wektorDzialaj S ψ)).re =
        (∑ i : Fin n, ‖wektorDzialaj Y1 ψ i‖ ^ 2) + (∑ i : Fin n, ‖wektorDzialaj Y2 ψ i‖ ^ 2) := by
    have hlhs :
        iloczynSkalarnyC ψ (wektorDzialaj (addM (mulM Y1 Y1) (mulM Y2 Y2)) ψ) =
          ((8 : ℂ) * iloczynSkalarnyC ψ ψ + (2 * r2) * iloczynSkalarnyC ψ (wektorDzialaj S ψ)) := by
      rw [hSOS_add, wektorDzialaj_add, wektorDzialaj_smul, wektorDzialaj_smul, wektorDzialaj_id,
        iloczynSkalarnyC_add_right, iloczynSkalarnyC_smul_right, iloczynSkalarnyC_smul_right]
    have hrhs :
        iloczynSkalarnyC ψ (wektorDzialaj (addM (mulM Y1 Y1) (mulM Y2 Y2)) ψ) =
          (((∑ i : Fin n, ‖wektorDzialaj Y1 ψ i‖ ^ 2) +
            (∑ i : Fin n, ‖wektorDzialaj Y2 ψ i‖ ^ 2) : ℝ) : ℂ) := by
      rw [wektorDzialaj_add, iloczynSkalarnyC_add_right,
        iloczynSkalarnyC_hermitian_sq Y1 hdag_Y1 ψ, iloczynSkalarnyC_hermitian_sq Y2 hdag_Y2 ψ,
        ← Complex.ofReal_add]
    have heq := congrArg Complex.re (hlhs.symm.trans hrhs)
    rw [iloczynSkalarnyC_self] at heq
    simp only [add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
      r2] at heq
    norm_num at heq ⊢
    linarith
  have hsos_nn1 : 0 ≤ ∑ i : Fin n, ‖wektorDzialaj X1 ψ i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsos_nn2 : 0 ≤ ∑ i : Fin n, ‖wektorDzialaj X2 ψ i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsos_nn3 : 0 ≤ ∑ i : Fin n, ‖wektorDzialaj Y1 ψ i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsos_nn4 : 0 ≤ ∑ i : Fin n, ‖wektorDzialaj Y2 ψ i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h8_eq : 8 * (∑ i : Fin n, ‖ψ i‖ ^ 2) =
      2 * Real.sqrt 2 * (2 * Real.sqrt 2 * ∑ i : Fin n, ‖ψ i‖ ^ 2) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      8 * (∑ i : Fin n, ‖ψ i‖ ^ 2) = 4 * 2 * (∑ i : Fin n, ‖ψ i‖ ^ 2) := by ring
      _ = 4 * Real.sqrt 2 ^ 2 * (∑ i : Fin n, ‖ψ i‖ ^ 2) := by rw [hsq2]
      _ = 2 * Real.sqrt 2 * (2 * Real.sqrt 2 * ∑ i : Fin n, ‖ψ i‖ ^ 2) := by ring
  have hbound : |(iloczynSkalarnyC ψ (wektorDzialaj S ψ)).re| ≤
      2 * Real.sqrt 2 * ∑ i : Fin n, ‖ψ i‖ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hre_minus, hre_plus, h8_eq]
  refine ⟨hSOS_sub, hSOS_add, hexp_im, hbound, ?_⟩
  constructor
  · intro heq
    have hzero :
        (∑ i : Fin n, ‖wektorDzialaj X1 ψ i‖ ^ 2) + (∑ i : Fin n, ‖wektorDzialaj X2 ψ i‖ ^ 2) = 0 := by
      rw [← hre_minus, heq, ← h8_eq, sub_self]
    have hz1 : ∑ i : Fin n, ‖wektorDzialaj X1 ψ i‖ ^ 2 = 0 := by linarith
    have hz2 : ∑ i : Fin n, ‖wektorDzialaj X2 ψ i‖ ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hz1 hz2
    constructor <;> funext i
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz1 i (Finset.mem_univ i)))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz2 i (Finset.mem_univ i)))
  · rintro ⟨hx1, hx2⟩
    have hz1 : ∑ i : Fin n, ‖wektorDzialaj X1 ψ i‖ ^ 2 = 0 := by
      rw [hx1]
      simp
    have hz2 : ∑ i : Fin n, ‖wektorDzialaj X2 ψ i‖ ^ 2 = 0 := by
      rw [hx2]
      simp
    have hdiff0 :
        2 * Real.sqrt 2 * (2 * Real.sqrt 2 * ∑ i : Fin n, ‖ψ i‖ ^ 2 -
          (iloczynSkalarnyC ψ (wektorDzialaj S ψ)).re) = 0 := by
      nlinarith [hre_minus, hz1, hz2, h8_eq]
    have hfac0 := (mul_eq_zero.mp hdiff0).resolve_left (by positivity)
    linarith

end LekcjaModulo.FizykaNoweMosty
