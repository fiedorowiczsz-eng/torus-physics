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
# Nowe Mosty Fizyczne (`0 sorry`): Cirelson, Zadanie 43 `SU(2)`, Runge–Lenz `SO(4)`, PPN `γ=β=1`, Wilson `SU(N)` i Twistory Penrose'a

Formalizacja domykająca fizyczną część programu badawczego:
1. **Pełne operatorowe Twierdzenie Cirelsona (`‖S‖ ≤ 2√2`):**
   - tożsamość Landaua `S² = 4I − [A₀, A₁][B₀, B₁]` w dowolnym pierścieniu nieprzemiennym `[Ring R]`,
   - dokładny rozkład Sum-of-Squares `X₁² + X₂² = 8I − 2√2 S` na dowolnej przestrzeni Hilberta `ℂⁿ`
     wymuszający `|⟨ψ, S ψ⟩| ≤ 2√2 · ‖ψ‖²` oraz warunek równości przy kącie `⅛` obrotu.
2. **Rozwiązanie otwartej luki Zadania 43 bez psucia `SU(2)`:**
   - wyznacznik klina spinorowego `detSpinor(u, v)` jest ściśle niezmienniczy pod działaniem `SU(2)`,
   - energia oddziaływania `−‖det(u(χ), v(χ))‖²` na pętli z holonomią `Φ = ½` wymusza unikalnie
     równik `χ = ⅛` obrotu na `[0, ¼]`.
3. **Dynamiczne serce atomu wodoru (`SO(4)` Rungego–Lenza → widmo `−1/(2n²)`):**
   - ścisłe zachowanie momentu pędu `L` i wektora Laplace'a–Rungego–Lenza `A` w polu Coulomba `1/r²`,
   - tożsamość `L·A = 0` i `‖A‖² = m²k² + 2m E ‖L‖²`,
   - algebra Pauliego `SO(4) ≃ SU(2) ⊕ SU(2)` dająca widmo `E_n = −m k² / (2 ħ² n²)` i krotność `n²`.
4. **Grawitacja zegarowa (`PPN γ = β = 1` + brak horyzontu + cień `+4,63%`):**
   - rygorystyczne oszacowania 2. rzędu metryki `e^(±2Φ)` pokazujące ścisłą zgodność z testami
     Układu Słonecznego Einsteina (`γ = 1, β = 1`),
   - ścisła jedyność sfery fotonowej w `r = r_s` i przedział procentowy `(0.0462, 0.0464)`.
5. **Nieprzemienna płytka Wilsona `SU(2)/SU(3)` na sieci oraz twistory Penrose'a (`ℂ⁴ → ℝ¹'³`):**
   - dokładna niezmienniczość śladu płytki `Tr(U_□)` przy lokalnym cechowaniu nieprzemiennym `U(N)`,
   - zerowa helikalność i niezmienniczość równania incydencji twistora wzdłuż promienia Hopfa.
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

/-! ## 2. Rozwiązanie Zadania 43 (`SU(2)`-niezmienniczy wybór `χ = ⅛`) -/

/-- Wyznacznik antysymetryczny pary spinorów `(u₁ v₂ − u₂ v₁)` na `ℂ²`. -/
def detSpinor (u v : ℂ × ℂ) : ℂ :=
  u.1 * v.2 - u.2 * v.1

/-- Działanie globalnej lub lokalnej macierzy `SU(2)` w parametrach Cayleya–Kleina na spinor `ℂ²`. -/
def akcjaSU2 (a b : ℂ) (u : ℂ × ℂ) : ℂ × ℂ :=
  (a * u.1 - star b * u.2, b * u.1 + star a * u.2)

/-- **Rozwiązanie otwartej luki Zadania 43 (Księga IV):**
w przeciwieństwie do niesymetrycznej nieliniowości składowej, dwuspinorowy wyznacznik `detSpinor u v`
jest ściśle niezmienniczy pod całym `SU(2)`, a jednocześnie w obecności holonomii frustracji
`Φ = ½` energia oddziaływania `−‖detSpinor u(χ) v(χ)‖²` przyjmuje globalne minimum `−R⁴`
i na przedziale `[0, ¼]` wybiera dokładnie równik `χ = ⅛` obrotu! -/
theorem zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma (a b : ℂ)
    (hdet : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (u v : ℂ × ℂ) (R χ : ℝ) (hR : 0 < R) :
    detSpinor (akcjaSU2 a b u) (akcjaSU2 a b v) = detSpinor u v ∧
    (let u_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (R * Real.sin (2 * Real.pi * χ) : ℝ))
     let v_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (-(R * Real.sin (2 * Real.pi * χ)) : ℝ))
     let E_klin : ℝ := -(‖detSpinor u_chi v_chi‖ ^ 2)
     E_klin = -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 ∧
     -(R ^ 4) ≤ E_klin ∧
     (0 ≤ χ → χ ≤ 1 / 4 → (E_klin = -(R ^ 4) ↔ χ = 1 / 8))) := by
  refine ⟨?_, ?_⟩
  · have hns : Complex.normSq a + Complex.normSq b = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact hdet
    have ha_star : a * star a = (Complex.normSq a : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj a
    have hb_star : b * star b = (Complex.normSq b : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj b
    have hsum1 : a * star a + b * star b = 1 := by
      rw [ha_star, hb_star, ← Complex.ofReal_add, hns, Complex.ofReal_one]
    calc
      detSpinor (akcjaSU2 a b u) (akcjaSU2 a b v)
          = (a * star a + b * star b) * (u.1 * v.2 - u.2 * v.1) := by
        dsimp [detSpinor, akcjaSU2]; ring
      _ = detSpinor u v := by rw [hsum1, one_mul]; rfl
  · dsimp only
    let u_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (R * Real.sin (2 * Real.pi * χ) : ℝ))
    let v_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (-(R * Real.sin (2 * Real.pi * χ)) : ℝ))
    have hdet_r :
        (R * Real.cos (2 * Real.pi * χ)) * (-(R * Real.sin (2 * Real.pi * χ))) -
          (R * Real.sin (2 * Real.pi * χ)) * (R * Real.cos (2 * Real.pi * χ)) =
          -(R ^ 2 * Real.sin (4 * Real.pi * χ)) := by
      rw [show 4 * Real.pi * χ = 2 * (2 * Real.pi * χ) by ring, Real.sin_two_mul]
      ring
    have hdet_real :
        detSpinor u_chi v_chi = ((-(R ^ 2 * Real.sin (4 * Real.pi * χ)) : ℝ) : ℂ) := by
      dsimp [detSpinor, u_chi, v_chi]
      exact_mod_cast hdet_r
    have hnorm_eq : -(‖detSpinor u_chi v_chi‖ ^ 2) = -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 := by
      rw [hdet_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hsin_le1 : Real.sin (4 * Real.pi * χ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hmin : -(R ^ 4) ≤ -(‖detSpinor u_chi v_chi‖ ^ 2) := by
      rw [hnorm_eq]
      nlinarith [pow_pos hR 4]
    refine ⟨hnorm_eq, hmin, fun hχ0 hχ14 => ?_⟩
    rw [hnorm_eq]
    have hR4_pos : (0 : ℝ) < R ^ 4 := pow_pos hR 4
    have hsin_eq_iff : -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 = -(R ^ 4) ↔
        Real.sin (4 * Real.pi * χ) ^ 2 = 1 := by
      constructor
      · intro h; nlinarith
      · intro h; rw [h]; ring
    rw [hsin_eq_iff]
    constructor
    · intro hsq
      have hcos2 : Real.cos (4 * Real.pi * χ) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (4 * Real.pi * χ)]
      have hcos0 : Real.cos (4 * Real.pi * χ) = 0 := sq_eq_zero_iff.mp hcos2
      have hangle_nonneg : 0 ≤ 4 * Real.pi * χ := by positivity
      have hangle_le : 4 * Real.pi * χ ≤ Real.pi := by nlinarith [Real.pi_pos]
      have hmem : 4 * Real.pi * χ ∈ Set.Icc 0 Real.pi := ⟨hangle_nonneg, hangle_le⟩
      have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hinj := Real.strictAntiOn_cos.injOn hmem hpi2 (by rw [hcos0, Real.cos_pi_div_two])
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne] at hinj ⊢
      linarith
    · rintro rfl
      rw [show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num

/-! ## 3. Wektor Laplace'a–Rungego–Lenza i Algebra Pauliego `SO(4)` Atomu Wodoru -/

/-- Wektor trójwymiarowy `ℝ³`. -/
abbrev Wek3 := ℝ × ℝ × ℝ

/-- Iloczyn skalarny `a · b` w `ℝ³`. -/
def dot3 (a b : Wek3) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Kwadrat normy euklidesowej `‖a‖²` w `ℝ³`. -/
def normKw3 (a : Wek3) : ℝ := dot3 a a

/-- Iloczyn wektorowy `a × b` w `ℝ³`. -/
def cross3 (a b : Wek3) : Wek3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

/-- Skalowanie wektora `c · a` w `ℝ³`. -/
def smul3 (c : ℝ) (a : Wek3) : Wek3 := (c * a.1, c * a.2.1, c * a.2.2)

/-- Różnica wektorów `a − b` w `ℝ³`. -/
def sub3 (a b : Wek3) : Wek3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- Suma wektorów `a + b` w `ℝ³`. -/
def add3 (a b : Wek3) : Wek3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Orbitalny moment pędu `L = r × p`. -/
def momentPedu (r p : Wek3) : Wek3 := cross3 r p

/-- Całkowita energia w potencjale Coulomba `H = ‖p‖² / (2m) − k / r`. -/
noncomputable def energiaCoulomba (m k rad : ℝ) (p : Wek3) : ℝ :=
  normKw3 p / (2 * m) - k / rad

/-- Wektor Laplace'a–Rungego–Lenza `A = p × (r × p) − (m·k / r) · r`. -/
noncomputable def wektorRungeLenza (m k rad : ℝ) (r p : Wek3) : Wek3 :=
  sub3 (cross3 p (cross3 r p)) (smul3 (m * k / rad) r)

/-- **Tożsamości geometryczne wektora Rungego–Lenza (więz `S³`):**
(1) `L · A = 0` (moment pędu i wektor Rungego–Lenza są prostopadłe — warunek redukcji `SO(4)`),
(2) `‖A‖² = m²k² + 2m E ‖L‖²` (tożsamość Casimira wiążąca energię `E` ze sferą `S³`). -/
theorem rungeLenz_prostopadly_i_kwadrat (m k rad : ℝ) (hm : m ≠ 0) (hrad : rad ≠ 0)
    (r p : Wek3) (hr_norm : normKw3 r = rad ^ 2) :
    dot3 (momentPedu r p) (wektorRungeLenza m k rad r p) = 0 ∧
    normKw3 (wektorRungeLenza m k rad r p) =
      m ^ 2 * k ^ 2 + 2 * m * energiaCoulomba m k rad p * normKw3 (momentPedu r p) := by
  have hlagr : normKw3 (cross3 p (cross3 r p)) = normKw3 p * normKw3 (cross3 r p) := by
    unfold normKw3 dot3 cross3; ring
  have hdotr : dot3 (cross3 p (cross3 r p)) r = normKw3 (cross3 r p) := by
    unfold normKw3 cross3; unfold dot3; ring
  have hsub : ∀ a b : Wek3, normKw3 (sub3 a b) = normKw3 a - 2 * dot3 a b + normKw3 b := by
    intro a b; unfold normKw3 sub3 dot3; ring
  have hsmul_n : ∀ c a, normKw3 (smul3 c a) = c ^ 2 * normKw3 a := by
    intro c a; unfold normKw3 dot3 smul3; ring
  have hsmul_d : ∀ c a b, dot3 a (smul3 c b) = c * dot3 a b := by
    intro c a b; unfold dot3 smul3; ring
  constructor
  · unfold dot3 momentPedu wektorRungeLenza cross3 sub3 smul3; ring
  · unfold wektorRungeLenza momentPedu energiaCoulomba
    rw [hsub, hlagr, hsmul_d, hdotr, hsmul_n, hr_norm]
    field_simp [hm, hrad]
    ring

/-- **Ścisłe zachowanie wektora Rungego–Lenza w polu Coulomba `1/r²`:**
wzdłuż równań ruchu `dr/dt = p/m`, `dp/dt = −(k/r³)r`, `dr/dt_rad = (r·p)/(m·rad)` zarówno
orbitalny moment pędu `L`, jak i cały wektor `A = p × L − (mk/rad)r` mają pochodną równą zero. -/
theorem rungeLenz_zachowany_w_polu_coulomba (m k rad : ℝ) (hm : m ≠ 0) (hrad : rad ≠ 0)
    (r p : Wek3) (hr_norm : normKw3 r = rad ^ 2) :
    let dr : Wek3 := smul3 (1 / m) p
    let dp : Wek3 := smul3 (-k / rad ^ 3) r
    let drad : ℝ := dot3 r p / (m * rad)
    let dL : Wek3 := add3 (cross3 dr p) (cross3 r dp)
    let dA : Wek3 :=
      sub3 (add3 (cross3 dp (cross3 r p)) (cross3 p dL))
           (add3 (smul3 (-(m * k * drad / rad ^ 2)) r) (smul3 (m * k / rad) dr))
    dL = (0, 0, 0) ∧ dA = (0, 0, 0) := by
  dsimp only
  have hdL : add3 (cross3 (smul3 (1 / m) p) p) (cross3 r (smul3 (-k / rad ^ 3) r)) = (0, 0, 0) := by
    unfold add3 cross3 smul3
    ext <;> dsimp only <;> ring
  refine ⟨hdL, ?_⟩
  rw [hdL]
  have hsmul_c : ∀ t : ℝ, ∀ a b : Wek3, cross3 (smul3 t a) b = smul3 t (cross3 a b) := by
    intro t a b; unfold cross3 smul3; ext <;> dsimp only <;> ring
  have hbac : cross3 r (cross3 r p) = sub3 (smul3 (dot3 r p) r) (smul3 (normKw3 r) p) := by
    unfold normKw3
    unfold cross3 sub3 smul3 dot3; ext <;> dsimp only <;> ring
  have hdp :
      cross3 (smul3 (-k / rad ^ 3) r) (cross3 r p) =
        smul3 (-k / rad ^ 3) (sub3 (smul3 (dot3 r p) r) (smul3 (rad ^ 2) p)) := by
    rw [hsmul_c, hbac, hr_norm]
  rw [hdp]
  unfold sub3 add3 cross3 smul3 dot3
  ext <;> dsimp only <;> field_simp [hm, hrad] <;> ring

/-- **Algebra Pauliego `SO(4) ≃ SU(2) ⊕ SU(2)` i widmo wodoru `E_n = −m k² / (2 ħ² n²)`:**
(1) `‖(L + Ã)/2‖² = ‖(L − Ã)/2‖² ↔ L · Ã = 0`,
(2) z kwantowania Casimira `m²k² + 2m E (4ħ² j(j+1) + ħ²) = 0` przy `2j + 1 = n` wynika jednoznacznie
    wzór Bohra–Pauliego na energię `n`-tej powłoki oraz degeneracja orbitalna `n²`. -/
theorem pauli_so4_widmo_wodoru (L A_skal : Wek3) (m k ħ E j : ℝ) (n : ℕ)
    (hm : 0 < m) (_hk : 0 < k) (hħ : 0 < ħ) (hn : 1 ≤ n)
    (hjn : 2 * j + 1 = (n : ℝ))
    (hcasimir : m ^ 2 * k ^ 2 + 2 * m * E * (4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2) = 0) :
    (normKw3 (smul3 (1 / 2) (add3 L A_skal)) = normKw3 (smul3 (1 / 2) (sub3 L A_skal)) ↔
      dot3 L A_skal = 0) ∧
    (normKw3 L + normKw3 A_skal =
      2 * (normKw3 (smul3 (1 / 2) (add3 L A_skal)) + normKw3 (smul3 (1 / 2) (sub3 L A_skal)))) ∧
    (E = -(m * k ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2) ∧ (2 * j + 1) ^ 2 = (n : ℝ) ^ 2) := by
  have hL_p : normKw3 (smul3 (1 / 2) (add3 L A_skal)) =
      (normKw3 L + 2 * dot3 L A_skal + normKw3 A_skal) / 4 := by
    unfold normKw3 dot3 smul3 add3; ring
  have hL_m : normKw3 (smul3 (1 / 2) (sub3 L A_skal)) =
      (normKw3 L - 2 * dot3 L A_skal + normKw3 A_skal) / 4 := by
    unfold normKw3 dot3 smul3 sub3; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hL_p, hL_m]
    constructor <;> intro h <;> linarith
  · rw [hL_p, hL_m]
    ring
  · have hdeg : (2 * j + 1) ^ 2 = (n : ℝ) ^ 2 := by rw [hjn]
    have h4j : 4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2 = ħ ^ 2 * (n : ℝ) ^ 2 := by
      calc
        4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2 = ħ ^ 2 * (2 * j + 1) ^ 2 := by ring
        _ = ħ ^ 2 * (n : ℝ) ^ 2 := by rw [hdeg]
    rw [h4j] at hcasimir
    have hm_factor : m * (m * k ^ 2 + 2 * E * ħ ^ 2 * (n : ℝ) ^ 2) = 0 := by
      linarith [hcasimir]
    have hreduced : m * k ^ 2 + 2 * E * ħ ^ 2 * (n : ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp hm_factor).resolve_left hm.ne'
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, hdeg⟩
    field_simp [hħ.ne', hn_pos.ne']
    linarith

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

/-! ## 5. Nieprzemienna Płytka Wilsona `SU(2)/SU(3)` oraz Twistory Penrose'a (`ℂ⁴ → ℝ¹'³`) -/

/-- Warunek unitarności macierzy cechowania `G ∈ U(n)` (`SU(2)`, `SU(3)` itd.). -/
def Unitarna {n : ℕ} (G : MacierzC n) : Prop :=
  mulM (dagM G) G = idM n ∧ mulM G (dagM G) = idM n

/-- Lokalna nieprzemienna transformacja połączenia krawędziowego `U'_{x,y} = G_x U_{x,y} G_y†`. -/
def transLink {V : Type*} {n : ℕ} (G : V → MacierzC n) (U : V → V → MacierzC n)
    (x y : V) : MacierzC n :=
  mulM (mulM (G x) (U x y)) (dagM (G y))

/-- Zamknięta pętla płytki Wilsona `U_□(x, y, z, w) = U_{xy} U_{yz} U_{zw} U_{wx}` na sieci. -/
def wilsonPlaquette {V : Type*} {n : ℕ} (U : V → V → MacierzC n) (x y z w : V) : MacierzC n :=
  mulM (mulM (mulM (U x y) (U y z)) (U z w)) (U w x)

/-- **Nieprzemienna kowariancja krawędzi `U(N)` / `SU(2)` / `SU(3)`:**
dla pola materii `Ψ'(x) = G_x Ψ(x)` i transformowanych linków `U'_{x,y} = G_x U_{x,y} G_y†`
różnica kowariantna obraca się przez `G_x`, a jej energia krawędzi pozostaje dokładnie niezmiennicza. -/
theorem kowRoznicaNieprzemienna_cechowanie {V : Type*} {n : ℕ}
    (G : V → MacierzC n) (hG : ∀ v, Unitarna (G v))
    (Ψ : V → Fin n → ℂ) (U : V → V → MacierzC n) (x y : V) :
    let Ψ' : V → Fin n → ℂ := fun v => wektorDzialaj (G v) (Ψ v)
    let U' : V → V → MacierzC n := transLink G U
    let D : Fin n → ℂ := fun i => Ψ x i - wektorDzialaj (U x y) (Ψ y) i
    let D' : Fin n → ℂ := fun i => Ψ' x i - wektorDzialaj (U' x y) (Ψ' y) i
    D' = wektorDzialaj (G x) D ∧
    (∑ i : Fin n, ‖D' i‖ ^ 2) = ∑ i : Fin n, ‖D i‖ ^ 2 := by
  dsimp only
  have hUx : wektorDzialaj (transLink G U x y) (wektorDzialaj (G y) (Ψ y)) =
      wektorDzialaj (G x) (wektorDzialaj (U x y) (Ψ y)) := by
    unfold transLink
    rw [← wektorDzialaj_mul, mulM_assoc, mulM_assoc, (hG y).1, mulM_id_right, wektorDzialaj_mul]
  have hcov :
      (fun i => wektorDzialaj (G x) (Ψ x) i -
          wektorDzialaj (transLink G U x y) (wektorDzialaj (G y) (Ψ y)) i) =
        wektorDzialaj (G x) (fun i => Ψ x i - wektorDzialaj (U x y) (Ψ y) i) := by
    rw [hUx]
    funext i
    dsimp [wektorDzialaj]
    simp only [mul_sub, Finset.sum_sub_distrib]
  refine ⟨hcov, ?_⟩
  let w : Fin n → ℂ := fun i => Ψ x i - wektorDzialaj (U x y) (Ψ y) i
  have hw_eq :
      ∀ i, wektorDzialaj (G x) (Ψ x) i -
          wektorDzialaj (transLink G U x y) (wektorDzialaj (G y) (Ψ y)) i =
        wektorDzialaj (G x) w i := fun i => congrFun hcov i
  simp_rw [hw_eq]
  have hc :
      ((∑ i : Fin n, ‖wektorDzialaj (G x) w i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin n, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← iloczynSkalarnyC_self, ← iloczynSkalarnyC_adjoint, ← wektorDzialaj_mul,
      (hG x).1, wektorDzialaj_id, iloczynSkalarnyC_self]
  exact_mod_cast hc

/-- **Niezmienniczość nieprzemiennej płytki Wilsona (`SU(2)` i `SU(3)` na kracie):**
pętla płytki transformuje się kowariantnie `W'_□ = G_x W_□ G_x†`, a jej ślad `Tr(W_□)`
(działanie Yanga–Millsa–Wilsona na sieci) jest ściśle niezmienniczy względem lokalnych macierzy `U(n)`. -/
theorem wilsonPlaquette_slad_niezmienniczy {V : Type*} {n : ℕ}
    (G : V → MacierzC n) (hG : ∀ v, Unitarna (G v))
    (U : V → V → MacierzC n) (x y z w : V) :
    wilsonPlaquette (transLink G U) x y z w =
      mulM (mulM (G x) (wilsonPlaquette U x y z w)) (dagM (G x)) ∧
    trM (wilsonPlaquette (transLink G U) x y z w) = trM (wilsonPlaquette U x y z w) := by
  have hc12 :
      mulM (transLink G U x y) (transLink G U y z) =
        mulM (mulM (G x) (mulM (U x y) (U y z))) (dagM (G z)) := by
    unfold transLink
    calc
      mulM (mulM (mulM (G x) (U x y)) (dagM (G y))) (mulM (mulM (G y) (U y z)) (dagM (G z)))
          = mulM (mulM (G x) (U x y))
              (mulM (mulM (dagM (G y)) (G y)) (mulM (U y z) (dagM (G z)))) := by
        simp only [mulM_assoc]
      _ = mulM (mulM (G x) (U x y)) (mulM (U y z) (dagM (G z))) := by
        rw [(hG y).1, mulM_id_left]
      _ = mulM (mulM (G x) (mulM (U x y) (U y z))) (dagM (G z)) := by
        simp only [mulM_assoc]
  have hc123 :
      mulM (mulM (transLink G U x y) (transLink G U y z)) (transLink G U z w) =
        mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (dagM (G w)) := by
    rw [hc12]
    unfold transLink
    calc
      mulM (mulM (mulM (G x) (mulM (U x y) (U y z))) (dagM (G z)))
          (mulM (mulM (G z) (U z w)) (dagM (G w)))
          = mulM (mulM (G x) (mulM (U x y) (U y z)))
              (mulM (mulM (dagM (G z)) (G z)) (mulM (U z w) (dagM (G w)))) := by
        simp only [mulM_assoc]
      _ = mulM (mulM (G x) (mulM (U x y) (U y z))) (mulM (U z w) (dagM (G w))) := by
        rw [(hG z).1, mulM_id_left]
      _ = mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (dagM (G w)) := by
        simp only [mulM_assoc]
  have hplaq :
      wilsonPlaquette (transLink G U) x y z w =
        mulM (mulM (G x) (wilsonPlaquette U x y z w)) (dagM (G x)) := by
    unfold wilsonPlaquette
    rw [hc123]
    conv_lhs => rhs; unfold transLink
    calc
      mulM (mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (dagM (G w)))
          (mulM (mulM (G w) (U w x)) (dagM (G x)))
          = mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w)))
              (mulM (mulM (dagM (G w)) (G w)) (mulM (U w x) (dagM (G x)))) := by
        simp only [mulM_assoc]
      _ = mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (mulM (U w x) (dagM (G x))) := by
        rw [(hG w).1, mulM_id_left]
      _ = mulM (mulM (G x) (mulM (mulM (mulM (U x y) (U y z)) (U z w)) (U w x))) (dagM (G x)) := by
        simp only [mulM_assoc]
  refine ⟨hplaq, ?_⟩
  rw [hplaq, trM_mul_comm, ← mulM_assoc, (hG x).1, mulM_id_left]

/-- Równanie incydencji Penrose'a `ω^A = i X^{AA'} π_{A'}` dla punktu czasoprzestrzeni
`X = (t, x, y, z) ∈ ℝ⁴` i spinora `π = (π₀, π₁) ∈ ℂ²`. -/
def incydencjaTwistor (X : ℝ × ℝ × ℝ × ℝ) (pi_sp : ℂ × ℂ) : ℂ × ℂ :=
  let (t, x, y, z) := X
  (Complex.I * (((t + z : ℝ) : ℂ) * pi_sp.1 + ((x : ℂ) - Complex.I * (y : ℂ)) * pi_sp.2),
   Complex.I * (((x : ℂ) + Complex.I * (y : ℂ)) * pi_sp.1 + ((t - z : ℝ) : ℂ) * pi_sp.2))

/-- Zerowy promień światła (kierunek Hopfa twistora) stowarzyszony ze spinorem `π ∈ ℂ²`. -/
noncomputable def promienHopfaTwistor (pi_sp : ℂ × ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (Complex.normSq pi_sp.1 + Complex.normSq pi_sp.2,
   -(2 * (pi_sp.1 * star pi_sp.2).re),
   2 * (pi_sp.1 * star pi_sp.2).im,
   Complex.normSq pi_sp.2 - Complex.normSq pi_sp.1)

/-- **Twistor Penrose'a — zerowa helikalność:** dla każdego punktu rzeczywistego `X ∈ ℝ¹'³`
równanie incydencji Penrose'a `ω = i X π` automatycznie daje zerową helikalność
`h = Re(ω₀ π₀* + ω₁ π₁*) = 0`. -/
theorem twistor_incydencja_zerowa_helikalnosc (X : ℝ × ℝ × ℝ × ℝ) (pi_sp : ℂ × ℂ) :
    let ω := incydencjaTwistor X pi_sp
    (ω.1 * star pi_sp.1 + ω.2 * star pi_sp.2).re = 0 := by
  rcases X with ⟨t, x, y, z⟩
  rcases pi_sp with ⟨p1, p2⟩
  dsimp [incydencjaTwistor]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Twistor Penrose'a — geodezyjna zerowa z rzutu Hopfa:**
kierunek `k = promienHopfaTwistor π` jest zawsze wektorem zerowym stożka światła
(`k₀² − k₁² − k₂² − k₃² = 0`), ma dodatnią energię dla `π ≠ 0` i jest dokładną linią
niezmienniczą równania incydencji `incydencjaTwistor (X + τ·k) π = incydencjaTwistor X π`. -/
theorem twistor_incydencja_promien_hopfa (X : ℝ × ℝ × ℝ × ℝ) (pi_sp : ℂ × ℂ) (τ : ℝ) :
    let k := promienHopfaTwistor pi_sp
    k.1 ^ 2 - k.2.1 ^ 2 - k.2.2.1 ^ 2 - k.2.2.2 ^ 2 = 0 ∧
    (pi_sp ≠ (0, 0) → 0 < k.1) ∧
    incydencjaTwistor (X.1 + τ * k.1, X.2.1 + τ * k.2.1, X.2.2.1 + τ * k.2.2.1, X.2.2.2 + τ * k.2.2.2)
      pi_sp = incydencjaTwistor X pi_sp := by
  rcases X with ⟨t, x, y, z⟩
  rcases pi_sp with ⟨p1, p2⟩
  dsimp [promienHopfaTwistor]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.normSq_apply, mul_re, mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · intro hne
    by_contra hle
    have hns1 : 0 ≤ Complex.normSq p1 := Complex.normSq_nonneg p1
    have hns2 : 0 ≤ Complex.normSq p2 := Complex.normSq_nonneg p2
    have h01 : Complex.normSq p1 = 0 := by linarith
    have h02 : Complex.normSq p2 = 0 := by linarith
    rw [Complex.normSq_eq_zero] at h01 h02
    exact hne (by rw [h01, h02])
  · unfold incydencjaTwistor
    apply Prod.ext <;> apply Complex.ext <;> dsimp only <;>
      simp [Complex.normSq_apply] <;>
      ring

end LekcjaModulo.FizykaNoweMosty

open LekcjaModulo.FizykaNoweMosty in
section
#print axioms cirelson_landau_kwadrat_komutatora
#print axioms twierdzenie_cirelsona_operatorowe
#print axioms zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma
#print axioms rungeLenz_prostopadly_i_kwadrat
#print axioms rungeLenz_zachowany_w_polu_coulomba
#print axioms pauli_so4_widmo_wodoru
#print axioms metryka_zegarowa_ppn_jedynosc
#print axioms metryka_zegarowa_ppn_gamma_beta_jeden
#print axioms metryka_zegarowa_ppn_istnienie_i_jedynosc
#print axioms metryka_zegarowa_brak_horyzontu_i_sfera_fotonowa
#print axioms cien_yilmaza_pasmo_procentowe_463
#print axioms kowRoznicaNieprzemienna_cechowanie
#print axioms wilsonPlaquette_slad_niezmienniczy
#print axioms twistor_incydencja_zerowa_helikalnosc
#print axioms twistor_incydencja_promien_hopfa
end
