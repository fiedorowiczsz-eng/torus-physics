/-
# Rzut lustra: dzeta na prostej krytycznej to rzeczywista fala w obracającej się ramie

Do książki (Epilog, „Jedno lustro”, widok piąty; rysunek roboczy `riemann_rzut_lustra.png`).
Mathlib ma od 2026 roku funkcję Hardy'ego Z (`hardyZ`, plik `NumberTheory/LSeries/HardyZ.lean`,
autor Thomas Lince): dzeta pełna Λ jest rzeczywista na prostej ½ — z symetrii sprzężenia i z lustra
Λ(1 − s) = Λ(s) — a Z(t) = Λ(½ + it)/|Γ_ℝ(½ + it)|. Tu dopisuję wniosek, którego tam nie ma:
ζ(½ + it) = u(t)·Z(t), gdzie u(t) = |Γ_ℝ(½ + it)|/Γ_ℝ(½ + it) ma moduł 1. Czyli pętle krzywej
ζ(½ + it) to rzeczywista fala Z(t) oglądana z ramy obróconej o kąt u(t). Związek u(t) z ciągłą fazą
Riemanna–Siegela θ(t) (u = e^{−iθ}) jest w Mathlib na liście TODO i tu go nie dowodzę.
-/
import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

open Complex

namespace LekcjaModulo.RzutLustra

/-- Rama obrotu: liczba o module 1 na prostej krytycznej. -/
noncomputable def rama (t : ℝ) : ℂ :=
  ((‖Gammaℝ (1 / 2 + t * I)‖ : ℝ) : ℂ) / Gammaℝ (1 / 2 + t * I)

lemma Gammaℝ_ne_zero_polowa (t : ℝ) : Gammaℝ (1 / 2 + t * I) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp)

lemma polowa_ne_zero (t : ℝ) : (1 : ℂ) / 2 + t * I ≠ 0 := by
  intro h
  have hre : ((1 : ℂ) / 2 + t * I).re = 0 := by rw [h]; simp
  simp at hre

/-- Rama ma moduł 1. -/
theorem norm_rama (t : ℝ) : ‖rama t‖ = 1 := by
  have hg := Gammaℝ_ne_zero_polowa t
  rw [rama, norm_div, norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr hg)

/-- **Rzut lustra.** Dzeta na prostej krytycznej to rzeczywista fala Hardy'ego Z(t)
pomnożona przez ramę o module 1. -/
theorem zeta_eq_rama_mul_hardyZ (t : ℝ) :
    riemannZeta (1 / 2 + t * I) = rama t * (hardyZ t : ℂ) := by
  have hg := Gammaℝ_ne_zero_polowa t
  rw [ofReal_hardyZ, rama, riemannZeta_def_of_ne_zero (polowa_ne_zero t)]
  generalize Gammaℝ (1 / 2 + t * I) = g at hg ⊢
  generalize completedRiemannZeta (1 / 2 + t * I) = L
  have hn : ((‖g‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hg
  field_simp

/-- Wersja słowna: istnieje kąt (liczba o module 1) i liczba rzeczywista, których iloczyn
daje dzetę na prostej krytycznej; liczba rzeczywista to Z(t), a jej zera to zera dzety. -/
theorem rzut_lustra (t : ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ riemannZeta (1 / 2 + t * I) = u * (hardyZ t : ℂ) ∧
      (hardyZ t = 0 ↔ riemannZeta (1 / 2 + t * I) = 0) :=
  ⟨rama t, norm_rama t, zeta_eq_rama_mul_hardyZ t, hardyZ_eq_zero_iff t⟩

/-! ## Łańcuch: od nawinięć okręgu do dzety (każde ogniwo to twierdzenie Mathlib)

(1) suma po wszystkich nawinięciach n ∈ ℤ z wagą e^{−π n² t} — „topologia” okręgu;
(2) lustro: t ↦ 1/t (zamiana okręgu przestrzeni z okręgiem czasu urojonego; Poisson, Jacobi 1829);
(3) dzeta pełna to transformata Mellina tej sumy, czyli zsumowanie po wszystkich skalach
    (w Mathlib: `completedHurwitzZetaEven 0` = Λ pary `hurwitzEvenFEPair 0` zbudowanej z tej sumy);
(4) lustro dzety Λ(1 − s) = Λ(s) (Riemann 1859);
(5) te same nawinięcia rozłożone na pierwsze: iloczyn Eulera (Euler 1737);
(6) na prostej lustra: ζ = rama · Z (wyżej). Hipotezy Riemanna to nie dowodzi. -/

open HurwitzZeta Real in
/-- (1) Suma po wszystkich nawinięciach okręgu. -/
theorem suma_nawiniec {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ rexp (-π * (n : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
  simpa using hasSum_int_evenKernel (0 : ℝ) ht

open HurwitzZeta in
/-- (2) Lustro nawinięć: t ↦ 1/t. -/
theorem lustro_nawiniec (t : ℝ) :
    evenKernel 0 t = 1 / t ^ (1 / 2 : ℝ) * evenKernel 0 (1 / t) := by
  rw [evenKernel_functional_equation 0 t, evenKernel_eq_cosKernel_of_zero]

open HurwitzZeta in
/-- (3) Dzeta pełna z sumy nawinięć (definicja w Mathlib przez transformatę Mellina). -/
theorem dzeta_z_nawiniec (s : ℂ) :
    completedRiemannZeta s = completedHurwitzZetaEven 0 s := rfl

/-- (4) Lustro dzety. -/
theorem lustro_dzety (s : ℂ) : completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- (5) Te same nawinięcia rozłożone na liczby pierwsze: iloczyn Eulera. -/
theorem pierwsze_w_dzecie {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

end LekcjaModulo.RzutLustra

#print axioms LekcjaModulo.RzutLustra.norm_rama
#print axioms LekcjaModulo.RzutLustra.zeta_eq_rama_mul_hardyZ
#print axioms LekcjaModulo.RzutLustra.rzut_lustra
#print axioms LekcjaModulo.RzutLustra.suma_nawiniec
#print axioms LekcjaModulo.RzutLustra.lustro_nawiniec
#print axioms LekcjaModulo.RzutLustra.dzeta_z_nawiniec
#print axioms LekcjaModulo.RzutLustra.lustro_dzety
#print axioms LekcjaModulo.RzutLustra.pierwsze_w_dzecie
