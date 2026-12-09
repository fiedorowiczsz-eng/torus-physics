import LekcjaModulo.RHObwarzanek
import LekcjaModulo.FrobeniusNormaPierwsza

/-!
# Klasyfikacja powrotów Frobeniusa dla y² = x³ − x

Wyniki dotyczą każdego zespolonego pierwiastka wielomianu
T² − a_p T + p, gdzie a_p pochodzi z liczby punktów tej konkretnej krzywej.
Gałąź p ≡ 1 (mod 4) nie ma powrotu po żadnej dodatniej liczbie kroków;
gałąź p ≡ 3 (mod 4) ma dokładny okres 4 po podzieleniu przez √p.
Nie jest to twierdzenie o dowolnej krzywej eliptycznej ani o klasycznej RH.
-/

namespace LekcjaModulo.FrobeniusKlasyfikacja

open Complex

/-- Faktoryzacja obejmuje oba pierwiastki, nie tylko wybranego świadka Gaussa. -/
theorem gaussian_roots_exhaustive (a b trace : ℤ) (p : ℕ)
    (htrace : trace = 2 * a) (hnorm : a ^ 2 + b ^ 2 = p)
    {α : ℂ} (hroot : α ^ 2 - trace * α + p = 0) :
    α = (a : ℂ) + b * I ∨ α = (a : ℂ) - b * I := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = p := by exact_mod_cast hnorm
  have htC : (trace : ℂ) = 2 * a := by exact_mod_cast htrace
  rw [htC, ← habC] at hroot
  have hfactor : (α - ((a : ℂ) + b * I)) * (α - ((a : ℂ) - b * I)) = 0 := by
    linear_combination hroot - (b : ℂ) ^ 2 * I_sq
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp

variable {p : ℕ} [hp : Fact p.Prime]

/-- Dla p ≡ 1 (mod 4) żaden z obu znormalizowanych pierwiastków nie wraca do 1. -/
theorem curve_normalized_no_return_of_one_mod_four (h1 : p % 4 = 1) {α : ℂ}
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) (n : ℕ) (hn : 0 < n) :
    (α / (Real.sqrt p : ℂ)) ^ n ≠ 1 := by
  have h2 : p ≠ 2 := by omega
  obtain ⟨a, b, ha, hab⟩ := RHObwarzanek.ap_eq_two_mul_of_one_mod_four h1
  have gauss (c : ℤ) (hc : a ^ 2 + c ^ 2 = p) :
      (((a : ℂ) + c * I) / (Real.sqrt p : ℂ)) ^ n ≠ 1 := by
    have hnorm : (⟨a, c⟩ : GaussianInt).norm = (p : ℤ) := by
      simpa [Zsqrtd.norm, pow_two] using hc
    simpa only [GaussianInt.toComplex_def'] using
      FrobeniusNormaPierwsza.normalized_no_return ⟨a, c⟩ p hp.out h2 hnorm n hn
  rcases gaussian_roots_exhaustive a b (RHObwarzanek.ap p) p ha hab hroot with h | h
  · rw [h]
    exact gauss b hab
  · rw [h]
    simpa only [Int.cast_neg, neg_mul, sub_eq_add_neg] using
      gauss (-b) (by simpa using hab)

/-- Dla p ≡ 3 (mod 4) każdy z obu znormalizowanych pierwiastków ma dokładny rząd 4. -/
theorem curve_normalized_primitive_four (h3 : p % 4 = 3) {α : ℂ}
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    IsPrimitiveRoot (α / (Real.sqrt p : ℂ)) 4 := by
  have hroot' : α ^ 2 + (p : ℂ) = 0 := by
    simpa [RHObwarzanek.ap_eq_zero_of_three_mod_four p h3] using hroot
  have hs : (Real.sqrt p : ℂ) ^ 2 = p := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)))
  have hfactor : (α - I * (Real.sqrt p : ℂ)) *
      (α - (-I) * (Real.sqrt p : ℂ)) = 0 := by
    calc
      _ = α ^ 2 + (Real.sqrt p : ℂ) ^ 2 := by
        linear_combination -(Real.sqrt p : ℂ) ^ 2 * I_sq
      _ = 0 := by rw [hs]; exact hroot'
  rcases mul_eq_zero.mp hfactor with h | h
  · rw [sub_eq_zero.mp h, mul_div_cancel_right₀ _ hs0]
    exact Complex.isPrimitiveRoot_I
  · rw [sub_eq_zero.mp h, mul_div_cancel_right₀ _ hs0]
    exact Complex.isPrimitiveRoot_neg_I

/-- Dokładne czasy powrotu: wszystkie i tylko wielokrotności 4, także n = 0. -/
theorem curve_normalized_return_iff_of_three_mod_four (h3 : p % 4 = 3) {α : ℂ}
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) (n : ℕ) :
    (α / (Real.sqrt p : ℂ)) ^ n = 1 ↔ 4 ∣ n :=
  (curve_normalized_primitive_four h3 hroot).pow_eq_one_iff_dvd n

/-- Pełna klasyfikacja dodatnich czasów powrotu dla każdej nieparzystej pierwszej p. -/
theorem curve_normalized_return_iff (h2 : p ≠ 2) {α : ℂ}
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) (n : ℕ) (hn : 0 < n) :
    (α / (Real.sqrt p : ℂ)) ^ n = 1 ↔ p % 4 = 3 ∧ 4 ∣ n := by
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.mpr h2
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h1 | h3
  · constructor
    · intro h
      exact (curve_normalized_no_return_of_one_mod_four h1 hroot n hn h).elim
    · rintro ⟨h3, -⟩
      omega
  · simpa [h3] using curve_normalized_return_iff_of_three_mod_four h3 hroot n

/-- Istnienie jakiegokolwiek dodatniego powrotu jest równoważne klasie 3 modulo 4. -/
theorem curve_normalized_has_return_iff (h2 : p ≠ 2) {α : ℂ}
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    (∃ n : ℕ, 0 < n ∧ (α / (Real.sqrt p : ℂ)) ^ n = 1) ↔ p % 4 = 3 := by
  constructor
  · rintro ⟨n, hn, hreturn⟩
    exact ((curve_normalized_return_iff h2 hroot n hn).mp hreturn).1
  · intro h3
    exact ⟨4, by decide, (curve_normalized_return_iff_of_three_mod_four h3 hroot 4).mpr
      (dvd_refl 4)⟩

#print axioms gaussian_roots_exhaustive
#print axioms curve_normalized_no_return_of_one_mod_four
#print axioms curve_normalized_primitive_four
#print axioms curve_normalized_return_iff_of_three_mod_four
#print axioms curve_normalized_return_iff
#print axioms curve_normalized_has_return_iff

end LekcjaModulo.FrobeniusKlasyfikacja
