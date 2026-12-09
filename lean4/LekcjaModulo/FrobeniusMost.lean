import LekcjaModulo.Naprawy
import LekcjaModulo.RHObwarzanek

/-!
# Niepowrót znormalizowanego pierwiastka Frobeniusa dla p = 5

Most między istniejącymi wynikami: `Naprawy.I_04_15_naprawa` oraz
`RHObwarzanek.piatka_frobenius`. Nie jest to deklaracja nowości matematycznej.

Wynik dotyczy zespolonej liczby `(-1 + 2i) / √5`. Nie dotyczy automorfizmu
Frobeniusa na ustalonym ciele skończonym ani wszystkich liczb pierwszych.
Dla gałęzi p ≡ 3 (mod 4) tej rodziny krzywych znormalizowane pierwiastki ±i
mają skończony okres.
-/

open Complex

namespace LekcjaModulo.FrobeniusMost

/-- Każda dodatnia potęga `2 + i` ma niezerową część urojoną; przeniesienie
istniejącego wyniku z liczb całkowitych Gaussa do liczb zespolonych. -/
lemma gaussian_two_add_I_im_ne_zero (n : ℕ) (hn : 0 < n) :
    (((2 : ℂ) + I) ^ n).im ≠ 0 := by
  intro h
  have hmap : GaussianInt.toComplex ((⟨2, 1⟩ : GaussianInt) ^ n) =
      ((2 : ℂ) + I) ^ n := by
    rw [map_pow]
    norm_num [GaussianInt.toComplex_def']
  have hcast : ((((⟨2, 1⟩ : GaussianInt) ^ n).im : ℤ) : ℝ) = 0 := by
    rw [GaussianInt.intCast_im]
    rw [hmap]
    exact h
  exact LekcjaModulo.Naprawy.I_04_15_naprawa n hn (by exact_mod_cast hcast)

/-- Znormalizowany pierwiastek Frobeniusa dla p = 5 nie wraca do jedynki
po żadnej dodatniej całkowitej liczbie potęgowań. -/
theorem frobenius_five_no_return (n : ℕ) (hn : 0 < n) :
    (((-1 : ℂ) + 2 * I) / (Real.sqrt 5 : ℂ)) ^ n ≠ 1 := by
  intro h
  have hs : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)))
  rw [div_pow] at h
  have hz : ((-1 : ℂ) + 2 * I) ^ n = (Real.sqrt 5 : ℂ) ^ n :=
    (div_eq_one_iff_eq (pow_ne_zero _ hs)).mp h
  have hp : ((-1 : ℂ) + 2 * I) ^ (4 * n) = (Real.sqrt 5 : ℂ) ^ (4 * n) := by
    have h4 := congrArg (fun z : ℂ => z ^ 4) hz
    simpa only [← pow_mul, Nat.mul_comm n 4] using h4
  have hi : (I : ℂ) ^ (4 * n) = 1 := by
    rw [pow_mul]
    norm_num
  rw [RHObwarzanek.piatka_frobenius, mul_pow, hi, one_mul] at hp
  apply gaussian_two_add_I_im_ne_zero (4 * n) (by omega)
  rw [hp, ← Complex.ofReal_pow, Complex.ofReal_im]

#print axioms LekcjaModulo.FrobeniusMost.gaussian_two_add_I_im_ne_zero
#print axioms LekcjaModulo.FrobeniusMost.frobenius_five_no_return

end LekcjaModulo.FrobeniusMost
