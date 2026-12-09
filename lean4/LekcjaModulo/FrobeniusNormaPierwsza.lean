import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Niepowrót liczby Gaussa o nieparzystej normie pierwszej

Jeżeli `z ∈ ℤ[i]` ma normę `p`, gdzie `p` jest nieparzystą liczbą pierwszą,
żadna dodatnia potęga `z` nie jest rzeczywista. W konsekwencji liczba zespolona
`z / √p` nie wraca do jedynki po żadnej dodatniej całkowitej liczbie potęgowań.

Dowód używa homomorfizmu `ℤ[i] → ZMod p`, `i ↦ re(z) / im(z)`. Współrzędne
są niezerowe modulo `p`, ponieważ w przeciwnym razie `p²` dzieliłoby `p`.
Homomorfizm wysyła `z` na `2 * re(z) ≠ 0`, a jego sprzężenie na zero.
Równość dodatnich potęg liczby i jej sprzężenia prowadzi więc do sprzeczności.

To twierdzenie arytmetyczne o liczbach Gaussa. Nie zakłada ani nie dowodzi
ogólnej teorii krzywych eliptycznych; nie dotyczy okresu automorfizmu Frobeniusa
na ustalonym ciele skończonym. Wyłączenie `p = 2` jest konieczne: `(1+i)^4 = -4`.
Nie deklarujemy nowości matematycznej argumentu.
-/

namespace LekcjaModulo.FrobeniusNormaPierwsza

/-- Norma pierwsza wymusza niezerowe redukcje obu współrzędnych modulo tę pierwszą. -/
lemma coordinates_mod_prime_ne_zero (z : GaussianInt) (p : ℕ) (hp : p.Prime)
    (hnorm : z.norm = (p : ℤ)) :
    (z.re : ZMod p) ≠ 0 ∧ (z.im : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hnormZ : z.re ^ 2 + z.im ^ 2 = (p : ℤ) := by
    simpa [Zsqrtd.norm, pow_two] using hnorm
  have hmod : (z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2 = 0 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hnormZ
    simpa using h
  have hnotboth : ¬ ((z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0) := by
    rintro ⟨ha, hb⟩
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp ha
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hb
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hfactor : (p : ℤ) * ((p : ℤ) * (a ^ 2 + b ^ 2)) = (p : ℤ) * 1 := by
      rw [ha, hb] at hnormZ
      nlinarith [hnormZ]
    have hone : (p : ℤ) * (a ^ 2 + b ^ 2) = 1 := mul_left_cancel₀ hp0 hfactor
    have hdvd : (p : ℤ) ∣ 1 := ⟨a ^ 2 + b ^ 2, hone.symm⟩
    have hdvdN : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one hdvdN
  constructor
  · intro ha
    have hb : (z.im : ZMod p) = 0 := by simpa [ha] using hmod
    exact hnotboth ⟨ha, hb⟩
  · intro hb
    have ha : (z.re : ZMod p) = 0 := by simpa [hb] using hmod
    exact hnotboth ⟨ha, hb⟩

/-- Dodatnie potęgi liczby Gaussa o nieparzystej normie pierwszej nie są rzeczywiste. -/
lemma gaussian_pow_im_ne_zero (z : GaussianInt) (p : ℕ) (hp : p.Prime)
    (hodd : p ≠ 2) (hnorm : z.norm = (p : ℤ)) (n : ℕ) (hn : 0 < n) :
    (z ^ n).im ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha, hb⟩ := coordinates_mod_prime_ne_zero z p hp hnorm
  have hnormZ : z.re ^ 2 + z.im ^ 2 = (p : ℤ) := by
    simpa [Zsqrtd.norm, pow_two] using hnorm
  have hmod : (z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2 = 0 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hnormZ
    simpa using h
  have hroot : ((z.re : ZMod p) / (z.im : ZMod p)) * ((z.re : ZMod p) / (z.im : ZMod p)) = ((-1 : ℤ) : ZMod p) := by
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hb hb)]
    push_cast
    linear_combination hmod
  let f : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨(z.re : ZMod p) / (z.im : ZMod p), hroot⟩
  have hfz : f z = 2 * (z.re : ZMod p) := by
    simp only [f, Zsqrtd.lift_apply_apply]
    field_simp
    ring
  have hfs : f (star z) = 0 := by
    simp only [f, Zsqrtd.lift_apply_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg]
    field_simp
    ring
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  intro him
  have hstar : star z ^ n = z ^ n := by
    rw [← star_pow]
    ext
    · rw [Zsqrtd.re_star]
    · rw [Zsqrtd.im_star, him, neg_zero]
  have h := congrArg f hstar
  rw [map_pow, map_pow, hfz, hfs, zero_pow hn.ne'] at h
  exact (pow_ne_zero n (mul_ne_zero htwo ha)) h.symm

/-- Ten sam wynik po kanonicznym osadzeniu `ℤ[i]` w `ℂ`. -/
lemma complex_pow_im_ne_zero (z : GaussianInt) (p : ℕ) (hp : p.Prime)
    (hodd : p ≠ 2) (hnorm : z.norm = (p : ℤ)) (n : ℕ) (hn : 0 < n) :
    ((GaussianInt.toComplex z) ^ n).im ≠ 0 := by
  intro h
  have hcast : (((z ^ n).im : ℤ) : ℝ) = 0 := by
    rw [GaussianInt.intCast_im, map_pow]
    exact h
  exact gaussian_pow_im_ne_zero z p hp hodd hnorm n hn (by exact_mod_cast hcast)

/-- Znormalizowana liczba o nieparzystej normie pierwszej nie jest pierwiastkiem jedności. -/
theorem normalized_no_return (z : GaussianInt) (p : ℕ) (hp : p.Prime)
    (hodd : p ≠ 2) (hnorm : z.norm = (p : ℤ)) (n : ℕ) (hn : 0 < n) :
    (GaussianInt.toComplex z / (Real.sqrt (p : ℝ) : ℂ)) ^ n ≠ 1 := by
  intro h
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)))
  rw [div_pow] at h
  have hz : (GaussianInt.toComplex z) ^ n = (Real.sqrt (p : ℝ) : ℂ) ^ n :=
    (div_eq_one_iff_eq (pow_ne_zero _ hs)).mp h
  apply complex_pow_im_ne_zero z p hp hodd hnorm n hn
  rw [hz, ← Complex.ofReal_pow, Complex.ofReal_im]

#print axioms LekcjaModulo.FrobeniusNormaPierwsza.coordinates_mod_prime_ne_zero
#print axioms LekcjaModulo.FrobeniusNormaPierwsza.gaussian_pow_im_ne_zero
#print axioms LekcjaModulo.FrobeniusNormaPierwsza.complex_pow_im_ne_zero
#print axioms LekcjaModulo.FrobeniusNormaPierwsza.normalized_no_return


end LekcjaModulo.FrobeniusNormaPierwsza
