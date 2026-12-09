import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Hipoteza Riemanna dla naszego obwarzanka (krzywa y² = x³ − x nad 𝔽_p)

Rozdz. 4 i 9 szkicu „Lekcja modulo”: kwadratowy obwarzanek, liczby Gaussa, 5 = (2 + i)(2 − i).
Krzywa E: y² = x³ − x nad zegarem o p stanach (ZMod p, p pierwsza nieparzysta).
#E(𝔽_p) = (liczba par (x, y) z y² = x³ − x) + 1 (punkt w nieskończoności), a_p = p + 1 − #E.

* A1 `ap_eq_zero_of_three_mod_four`: p ≡ 3 (mod 4) ⇒ a_p = 0, #E = p + 1.
* A2 `ap_eq_two_mul_of_one_mod_four`: p ≡ 1 (mod 4) ⇒ ∃ a b ∈ ℤ, a_p = 2a, a² + b² = p;
  stąd `hasse_bound`: a_p² ≤ 4p (hipoteza Riemanna dla tej krzywej), dla KAŻDEJ p.
  Droga: suma Jacobiego J(χ, χ²) z charakterem χ rzędu 4 (ćwierćobrót!) ma |J|² = p.
* Normalizacja znaku a (a + b ≡ 1 mod 4, b parzyste) — sprawdzona w jądrze do N.
* A3 `frobenius_roots`: α = a ± b·i spełnia α² − a_p α + p = 0 i |α|² = p.
* B1 `norm_one_sub_inv_eq_one_iff`: |1 − 1/ρ| = 1 ⇔ Re ρ = ½.

Bez sorry/admit/axiom/native_decide/Float.
-/

namespace RHObwarzanek

open Finset

section Krzywa

variable (p : ℕ) [hp : Fact p.Prime]

/-- Punkty afiniczne krzywej y² = x³ − x nad ZMod p. -/
def punktyAfiniczne : Finset (ZMod p × ZMod p) :=
  univ.filter (fun q => q.2 ^ 2 = q.1 ^ 3 - q.1)

/-- #E(𝔽_p): punkty afiniczne plus punkt w nieskończoności. -/
def liczbaPunktow : ℕ := (punktyAfiniczne p).card + 1

/-- Ślad Frobeniusa a_p = p + 1 − #E(𝔽_p). -/
def ap : ℤ := (p : ℤ) + 1 - liczbaPunktow p

lemma ringChar_ne_two (h2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact h2

/-- Liczba punktów przez znak kwadratowy: #afiniczne = p + Σ_x χ(x³ − x). -/
theorem card_affine (h2 : p ≠ 2) :
    ((punktyAfiniczne p).card : ℤ) = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  have hF := ringChar_ne_two p h2
  have h1 : (punktyAfiniczne p).card =
      ∑ x : ZMod p, (univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card := by
    rw [punktyAfiniczne, card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  rw [h1]
  push_cast
  have h3 : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) =
      quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF (x ^ 3 - x)]
    congr 2
    ext y; simp
  simp_rw [h3, sum_add_distrib]
  simp [ZMod.card, add_comm]

theorem ap_eq_neg_sum (h2 : p ≠ 2) :
    ap p = -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  have := card_affine p h2
  unfold ap liczbaPunktow
  push_cast
  linarith

/-- **A1.** p ≡ 3 (mod 4) ⇒ a_p = 0: znak kwadratowy znosi się parami x ↔ −x. -/
theorem ap_eq_zero_of_three_mod_four (h3 : p % 4 = 3) : ap p = 0 := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at h3
  rw [ap_eq_neg_sum p h2, neg_eq_zero]
  apply quadraticChar_sum_comp_eq_zero_of_odd
  · rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  · intro x; ring

/-- **A1** w postaci liczby punktów: #E(𝔽_p) = p + 1. -/
theorem liczbaPunktow_of_three_mod_four (h3 : p % 4 = 3) : liczbaPunktow p = p + 1 := by
  have := ap_eq_zero_of_three_mod_four p h3
  unfold ap at this
  omega

end Krzywa

section Jacobi

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

open Complex MulChar

lemma dvd_of_pow_eq_one_four {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) {k : ℕ}
    (h : χ ^ k = 1) : 4 ∣ k :=
  hχ ▸ orderOf_dvd_of_pow_eq_one h

lemma pow_four_eq_one {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) : χ ^ 4 = 1 :=
  hχ ▸ pow_orderOf_eq_one χ

/-- Wartości charakteru rzędu 4 poza zerem to ćwierćobroty: (χ a)⁴ = 1. -/
lemma apply_pow_four {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) {a : ZMod p} (ha : a ≠ 0) :
    χ a ^ 4 = 1 := by
  rw [← pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0), pow_four_eq_one hχ]
  exact one_apply (Ne.isUnit ha)

/-- Kwadrat charakteru rzędu 4 to znak kwadratowy (rachunek: kwadraty dają 1, a gdyby
jakaś niereszta dawała 1, charakter χ² byłby trywialny). -/
lemma sq_char_eq_quadratic (h2 : p ≠ 2) {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    (a : ZMod p) : (χ ^ 2) a = (quadraticChar (ZMod p) a : ℂ) := by
  have hF := ringChar_ne_two p h2
  have hne : χ ^ 2 ≠ 1 := by
    intro h
    have := dvd_of_pow_eq_one_four hχ h
    norm_num at this
  have hsq : ∀ b : ZMod p, b ≠ 0 → (χ ^ 2) (b * b) = 1 := by
    intro b hb
    rw [pow_apply' χ two_ne_zero, map_mul, ← pow_two, ← pow_mul]
    exact apply_pow_four hχ hb
  have hval : ∀ c : ZMod p, c ≠ 0 → (χ ^ 2) c = 1 ∨ (χ ^ 2) c = -1 := by
    intro c hc
    have h4 : ((χ ^ 2) c) ^ 2 = 1 := by
      rw [pow_apply' χ two_ne_zero, ← pow_mul]; exact apply_pow_four hχ hc
    have : ((χ ^ 2) c - 1) * ((χ ^ 2) c + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  by_cases h0 : a = 0
  · subst h0; simp
  by_cases hs : IsSquare a
  · rw [(quadraticChar_one_iff_isSquare h0).mpr hs]
    obtain ⟨b, rfl⟩ := hs
    have hb : b ≠ 0 := by rintro rfl; simp at h0
    simp [hsq b hb]
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    rcases hval a h0 with h | h
    · exfalso
      apply hne
      rw [MulChar.eq_one_iff]
      intro u
      have hu : (u : ZMod p) ≠ 0 := u.ne_zero
      by_cases hus : IsSquare (u : ZMod p)
      · obtain ⟨b, hb⟩ := hus
        have hb0 : b ≠ 0 := by rintro rfl; simp [hu] at hb
        rw [hb]; exact hsq b hb0
      · have hprod : IsSquare ((u : ZMod p) * a) := by
          rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hu h0), map_mul,
            quadraticChar_neg_one_iff_not_isSquare.mpr hus,
            quadraticChar_neg_one_iff_not_isSquare.mpr hs]
          norm_num
        obtain ⟨b, hb⟩ := hprod
        have hb0 : b ≠ 0 := by
          rintro rfl; simp [hu, h0] at hb
        have := hsq b hb0
        rw [← hb, map_mul, h, mul_one] at this
        exact this
    · rw [h]; simp

/-- Suma po kwadratach: Σ_x g(x²) = Σ_t (1 + χ(t)) g(t). -/
lemma sum_comp_sq (h2 : p ≠ 2) (g : ZMod p → ℂ) :
    ∑ x : ZMod p, g (x ^ 2) = ∑ t : ZMod p, ((quadraticChar (ZMod p) t : ℂ) + 1) * g t := by
  have hF := ringChar_ne_two p h2
  rw [← Finset.sum_fiberwise univ (fun x : ZMod p => x ^ 2) (fun x => g (x ^ 2))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts hF t
  rw [Set.toFinset_ofPred] at h
  have h' := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h'
  exact h'

/-- Suma znaków po krzywej = J(χ, χ²) + J(χ⁻¹, χ²), gdy p ≡ 1 (mod 4). -/
theorem sum_eq_jacobi (h1 : p % 4 = 1) {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) : ℤ) : ℂ) =
      jacobiSum χ (χ ^ 2) + jacobiSum χ⁻¹ (χ ^ 2) := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at h1
  have hq := sq_char_eq_quadratic h2 hχ
  have h4 := pow_four_eq_one hχ
  have hm1 : (χ ^ 2) (-1) = 1 := by
    rw [hq, quadraticChar_neg_one (ringChar_ne_two p h2), ZMod.card,
      ZMod.χ₄_nat_one_mod_four h1]
    simp
  push_cast
  have hterm : ∀ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) : ℂ) =
      χ (x ^ 2) * (χ ^ 2) (x ^ 2 - 1) := by
    intro x
    rw [← hq, show x ^ 3 - x = x * (x ^ 2 - 1) by ring, map_mul, pow_apply' χ two_ne_zero,
      map_pow]
  simp_rw [hterm]
  rw [sum_comp_sq h2 (fun t => χ t * (χ ^ 2) (t - 1))]
  simp_rw [← hq]
  unfold jacobiSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h3 : χ ^ 2 * χ = χ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, mul_assoc, ← pow_two, ← pow_add]
    exact h4
  have hinv : (χ ^ 2) t * χ t = χ⁻¹ t := by
    rw [← MulChar.mul_apply, h3]
  have hneg : (χ ^ 2) (t - 1) = (χ ^ 2) (1 - t) := by
    rw [show t - 1 = (-1) * (1 - t) by ring, map_mul, hm1, one_mul]
  rw [hneg]
  linear_combination (χ ^ 2) (1 - t) * hinv

lemma jacobi_inv_eq_conj (χ ψ : MulChar (ZMod p) ℂ) :
    jacobiSum χ⁻¹ ψ⁻¹ = starRingEnd ℂ (jacobiSum χ ψ) := by
  unfold jacobiSum
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_apply', star_apply']

/-- Liczba Gaussa m + n·i (punkt kratki z rozdz. 4). -/
def IsGauss (z : ℂ) : Prop := ∃ m n : ℤ, z = m + n * I

lemma isGauss_add {z w : ℂ} (hz : IsGauss z) (hw : IsGauss w) : IsGauss (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

lemma isGauss_zero : IsGauss 0 := ⟨0, 0, by simp⟩

lemma isGauss_mul_int {z : ℂ} (hz : IsGauss z) (k : ℤ) : IsGauss (z * k) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨a * k, b * k, by push_cast; ring⟩

/-- z⁴ = 1 ⇒ z ∈ {1, i, −1, −i}: cztery ćwierćobroty leżą na kratce. -/
lemma isGauss_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : IsGauss z := by
  have hI : I ^ 2 = -1 := I_sq
  have : (z - 1) * (z + 1) * (z - I) * (z + I) = 0 := by
    linear_combination hz + (1 - z ^ 2) * hI
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨1, 0, by push_cast; linear_combination h⟩
      · exact ⟨-1, 0, by push_cast; linear_combination h⟩
    · exact ⟨0, 1, by push_cast; linear_combination h⟩
  · exact ⟨0, -1, by push_cast; linear_combination h⟩

lemma jacobi_isGauss (h2 : p ≠ 2) {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    IsGauss (jacobiSum χ (χ ^ 2)) := by
  unfold jacobiSum
  refine Finset.sum_induction _ IsGauss (fun _ _ => isGauss_add) isGauss_zero ?_
  intro x _
  rw [sq_char_eq_quadratic h2 hχ]
  apply isGauss_mul_int
  by_cases hx : x = 0
  · subst hx; simpa using isGauss_zero
  · exact isGauss_of_pow_four (apply_pow_four hχ hx)

/-- **A2 (ogólnie).** p ≡ 1 (mod 4) ⇒ a_p = 2a dla pewnych a, b ∈ ℤ z a² + b² = p.
Liczbę a + b·i daje suma Jacobiego J(χ, χ²): punkt kratki Gaussa o module √p. -/
theorem ap_eq_two_mul_of_one_mod_four (h1 : p % 4 = 1) :
    ∃ a b : ℤ, ap p = 2 * a ∧ a ^ 2 + b ^ 2 = p := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at h1
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := 4)
    (by rw [ZMod.card]; omega) Complex.isPrimitiveRoot_I
  have h4 := pow_four_eq_one hχ
  have hψinv : (χ ^ 2)⁻¹ = χ ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]; exact h4
  have hS := sum_eq_jacobi h1 hχ
  have hconj : jacobiSum χ⁻¹ (χ ^ 2) = starRingEnd ℂ (jacobiSum χ (χ ^ 2)) := by
    rw [← jacobi_inv_eq_conj, hψinv]
  have hnorm : jacobiSum χ (χ ^ 2) * starRingEnd ℂ (jacobiSum χ (χ ^ 2)) = p := by
    rw [← jacobi_inv_eq_conj]
    have := jacobiSum_mul_jacobiSum_inv (F := ZMod p) (F' := ℂ)
      (χ := χ) (φ := χ ^ 2) ?_ ?_ ?_ ?_
    · rw [this, ZMod.card]
    · rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact (hp.out.ne_zero).symm
    · intro h; have := dvd_of_pow_eq_one_four hχ (k := 1) (by rw [pow_one]; exact h)
      norm_num at this
    · intro h; have := dvd_of_pow_eq_one_four hχ h; norm_num at this
    · intro h
      have := dvd_of_pow_eq_one_four hχ (k := 3) (by rw [pow_succ']; exact h)
      norm_num at this
  obtain ⟨m, n, hJ⟩ := jacobi_isGauss h2 hχ
  refine ⟨-m, n, ?_, ?_⟩
  · have hsum : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) : ℤ) : ℂ) = ((2 * m : ℤ) : ℂ) := by
      rw [hS, hconj, hJ]
      apply Complex.ext <;> simp <;> ring
    have hsum' := Int.cast_injective hsum
    rw [ap_eq_neg_sum p h2, hsum']
    ring
  · rw [hJ] at hnorm
    have : ((m ^ 2 + n ^ 2 : ℤ) : ℂ) = ((p : ℤ) : ℂ) := by
      push_cast
      rw [← hnorm]
      apply Complex.ext <;> simp [pow_two] <;> ring
    have := Int.cast_injective this
    rw [← this]
    ring

/-- **Hipoteza Riemanna dla krzywej y² = x³ − x (granica Hassego):** a_p² ≤ 4p
dla każdej pierwszej nieparzystej p. -/
theorem hasse_bound (h2 : p ≠ 2) : ap p ^ 2 ≤ 4 * p := by
  have hodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr h2
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h1 | h3
  · obtain ⟨a, b, ha, hab⟩ := ap_eq_two_mul_of_one_mod_four h1
    rw [ha, ← hab]
    nlinarith [sq_nonneg b]
  · rw [ap_eq_zero_of_three_mod_four p h3]
    positivity

end Jacobi

section Frobenius

open Complex

/-- **A3 (lemat).** Jeśli a_p = 2a i a² + b² = q, to α = a + b·i i jego sprzężenie są
pierwiastkami T² − a_p·T + q, a |α|² = q, |α| = √q: dwa obroty Frobeniusa, punkt kratki Gaussa
na okręgu o promieniu √q. -/
theorem frobenius_roots (a b apv : ℤ) (q : ℕ) (h : apv = 2 * a) (hab : a ^ 2 + b ^ 2 = q) :
    ((a : ℂ) + b * I) ^ 2 - apv * ((a : ℂ) + b * I) + q = 0 ∧
    ((a : ℂ) - b * I) ^ 2 - apv * ((a : ℂ) - b * I) + q = 0 ∧
    ((a : ℂ) + b * I) * ((a : ℂ) - b * I) = q ∧
    normSq ((a : ℂ) + b * I) = q ∧ ‖(a : ℂ) + b * I‖ = Real.sqrt q := by
  have hI : I ^ 2 = -1 := I_sq
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = q := by exact_mod_cast hab
  have hapC : (apv : ℂ) = 2 * a := by exact_mod_cast h
  have hns : normSq ((a : ℂ) + b * I) = q := by
    rw [normSq_apply]
    simp
    have : ((a : ℝ)) ^ 2 + (b : ℝ) ^ 2 = q := by exact_mod_cast hab
    nlinarith [this]
  refine ⟨?_, ?_, ?_, hns, ?_⟩
  · rw [hapC, ← habC]; linear_combination (b : ℂ) ^ 2 * hI
  · rw [hapC, ← habC]; linear_combination (b : ℂ) ^ 2 * hI
  · rw [← habC]; linear_combination -(b : ℂ) ^ 2 * hI
  · rw [← hns, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A3 dla krzywej.** p ≡ 1 (mod 4): pierwiastki T² − a_p T + p to liczby Gaussa
α = a + b·i o module √p. -/
theorem curve_frobenius_roots (h1 : p % 4 = 1) :
    ∃ a b : ℤ, ((a : ℂ) + b * I) ^ 2 - ap p * ((a : ℂ) + b * I) + p = 0 ∧
      normSq ((a : ℂ) + b * I) = p ∧ ‖(a : ℂ) + b * I‖ = Real.sqrt p := by
  obtain ⟨a, b, ha, hab⟩ := ap_eq_two_mul_of_one_mod_four h1
  obtain ⟨r1, -, -, r4, r5⟩ := frobenius_roots a b (ap p) p ha hab
  exact ⟨a, b, r1, r4, r5⟩

/-- p ≡ 3 (mod 4): T² + p, pierwiastki ±i·√p (czysty ćwierćobrót o module √p). -/
theorem curve_frobenius_roots_three (h3 : p % 4 = 3) :
    ((I * Real.sqrt p) ^ 2 - ap p * (I * Real.sqrt p) + p = 0) ∧ ‖I * (Real.sqrt p : ℂ)‖ = Real.sqrt p := by
  rw [ap_eq_zero_of_three_mod_four p h3]
  constructor
  · have hs : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; simp
    rw [mul_pow, hs, I_sq]; push_cast; ring
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Piątka z rozdz. 4: −1 + 2i = i·(2 + i), czyli α dla p = 5 to 2 + i z dokładnością
do ćwierćobrotu. -/
theorem piatka_frobenius : (-1 : ℂ) + 2 * I = I * (2 + I) := by
  have hI : I ^ 2 = -1 := I_sq
  linear_combination -hI

end Frobenius

section Obiegi

open Complex

/-- **B1.** Dla ρ ≠ 0: |1 − 1/ρ| = 1 ⇔ Re ρ = ½. Zero na prostej krytycznej to liczba
z = 1 − 1/ρ na okręgu jednostkowym: czysty obrót, bez rozciągania. -/
theorem norm_one_sub_inv_eq_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) : ‖1 - 1 / ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have h : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
  have hn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ
  rw [h, norm_div, div_eq_one_iff_eq hn,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero]
  constructor <;> intro h <;> nlinarith [h]

/-- Re ρ > ½ ⇔ |1 − 1/ρ| < 1: poza prostą obrót zamienia się w spiralę do środka
(albo, dla Re ρ < ½, na zewnątrz). -/
theorem norm_one_sub_inv_lt_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) : ‖1 - 1 / ρ‖ < 1 ↔ 1 / 2 < ρ.re := by
  have h : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [h, norm_div, div_lt_one hn,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero]
  constructor <;> intro h <;> nlinarith [h]

/-- Czysty obrót: |z| = 1 ⇒ |zⁿ| = 1 i Re(1 − zⁿ) ≥ 0 dla każdego n. To jest powód,
dla którego przy hipotezie Riemanna każdy wyraz kryterium Li ma nieujemną część rzeczywistą. -/
theorem pure_rotation {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n‖ = 1 ∧ 0 ≤ (1 - z ^ n).re := by
  have h1 : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  refine ⟨h1, ?_⟩
  have := Complex.re_le_norm (z ^ n)
  rw [h1] at this
  simp only [sub_re, one_re]
  linarith

/-- Zero na prostej krytycznej daje wyraz Li o nieujemnej części rzeczywistej. -/
theorem li_term_nonneg {ρ : ℂ} (hρ : ρ ≠ 0) (hre : ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ (1 - (1 - 1 / ρ) ^ n).re :=
  (pure_rotation ((norm_one_sub_inv_eq_one_iff hρ).mpr hre) n).2

end Obiegi

section Rachunek

/-! ### Liczenie punktów na liczbach naturalnych (dla jądra Lean)

`ileY p c` = liczba y z y² ≡ c (mod p), przez kryterium Eulera; `licz p n` = Σ_{k<n} ileY p (k³ − k).
Twierdzenie `liczbaPunktow_eq_licz` wiąże to z prawdziwą liczbą punktów nad ZMod p. -/

/-- c^e mod p w dwóch piętrach (wykładnik rozbity na 64·(e/64) + e mod 64). -/
def powModE (p c e : ℕ) : ℕ := ((c ^ 64 % p) ^ (e / 64) % p) * (c ^ (e % 64) % p) % p

lemma powModE_cast (p c e : ℕ) : ((powModE p c e : ℕ) : ZMod p) = (c : ZMod p) ^ e := by
  unfold powModE
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

/-- Liczba pierwiastków y² ≡ c (mod p) przez kryterium Eulera (dla p pierwszej nieparzystej). -/
def ileY (p c : ℕ) : ℕ :=
  if c % p = 0 then 1 else if powModE p (c % p) (p / 2) = 1 then 2 else 0

/-- Σ_{k<n} #{y : y² ≡ k³ − k (mod p)}. -/
def licz (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => licz p k + ileY p (k ^ 3 - k)

variable {p : ℕ} [hp : Fact p.Prime]

lemma card_eq_sum_fiber :
    (punktyAfiniczne p).card =
      ∑ x : ZMod p, (univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card := by
  rw [punktyAfiniczne, card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

lemma fiber_card (h2 : p ≠ 2) (k : ℕ) :
    (univ.filter (fun y : ZMod p => y ^ 2 = (k : ZMod p) ^ 3 - k)).card = ileY p (k ^ 3 - k) := by
  have hF := ringChar_ne_two p h2
  have hc : ((k ^ 3 - k : ℕ) : ZMod p) = (k : ZMod p) ^ 3 - k := by
    rw [Nat.cast_sub (Nat.le_self_pow (by norm_num) k)]; push_cast; ring
  have h := quadraticChar_card_sqrts hF ((k : ZMod p) ^ 3 - k)
  rw [Set.toFinset_ofPred] at h
  rw [← hc] at h ⊢
  generalize k ^ 3 - k = c at h ⊢
  have hp1 : 1 < p := hp.out.one_lt
  unfold ileY
  by_cases h0 : c % p = 0
  · rw [if_pos h0]
    have : (c : ZMod p) = 0 := by
      rw [CharP.cast_eq_zero_iff (ZMod p) p]; exact Nat.dvd_of_mod_eq_zero h0
    rw [this, MulChar.map_zero] at h
    rw [this]
    omega
  · rw [if_neg h0]
    have hne : (c : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]; intro hd; exact h0 (Nat.mod_eq_zero_of_dvd hd)
    rw [quadraticChar_eq_pow_of_char_ne_two hF hne, ZMod.card] at h
    have hpow : (c : ZMod p) ^ (p / 2) = ((powModE p (c % p) (p / 2) : ℕ) : ZMod p) := by
      rw [powModE_cast, ZMod.natCast_mod]
    have hlt : powModE p (c % p) (p / 2) < p := Nat.mod_lt _ (by omega)
    by_cases h1 : powModE p (c % p) (p / 2) = 1
    · rw [if_pos h1]
      rw [if_pos (by rw [hpow, h1, Nat.cast_one])] at h
      omega
    · rw [if_neg h1]
      have : ¬ (c : ZMod p) ^ (p / 2) = 1 := by
        rw [hpow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt hp1]
        exact h1
      rw [if_neg this] at h
      omega

lemma sum_zmod_eq_sum_range (F : ZMod p → ℕ) :
    ∑ x : ZMod p, F x = ∑ k ∈ range p, F (k : ZMod p) := by
  symm
  apply Finset.sum_nbij (fun k : ℕ => (k : ZMod p))
  · intro a _; exact mem_univ _
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro x _
    exact ⟨x.val, by simp [ZMod.val_lt], ZMod.natCast_zmod_val x⟩
  · intro a _; rfl

omit hp in
lemma sum_range_eq_licz (n : ℕ) : ∑ k ∈ range n, ileY p (k ^ 3 - k) = licz p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, licz]

/-- Liczba punktów krzywej nad ZMod p = rachunek na liczbach naturalnych. -/
theorem liczbaPunktow_eq_licz (h2 : p ≠ 2) : liczbaPunktow p = licz p p + 1 := by
  unfold liczbaPunktow
  rw [card_eq_sum_fiber, sum_zmod_eq_sum_range, ← sum_range_eq_licz]
  congr 1
  exact sum_congr rfl fun k _ => fiber_card h2 k

theorem ap_eq_licz (h2 : p ≠ 2) : ap p = (p : ℤ) - licz p p := by
  unfold ap; rw [liczbaPunktow_eq_licz h2]; push_cast; ring

end Rachunek

section Sprawdzenie

/-- Szuka b = k, k+1, … (paliwo f) z b² + A² = p; przerywa, gdy b² + A² > p. -/
def szukajB (A p : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, k => if k * k + A * A = p then some k else
      if p < k * k + A * A then none else szukajB A p f (k + 1)

/-- Normalizacja dla p przy danej liczbie punktów afinicznych n:
a_p = p − n = 2a, a² + b² = p, b parzyste, a + b ≡ 1 (mod 4). -/
def sprawdzN (p n : ℕ) : Bool :=
  ((p : ℤ) - n) % 2 == 0 &&
    match szukajB (((p : ℤ) - n) / 2).natAbs p (p + 1) 0 with
    | some b => (b % 2 == 0) && ((((p : ℤ) - n) / 2 + b) % 4 == 1)
    | none => false

def sprawdzP (p : ℕ) : Bool := sprawdzN p (licz p p)

/-- Czy p ma dzielnik d z 2 ≤ d < p wśród d, d+1, … (przerywa, gdy d² > p). -/
def maDzielnik (p d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => if p < d * d then false else
      (decide (2 ≤ d) && decide (d < p) && p % d == 0) || maDzielnik p (d + 1) f

/-- Warunek dla jednej liczby n: n ≢ 1 (mod 4), albo n < 2, albo n złożona,
albo normalizacja zachodzi. -/
def warunek (n : ℕ) : Bool :=
  n % 4 != 1 || decide (n < 2) || maDzielnik n 2 n || sprawdzP n

/-- Warunek dla wszystkich n ∈ [a, a + k). -/
def zakres (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => warunek (a + k) && zakres a k

lemma szukajB_spec {A p : ℕ} : ∀ {f k b : ℕ}, szukajB A p f k = some b → b * b + A * A = p := by
  intro f
  induction f with
  | zero => intro k b h; simp [szukajB] at h
  | succ f ih =>
    intro k b h
    simp only [szukajB] at h
    split_ifs at h with h1 h2
    · cases h; exact h1
    · exact ih h

lemma maDzielnik_spec {p d f : ℕ} (h : maDzielnik p d f = true) : ¬ p.Prime := by
  induction f generalizing d with
  | zero => simp [maDzielnik] at h
  | succ k ih =>
    simp only [maDzielnik] at h
    split_ifs at h with h0
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
    · exact ih h

lemma zakres_spec {a : ℕ} : ∀ {k : ℕ}, zakres a k = true → ∀ n, a ≤ n → n < a + k →
    warunek n = true := by
  intro k
  induction k with
  | zero => intro _ n h1 h2; omega
  | succ k ih =>
    intro h n h1 h2
    simp only [zakres, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show n < (a + k).succ by omega) with h3 | h3
    · exact ih h.2 n h1 h3
    · rw [h3]; exact h.1

lemma zakres_append {a b k m n : ℕ} (h1 : zakres a k = true) (h2 : zakres b m = true)
    (hb : b = a + k) (hn : n = k + m) : zakres a n = true := by
  subst hb hn
  induction m with
  | zero => exact h1
  | succ m ih =>
    simp only [zakres, Bool.and_eq_true] at h2 ⊢
    refine ⟨?_, ih h2.2⟩
    have h3 := h2.1
    rw [Nat.add_assoc] at h3
    exact h3

/-- Z pozytywnego sprawdzenia: a_p = 2a, a² + b² = p, b parzyste, a + b ≡ 1 (mod 4). -/
theorem normalizacja_of_sprawdzP {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h : sprawdzP p = true) :
    ∃ a b : ℤ, ap p = 2 * a ∧ a ^ 2 + b ^ 2 = p ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 := by
  unfold sprawdzP sprawdzN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h3⟩ := h
  split at h3
  · rename_i b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    have hbb := szukajB_spec hb
    refine ⟨((p : ℤ) - licz p p) / 2, b, ?_, ?_, ?_, h3.2⟩
    · rw [ap_eq_licz h2, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)]
    · have := congrArg (Nat.cast : ℕ → ℤ) hbb
      push_cast at this
      have h4 := abs_mul_abs_self (((p : ℤ) - licz p p) / 2)
      linear_combination this - h4
    · exact_mod_cast h3.1
  · simp at h3

/-- Ze sprawdzenia przedziału [0, N): normalizacja dla każdej pierwszej p < N, p ≡ 1 (mod 4). -/
theorem normalizacja_of_zakres {N : ℕ} (hz : zakres 0 N = true) {p : ℕ} [hp : Fact p.Prime]
    (hpN : p < N) (h1 : p % 4 = 1) :
    ∃ a b : ℤ, ap p = 2 * a ∧ a ^ 2 + b ^ 2 = p ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at h1
  have hw := zakres_spec hz p (Nat.zero_le _) (by omega)
  simp only [warunek, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · exact absurd h1 hw
  · exact absurd hp.out.two_le (by omega)
  · exact absurd hp.out (maDzielnik_spec hw)
  · exact normalizacja_of_sprawdzP h2 hw

end Sprawdzenie

section Jadro

/-! ### Sprawdzenie normalizacji w jądrze Lean dla wszystkich p < 5000

Każdy kawałek [50·i, 50·i + 50) liczony osobno przez `decide +kernel` (redukcja w jądrze,
bez `native_decide`); kawałki sklejane lematem `zakres_append`. -/

theorem kawalek_0 : zakres 0 50 = true := by decide +kernel
theorem kawalek_1 : zakres 50 50 = true := by decide +kernel
theorem kawalek_2 : zakres 100 50 = true := by decide +kernel
theorem kawalek_3 : zakres 150 50 = true := by decide +kernel
theorem kawalek_4 : zakres 200 50 = true := by decide +kernel
theorem kawalek_5 : zakres 250 50 = true := by decide +kernel
theorem kawalek_6 : zakres 300 50 = true := by decide +kernel
theorem kawalek_7 : zakres 350 50 = true := by decide +kernel
theorem kawalek_8 : zakres 400 50 = true := by decide +kernel
theorem kawalek_9 : zakres 450 50 = true := by decide +kernel
theorem kawalek_10 : zakres 500 50 = true := by decide +kernel
theorem kawalek_11 : zakres 550 50 = true := by decide +kernel
theorem kawalek_12 : zakres 600 50 = true := by decide +kernel
theorem kawalek_13 : zakres 650 50 = true := by decide +kernel
theorem kawalek_14 : zakres 700 50 = true := by decide +kernel
theorem kawalek_15 : zakres 750 50 = true := by decide +kernel
theorem kawalek_16 : zakres 800 50 = true := by decide +kernel
theorem kawalek_17 : zakres 850 50 = true := by decide +kernel
theorem kawalek_18 : zakres 900 50 = true := by decide +kernel
theorem kawalek_19 : zakres 950 50 = true := by decide +kernel
theorem kawalek_20 : zakres 1000 50 = true := by decide +kernel
theorem kawalek_21 : zakres 1050 50 = true := by decide +kernel
theorem kawalek_22 : zakres 1100 50 = true := by decide +kernel
theorem kawalek_23 : zakres 1150 50 = true := by decide +kernel
theorem kawalek_24 : zakres 1200 50 = true := by decide +kernel
theorem kawalek_25 : zakres 1250 50 = true := by decide +kernel
theorem kawalek_26 : zakres 1300 50 = true := by decide +kernel
theorem kawalek_27 : zakres 1350 50 = true := by decide +kernel
theorem kawalek_28 : zakres 1400 50 = true := by decide +kernel
theorem kawalek_29 : zakres 1450 50 = true := by decide +kernel
theorem kawalek_30 : zakres 1500 50 = true := by decide +kernel
theorem kawalek_31 : zakres 1550 50 = true := by decide +kernel
theorem kawalek_32 : zakres 1600 50 = true := by decide +kernel
theorem kawalek_33 : zakres 1650 50 = true := by decide +kernel
theorem kawalek_34 : zakres 1700 50 = true := by decide +kernel
theorem kawalek_35 : zakres 1750 50 = true := by decide +kernel
theorem kawalek_36 : zakres 1800 50 = true := by decide +kernel
theorem kawalek_37 : zakres 1850 50 = true := by decide +kernel
theorem kawalek_38 : zakres 1900 50 = true := by decide +kernel
theorem kawalek_39 : zakres 1950 50 = true := by decide +kernel
theorem kawalek_40 : zakres 2000 50 = true := by decide +kernel
theorem kawalek_41 : zakres 2050 50 = true := by decide +kernel
theorem kawalek_42 : zakres 2100 50 = true := by decide +kernel
theorem kawalek_43 : zakres 2150 50 = true := by decide +kernel
theorem kawalek_44 : zakres 2200 50 = true := by decide +kernel
theorem kawalek_45 : zakres 2250 50 = true := by decide +kernel
theorem kawalek_46 : zakres 2300 50 = true := by decide +kernel
theorem kawalek_47 : zakres 2350 50 = true := by decide +kernel
theorem kawalek_48 : zakres 2400 50 = true := by decide +kernel
theorem kawalek_49 : zakres 2450 50 = true := by decide +kernel
theorem kawalek_50 : zakres 2500 50 = true := by decide +kernel
theorem kawalek_51 : zakres 2550 50 = true := by decide +kernel
theorem kawalek_52 : zakres 2600 50 = true := by decide +kernel
theorem kawalek_53 : zakres 2650 50 = true := by decide +kernel
theorem kawalek_54 : zakres 2700 50 = true := by decide +kernel
theorem kawalek_55 : zakres 2750 50 = true := by decide +kernel
theorem kawalek_56 : zakres 2800 50 = true := by decide +kernel
theorem kawalek_57 : zakres 2850 50 = true := by decide +kernel
theorem kawalek_58 : zakres 2900 50 = true := by decide +kernel
theorem kawalek_59 : zakres 2950 50 = true := by decide +kernel
theorem kawalek_60 : zakres 3000 50 = true := by decide +kernel
theorem kawalek_61 : zakres 3050 50 = true := by decide +kernel
theorem kawalek_62 : zakres 3100 50 = true := by decide +kernel
theorem kawalek_63 : zakres 3150 50 = true := by decide +kernel
theorem kawalek_64 : zakres 3200 50 = true := by decide +kernel
theorem kawalek_65 : zakres 3250 50 = true := by decide +kernel
theorem kawalek_66 : zakres 3300 50 = true := by decide +kernel
theorem kawalek_67 : zakres 3350 50 = true := by decide +kernel
theorem kawalek_68 : zakres 3400 50 = true := by decide +kernel
theorem kawalek_69 : zakres 3450 50 = true := by decide +kernel
theorem kawalek_70 : zakres 3500 50 = true := by decide +kernel
theorem kawalek_71 : zakres 3550 50 = true := by decide +kernel
theorem kawalek_72 : zakres 3600 50 = true := by decide +kernel
theorem kawalek_73 : zakres 3650 50 = true := by decide +kernel
theorem kawalek_74 : zakres 3700 50 = true := by decide +kernel
theorem kawalek_75 : zakres 3750 50 = true := by decide +kernel
theorem kawalek_76 : zakres 3800 50 = true := by decide +kernel
theorem kawalek_77 : zakres 3850 50 = true := by decide +kernel
theorem kawalek_78 : zakres 3900 50 = true := by decide +kernel
theorem kawalek_79 : zakres 3950 50 = true := by decide +kernel
theorem kawalek_80 : zakres 4000 50 = true := by decide +kernel
theorem kawalek_81 : zakres 4050 50 = true := by decide +kernel
theorem kawalek_82 : zakres 4100 50 = true := by decide +kernel
theorem kawalek_83 : zakres 4150 50 = true := by decide +kernel
theorem kawalek_84 : zakres 4200 50 = true := by decide +kernel
theorem kawalek_85 : zakres 4250 50 = true := by decide +kernel
theorem kawalek_86 : zakres 4300 50 = true := by decide +kernel
theorem kawalek_87 : zakres 4350 50 = true := by decide +kernel
theorem kawalek_88 : zakres 4400 50 = true := by decide +kernel
theorem kawalek_89 : zakres 4450 50 = true := by decide +kernel
theorem kawalek_90 : zakres 4500 50 = true := by decide +kernel
theorem kawalek_91 : zakres 4550 50 = true := by decide +kernel
theorem kawalek_92 : zakres 4600 50 = true := by decide +kernel
theorem kawalek_93 : zakres 4650 50 = true := by decide +kernel
theorem kawalek_94 : zakres 4700 50 = true := by decide +kernel
theorem kawalek_95 : zakres 4750 50 = true := by decide +kernel
theorem kawalek_96 : zakres 4800 50 = true := by decide +kernel
theorem kawalek_97 : zakres 4850 50 = true := by decide +kernel
theorem kawalek_98 : zakres 4900 50 = true := by decide +kernel
theorem kawalek_99 : zakres 4950 50 = true := by decide +kernel

theorem do_1 : zakres 0 50 = true := kawalek_0
theorem do_2 : zakres 0 100 = true := zakres_append do_1 kawalek_1 rfl rfl
theorem do_3 : zakres 0 150 = true := zakres_append do_2 kawalek_2 rfl rfl
theorem do_4 : zakres 0 200 = true := zakres_append do_3 kawalek_3 rfl rfl
theorem do_5 : zakres 0 250 = true := zakres_append do_4 kawalek_4 rfl rfl
theorem do_6 : zakres 0 300 = true := zakres_append do_5 kawalek_5 rfl rfl
theorem do_7 : zakres 0 350 = true := zakres_append do_6 kawalek_6 rfl rfl
theorem do_8 : zakres 0 400 = true := zakres_append do_7 kawalek_7 rfl rfl
theorem do_9 : zakres 0 450 = true := zakres_append do_8 kawalek_8 rfl rfl
theorem do_10 : zakres 0 500 = true := zakres_append do_9 kawalek_9 rfl rfl
theorem do_11 : zakres 0 550 = true := zakres_append do_10 kawalek_10 rfl rfl
theorem do_12 : zakres 0 600 = true := zakres_append do_11 kawalek_11 rfl rfl
theorem do_13 : zakres 0 650 = true := zakres_append do_12 kawalek_12 rfl rfl
theorem do_14 : zakres 0 700 = true := zakres_append do_13 kawalek_13 rfl rfl
theorem do_15 : zakres 0 750 = true := zakres_append do_14 kawalek_14 rfl rfl
theorem do_16 : zakres 0 800 = true := zakres_append do_15 kawalek_15 rfl rfl
theorem do_17 : zakres 0 850 = true := zakres_append do_16 kawalek_16 rfl rfl
theorem do_18 : zakres 0 900 = true := zakres_append do_17 kawalek_17 rfl rfl
theorem do_19 : zakres 0 950 = true := zakres_append do_18 kawalek_18 rfl rfl
theorem do_20 : zakres 0 1000 = true := zakres_append do_19 kawalek_19 rfl rfl
theorem do_21 : zakres 0 1050 = true := zakres_append do_20 kawalek_20 rfl rfl
theorem do_22 : zakres 0 1100 = true := zakres_append do_21 kawalek_21 rfl rfl
theorem do_23 : zakres 0 1150 = true := zakres_append do_22 kawalek_22 rfl rfl
theorem do_24 : zakres 0 1200 = true := zakres_append do_23 kawalek_23 rfl rfl
theorem do_25 : zakres 0 1250 = true := zakres_append do_24 kawalek_24 rfl rfl
theorem do_26 : zakres 0 1300 = true := zakres_append do_25 kawalek_25 rfl rfl
theorem do_27 : zakres 0 1350 = true := zakres_append do_26 kawalek_26 rfl rfl
theorem do_28 : zakres 0 1400 = true := zakres_append do_27 kawalek_27 rfl rfl
theorem do_29 : zakres 0 1450 = true := zakres_append do_28 kawalek_28 rfl rfl
theorem do_30 : zakres 0 1500 = true := zakres_append do_29 kawalek_29 rfl rfl
theorem do_31 : zakres 0 1550 = true := zakres_append do_30 kawalek_30 rfl rfl
theorem do_32 : zakres 0 1600 = true := zakres_append do_31 kawalek_31 rfl rfl
theorem do_33 : zakres 0 1650 = true := zakres_append do_32 kawalek_32 rfl rfl
theorem do_34 : zakres 0 1700 = true := zakres_append do_33 kawalek_33 rfl rfl
theorem do_35 : zakres 0 1750 = true := zakres_append do_34 kawalek_34 rfl rfl
theorem do_36 : zakres 0 1800 = true := zakres_append do_35 kawalek_35 rfl rfl
theorem do_37 : zakres 0 1850 = true := zakres_append do_36 kawalek_36 rfl rfl
theorem do_38 : zakres 0 1900 = true := zakres_append do_37 kawalek_37 rfl rfl
theorem do_39 : zakres 0 1950 = true := zakres_append do_38 kawalek_38 rfl rfl
theorem do_40 : zakres 0 2000 = true := zakres_append do_39 kawalek_39 rfl rfl
theorem do_41 : zakres 0 2050 = true := zakres_append do_40 kawalek_40 rfl rfl
theorem do_42 : zakres 0 2100 = true := zakres_append do_41 kawalek_41 rfl rfl
theorem do_43 : zakres 0 2150 = true := zakres_append do_42 kawalek_42 rfl rfl
theorem do_44 : zakres 0 2200 = true := zakres_append do_43 kawalek_43 rfl rfl
theorem do_45 : zakres 0 2250 = true := zakres_append do_44 kawalek_44 rfl rfl
theorem do_46 : zakres 0 2300 = true := zakres_append do_45 kawalek_45 rfl rfl
theorem do_47 : zakres 0 2350 = true := zakres_append do_46 kawalek_46 rfl rfl
theorem do_48 : zakres 0 2400 = true := zakres_append do_47 kawalek_47 rfl rfl
theorem do_49 : zakres 0 2450 = true := zakres_append do_48 kawalek_48 rfl rfl
theorem do_50 : zakres 0 2500 = true := zakres_append do_49 kawalek_49 rfl rfl
theorem do_51 : zakres 0 2550 = true := zakres_append do_50 kawalek_50 rfl rfl
theorem do_52 : zakres 0 2600 = true := zakres_append do_51 kawalek_51 rfl rfl
theorem do_53 : zakres 0 2650 = true := zakres_append do_52 kawalek_52 rfl rfl
theorem do_54 : zakres 0 2700 = true := zakres_append do_53 kawalek_53 rfl rfl
theorem do_55 : zakres 0 2750 = true := zakres_append do_54 kawalek_54 rfl rfl
theorem do_56 : zakres 0 2800 = true := zakres_append do_55 kawalek_55 rfl rfl
theorem do_57 : zakres 0 2850 = true := zakres_append do_56 kawalek_56 rfl rfl
theorem do_58 : zakres 0 2900 = true := zakres_append do_57 kawalek_57 rfl rfl
theorem do_59 : zakres 0 2950 = true := zakres_append do_58 kawalek_58 rfl rfl
theorem do_60 : zakres 0 3000 = true := zakres_append do_59 kawalek_59 rfl rfl
theorem do_61 : zakres 0 3050 = true := zakres_append do_60 kawalek_60 rfl rfl
theorem do_62 : zakres 0 3100 = true := zakres_append do_61 kawalek_61 rfl rfl
theorem do_63 : zakres 0 3150 = true := zakres_append do_62 kawalek_62 rfl rfl
theorem do_64 : zakres 0 3200 = true := zakres_append do_63 kawalek_63 rfl rfl
theorem do_65 : zakres 0 3250 = true := zakres_append do_64 kawalek_64 rfl rfl
theorem do_66 : zakres 0 3300 = true := zakres_append do_65 kawalek_65 rfl rfl
theorem do_67 : zakres 0 3350 = true := zakres_append do_66 kawalek_66 rfl rfl
theorem do_68 : zakres 0 3400 = true := zakres_append do_67 kawalek_67 rfl rfl
theorem do_69 : zakres 0 3450 = true := zakres_append do_68 kawalek_68 rfl rfl
theorem do_70 : zakres 0 3500 = true := zakres_append do_69 kawalek_69 rfl rfl
theorem do_71 : zakres 0 3550 = true := zakres_append do_70 kawalek_70 rfl rfl
theorem do_72 : zakres 0 3600 = true := zakres_append do_71 kawalek_71 rfl rfl
theorem do_73 : zakres 0 3650 = true := zakres_append do_72 kawalek_72 rfl rfl
theorem do_74 : zakres 0 3700 = true := zakres_append do_73 kawalek_73 rfl rfl
theorem do_75 : zakres 0 3750 = true := zakres_append do_74 kawalek_74 rfl rfl
theorem do_76 : zakres 0 3800 = true := zakres_append do_75 kawalek_75 rfl rfl
theorem do_77 : zakres 0 3850 = true := zakres_append do_76 kawalek_76 rfl rfl
theorem do_78 : zakres 0 3900 = true := zakres_append do_77 kawalek_77 rfl rfl
theorem do_79 : zakres 0 3950 = true := zakres_append do_78 kawalek_78 rfl rfl
theorem do_80 : zakres 0 4000 = true := zakres_append do_79 kawalek_79 rfl rfl
theorem do_81 : zakres 0 4050 = true := zakres_append do_80 kawalek_80 rfl rfl
theorem do_82 : zakres 0 4100 = true := zakres_append do_81 kawalek_81 rfl rfl
theorem do_83 : zakres 0 4150 = true := zakres_append do_82 kawalek_82 rfl rfl
theorem do_84 : zakres 0 4200 = true := zakres_append do_83 kawalek_83 rfl rfl
theorem do_85 : zakres 0 4250 = true := zakres_append do_84 kawalek_84 rfl rfl
theorem do_86 : zakres 0 4300 = true := zakres_append do_85 kawalek_85 rfl rfl
theorem do_87 : zakres 0 4350 = true := zakres_append do_86 kawalek_86 rfl rfl
theorem do_88 : zakres 0 4400 = true := zakres_append do_87 kawalek_87 rfl rfl
theorem do_89 : zakres 0 4450 = true := zakres_append do_88 kawalek_88 rfl rfl
theorem do_90 : zakres 0 4500 = true := zakres_append do_89 kawalek_89 rfl rfl
theorem do_91 : zakres 0 4550 = true := zakres_append do_90 kawalek_90 rfl rfl
theorem do_92 : zakres 0 4600 = true := zakres_append do_91 kawalek_91 rfl rfl
theorem do_93 : zakres 0 4650 = true := zakres_append do_92 kawalek_92 rfl rfl
theorem do_94 : zakres 0 4700 = true := zakres_append do_93 kawalek_93 rfl rfl
theorem do_95 : zakres 0 4750 = true := zakres_append do_94 kawalek_94 rfl rfl
theorem do_96 : zakres 0 4800 = true := zakres_append do_95 kawalek_95 rfl rfl
theorem do_97 : zakres 0 4850 = true := zakres_append do_96 kawalek_96 rfl rfl
theorem do_98 : zakres 0 4900 = true := zakres_append do_97 kawalek_97 rfl rfl
theorem do_99 : zakres 0 4950 = true := zakres_append do_98 kawalek_98 rfl rfl
theorem do_100 : zakres 0 5000 = true := zakres_append do_99 kawalek_99 rfl rfl

/-- Wszystkie n < 5000 spełniają warunek (sprawdzone w jądrze). -/
theorem sprawdzone_do_5000 : zakres 0 5000 = true := do_100

/-- **A2, normalizacja (sprawdzona do 5000).** Dla każdej pierwszej p < 5000, p ≡ 1 (mod 4):
a_p = 2a, a² + b² = p, b parzyste, a + b ≡ 1 (mod 4), czyli a + b·i ≡ 1 (mod 2 + 2i). -/
theorem normalizacja_do_5000 {p : ℕ} [Fact p.Prime] (hpN : p < 5000) (h1 : p % 4 = 1) :
    ∃ a b : ℤ, ap p = 2 * a ∧ a ^ 2 + b ^ 2 = p ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 :=
  normalizacja_of_zakres sprawdzone_do_5000 hpN h1

end Jadro

section Piatka

instance fakt5 : Fact (Nat.Prime 5) := ⟨by decide⟩
instance fakt13 : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Piątka: 7 punktów afinicznych + punkt w nieskończoności = 8, a_5 = −2. -/
theorem liczbaPunktow_piec : liczbaPunktow 5 = 8 := by
  rw [liczbaPunktow_eq_licz (by norm_num)]
  decide +kernel

theorem ap_piec : ap 5 = -2 := by
  rw [ap_eq_licz (by norm_num)]
  decide +kernel

/-- Trzynastka: a_13 = 6 = 2·3, 13 = 3² + 2². -/
theorem ap_trzynascie : ap 13 = 6 := by
  rw [ap_eq_licz (by norm_num)]
  decide +kernel

end Piatka


end RHObwarzanek

#print axioms RHObwarzanek.ap_eq_zero_of_three_mod_four
#print axioms RHObwarzanek.liczbaPunktow_of_three_mod_four
#print axioms RHObwarzanek.ap_eq_two_mul_of_one_mod_four
#print axioms RHObwarzanek.hasse_bound
#print axioms RHObwarzanek.curve_frobenius_roots
#print axioms RHObwarzanek.curve_frobenius_roots_three
#print axioms RHObwarzanek.piatka_frobenius
#print axioms RHObwarzanek.norm_one_sub_inv_eq_one_iff
#print axioms RHObwarzanek.norm_one_sub_inv_lt_one_iff
#print axioms RHObwarzanek.li_term_nonneg
#print axioms RHObwarzanek.normalizacja_do_5000
#print axioms RHObwarzanek.liczbaPunktow_piec
#print axioms RHObwarzanek.ap_piec
#print axioms RHObwarzanek.ap_trzynascie
