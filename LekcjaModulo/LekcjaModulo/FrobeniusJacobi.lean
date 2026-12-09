import LekcjaModulo.FrobeniusRozszerzenia
/-!
# Rachunek kwartowych sum Jacobiego nad dowolnym ciałem skończonym

Uogólnienie dowodu `RHObwarzanek.sum_eq_jacobi`: identyfikuje rzeczywistą
sumę charakteru kwadratowego krzywej y²=x³−x z dwiema sumami Jacobiego.
Nie zakłada wzoru na liczbę punktów nad rozszerzeniami.
-/
namespace LekcjaModulo.FrobeniusJacobi
set_option linter.unusedSectionVars false
open Finset Complex MulChar
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
lemma dvd_of_pow_eq_one_four {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {k : ℕ}
    (h : χ ^ k = 1) : 4 ∣ k :=
  hχ ▸ orderOf_dvd_of_pow_eq_one h

lemma pow_four_eq_one {χ : MulChar F ℂ} (hχ : orderOf χ = 4) : χ ^ 4 = 1 :=
  hχ ▸ pow_orderOf_eq_one χ

/-- Wartości charakteru rzędu 4 poza zerem to ćwierćobroty: (χ a)⁴ = 1. -/
lemma apply_pow_four {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {a : F} (ha : a ≠ 0) :
    χ a ^ 4 = 1 := by
  rw [← pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0), pow_four_eq_one hχ]
  exact one_apply (Ne.isUnit ha)

/-- Kwadrat charakteru rzędu 4 to znak kwadratowy (rachunek: kwadraty dają 1, a gdyby
jakaś niereszta dawała 1, charakter χ² byłby trywialny). -/
lemma sq_char_eq_quadratic (_h2 : ringChar F ≠ 2) {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    (a : F) : (χ ^ 2) a = (quadraticChar F a : ℂ) := by
  have hne : χ ^ 2 ≠ 1 := by
    intro h
    have := dvd_of_pow_eq_one_four hχ h
    norm_num at this
  have hsq : ∀ b : F, b ≠ 0 → (χ ^ 2) (b * b) = 1 := by
    intro b hb
    rw [pow_apply' χ two_ne_zero, map_mul, ← pow_two, ← pow_mul]
    exact apply_pow_four hχ hb
  have hval : ∀ c : F, c ≠ 0 → (χ ^ 2) c = 1 ∨ (χ ^ 2) c = -1 := by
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
      have hu : (u : F) ≠ 0 := u.ne_zero
      by_cases hus : IsSquare (u : F)
      · obtain ⟨b, hb⟩ := hus
        have hb0 : b ≠ 0 := by rintro rfl; simp [hu] at hb
        rw [hb]; exact hsq b hb0
      · have hprod : IsSquare ((u : F) * a) := by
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
lemma sum_comp_sq (h2 : ringChar F ≠ 2) (g : F → ℂ) :
    ∑ x : F, g (x ^ 2) = ∑ t : F, ((quadraticChar F t : ℂ) + 1) * g t := by
  rw [← Finset.sum_fiberwise univ (fun x : F => x ^ 2) (fun x => g (x ^ 2))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts h2 t
  rw [Set.toFinset_ofPred] at h
  have h' := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h'
  exact h'

/-- Suma znaków po krzywej = J(χ, χ²) + J(χ⁻¹, χ²), gdy #F ≡ 1 (mod 4). -/
theorem sum_eq_jacobi (h1 : Fintype.card F % 4 = 1) {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    ((∑ x : F, quadraticChar F (x ^ 3 - x) : ℤ) : ℂ) =
      jacobiSum χ (χ ^ 2) + jacobiSum χ⁻¹ (χ ^ 2) := by
  have h2 : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two (F := F) h
    omega
  have hq := sq_char_eq_quadratic h2 hχ
  have h4 := pow_four_eq_one hχ
  have hm1 : (χ ^ 2) (-1) = 1 := by
    rw [hq, quadraticChar_neg_one h2,
      ZMod.χ₄_nat_one_mod_four h1]
    simp
  push_cast
  have hterm : ∀ x : F, (quadraticChar F (x ^ 3 - x) : ℂ) =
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


/-- The genuine curve point count expressed in terms of quartic Jacobi sums. -/
theorem pointCount_eq_jacobi (h1 : Fintype.card F % 4 = 1)
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    (FrobeniusRozszerzenia.pointCount F : ℂ) = Fintype.card F + 1 +
      jacobiSum χ (χ ^ 2) + jacobiSum χ⁻¹ (χ ^ 2) := by
  have h2 : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two (F := F) h
    omega
  have hc := FrobeniusRozszerzenia.pointCount_eq_character_sum F h2
  have hcC := congrArg (Int.cast : ℤ → ℂ) hc
  push_cast at hcC
  have hJ := sum_eq_jacobi h1 hχ
  push_cast at hJ
  rw [hcC, hJ]
  ring

#print axioms sum_eq_jacobi
#print axioms pointCount_eq_jacobi
theorem quartic_jacobi_product {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    jacobiSum χ (χ^2) * jacobiSum χ⁻¹ (χ^2) = Fintype.card F := by
  have h4 := pow_four_eq_one hχ
  have hψinv : (χ ^ 2)⁻¹ = χ ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]; exact h4
  suffices H : jacobiSum χ (χ^2) * jacobiSum χ⁻¹ (χ^2)⁻¹ = Fintype.card F by
    simpa only [hψinv] using H
  refine jacobiSum_mul_jacobiSum_inv (χ := χ) (φ := χ^2) ?_ ?_ ?_ ?_
  · simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm
  · intro h
    have := dvd_of_pow_eq_one_four hχ (k := 1) (by rw [pow_one]; exact h)
    norm_num at this
  · intro h
    have := dvd_of_pow_eq_one_four hχ h
    norm_num at this
  · intro h
    have := dvd_of_pow_eq_one_four hχ (k := 3) (by rw [pow_succ']; exact h)
    norm_num at this

theorem quartic_jacobi_pair {p : ℕ} [Fact p.Prime] (h1 : p % 4 = 1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    -jacobiSum χ (χ^2) + -jacobiSum χ⁻¹ (χ^2) = (RHObwarzanek.ap p : ℂ) ∧
    (-jacobiSum χ (χ^2)) * (-jacobiSum χ⁻¹ (χ^2)) = (p : ℂ) := by
  constructor
  · have hc := pointCount_eq_jacobi (F := ZMod p) (by simpa using h1) hχ
    change (RHObwarzanek.liczbaPunktow p : ℂ) = _ at hc
    rw [ZMod.card] at hc
    simp only [RHObwarzanek.ap, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linear_combination hc
  · simpa using quartic_jacobi_product hχ

#print axioms quartic_jacobi_product
#print axioms quartic_jacobi_pair


noncomputable section
variable (k K : Type*) [Field k] [Field K] [Finite K] [Algebra k K]

/-- Pullback of characters along the genuine field norm. -/
def normPullback : MulChar k ℂ →* MulChar K ℂ where
  toFun χ :=
    { toFun := fun x => χ (Algebra.norm k x)
      map_one' := by simp
      map_mul' := by simp
      map_nonunit' := by
        intro x hx
        have hx0 : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
        subst x
        rw [Algebra.norm_zero]
        exact MulChar.map_zero χ }
  map_one' := by
    ext x
    exact (MulChar.one_apply (IsUnit.map (Algebra.norm k) x.isUnit)).trans
      (MulChar.one_apply x.isUnit).symm
  map_mul' χ ψ := by
    ext x
    rfl

@[simp] theorem normPullback_apply (χ : MulChar k ℂ) (x : K) :
    normPullback k K χ x = χ (Algebra.norm k x) := rfl

theorem normPullback_injective : Function.Injective (normPullback k K) := by
  intro χ ψ h
  apply DFunLike.ext
  intro a
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective k K a
  have hxy := DFunLike.congr_fun h x
  simpa [normPullback_apply, hx] using hxy

@[simp] theorem orderOf_normPullback (χ : MulChar k ℂ) :
    orderOf (normPullback k K χ) = orderOf χ :=
  orderOf_injective (normPullback k K) (normPullback_injective k K) χ

#print axioms orderOf_normPullback
end

end LekcjaModulo.FrobeniusJacobi
