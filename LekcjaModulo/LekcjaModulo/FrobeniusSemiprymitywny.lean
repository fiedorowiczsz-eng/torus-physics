import Mathlib.Algebra.QuadraticAlgebra.Basic
import LekcjaModulo.FrobeniusJacobi

/-!
# Dodatni znak semiprymitywnej sumy Jacobiego

Dla kwadratowego rozszerzenia ciała F oraz niebanalnych charakterów χ,ψ,χψ
trywialnych na F* dowodzimy bezpośrednio J(χ,ψ)=#F. Rozkład po prostych
nad F daje sumę znormalizowaną równą −1; poza osią bazową suma Jacobiego
jest iloczynem tych sum z usuniętą przekątną. To ustala znak +#F, nie tylko
wartość bezwzględną.

Gdy #F≡3 modulo4, surjektywność normy rozszerzenia i podzielność #F+1
przez4 pokazują, że każdy charakter kwartowy jest trywialny na F*.
Otrzymujemy J(χ,χ²)=J(χ⁻¹,χ²)=#F.

`QuadraticModel p` jest ciałem F_p[i], i²=−1, przy p pierwszej i p≡3mod4.
Końcowy świadek obejmuje istnienie charakteru rzędu4 oraz oba znaki +p.
Nie założono wzoru zliczania punktów ani żadnej wartości sumy Jacobiego.
Jest to formalizacja znanego rachunku, bez roszczenia nowości matematycznej.
-/

namespace LekcjaModulo.FrobeniusSemiprymitywny
set_option linter.unusedSectionVars false
open Finset QuadraticAlgebra MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {A B : F} [Fact (∀ r : F, r ^ 2 ≠ A + B * r)]

local instance : Fintype (QuadraticAlgebra F A B) :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd A B).symm

local notation "K" => QuadraticAlgebra F A B

lemma sum_coordinates (f : K → ℂ) :
    ∑ z : K, f z = ∑ y : F, ∑ x : F, f ⟨x,y⟩ := by
  calc
    _ = ∑ xy : F × F, f ⟨xy.1, xy.2⟩ :=
      ((QuadraticAlgebra.equivProd A B).symm.sum_comp f).symm
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma char_mk_normalize (χ : MulChar K ℂ)
    (hbase : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1)
    (x y : F) (hy : y ≠ 0) : χ ⟨x,y⟩ = χ ⟨x / y, 1⟩ := by
  have hmk : (⟨x,y⟩ : K) = QuadraticAlgebra.C y * ⟨x / y, 1⟩ := by
    ext <;> simp [mul_div_cancel₀, hy]
  rw [hmk, map_mul, hbase y hy, one_mul]

lemma char_base_eq_trivial (χ : MulChar K ℂ)
    (hbase : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1) (x : F) :
    χ (QuadraticAlgebra.C x) = (1 : MulChar F ℂ) x := by
  by_cases hx : x = 0
  · subst x; simp
  · rw [hbase x hx, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

lemma sum_base (χ : MulChar K ℂ)
    (hbase : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1) :
    ∑ x : F, χ ⟨x,0⟩ = (Fintype.card F - 1 : ℕ) := by
  change ∑ x : F, χ (QuadraticAlgebra.C x) = _
  simp_rw [char_base_eq_trivial χ hbase]
  rw [MulChar.sum_one_eq_card_units, Fintype.card_units]

lemma sum_normalized_line (χ : MulChar K ℂ)
    (hbase : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1)
    (y : F) (hy : y ≠ 0) :
    ∑ x : F, χ ⟨x,y⟩ = ∑ x : F, χ ⟨x,1⟩ := by
  simp_rw [char_mk_normalize χ hbase _ _ hy]
  exact Equiv.sum_comp (Equiv.divRight₀ y hy) (fun x : F => χ (⟨x,1⟩ : K))

lemma projective_line_sum (χ : MulChar K ℂ)
    (hχ : χ ≠ 1)
    (hbase : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1) :
    ∑ x : F, χ ⟨x,1⟩ = -1 := by
  have htotal := MulChar.sum_eq_zero_of_ne_one hχ
  rw [sum_coordinates] at htotal
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F))] at htotal
  have hrows : ∑ y ∈ univ.erase (0 : F), ∑ x : F, χ ⟨x,y⟩ =
      (Fintype.card F - 1 : ℕ) * ∑ x : F, χ ⟨x,1⟩ := by
    calc
      _ = ∑ y ∈ univ.erase (0 : F), ∑ x : F, χ ⟨x,1⟩ := by
        apply sum_congr rfl
        intro y hy
        exact sum_normalized_line χ hbase y (mem_erase.mp hy).1
      _ = _ := by simp
  rw [hrows, sum_base χ hbase] at htotal
  have hcard : ((Fintype.card F - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt (Fintype.one_lt_card : 1 < Fintype.card F))
  apply (mul_left_cancel₀ hcard)
  linear_combination htotal

lemma jacobi_base_row (χ ψ : MulChar K ℂ)
    (hχ : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1)
    (hψ : ∀ x : F, x ≠ 0 → ψ (QuadraticAlgebra.C x) = 1) :
    ∑ x : F, χ ⟨x,0⟩ * ψ (1 - (⟨x,0⟩ : K)) = (Fintype.card F : ℂ) - 2 := by
  have h : ∀ x : F, (1 - (⟨x,0⟩ : K)) = QuadraticAlgebra.C (1 - x) := by
    intro x; ext <;> simp
  simp_rw [h]
  change ∑ x : F, χ (QuadraticAlgebra.C x) * ψ (QuadraticAlgebra.C (1-x)) = _
  simp_rw [char_base_eq_trivial χ hχ, char_base_eq_trivial ψ hψ]
  exact jacobiSum_one_one

lemma jacobi_row_normalize (χ ψ : MulChar K ℂ)
    (hχ : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1)
    (hψ : ∀ x : F, x ≠ 0 → ψ (QuadraticAlgebra.C x) = 1)
    (y : F) (hy : y ≠ 0) :
    ∑ x : F, χ ⟨x,y⟩ * ψ (1 - (⟨x,y⟩ : K)) =
      ∑ x : F, χ ⟨x,1⟩ * ψ ⟨x - y⁻¹,1⟩ := by
  have h : ∀ x : F, (1 - (⟨x,y⟩ : K)) = (⟨1-x,-y⟩ : K) := by
    intro x; ext <;> simp
  calc
    _ = ∑ x : F, χ ⟨x / y,1⟩ * ψ ⟨x / y - y⁻¹,1⟩ := by
      apply sum_congr rfl
      intro x hx
      rw [h, char_mk_normalize χ hχ _ _ hy,
        char_mk_normalize ψ hψ _ _ (neg_ne_zero.mpr hy)]
      have hd : (1-x) / (-y) = x / y - y⁻¹ := by field_simp; ring
      rw [hd]
    _ = _ := Equiv.sum_comp (Equiv.divRight₀ y hy)
      (fun x : F => χ (⟨x,1⟩ : K) * ψ ⟨x-y⁻¹,1⟩)

lemma sum_off_diagonal (f : F → ℂ) (x : F) :
    ∑ y ∈ univ.erase (0 : F), f (x - y⁻¹) = (∑ t : F, f t) - f x := by
  have h : ∑ y : F, f (x - y⁻¹) = ∑ t : F, f t :=
    Equiv.sum_comp ((Equiv.inv F).trans (Equiv.subLeft x)) f
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F))] at h
  simpa using eq_sub_of_add_eq h

lemma jacobi_projective_formula (χ ψ : MulChar K ℂ)
    (hχ : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1)
    (hψ : ∀ x : F, x ≠ 0 → ψ (QuadraticAlgebra.C x) = 1) :
    jacobiSum χ ψ = (Fintype.card F : ℂ) - 2 +
      (∑ x : F, χ ⟨x,1⟩) * (∑ x : F, ψ ⟨x,1⟩) -
      ∑ x : F, (χ * ψ) ⟨x,1⟩ := by
  unfold jacobiSum
  rw [sum_coordinates, ← Finset.sum_erase_add _ _ (mem_univ (0 : F)),
    jacobi_base_row χ ψ hχ hψ]
  have hrows : ∑ y ∈ univ.erase (0 : F), ∑ x : F, χ ⟨x,y⟩ * ψ (1 - (⟨x,y⟩ : K)) =
      (∑ x : F, χ ⟨x,1⟩) * (∑ x : F, ψ ⟨x,1⟩) -
        ∑ x : F, (χ * ψ) ⟨x,1⟩ := by
    calc
      _ = ∑ y ∈ univ.erase (0 : F), ∑ x : F, χ ⟨x,1⟩ * ψ ⟨x-y⁻¹,1⟩ := by
        apply sum_congr rfl
        intro y hy
        exact jacobi_row_normalize χ ψ hχ hψ y (mem_erase.mp hy).1
      _ = ∑ x : F, χ ⟨x,1⟩ * ((∑ t : F, ψ ⟨t,1⟩) - ψ ⟨x,1⟩) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [← mul_sum]
        exact congrArg (fun z : ℂ => χ (⟨x,1⟩ : K) * z)
          (sum_off_diagonal (fun t : F => ψ (⟨t,1⟩ : K)) x)
      _ = _ := by simp_rw [mul_sub, sum_sub_distrib, sum_mul, MulChar.mul_apply]
  rw [hrows]
  ring

/-- A direct projective-line computation fixes the sign +|F|. -/
theorem jacobi_eq_card_of_base_trivial (χ ψ : MulChar K ℂ)
    (hχn : χ ≠ 1) (hψn : ψ ≠ 1) (hχψn : χ * ψ ≠ 1)
    (hχ : ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1)
    (hψ : ∀ x : F, x ≠ 0 → ψ (QuadraticAlgebra.C x) = 1) :
    jacobiSum χ ψ = (Fintype.card F : ℂ) := by
  have hχψ : ∀ x : F, x ≠ 0 → (χ * ψ) (QuadraticAlgebra.C x) = 1 := by
    intro x hx
    rw [MulChar.mul_apply, hχ x hx, hψ x hx, one_mul]
  rw [jacobi_projective_formula χ ψ hχ hψ,
    projective_line_sum χ hχn hχ, projective_line_sum ψ hψn hψ,
    projective_line_sum (χ * ψ) hχψn hχψ]
  ring

#print axioms jacobi_eq_card_of_base_trivial

lemma card_quadratic : Fintype.card K = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd A B), Fintype.card_prod]
  ring

lemma quartic_trivial_on_base (h3 : Fintype.card F % 4 = 3)
    (χ : MulChar K ℂ) (hχ : orderOf χ = 4) :
    ∀ x : F, x ≠ 0 → χ (QuadraticAlgebra.C x) = 1 := by
  intro x hx
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective F K x
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hy
    exact hx hy.symm
  have hdeg : (Nat.card K - 1) / (Nat.card F - 1) = Fintype.card F + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_quadratic]
    have hf : Fintype.card F ^ 2 - 1 =
        (Fintype.card F + 1) * (Fintype.card F - 1) := by
      simpa using (sq_tsub_sq (Fintype.card F) 1)
    rw [hf]
    exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Fintype.one_lt_card)
  have hnorm : (QuadraticAlgebra.C x : K) = y ^ (Fintype.card F + 1) := by
    rw [← hy]
    change algebraMap F K (Algebra.norm F y) = _
    rw [FiniteField.algebraMap_norm_eq_pow, hdeg]
  have hd : 4 ∣ Fintype.card F + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨m, hm⟩ := hd
  rw [hnorm, map_pow, hm, pow_mul,
    LekcjaModulo.FrobeniusJacobi.apply_pow_four hχ hy0, one_pow]

/-- Semiprimitive sign: every quartic character over a quadratic field above #F≡3 gives +#F. -/
theorem jacobi_quartic_quadratic (h3 : Fintype.card F % 4 = 3)
    (χ : MulChar K ℂ) (hχ : orderOf χ = 4) :
    jacobiSum χ (χ ^ 2) = (Fintype.card F : ℂ) := by
  have hbase := quartic_trivial_on_base h3 χ hχ
  have hn1 : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hχ
    norm_num at hχ
  have hn2 : χ ^ 2 ≠ 1 := by
    exact pow_ne_one_of_lt_orderOf (by decide) (by rw [hχ]; decide)
  have hn3 : χ * χ ^ 2 ≠ 1 := by
    rw [← pow_succ']
    exact pow_ne_one_of_lt_orderOf (by decide) (by rw [hχ]; decide)
  apply jacobi_eq_card_of_base_trivial χ (χ^2) hn1 hn2 hn3 hbase
  intro x hx
  rw [MulChar.pow_apply' χ two_ne_zero, hbase x hx, one_pow]

/-- The second Jacobi sum has the same positive sign. -/
theorem jacobi_inverse_quartic_quadratic (h3 : Fintype.card F % 4 = 3)
    (χ : MulChar K ℂ) (hχ : orderOf χ = 4) :
    jacobiSum χ⁻¹ (χ ^ 2) = (Fintype.card F : ℂ) := by
  have hbase := quartic_trivial_on_base h3 χ hχ
  have hbaseinv := quartic_trivial_on_base h3 χ⁻¹ (by simpa using hχ)
  have hn1 : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hχ
    norm_num at hχ
  have hnin : χ⁻¹ ≠ 1 := by simpa using hn1
  have hn2 : χ ^ 2 ≠ 1 := by
    exact pow_ne_one_of_lt_orderOf (by decide) (by rw [hχ]; decide)
  have hn3 : χ⁻¹ * χ ^ 2 ≠ 1 := by simpa [pow_two, ← mul_assoc] using hn1
  apply jacobi_eq_card_of_base_trivial χ⁻¹ (χ^2) hnin hn2 hn3 hbaseinv
  intro x hx
  rw [MulChar.pow_apply' χ two_ne_zero, hbase x hx, one_pow]

#print axioms jacobi_quartic_quadratic
#print axioms jacobi_inverse_quartic_quadratic

/-- Explicit quadratic model F_p[i] with i²=-1, used when p≡3 mod4. -/
abbrev QuadraticModel (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

instance quadraticModelFintype (p : ℕ) [Fact p.Prime] : Fintype (QuadraticModel p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (-1) 0).symm

instance quadraticModelNoRoot (p : ℕ) [Fact p.Prime] [h3 : Fact (p % 4 = 3)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -1 + 0 * r) := by
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card, h3.out]
    simp
  exact ⟨fun r hr => hns ⟨r, by simpa [sq] using hr.symm⟩⟩

lemma card_quadraticModel (p : ℕ) [Fact p.Prime] :
    Fintype.card (QuadraticModel p) = p ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod p) 0), Fintype.card_prod,
    ZMod.card]
  ring

/-- The concrete quadratic anchor supplies both Jacobi sums with the true sign +p. -/
theorem exists_quartic_pair_jacobi (p : ℕ) [Fact p.Prime] [h3 : Fact (p % 4 = 3)] :
    ∃ χ : MulChar (QuadraticModel p) ℂ, orderOf χ = 4 ∧
      jacobiSum χ (χ ^ 2) = (p : ℂ) ∧ jacobiSum χ⁻¹ (χ ^ 2) = (p : ℂ) := by
  have hd : 4 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by have := h3.out; omega)
  have hdq : 4 ∣ Fintype.card (QuadraticModel p) - 1 := by
    rw [card_quadraticModel]
    have hf : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using (sq_tsub_sq p 1)
    rw [hf]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (QuadraticModel p) hdq Complex.isPrimitiveRoot_I
  have hq : Fintype.card (ZMod p) % 4 = 3 := by simpa [ZMod.card] using h3.out
  refine ⟨χ, hχ, ?_, ?_⟩
  · simpa [ZMod.card] using jacobi_quartic_quadratic hq χ hχ
  · simpa [ZMod.card] using jacobi_inverse_quartic_quadratic hq χ hχ

#print axioms exists_quartic_pair_jacobi

end LekcjaModulo.FrobeniusSemiprymitywny
