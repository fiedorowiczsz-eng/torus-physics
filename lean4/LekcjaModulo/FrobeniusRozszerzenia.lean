import LekcjaModulo.RHObwarzanek
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Rzeczywiste zliczanie punktów nad rozszerzeniami ciał skończonych

Licznik `pointCount F` zlicza wszystkie pary (x,y) spełniające y²=x³−x
oraz jeden punkt w nieskończoności; nie jest definicją przez wartości własne.
`extensionPointCount p n` używa rzeczywistego ciała `GaloisField p n`.
Dla n>0 ma ono p^n elementów. Stopień zero nie ma interpretacji jako rozszerzenie
stopnia zero i nie występuje w twierdzeniach o rozszerzeniach.

Dowodzimy niezależności licznika od modelu ciała, zgodności w stopniu 1
z `RHObwarzanek.liczbaPunktow`, oraz wzoru p^n+1 dla p≡3 (mod 4)
i nieparzystego n. Dowód korzysta z sumy charakteru kwadratowego dla
nieparzystego wielomianu x³−x.

Pełny wzór p^n+1−α^n−β^n dla wszystkich dodatnich n NIE jest tutaj dowiedziony.
W szczególności moduł nie zakłada tej formuły, nie definiuje nią licznika
i nie zastępuje brakującego twierdzenia Hassego–Davenporta.
-/

namespace LekcjaModulo.FrobeniusRozszerzenia

open Finset

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Actual affine solutions; this definition does not use Frobenius eigenvalues. -/
def affinePoints : Finset (F × F) :=
  univ.filter (fun q => q.2 ^ 2 = q.1 ^ 3 - q.1)

/-- Affine solutions and the unique point at infinity of this Weierstrass equation. -/
def pointCount : ℕ := (affinePoints F).card + 1

/-- Counting the equation is invariant under an isomorphism of finite fields. -/
theorem pointCount_ringEquiv {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : F ≃+* K) : pointCount F = pointCount K := by
  unfold pointCount
  congr 1
  apply Finset.card_equiv (Equiv.prodCongr e.toEquiv e.toEquiv)
  intro q
  simp only [affinePoints, mem_filter, mem_univ, true_and,
    Equiv.prodCongr_apply, RingEquiv.toEquiv_eq_coe]
  exact (e.injective.eq_iff).symm.trans (by simp)

/-- In particular the count depends only on the finite-field cardinality. -/
theorem pointCount_eq_of_card_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card F = Fintype.card K) : pointCount F = pointCount K :=
  pointCount_ringEquiv F (FiniteField.ringEquivOfCardEq hcard)

theorem card_affine (hF : ringChar F ≠ 2) :
    ((affinePoints F).card : ℤ) = Fintype.card F +
      ∑ x : F, quadraticChar F (x ^ 3 - x) := by
  classical
  have h1 : (affinePoints F).card =
      ∑ x : F, (univ.filter (fun y : F => y ^ 2 = x ^ 3 - x)).card := by
    rw [affinePoints, card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  rw [h1]
  push_cast
  have h3 : ∀ x : F, ((univ.filter (fun y : F => y ^ 2 = x ^ 3 - x)).card : ℤ) =
      quadraticChar F (x ^ 3 - x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF (x ^ 3 - x)]
    congr 2
    ext y; simp
  simp_rw [h3, sum_add_distrib]
  simp [add_comm]

theorem pointCount_eq_character_sum (hF : ringChar F ≠ 2) :
    (pointCount F : ℤ) = Fintype.card F + 1 +
      ∑ x : F, quadraticChar F (x ^ 3 - x) := by
  unfold pointCount
  push_cast
  rw [card_affine F hF]
  ring

theorem pointCount_of_card_three_mod_four (hq : Fintype.card F % 4 = 3) :
    pointCount F = Fintype.card F + 1 := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two (F := F) h
    omega
  have hsum : ∑ x : F, quadraticChar F (x ^ 3 - x) = 0 := by
    apply quadraticChar_sum_comp_eq_zero_of_odd
    · rw [FiniteField.isSquare_neg_one_iff, hq]
      simp
    · intro x; ring
  have h := pointCount_eq_character_sum F hF
  rw [hsum, add_zero] at h
  exact_mod_cast h

lemma odd_pow_three_mod_four (p n : ℕ) (hp : p % 4 = 3) (hn : Odd n) :
    p ^ n % 4 = 3 := by
  have hcast : (p : ZMod 4) = -1 := by
    have h : (p : ZMod 4) = (3 : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff p 3 4).mpr (by simpa [Nat.ModEq] using hp)
    calc (p : ZMod 4) = 3 := h
         _ = -1 := by decide
  have hpow : ((p ^ n : ℕ) : ZMod 4) = (3 : ZMod 4) := by
    rw [Nat.cast_pow, hcast, hn.neg_one_pow]
    decide
  have := (ZMod.natCast_eq_natCast_iff (p ^ n) 3 4).mp hpow
  simpa [Nat.ModEq] using this

variable (p n : ℕ) [Fact p.Prime]

/-- Genuine point count over the degree-n finite extension represented by GaloisField. -/
noncomputable def extensionPointCount : ℕ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact pointCount (GaloisField p n)

/-- Any finite-field model of cardinality p^n computes the same extension count. -/
theorem extensionPointCount_eq_pointCount (hn : n ≠ 0)
    (hcard : Fintype.card F = p ^ n) : extensionPointCount p n = pointCount F := by
  classical
  let : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  change pointCount (GaloisField p n) = pointCount F
  apply pointCount_eq_of_card_eq
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn, hcard]

theorem extensionPointCount_of_three_mod_four_odd (hp : p % 4 = 3) (hn : Odd n) :
    extensionPointCount p n = p ^ n + 1 := by
  classical
  let : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn0
  change pointCount (GaloisField p n) = p ^ n + 1
  rw [pointCount_of_card_three_mod_four]
  · rw [hcard]
  · rw [hcard]
    exact odd_pow_three_mod_four p n hp hn

/-- The degree-one extension has the same actual count as the original model. -/
theorem extensionPointCount_one :
    extensionPointCount p 1 = RHObwarzanek.liczbaPunktow p := by
  classical
  let : Fintype (GaloisField p 1) := Fintype.ofFinite (GaloisField p 1)
  change pointCount (GaloisField p 1) = RHObwarzanek.liczbaPunktow p
  rw [pointCount_ringEquiv (GaloisField p 1) (GaloisField.equivZmodP p).toRingEquiv]
  rfl

#print axioms pointCount_ringEquiv
#print axioms pointCount_eq_of_card_eq
#print axioms card_affine
#print axioms pointCount_eq_character_sum
#print axioms pointCount_of_card_three_mod_four
#print axioms odd_pow_three_mod_four
#print axioms extensionPointCount_eq_pointCount
#print axioms extensionPointCount_one
#print axioms extensionPointCount_of_three_mod_four_odd

end LekcjaModulo.FrobeniusRozszerzenia
