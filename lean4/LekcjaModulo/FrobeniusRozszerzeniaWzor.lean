import LekcjaModulo.FrobeniusJacobi
import LekcjaModulo.FrobeniusSlad
import LekcjaModulo.FrobeniusHasseDavenport
import LekcjaModulo.FrobeniusSemiprymitywny
import Mathlib.FieldTheory.Finite.Extension
/-!
# Wszystkie dodatnie stopnie rozszerzeń krzywej y²=x³−x

`extensionPointCount` pozostaje niezależną definicją przez rzeczywiste pary
rozwiązań w `GaloisField p n`. Poniższe dowody łączą zliczenie charakterami,
lifting Hassego–Davenporta i dokładną semiprymitywną wartość sumy Jacobiego.

Dla p≡1 modulo4 podnosimy sumy znad F_p. Dla p≡3 i parzystego stopnia
używamy najpierw rzeczywistego modelu F_p[i], a potem jego rozszerzenia.
Nieparzyste stopnie w tej drugiej gałęzi mają zerowy ślad. Wynik dla każdego
n>0 utożsamia faktyczny licznik z wcześniej zdefiniowanym kandydatem
z rekurencji; nie przyjmuje tego utożsamienia jako hipotezy.

Zakres końcowych twierdzeń: p pierwsza, p≠2, n>0, ta konkretna krzywa.
-/

namespace LekcjaModulo.FrobeniusRozszerzeniaWzor
open Finset Complex MulChar LekcjaModulo.FrobeniusJacobi

/-- Our monoid-hom pullback is the same norm pullback used by Hasse--Davenport. -/
lemma normPullback_eq_normMulChar (k K : Type*) [Field k] [Field K] [Finite K]
    [Algebra k K] (χ : MulChar k ℂ) :
    normPullback k K χ = LanglandsFirstMainLemma.normMulChar k K χ := by
  ext x
  rfl

/-- Actual point counts over every finite extension of a field with cardinality 1 modulo 4. -/
theorem pointCount_eq_jacobi_powers
    (k K : Type*) [Field k] [Fintype k] [DecidableEq k]
    [Field K] [Fintype K] [DecidableEq K] [Algebra k K]
    (hk : Fintype.card k % 4 = 1) {χ : MulChar k ℂ} (hχ : orderOf χ = 4) :
    (LekcjaModulo.FrobeniusRozszerzenia.pointCount K : ℂ) =
      (Fintype.card k : ℂ) ^ Module.finrank k K + 1 -
        (-jacobiSum χ (χ^2)) ^ Module.finrank k K -
        (-jacobiSum χ⁻¹ (χ^2)) ^ Module.finrank k K := by
  have hLift : ∀ η ψ : MulChar k ℂ, η * ψ ≠ 1 →
      -jacobiSum (normPullback k K η) (normPullback k K ψ) =
        (-jacobiSum η ψ) ^ Module.finrank k K := by
    intro η ψ hηψ
    simpa only [normPullback_eq_normMulChar] using
      FrobeniusHasseDavenport.neg_jacobiSum_norm k K η ψ hηψ
  have hχ0 : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hχ
    norm_num at hχ
  have h12 : χ * χ ^ 2 ≠ 1 := by
    intro h
    have hh := dvd_of_pow_eq_one_four hχ (k := 3) (by rw [pow_succ']; exact h)
    norm_num at hh
  have hi2 : χ⁻¹ * χ ^ 2 ≠ 1 := by
    have he : χ⁻¹ * χ ^ 2 = χ := by group
    simpa only [he] using hχ0
  have hcard : Fintype.card K = Fintype.card k ^ Module.finrank k K :=
    Module.card_eq_pow_finrank
  have hq : Fintype.card K % 4 = 1 := by
    rw [hcard, Nat.pow_mod, hk]
    simp
  have hc := pointCount_eq_jacobi (F := K) hq
    (χ := normPullback k K χ) (by rw [orderOf_normPullback]; exact hχ)
  have hL1 := hLift χ (χ ^ 2) h12
  have hL2 := hLift χ⁻¹ (χ ^ 2) hi2
  simp only [map_pow, map_inv] at hL1 hL2
  rw [hcard] at hc
  push_cast at hc
  linear_combination hc - hL1 - hL2

#print axioms pointCount_eq_jacobi_powers

/-- All positive-degree extensions in the ordinary branch, with the genuine point count. -/
theorem extensionPointCount_eq_candidate_of_one_mod_four
    (p n : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hn : 0 < n) :
    (FrobeniusRozszerzenia.extensionPointCount p n : ℤ) =
      FrobeniusSlad.candidateCount (RHObwarzanek.ap p) p n := by
  classical
  let : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := 4)
    (by rw [ZMod.card]; omega) Complex.isPrimitiveRoot_I
  have hN := pointCount_eq_jacobi_powers (ZMod p) (GaloisField p n)
    (by simpa using hp) hχ
  rw [GaloisField.finrank p hn.ne', ZMod.card] at hN
  obtain ⟨hs, hm⟩ := quartic_jacobi_pair hp hχ
  have hcand := FrobeniusSlad.candidateCount_eq_roots
    (RHObwarzanek.ap p) p (-jacobiSum χ (χ^2)) (-jacobiSum χ⁻¹ (χ^2))
    hs (by simpa using hm) n
  have hh : ((FrobeniusRozszerzenia.extensionPointCount p n : ℤ) : ℂ) =
      (FrobeniusSlad.candidateCount (RHObwarzanek.ap p) p n : ℂ) := by
    change (FrobeniusRozszerzenia.pointCount (GaloisField p n) : ℂ) = _
    simpa using hN.trans hcand.symm
  exact Int.cast_injective hh

/-- Root form of the same theorem, for either root and its uniquely determined partner. -/
theorem extensionPointCount_eq_roots_of_one_mod_four
    (p n : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hn : 0 < n) (α : ℂ)
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    (FrobeniusRozszerzenia.extensionPointCount p n : ℂ) =
      (p : ℂ) ^ n + 1 - α ^ n - ((RHObwarzanek.ap p : ℂ) - α) ^ n := by
  obtain ⟨hs, hm, -⟩ := FrobeniusSlad.companion_root (RHObwarzanek.ap p) p α
    (by simpa using hroot)
  have h := congrArg (Int.cast : ℤ → ℂ)
    (extensionPointCount_eq_candidate_of_one_mod_four p n hp hn)
  rw [FrobeniusSlad.candidateCount_eq_roots _ _ α _ hs hm n] at h
  exact h

#print axioms extensionPointCount_eq_candidate_of_one_mod_four
#print axioms extensionPointCount_eq_roots_of_one_mod_four

theorem powerTrace_zero_even (q : ℤ) (m : ℕ) :
    FrobeniusSlad.powerTrace 0 q (2*m) = 2 * (-q) ^ m := by
  induction m with
  | zero => norm_num [FrobeniusSlad.powerTrace]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, FrobeniusSlad.powerTrace, ih, pow_succ]
    ring

theorem powerTrace_zero_odd (q : ℤ) (m : ℕ) :
    FrobeniusSlad.powerTrace 0 q (2*m+1) = 0 := by
  induction m with
  | zero => norm_num [FrobeniusSlad.powerTrace]
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, FrobeniusSlad.powerTrace, ih]
    ring

theorem extensionPointCount_eq_candidate_three_odd
    (p n : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (hn : Odd n) :
    (FrobeniusRozszerzenia.extensionPointCount p n : ℤ) = FrobeniusSlad.candidateCount (RHObwarzanek.ap p) p n := by
  rw [FrobeniusRozszerzenia.extensionPointCount_of_three_mod_four_odd p n hp hn,
    RHObwarzanek.ap_eq_zero_of_three_mod_four p hp]
  obtain ⟨m, hm⟩ := hn
  have hm' : n = 2*m+1 := by omega
  rw [FrobeniusSlad.candidateCount, hm', powerTrace_zero_odd]
  push_cast
  ring


theorem extensionPointCount_even_eq_model (p m : ℕ) [Fact p.Prime] [NeZero m]
    (K : Type*) [Field K] [Fintype K] [CharP K p]
    [Fintype (FiniteField.Extension K p m)] [DecidableEq (FiniteField.Extension K p m)]
    (hcard : Fintype.card K = p ^ 2) :
    FrobeniusRozszerzenia.extensionPointCount p (2*m) = FrobeniusRozszerzenia.pointCount (FiniteField.Extension K p m) := by
  apply FrobeniusRozszerzenia.extensionPointCount_eq_pointCount
  · exact mul_ne_zero (by norm_num) (NeZero.ne m)
  · rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension,
      Nat.card_eq_fintype_card, hcard, ← pow_mul]



/-- The even-degree supersingular branch uses a quadratic base model and a genuine extension. -/
theorem extensionPointCount_eq_candidate_three_even
    (p m : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (hm : 0 < m) :
    (FrobeniusRozszerzenia.extensionPointCount p (2*m) : ℤ) =
      FrobeniusSlad.candidateCount (RHObwarzanek.ap p) p (2*m) := by
  classical
  letI : Fact (p % 4 = 3) := ⟨hp⟩
  letI : NeZero m := ⟨hm.ne'⟩
  let K := FrobeniusSemiprymitywny.QuadraticModel p
  let : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  let E := FiniteField.Extension K p m
  let : Fintype E := Fintype.ofFinite E
  have hcardK : Fintype.card K = p^2 := FrobeniusSemiprymitywny.card_quadraticModel p
  have hk : Fintype.card K % 4 = 1 := by
    norm_num [hcardK, Nat.pow_mod, hp]
  obtain ⟨χ, hχ, hJ, hJi⟩ := FrobeniusSemiprymitywny.exists_quartic_pair_jacobi p
  have hN := pointCount_eq_jacobi_powers K E hk hχ
  rw [FiniteField.finrank_extension, hJ, hJi, hcardK] at hN
  push_cast at hN
  have hcand : (FrobeniusSlad.candidateCount (RHObwarzanek.ap p) p (2*m) : ℂ) =
      (p : ℂ)^(2*m)+1-2*(-(p : ℂ))^m := by
    rw [RHObwarzanek.ap_eq_zero_of_three_mod_four p hp,
      FrobeniusSlad.candidateCount, powerTrace_zero_even]
    push_cast
    ring
  have hmodel := extensionPointCount_even_eq_model p m K hcardK
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [hmodel, hcand]
  change (FrobeniusRozszerzenia.pointCount E : ℂ) = _
  rw [hN, ← pow_mul]
  ring

/-- The full point-count formula for this curve, all odd primes and every positive degree. -/
theorem extensionPointCount_eq_candidate
    (p n : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) (hn : 0 < n) :
    (FrobeniusRozszerzenia.extensionPointCount p n : ℤ) =
      FrobeniusSlad.candidateCount (RHObwarzanek.ap p) p n := by
  have hpodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr hodd
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h1 | h3
  · exact extensionPointCount_eq_candidate_of_one_mod_four p n h1 hn
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, hm⟩ := he
      have hm' : n = 2*m := by omega
      rw [hm']
      exact extensionPointCount_eq_candidate_three_even p m h3 (by omega)
    · exact extensionPointCount_eq_candidate_three_odd p n h3 ho

/-- Every root of the actual base-point-count polynomial gives the same extension counts. -/
theorem extensionPointCount_eq_roots
    (p n : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (hn : 0 < n) (α : ℂ)
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    (FrobeniusRozszerzenia.extensionPointCount p n : ℂ) =
      (p : ℂ) ^ n + 1 - α ^ n - ((RHObwarzanek.ap p : ℂ) - α) ^ n := by
  obtain ⟨hs, hm, -⟩ := FrobeniusSlad.companion_root (RHObwarzanek.ap p) p α
    (by simpa using hroot)
  have h := congrArg (Int.cast : ℤ → ℂ)
    (extensionPointCount_eq_candidate p n hodd hn)
  rw [FrobeniusSlad.candidateCount_eq_roots _ _ α _ hs hm n] at h
  exact h

#print axioms extensionPointCount_eq_candidate
#print axioms extensionPointCount_eq_roots

/-- A nontrivial finite-field extension is not the residue ring modulo p^n.
The obstruction is the different characteristic, not the cardinality. -/
theorem no_ringEquiv_to_zmod_prime_power (p n : ℕ) [hp : Fact p.Prime] (hn : 1 < n) :
    ¬ Nonempty (GaloisField p n ≃+* ZMod (p^n)) := by
  rintro ⟨e⟩
  have hz : (p : GaloisField p n) = 0 := CharP.cast_eq_zero _ p
  have he := congrArg e hz
  rw [map_natCast, map_zero] at he
  have hdvd : p^n ∣ p := (ZMod.natCast_eq_zero_iff p (p^n)).mp he
  have hlt : p < p^n := by
    simpa using (Nat.pow_lt_pow_right hp.out.one_lt hn)
  have hle : p^n ≤ p := Nat.le_of_dvd hp.out.pos hdvd
  omega

#print axioms no_ringEquiv_to_zmod_prime_power

end LekcjaModulo.FrobeniusRozszerzeniaWzor
