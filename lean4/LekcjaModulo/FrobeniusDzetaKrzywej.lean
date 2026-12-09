import LekcjaModulo.FrobeniusPunktyDzeta
import LekcjaModulo.FrobeniusRozszerzeniaWzor

/-!
# Potęgi pierwiastków i formalna dzeta krzywej y²=x³−x

Końcowe twierdzenia dotyczą rzeczywistych liczników rozwiązań nad F_(p^n),
dla każdej nieparzystej liczby pierwszej p i każdego n>0.
Nie przyjmują wzoru na liczby punktów jako założenia.
Tożsamość funkcji dzeta jest równością formalnych szeregów nad ℂ.
-/

namespace LekcjaModulo.FrobeniusDzetaKrzywej

open FrobeniusRozszerzenia FrobeniusSlad FrobeniusPunktyDzeta PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- Dowolny pierwiastek i jego partner dają rzeczywiste zliczenia we wszystkich
dodatnich stopniach rozszerzenia, dla każdej nieparzystej liczby pierwszej. -/
theorem point_counts_eq_roots (hp : p ≠ 2) (α : ℂ)
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) (n : ℕ) (hn : 0 < n) :
    (extensionPointCount p n : ℂ) =
      (p : ℂ) ^ n + 1 - α ^ n - ((RHObwarzanek.ap p : ℂ) - α) ^ n := by
  have h := FrobeniusRozszerzeniaWzor.extensionPointCount_eq_candidate p n hp hn
  have hc : (extensionPointCount p n : ℂ) =
      (candidateCount (RHObwarzanek.ap p) p n : ℂ) := by exact_mod_cast h
  obtain ⟨hs, hprod, -⟩ := companion_root (RHObwarzanek.ap p) p α (by simpa using hroot)
  exact hc.trans (by
    simpa using (candidateCount_eq_roots
      (RHObwarzanek.ap p) p α ((RHObwarzanek.ap p : ℂ) - α) hs hprod n))

/-- Istnienie pierwiastka nad ℂ; niezależne od teorii zliczania punktów. -/
theorem frobenius_root_exists :
    ∃ α : ℂ, α ^ 2 - RHObwarzanek.ap p * α + p = 0 := by
  let a : ℂ := RHObwarzanek.ap p
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * (p : ℂ))
    (n := 2) (by norm_num)
  refine ⟨(a + d) / 2, ?_⟩
  change ((a + d) / 2) ^ 2 - a * ((a + d) / 2) + p = 0
  linear_combination hd / 4

/-- Pełna formalna funkcja dzeta rzeczywistych zliczeń krzywej. -/
theorem curveZeta_eq_rational (hp : p ≠ 2) :
    curveZeta p =
      (1 - C (RHObwarzanek.ap p : ℂ) * X + C (p : ℂ) * X ^ 2) *
        ((1 - X) * (1 - C (p : ℂ) * X))⁻¹ := by
  obtain ⟨α, hα⟩ := frobenius_root_exists p
  apply (curveZeta_eq_rational_iff_point_counts p α hα).mpr
  exact fun n hn => point_counts_eq_roots p hp α hα n hn

/-- Rzeczywiste liczby punktów spełniają rekurencję wyznaczoną przez aₚ i p.
Indeksy są dodatnie, więc nie przypisujemy znaczenia geometrycznego N₀. -/
theorem point_count_recurrence (hp : p ≠ 2) (n : ℕ) :
    (extensionPointCount p (n + 3) : ℤ) =
      RHObwarzanek.ap p * (extensionPointCount p (n + 2) : ℤ) -
        p * (extensionPointCount p (n + 1) : ℤ) +
        (p + 1 - RHObwarzanek.ap p) * ((p : ℤ) ^ (n + 2) + 1) := by
  rw [FrobeniusRozszerzeniaWzor.extensionPointCount_eq_candidate p (n + 3) hp (by omega),
    FrobeniusRozszerzeniaWzor.extensionPointCount_eq_candidate p (n + 2) hp (by omega),
    FrobeniusRozszerzeniaWzor.extensionPointCount_eq_candidate p (n + 1) hp (by omega)]
  simpa [Nat.add_assoc] using candidateCount_recurrence (RHObwarzanek.ap p) p (n + 1)

#print axioms point_counts_eq_roots
#print axioms curveZeta_eq_rational
#print axioms point_count_recurrence

end LekcjaModulo.FrobeniusDzetaKrzywej
