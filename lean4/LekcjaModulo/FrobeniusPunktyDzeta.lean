import LekcjaModulo.FrobeniusSlad
import LekcjaModulo.FrobeniusRozszerzenia
import LekcjaModulo.FrobeniusDzeta

/-!
# Dzeta rzeczywistego licznika punktów i potęgi pierwiastków

Funkcja dzeta jest zdefiniowana przez rzeczywiste zliczenia nad `GaloisField p n`.
Twierdzenie `curveZeta_eq_rational_iff_point_counts` nie zakłada ani nie dowodzi
wszystkich zliczeń: ustala ich dokładną równoważność z tożsamością szeregu.
Nieparzyste stopnie dla p≡3 (mod 4) są dowiedzione bezwarunkowo.
Wszystkie szeregi są formalne; nie zakładamy zbieżności analitycznej.
-/

namespace LekcjaModulo.FrobeniusPunktyDzeta

open FrobeniusRozszerzenia FrobeniusSlad FrobeniusDzeta PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- Formalna dzeta z niezależnie zdefiniowanych rzeczywistych liczb punktów.
Wyraz indeksu 0 nie wchodzi do logarytmu i nie oznacza ciała F₁. -/
noncomputable def curveZeta : PowerSeries ℂ :=
  zetaSeries (fun n => (extensionPointCount p n : ℂ))

/-- Pełny wzór dzeta jest równoważny wszystkim dodatnim zliczeniom tej krzywej. -/
theorem curveZeta_eq_rational_iff_point_counts (α : ℂ)
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    curveZeta p =
      (1 - C (RHObwarzanek.ap p : ℂ) * X + C (p : ℂ) * X ^ 2) *
        ((1 - X) * (1 - C (p : ℂ) * X))⁻¹ ↔
      ∀ n : ℕ, 0 < n → (extensionPointCount p n : ℂ) =
        (p : ℂ) ^ n + 1 - α ^ n - ((RHObwarzanek.ap p : ℂ) - α) ^ n := by
  obtain ⟨hs, hp, -⟩ := companion_root (RHObwarzanek.ap p) p α (by simpa using hroot)
  exact zeta_eq_rational_iff_counts _ _ _ _ _ hs (by simpa using hp)

/-- Bezwarunkowa formuła przez pierwiastki dla p≡3 i nieparzystych stopni. -/
theorem point_counts_of_three_mod_four_odd (hp : p % 4 = 3)
    (α : ℂ) (n : ℕ) (hn : Odd n) :
    (extensionPointCount p n : ℂ) =
      (p : ℂ) ^ n + 1 - α ^ n - ((RHObwarzanek.ap p : ℂ) - α) ^ n := by
  rw [extensionPointCount_of_three_mod_four_odd p n hp hn,
    RHObwarzanek.ap_eq_zero_of_three_mod_four p hp]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.cast_zero, zero_sub,
    hn.neg_pow]
  ring

/-- Zliczenie w stopniu 1 jest wzorem przez dowolny α i partnera aₚ−α. -/
theorem point_counts_one (α : ℂ) :
    (extensionPointCount p 1 : ℂ) =
      (p : ℂ) ^ 1 + 1 - α ^ 1 - ((RHObwarzanek.ap p : ℂ) - α) ^ 1 := by
  rw [extensionPointCount_one]
  simp only [pow_one, RHObwarzanek.ap, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  ring

#print axioms curveZeta_eq_rational_iff_point_counts
#print axioms point_counts_of_three_mod_four_odd
#print axioms point_counts_one

end LekcjaModulo.FrobeniusPunktyDzeta
