import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AudytWave2

/-- Dokładny zakres części geometrycznej przesłanki E108, kiedy wszystkie
    cztery wielkości są swobodnymi liczbami rzeczywistymi. -/
theorem swobodne_wysokosci_iff (L U : ℝ) :
    (∃ h₁ h₂ w δ : ℝ, h₂ = 13*h₁ - δ ∧ 12*h₁ = w + δ ∧
      L ≤ w ∧ h₂ - h₁ < U) ↔ L < U := by
  constructor
  · rintro ⟨h₁, h₂, w, δ, h₂eq, h₁eq, hL, hU⟩
    linarith
  · intro h
    exact ⟨0, L, L, -L, by linarith, by linarith, le_rfl, by linarith⟩

#print axioms swobodne_wysokosci_iff

end AudytWave2
