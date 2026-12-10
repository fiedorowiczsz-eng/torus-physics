import TorusPhysics.CompactionCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace AudytWave2

/-- Cztery ściśle dodatnie pierwiastki mas spełniają relację Koidego. -/
theorem koide_cztery_dodatnie :
    ∃ x : ℝ, 0 < x ∧ (1+1+1+x^2) / (1+1+1+x)^2 = 2/3 := by
  refine ⟨6+3*Real.sqrt 5, by positivity, ?_⟩
  have hn : (1+1+1+(6+3*Real.sqrt 5) : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Alternatywna energia niezmiennicza jako funkcja normy wyznacznika. -/
noncomputable def energiaAlternatywna (s : ℝ) : ℝ := (s-1/2)^2

open TorusPhysics.Spec TorusPhysics.CompactionCore

theorem energia_zachowana (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1)
    (u v : ℂ × ℂ) (R : ℝ) :
    energiaAlternatywna (‖canonicalWedge
      (a*u.1 - star b*u.2, b*u.1 + star a*u.2)
      (a*v.1 - star b*v.2, b*v.1 + star a*v.2)‖^2 / R^4) =
    energiaAlternatywna (‖canonicalWedge u v‖^2 / R^4) := by
  rw [canonicalWedge_su2_invariant a b h u v]

/-- Na tej samej rodzinie s(χ)=sin²(4πχ) co w Goal 10 alternatywna energia
    ma globalne minimum w 1/16, podczas gdy w 1/8 jest ściśle dodatnia. -/
theorem minimum_innej_energii :
    (∀ χ : ℝ, 0 ≤ energiaAlternatywna ((Real.sin (4*Real.pi*χ))^2)) ∧
    energiaAlternatywna ((Real.sin (4*Real.pi*(1/16)))^2) = 0 ∧
    energiaAlternatywna ((Real.sin (4*Real.pi*(1/8)))^2) = 1/4 := by
  refine ⟨fun _ => sq_nonneg _, ?_, ?_⟩
  · rw [show 4*Real.pi*(1/16) = Real.pi/4 by ring, Real.sin_pi_div_four]
    unfold energiaAlternatywna
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [show 4*Real.pi*(1/8) = Real.pi/2 by ring, Real.sin_pi_div_two]
    norm_num [energiaAlternatywna]

#print axioms koide_cztery_dodatnie
#print axioms energia_zachowana
#print axioms minimum_innej_energii

end AudytWave2
