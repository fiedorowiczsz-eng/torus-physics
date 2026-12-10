import TorusPhysics.Spec
import Mathlib.Tactic

namespace AudytWave2
open TorusPhysics.Spec

/-- Dla 3+13=16 lokalny świadek (1,7,8) spełnia podzielności
    z Goal 22 i osiąga najmniejszy dodatni wyznacznik równy 8. -/
theorem klin_osiem_lokalnie :
    rad 3 = 3 ∧ rad 13 = 13 ∧ rad 16 = 2 ∧
    ∃ da db dc : ℤ, da + db = dc ∧ 1 ∣ da ∧ 1 ∣ db ∧ 8 ∣ dc ∧
      canonicalWedge (3,da) (13,db) = 8 := by
  have hprime (p : ℕ) (hp : Nat.Prime p) : rad p = p := by
    simp [rad, hp]
  have h16 : rad 16 = 2 := by
    rw [show (16:ℕ) = 2^4 by norm_num, rad, Nat.primeFactors_prime_pow (by decide) (by decide)]
    simp
  refine ⟨hprime 3 (by decide), hprime 13 (by decide), h16, 1, 7, 8, ?_⟩
  norm_num [canonicalWedge]

/-- Każda całkowitowartościowa pochodna z Leibnizem oraz addytywnością
    na 3+13=16 daje wyznacznik podzielny przez 16. -/
theorem globalny_klin_podzielny_szesnascie (d : ℕ → ℤ)
    (leibniz : ∀ a b : ℕ, d (a*b) = (a:ℤ)*d b + (b:ℤ)*d a)
    (hadd : d 3 + d 13 = d 16) :
    16 ∣ canonicalWedge ((3:ℤ),d 3) (13,d 13) := by
  have h4 := leibniz 2 2
  have h16 := leibniz 4 4
  norm_num at h4 h16
  refine ⟨6*d 2 - d 3, ?_⟩
  unfold canonicalWedge
  change 3 * d 13 - d 3 * 13 = 16 * (6 * d 2 - d 3)
  linarith

/-- Obraz drugiego wiersza na jądrze pierwszego, prymitywnego wiersza
    jest dokładnie ideałem trzech minorów. t jest świadkiem Bézouta dla r. -/
theorem obraz_jadra_przez_minory
    (r₁ r₂ r₃ s₁ s₂ s₃ t₁ t₂ t₃ w : ℤ)
    (hbez : r₁*t₁ + r₂*t₂ + r₃*t₃ = 1) :
    (∃ x y z : ℤ, r₁*x+r₂*y+r₃*z = 0 ∧ s₁*x+s₂*y+s₃*z = w) ↔
    (∃ k l m : ℤ, k*(r₁*s₂-r₂*s₁) + l*(r₁*s₃-r₃*s₁) + m*(r₂*s₃-r₃*s₂) = w) := by
  constructor
  · rintro ⟨x, y, z, hker, rfl⟩
    refine ⟨t₁*y-t₂*x, t₁*z-t₃*x, t₂*z-t₃*y, ?_⟩
    linear_combination (s₁*x+s₂*y+s₃*z)*hbez - (s₁*t₁+s₂*t₂+s₃*t₃)*hker
  · rintro ⟨k, l, m, rfl⟩
    refine ⟨-r₂*k-r₃*l, r₁*k-r₃*m, r₁*l+r₂*m, ?_, ?_⟩ <;> ring

#print axioms obraz_jadra_przez_minory
#print axioms klin_osiem_lokalnie
#print axioms globalny_klin_podzielny_szesnascie

end AudytWave2
