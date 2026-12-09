import LekcjaModulo.RHObwarzanek

/-!
# Potęgi pierwiastków, ślad i jawna brakująca rekurencja zliczeń

`powerTrace` jest całkowitą rekurencją sumy potęg dwóch pierwiastków.
`candidateCount` jest liczbą przewidywaną przez tę rekurencję, NIE definicją
liczby punktów nad rozszerzeniem. Równość z rzeczywistym licznikiem wymaga
osobnego dowodu. Indeks 0 kandydata jest pomocniczy i nie oznacza ciała F₁.
-/

namespace LekcjaModulo.FrobeniusSlad

/-- Całkowita rekurencja śladów: S₀=2, S₁=a, Sₙ₊₂=aSₙ₊₁−qSₙ. -/
def powerTrace (a q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * powerTrace a q (n + 1) - q * powerTrace a q n

/-- Suma potęg dwóch liczb o sumie a i iloczynie q spełnia rekurencję śladu. -/
theorem power_sum_recurrence (α β : ℂ) (n : ℕ) :
    α ^ (n + 2) + β ^ (n + 2) =
      (α + β) * (α ^ (n + 1) + β ^ (n + 1)) - α * β * (α ^ n + β ^ n) := by
  simp only [pow_succ]
  ring

/-- Rekurencja równa się sumie potęg, także dla n=0; bez założeń geometrycznych. -/
theorem powerTrace_eq_power_sum (a q : ℤ) (α β : ℂ)
    (hsum : α + β = a) (hprod : α * β = q) (n : ℕ) :
    (powerTrace a q n : ℂ) = α ^ n + β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [powerTrace]
  | one => simpa [powerTrace] using hsum.symm
  | more n h0 h1 =>
    simp only [powerTrace, Int.cast_sub, Int.cast_mul, h0, h1]
    rw [← hsum, ← hprod]
    exact (power_sum_recurrence α β n).symm

/-- Drugi pierwiastek to a−α; suma i iloczyn wynikają z równania pierwszego. -/
theorem companion_root (a q : ℤ) (α : ℂ) (hroot : α ^ 2 - a * α + q = 0) :
    α + ((a : ℂ) - α) = a ∧ α * ((a : ℂ) - α) = q ∧
      ((a : ℂ) - α) ^ 2 - a * ((a : ℂ) - α) + q = 0 := by
  constructor
  · ring
  constructor
  · linear_combination -hroot
  · linear_combination hroot

/-- Każdy pierwiastek wielomianu tej krzywej i jego partner dają ten sam ślad. -/
theorem curve_power_sum_eq_trace {p : ℕ} [Fact p.Prime] (α : ℂ)
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) (n : ℕ) :
    (powerTrace (RHObwarzanek.ap p) p n : ℂ) =
      α ^ n + ((RHObwarzanek.ap p : ℂ) - α) ^ n := by
  obtain ⟨hs, hp, -⟩ := companion_root (RHObwarzanek.ap p) p α (by simpa using hroot)
  exact powerTrace_eq_power_sum _ _ _ _ hs hp n

/-- Kandydat na zliczenie qⁿ+1−Sₙ; nie utożsamia się go definicyjnie z punktami. -/
def candidateCount (a q : ℤ) (n : ℕ) : ℤ := q ^ n + 1 - powerTrace a q n

theorem candidateCount_zero (a q : ℤ) : candidateCount a q 0 = 0 := by
  norm_num [candidateCount, powerTrace]

theorem candidateCount_one (a q : ℤ) : candidateCount a q 1 = q + 1 - a := by
  simp [candidateCount, powerTrace]

/-- Tożsamość kandydata z wyrażeniem przez pierwiastki jest czysto algebraiczna. -/
theorem candidateCount_eq_roots (a q : ℤ) (α β : ℂ)
    (hsum : α + β = a) (hprod : α * β = q) (n : ℕ) :
    (candidateCount a q n : ℂ) = (q : ℂ) ^ n + 1 - α ^ n - β ^ n := by
  simp only [candidateCount, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_one,
    powerTrace_eq_power_sum a q α β hsum hprod n]
  ring

/-- Kandydat ma jawną rekurencję niejednorodną. -/
theorem candidateCount_recurrence (a q : ℤ) (n : ℕ) :
    candidateCount a q (n + 2) =
      a * candidateCount a q (n + 1) - q * candidateCount a q n +
        (q + 1 - a) * (q ^ (n + 1) + 1) := by
  simp only [candidateCount, powerTrace, pow_succ]
  ring

/-- Dokładna przesłanka, której potrzebuje rzeczywisty licznik punktów. -/
theorem eq_candidateCount_iff_recurrence (N : ℕ → ℤ) (a q : ℤ) :
    (∀ n, N n = candidateCount a q n) ↔
      N 0 = 0 ∧ N 1 = q + 1 - a ∧
      ∀ n, N (n + 2) = a * N (n + 1) - q * N n + (q + 1 - a) * (q ^ (n + 1) + 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [h, candidateCount_zero]
    · rw [h, candidateCount_one]
    · intro n
      simp only [h]
      exact candidateCount_recurrence a q n
  · rintro ⟨h0, h1, hs⟩ n
    induction n using Nat.twoStepInduction with
    | zero => simpa only [candidateCount_zero] using h0
    | one => simpa only [candidateCount_one] using h1
    | more n ih0 ih1 => rw [hs, ih0, ih1, ← candidateCount_recurrence]

/-- W stopniu 1 kandydat zgadza się z rzeczywistą definicją liczby punktów nad F_p. -/
theorem candidateCount_one_eq_base_points (p : ℕ) [Fact p.Prime] :
    candidateCount (RHObwarzanek.ap p) p 1 = (RHObwarzanek.liczbaPunktow p : ℤ) := by
  rw [candidateCount_one, RHObwarzanek.ap]
  ring

#print axioms powerTrace_eq_power_sum
#print axioms curve_power_sum_eq_trace
#print axioms eq_candidateCount_iff_recurrence
#print axioms candidateCount_one_eq_base_points

end LekcjaModulo.FrobeniusSlad
