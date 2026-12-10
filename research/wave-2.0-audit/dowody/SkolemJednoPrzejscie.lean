import TorusPhysics.Branch1_CarryFree.SkolemSL2Z

namespace AudytWave2

/-- Skanuje kolejne stany. Licznik jest liczbą pozostałych pozycji. -/
def zeroPrzed (krok : ℤ × ℤ → ℤ × ℤ) : ℕ → ℤ × ℤ → Bool
  | 0, _ => false
  | n + 1, z => if z.1 = 0 then true else zeroPrzed krok n (krok z)

theorem zeroPrzed_iff (krok : ℤ × ℤ → ℤ × ℤ) (n : ℕ) (z : ℤ × ℤ) :
    zeroPrzed krok n z = true ↔ ∃ i < n, ((krok^[i]) z).1 = 0 := by
  induction n generalizing z with
  | zero => simp [zeroPrzed]
  | succ n ih =>
    by_cases hz : z.1 = 0
    · simp only [zeroPrzed, ite_eq_left hz, true_iff]
      exact ⟨0, Nat.zero_lt_succ _, hz⟩
    · simp only [zeroPrzed, ite_eq_right hz, ih]
      constructor
      · rintro ⟨i, hi, hzero⟩
        exact ⟨i+1, Nat.succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using hzero⟩
      · rintro ⟨i, hi, hzero⟩
        cases i with
        | zero => exact (hz hzero).elim
        | succ i =>
          exact ⟨i, Nat.lt_of_succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using hzero⟩

open LekcjaModulo.SkolemDomino

/-- Jednoprzebiegowa wersja certyfikowanej procedury z Wave 2.0. -/
def czyZeroLiniowo (a b u₀ u₁ : ℤ) : Bool :=
  zeroPrzed (LekcjaModulo.GrafPokrycWynikan.krokPetliRekurencyjnej b a)
    (granicaSkolem2 a b u₀ u₁ + 1) (u₀, u₁)

theorem ten_sam_test (a b u₀ u₁ : ℤ) :
    czyZeroLiniowo a b u₀ u₁ = czyZeroSkolemSL2Z a b u₀ u₁ := by
  apply Bool.eq_iff_iff.mpr
  rw [czyZeroLiniowo, zeroPrzed_iff, czyZeroSkolemSL2Z, List.any_eq_true]
  simp only [List.mem_range, beq_iff_eq]

theorem skolem_jeden_przebieg_iff (a b : ℤ) (hb : b = 1 ∨ b = -1) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    czyZeroLiniowo a b (u 0) (u 1) = true ↔ ∃ n, u n = 0 := by
  rw [ten_sam_test]
  exact czyZeroSkolemSL2Z_iff a b hb u hrec

#print axioms skolem_jeden_przebieg_iff

end AudytWave2
