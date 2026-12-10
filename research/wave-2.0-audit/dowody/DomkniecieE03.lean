import LekcjaModulo.ZanurzenieFraktal3D

namespace AudytWave2

open LekcjaModulo.ZanurzenieFraktal3D

/-- Każdy indeks skończonej wieży ma adres, również dla pustej listy
    podstaw. Podstawa zerowa daje pusty zbiór indeksów. -/
theorem adres_istnieje (ms : List ℕ) : Function.Surjective (@kodujSolenoid ms) := by
  induction ms with
  | nil =>
    intro i
    exact ⟨(), Fin.ext (by have := i.isLt; simp_all [kodujSolenoid])⟩
  | cons m ms ih =>
    intro i
    have hi : i.val < m * ms.prod := by simpa using i.isLt
    have hp : 0 < ms.prod := by
      by_contra! h
      have hz : ms.prod = 0 := by omega
      simp [hz] at hi
    let d : Fin m := ⟨i.val / ms.prod, (Nat.div_lt_iff_lt_mul hp).2 hi⟩
    let r : Fin ms.prod := ⟨i.val % ms.prod, Nat.mod_lt _ hp⟩
    obtain ⟨rest, hrest⟩ := ih r
    refine ⟨(d, rest), Fin.ext ?_⟩
    change d.val * ms.prod + (kodujSolenoid rest).val = i.val
    rw [hrest]
    exact Nat.div_add_mod' _ _

/-- Pełna bijekcja kodowania dyskretnych adresów dla każdej listy podstaw. -/
theorem adres_bijekcja (ms : List ℕ) : Function.Bijective (@kodujSolenoid ms) :=
  ⟨kodowanieSolenoidu_bijekcja ms, adres_istnieje ms⟩

#print axioms adres_bijekcja

end AudytWave2
