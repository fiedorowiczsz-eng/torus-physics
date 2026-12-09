/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Arytmetyka obiegów dla Księgi II (CRT, naszyjnik Fermata, nici wzajemności)

Formalizacja twierdzeń klasycznych z Dodatku F (`F.5`, `F.8`, `F.10`) w Wydaniu Przyczynowym:
1. Izomorfizm pierścieniowy CRT `ZMod (m * n) ≃+* ZMod m × ZMod n`
   oraz rozpad wspólnych obiegów na `gcd m n` pętli o długości `lcm m n` (`3×5` vs `4×6`).
2. Małe Twierdzenie Fermata z obracania naszyjnika o `p` koralikach (`a^p ≡ a [mod p]`)
   oraz jawny kontrprzykład złożonej szóstki (`2^6 - 2 = 62`, niepodzielne przez `6`).
3. Prawo wzajemności reszt kwadratowych z przekątnej nici `q / p` na obwarzanku Eisensteina
   oraz dokładny przykład dla pary `(5, 7)` (`3 + 3 = 6`).
-/

set_option autoImplicit false

namespace LekcjaModulo.ArytmetykaObiegow

open scoped BigOperators

/-! ## 1. Chińskie Twierdzenie o Resztach jako wieża obiegów bez przeniesień (`F.5`) -/

/-- Równoważność pierścieniowa wieży dwóch względnie pierwszych tarcz zegara (`CRT`). -/
def crtObwarzanek {m n : ℕ} (h : Nat.Coprime m n) : ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- Na względnie pierwszych tarczach `m` i `n` odwzorowanie do iloczynu dwóch obiegów
jest bijekcją i zachowuje jednocześnie dodawanie oraz mnożenie bez przeniesień. -/
theorem crt_obwarzanek_izomorfizm {m n : ℕ} (h : Nat.Coprime m n)
    (a b : ZMod (m * n)) :
    Function.Bijective (crtObwarzanek h) ∧
    crtObwarzanek h (a + b) = crtObwarzanek h a + crtObwarzanek h b ∧
    crtObwarzanek h (a * b) = crtObwarzanek h a * crtObwarzanek h b :=
  ⟨(crtObwarzanek h).bijective, map_add _ a b, map_mul _ a b⟩

/-- Rozpad dyskretnego obwarzanka `m × n` na `gcd m n` osobnych pętli długości `lcm m n`:
przykład `3 × 5` (`1` pętla `15` punktów) wobec `4 × 6` (`2` pętle po `12`). -/
theorem crt_rozpad_na_petle (m n : ℕ) :
    Nat.gcd m n * Nat.lcm m n = m * n ∧
    (Nat.gcd 3 5 = 1 ∧ Nat.lcm 3 5 = 15) ∧
    (Nat.gcd 4 6 = 2 ∧ Nat.lcm 4 6 = 12) := by
  refine ⟨Nat.gcd_mul_lcm m n, by decide, by decide⟩

/-! ## 2. Małe Twierdzenie Fermata z naszyjnika (`F.8`) -/

/-- Małe twierdzenie Fermata: dla każdej liczby pierwszej `p` i liczby `a`,
`a^p ≡ a (mod p)`, co odpowiada dzieleniu niejednorodnych naszyjników na paczki po `p`. -/
theorem male_twierdzenie_fermata_naszyjnik (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    (a : ZMod p) ^ p = a ∧ p ∣ a ^ p - a := by
  have hpow : (a : ZMod p) ^ p = (a : ZMod p) := ZMod.pow_card (a : ZMod p)
  refine ⟨hpow, ?_⟩
  have hle : a ≤ a ^ p := Nat.le_self_pow hp.out.ne_zero a
  have hz : ((a ^ p - a : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, hpow, sub_self]
  exact (ZMod.natCast_eq_zero_iff (a ^ p - a) p).mp hz

/-- Kontrprzykład złożonej szóstki: dla `6` koralików w `2` kolorach zostaje `62` naszyjniki,
które nie dzielą się równo na paczki po `6` (występuje naszyjnik okresu `2`). -/
theorem fermat_naszyjnik_kontrprzyklad_6 :
    2 ^ 6 - 2 = 62 ∧ ¬ (6 ∣ 2 ^ 6 - 2) := by
  decide

/-! ## 3. Prawo wzajemności reszt kwadratowych z nici na obwarzanku (`F.10`) -/

/-- Geometryczny podział punktów kratki prostokąta `(p/2) × (q/2)` przez przekątną `q/p`
oraz wynikające z niego prawo wzajemności reszt kwadratowych (Gauss 1801, Eisenstein 1844). -/
theorem eisenstein_podzial_nici_obwarzanka {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    (∑ a ∈ Finset.Ico 1 (p / 2).succ, a * q / p) +
        (∑ a ∈ Finset.Ico 1 (q / 2).succ, a * p / q) = p / 2 * (q / 2) ∧
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) :=
  ⟨ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q (ZMod.prime_ne_zero p q hpq),
    legendreSym.quadratic_reciprocity hp hq hpq⟩

/-- Przykład nici `7/5` w prostokącie `2 × 3`: trzy punkty pod przekątną i trzy nad nią. -/
theorem eisenstein_przyklad_5_7 :
    (∑ a ∈ Finset.Ico 1 3, a * 7 / 5) = 3 ∧
    (∑ a ∈ Finset.Ico 1 4, a * 5 / 7) = 3 ∧
    3 + 3 = (5 / 2) * (7 / 2) := by
  decide

end LekcjaModulo.ArytmetykaObiegow

open LekcjaModulo.ArytmetykaObiegow in
section
#print axioms crt_obwarzanek_izomorfizm
#print axioms crt_rozpad_na_petle
#print axioms male_twierdzenie_fermata_naszyjnik
#print axioms fermat_naszyjnik_kontrprzyklad_6
#print axioms eisenstein_podzial_nici_obwarzanka
#print axioms eisenstein_przyklad_5_7
end
