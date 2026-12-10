/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sfera Hopfa–Focka S³, orbitale elektronów i Tablica Mendelejewa

Formalizacja dla Księgi VII Wydania Przyczynowego:
1. Rzut stereograficzny Focka przestrzeni pędów `ℝ³` na sferę jednostkową `S³ ⊂ ℝ⁴`.
2. Liczba orbitali w `n`-tej powłoce (`∑_{l < n} (2l + 1) = n²`) oraz tożsamość wymiaru
   harmonik hipersferycznych na `S³`: `choose (k + 3) 3 = choose (k + 1) 3 + (k + 1)²`.
3. Antysymetria funkcji falowej dwóch cząstek (zakaz Pauliego).
4. Pojemność zamkniętych powłok z podwojeniem spinorowym: `2n²` (`2, 8, 18, 32, 50`).
5. Reguła ekranowania `(n + l, n)` generująca wszystkie podpowłoki od `1s` do `7p`,
   dokładne długości okresów `[2, 8, 8, 18, 18, 32, 32]` oraz gazy szlachetne
   `[2, 10, 18, 36, 54, 86, 118]`.
-/

set_option autoImplicit false

namespace LekcjaModulo.AtomyMendelejew

open Finset

/-! ## 1. Rzut stereograficzny Focka `ℝ³ → S³` -/

/-- Odwzorowanie Focka z przestrzeni pędów `p = (p₁, p₂, p₃) ∈ ℝ³` i skali `p₀`
na czterowymiarową współrzędną na sferze Hopfa `S³ ⊂ ℝ⁴`. -/
noncomputable def rzutFockaS3 (p : ℝ × ℝ × ℝ) (p0 : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let d := p0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  (2 * p0 * p.1 / d,
   2 * p0 * p.2.1 / d,
   2 * p0 * p.2.2 / d,
   (p0 ^ 2 - (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) / d)

/-- Obraz dowolnego pędu `p ∈ ℝ³` przy skali `p₀ ≠ 0` leży dokładnie na sferze
jednostkowej `u₁² + u₂² + u₃² + u₄² = 1`. -/
theorem rzutFocka_lezy_na_S3 (p : ℝ × ℝ × ℝ) (p0 : ℝ) (hp0 : p0 ≠ 0) :
    let u := rzutFockaS3 p p0
    u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2 = 1 := by
  dsimp only [rzutFockaS3]
  have hp0_sq : 0 < p0 ^ 2 := sq_pos_of_ne_zero hp0
  have hd_pos : 0 < p0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
  have hd : p0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≠ 0 := hd_pos.ne'
  field_simp [hd]
  ring

/-! ## 2. Liczba orbitali i wymiar harmonik sfery `S³` -/

/-- Suma orbitali magnetycznych po poziomach momentów pędu `0 ≤ l < n` wynosi dokładnie `n²`. -/
theorem liczba_orbitali_S3_eq_kwadrat (n : ℕ) :
    ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Addytywna tożsamość wymiarów przestrzeni wielomianów harmonicznych stopnia `k` w `ℝ⁴`:
różnica wymiarów wielomianów jednorodnych stopnia `k` i `k - 2` wynosi zawsze `(k + 1)²`. -/
theorem choose_add_three_three (k : ℕ) :
    Nat.choose (k + 3) 3 = Nat.choose (k + 1) 3 + (k + 1) ^ 2 := by
  have hpas : ∀ m : ℕ, Nat.choose (m + 2) 2 = Nat.choose m 2 + 2 * m + 1 := by
    intro m
    calc
      Nat.choose (m + 2) 2 = Nat.choose (m + 1) 1 + Nat.choose (m + 1) 2 := by
        rw [Nat.choose_succ_succ (m + 1) 1, Nat.add_comm]
      _ = (m + 1) + (Nat.choose m 1 + Nat.choose m 2) := by
        rw [Nat.choose_one_right, Nat.choose_succ_succ m 1]
      _ = (m + 1) + (m + Nat.choose m 2) := by rw [Nat.choose_one_right]
      _ = Nat.choose m 2 + 2 * m + 1 := by ring
  induction k with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, Nat.choose_succ_succ (m + 3) 2]
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, Nat.choose_succ_succ (m + 1) 2]
    rw [ih, hpas (m + 1)]
    ring

/-- Wymiar przestrzeni harmonik hipersferycznych stopnia `k` na `S³` w postaci wielomianowej:
dla `k = n - 1` (`n ≥ 1`) daje `n²` stanów. -/
theorem wymiar_harmonicznych_S3_eq_kwadrat (k : ℕ) :
    (k + 3) * (k + 2) * (k + 1) = (k + 1) * k * (k - 1) + 6 * (k + 1) ^ 2 := by
  cases k with
  | zero => norm_num
  | succ m =>
    simp only [Nat.succ_sub_one]
    ring

/-! ## 3. Zakaz Pauliego i pojemność powłok `2n²` -/

/-- Antysymetryzacja iloczynu dwóch stanów jednocząstkowych zmienia znak przy zamianie
argumentów, a przy próbie obsadzenia tego samego stanu `ψ₁ = ψ₂` znika tożsamościowo. -/
theorem zakaz_pauliego_antysymetria {α β : Type*} [CommRing β]
    (ψ₁ ψ₂ : α → β) (x₁ x₂ : α) :
    (ψ₁ x₂ * ψ₂ x₁ - ψ₂ x₂ * ψ₁ x₁ = -(ψ₁ x₁ * ψ₂ x₂ - ψ₂ x₁ * ψ₁ x₂)) ∧
    (ψ₁ x₁ * ψ₁ x₂ - ψ₁ x₁ * ψ₁ x₂ = 0) := by
  constructor <;> ring

/-- Pojemność `n`-tej powłoki po uwzględnieniu dwóch kierunków spinora (`2 · ∑ (2l + 1)`). -/
def pojemnoscPowloki (n : ℕ) : ℕ :=
  2 * ∑ l ∈ Finset.range n, (2 * l + 1)

/-- Każda zamknięta powłoka `n` mieści dokładnie `2n²` elektronów. -/
theorem pojemnoscPowloki_eq_2n_kw (n : ℕ) :
    pojemnoscPowloki n = 2 * n ^ 2 := by
  unfold pojemnoscPowloki
  rw [liczba_orbitali_S3_eq_kwadrat]

/-- Pierwsze pięć zamkniętych powłok ma pojemności `2, 8, 18, 32, 50`. -/
theorem pojemnosci_pieciu_powlok :
    ([1, 2, 3, 4, 5] : List ℕ).map pojemnoscPowloki = [2, 8, 18, 32, 50] := by
  decide

/-! ## 4. Reguła `(n + l, n)` i pełna Tablica Mendelejewa (`Z = 1..118`) -/

/-- Podpowłoka opisana główną liczbą kwantową `n` (piętro na `S³`) i orbitalną `l`
    jako para `(n, l) : ℕ × ℕ` (bez własnej deklaracji `structure`). -/
abbrev Podpowloka := ℕ × ℕ

/-- Główna liczba kwantowa `n` podpowłoki `(n, l)`. -/
def Podpowloka.n (s : Podpowloka) : ℕ := s.1

/-- Orbitalna liczba kwantowa `l` podpowłoki `(n, l)`. -/
def Podpowloka.l (s : Podpowloka) : ℕ := s.2

/-- Pojemność podpowłoki z podwojeniem spinorowym: `2(2l + 1)`. -/
def Podpowloka.pojemnosc (s : Podpowloka) : ℕ :=
  2 * (2 * s.2 + 1)

/-- Klucz porządku Madelunga–Kleczkowskiego: mniejsze `n + l`, przy remisie mniejsze `n`. -/
def leKluczMadelunga (a b : Podpowloka) : Bool :=
  a.1 + a.2 < b.1 + b.2 || (a.1 + a.2 == b.1 + b.2 && a.1 ≤ b.1)

/-- Wstawienie podpowłoki z zachowaniem porządku Madelunga. -/
def wstawPodpowloke (x : Podpowloka) : List Podpowloka → List Podpowloka
  | [] => [x]
  | y :: ys => if leKluczMadelunga x y then x :: y :: ys else y :: wstawPodpowloke x ys

/-- Sortowanie listy podpowłok według klucza `(n + l, n)`. -/
def sortujPodpowloki : List Podpowloka → List Podpowloka
  | [] => []
  | x :: xs => wstawPodpowloke x (sortujPodpowloki xs)

/-- Zbiór dopuszczalnych podpowłok dla pierwszych siedmiu pięter (`1 ≤ n ≤ 7`, `l < n`,
`n + l ≤ 8`). -/
def dopuszczalnePodpowloki : List Podpowloka :=
  (List.range 7).flatMap fun i =>
    let n := i + 1
    ((List.range n).filter fun l => n + l ≤ 8).map fun l => ⟨n, l⟩

/-- Podpowłoki ułożone rosnąco według energii ekranowania `(n + l, n)`. -/
def podpowlokiPosortowane : List Podpowloka :=
  sortujPodpowloki dopuszczalnePodpowloki

/-- Podział ciągu podpowłok na okresy Mendelejewa: każdy nowy okres otwiera
stan `s` (`l = 0`). -/
def zbierzOkresy (biezacy : List Podpowloka) : List Podpowloka → List (List Podpowloka)
  | [] => if biezacy.isEmpty then [] else [biezacy]
  | s :: ss =>
    if s.2 == 0 then
      if biezacy.isEmpty then zbierzOkresy [s] ss
      else biezacy :: zbierzOkresy [s] ss
    else zbierzOkresy (biezacy ++ [s]) ss

/-- Siedem okresów Tablicy Mendelejewa wyznaczonych automatycznie z reguły `(n + l, n)`. -/
def okresyMendelejewa : List (List Podpowloka) :=
  zbierzOkresy [] podpowlokiPosortowane

/-- Sumy pojemności podpowłok w kolejnych okresach. -/
def dlugosciOkresow : List ℕ :=
  okresyMendelejewa.map fun okres => (okres.map Podpowloka.pojemnosc).sum

/-- Sumy częściowe listy liczb naturalnych. -/
def sumyCzesciowe (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x) :: sumyCzesciowe (acc + x) xs

/-- Dokładna kolejność 19 podpowłok od `1s` do `7p` wychodzi samoczynnie z `(n + l, n)`. -/
theorem kolejnosc_podpowlok_madelunga :
    podpowlokiPosortowane =
      [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨4, 0⟩, ⟨3, 2⟩, ⟨4, 1⟩, ⟨5, 0⟩, ⟨4, 2⟩,
       ⟨5, 1⟩, ⟨6, 0⟩, ⟨4, 3⟩, ⟨5, 2⟩, ⟨6, 1⟩, ⟨7, 0⟩, ⟨5, 3⟩, ⟨6, 2⟩, ⟨7, 1⟩] := by
  decide

/-- Siedem okresów Tablicy Mendelejewa ma długości dokładnie `[2, 8, 8, 18, 18, 32, 32]`. -/
theorem dlugosci_okresow_mendelejewa :
    dlugosciOkresow = [2, 8, 8, 18, 18, 32, 32] := by
  decide

/-- Wzór zamknięty długości `k`-tego okresu (`1 ≤ k ≤ 7`): `2 · ((k + 2) / 2)²`. -/
theorem wzor_okresu_mendelejewa :
    ([1, 2, 3, 4, 5, 6, 7] : List ℕ).map (fun k => 2 * ((k + 2) / 2) ^ 2) =
      dlugosciOkresow := by
  decide

/-- Zamknięcie kolejnych siedmiu okresów daje dokładnie liczby atomowe gazów szlachetnych:
`2 (He), 10 (Ne), 18 (Ar), 36 (Kr), 54 (Xe), 86 (Rn), 118 (Og)`. -/
theorem liczby_atomowe_gazow_szlachetnych :
    sumyCzesciowe 0 dlugosciOkresow = [2, 10, 18, 36, 54, 86, 118] := by
  decide

end LekcjaModulo.AtomyMendelejew

open LekcjaModulo.AtomyMendelejew in
section
#print axioms rzutFocka_lezy_na_S3
#print axioms liczba_orbitali_S3_eq_kwadrat
#print axioms choose_add_three_three
#print axioms wymiar_harmonicznych_S3_eq_kwadrat
#print axioms zakaz_pauliego_antysymetria
#print axioms pojemnoscPowloki_eq_2n_kw
#print axioms pojemnosci_pieciu_powlok
#print axioms kolejnosc_podpowlok_madelunga
#print axioms dlugosci_okresow_mendelejewa
#print axioms wzor_okresu_mendelejewa
#print axioms liczby_atomowe_gazow_szlachetnych
end
