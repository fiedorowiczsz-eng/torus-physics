/-
# Pętla n ogniw z pół obrotu frustracji (rozdz. 14 i 16 „Lekcji modulo”, 22.11.2026)

Luka 🧱 z rozdz. 14 (szkic.md, l. 1706: „najlepszy kompromis na pętli z n połączeniami, gdy pętla
dokłada pół obrotu, to n razy kosinus 1/(2n) obrotu … Ogólnego dowodu tego wzoru jeszcze nie
mam”) i z `odratowanie.md` #125. Ten plik ją zamyka.

**Obraz.** Pętla z n ogniw (połączeń). Na ogniwie i stoi relacja faz αᵢ: o ile jedna wskazówka
wyprzedza sąsiednią. Ogniwo chce, żeby wskazówki stały zgodnie; jego zgodność mierzy cos αᵢ
(1 przy zgodzie, −1 naprzeciw). Pętla dokłada pół obrotu (holonomia ½): po obejściu relacje
sumują się do pół obrotu modulo pełny obrót, Σαᵢ = π + 2π·m (pełny obrót to 2π, pół obrotu
to π). Wszystkich ogniw naraz nie da się zadowolić: to frustracja.

**Wynik.** Najlepszy kompromis to rozłożyć pół obrotu po równo: każde ogniwo bierze 1/(2n)
obrotu, czyli π/n, a łączna zgodność wynosi n·cos(π/n); więcej się nie da (`petla_n_cos_le_mod`,
`petla_n_cos_le`; równość `petla_n_cos_rowne`; maksimum `petla_n_max`).
* n = 3: 3·cos(⅙ obrotu) = 3/2 (`petla_3`). To trzy wskazówki z rozdz. 16. Koszt Σ(1 + cos) ≥ 3/2
  z `V_16_4` liczy wariant, w którym każda para woli stać naprzeciw (⚙, szkic rozdz. 16); po
  przesunięciu każdego ogniwa o pół obrotu to ta sama pętla z holonomią ½, bo trzy połówki to
  półtora obrotu, czyli pół obrotu modulo pełny obrót (`petla_3_daje_koszt`). Przy parzystym n
  takie przesunięcie nie frustruje: n połówek to całe obroty.
* n = 4: 4·cos(⅛ obrotu) = 2√2 (`petla_4`). To gra Ani i Bartka z rozdz. 14: kosinusowa granica
  Cirelsona `chsh_cos_le` jest pętlą czterech ogniw (`petla_4_daje_chsh`).
* Ostry odczyt: każde ogniwo stoi albo zgodnie, albo naprzeciw (znak εᵢ = ±1); pętla dokłada pół
  obrotu dokładnie wtedy, gdy iloczyn znaków to −1. Wtedy całe pół obrotu płaci jedno ogniwo:
  Σεᵢ ≤ n − 2 (`petla_n_znaki`), z równością przy jednym ogniwie naprzeciw
  (`petla_n_znaki_rowne`); dla n = 4 to granica 2 gotowych planów z rozdz. 14. Dla n ≥ 3
  rozłożenie po równo wygrywa: n − 2 < n·cos(π/n) (`petla_n_znaki_lt`); dla n = 2 oba dają 0.

**Kto to znał** ✅. To, do czego doszliśmy, to łańcuchowe nierówności Bella: S. L. Braunstein,
C. M. Caves, *Wringing out better Bell inequalities*, Annals of Physics 202 (1990) 22. Dla pętli
2N ustawień (N po każdej stronie) gotowe plany dają najwyżej 2N − 2, a pary splątane z korelacją
cos(α − β) dają 2N·cos(π/(2N)): to n − 2 i n·cos(π/n) dla n = 2N. Nieparzysta pętla wskazówek
to frustracja geometryczna (Wannier 1950, Toulouse 1977).

**Dowód** (szkic koordynatora; tu sprawdzony w całości):
1. Redukcja (`petla_n_cos_le_mod`): każdy kąt zastępujemy resztą βᵢ ∈ (−π, π] (to samo cos);
   Σβᵢ jest nieparzystą wielokrotnością π, więc |Σβᵢ| ≥ π, a xᵢ = |βᵢ| ∈ [0, π] mają Σxᵢ ≥ π
   i cos xᵢ = cos αᵢ.
2. n ≥ 4 (`rdzen`): punkt styczności x₀ = π/n ≤ π/4 i styczna cos x ≤ cos x₀ − sin x₀·(x − x₀)
   na całym [0, π] (`styczna`). Na [0, π/2] z wklęsłości (`styczna_wklesla`, przez
   d·cos d ≤ sin d); na [π/2, π] styczna w x₀ leży nad styczną w π/4, a ta nad cięciwą
   −(2/π)(x − π/2), nad którą leży kosinus (nierówność Jordana); zostaje widełka
   (√2/2)·(3π/4 − 1) ≤ 1 (π < 3,15 i √2/2 < 0,71). Suma stycznych daje
   n·cos x₀ − sin x₀·(Σxᵢ − π) ≤ n·cos x₀. Dla x₀ = π/3 styczna zawodzi w x = π
   (cos(π/3) − sin(π/3)·2π/3 < −1), dlatego:
3. n = 3 przez sumę kwadratów jak w `V_16_4`:
   3 − 2cos a − 2cos b + 2cos(a + b) = (1 − cos a − cos b)² + (sin a − sin b)²;
   n = 2: cos a + cos(π − a) = 0; n = 1: cos π = −1; n = 0: 0 ≤ 0.
4. Ostry odczyt: gdyby żaden znak nie był −1, iloczyn byłby 1; jedno −1, reszta ≤ 1.

**Zrobione:** wszystkie trzy priorytety zadania naraz: dowolne kąty rzeczywiste i warunek tylko
modulo pełny obrót (Σαᵢ = π + 2π·m, m ∈ ℤ). Twierdzenie zachodzi dla każdego n; założenie n ≥ 2
z książki okazało się zbędne (n = 0 i n = 1 są trywialne).

**Czego tu NIE dowodzimy:** że n·cos(π/n) to maksimum wszystkich strategii kwantowych w grze
łańcuchowej. Tu jest maksimum sumy kosinusów po kątach (korelacja cos(α − β) przyjęta jako dana,
jak w `IV_14_7b`). Dla n = 4 granicę wszystkich strategii daje twierdzenie Cirelsona `IV_14_7a`;
dla pętli 2N to osobne twierdzenie (S. Wehner, Phys. Rev. A 73 (2006) 022110 ⟦źr.: sprawdzić⟧).

Zasada 11: bez `Float`; arytmetyka dokładna (ℝ, ℤ z dowodami; π i √2 tylko przez wymierne
widełki). Bez `sorry`, `admit`, własnych `axiom`, `native_decide`. Na końcu `#print axioms`.
Cudze pliki Lean nie są edytowane; tylko importowane (`Czesc4`, `Czesc5`, dla dwóch twierdzeń
o spójności na końcu pliku).
-/
import LekcjaModulo.Czesc4
import LekcjaModulo.Czesc5
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open Real

namespace LekcjaModulo.PetlaN

/-! ## Styczna do kosinusa -/

/-- `d · cos d ≤ sin d` na `[0, π/2]` (to samo co `d ≤ tg d`; w `π/2` obie strony to 0 i 1). -/
lemma x_cos_le_sin {d : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ π / 2) : d * cos d ≤ sin d := by
  rcases h2.lt_or_eq with hlt | heq
  · have hc : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
    have ht := le_tan h0 hlt
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact ht
  · rw [heq, cos_pi_div_two, sin_pi_div_two]; norm_num

/-- **Styczna w części wklęsłej.** Dla `x₀, x ∈ [0, π/2]`:
`cos x ≤ cos x₀ − sin x₀ · (x − x₀)`. Z `d = x − x₀` to `cos x₀ (1 − cos d) ≥ sin x₀ (d − sin d)`:
dla `d ≤ 0` obie strony mają dobre znaki; dla `d > 0` mnożymy przez `sin d > 0` i korzystamy
z `cos x ≥ 0` (czyli `sin x₀ sin d ≤ cos x₀ cos d`) oraz `d cos d ≤ sin d`. -/
lemma styczna_wklesla {x₀ x : ℝ} (h0 : 0 ≤ x₀) (h2 : x₀ ≤ π / 2) (hx0 : 0 ≤ x)
    (hx2 : x ≤ π / 2) : cos x ≤ cos x₀ - sin x₀ * (x - x₀) := by
  have hπ := pi_pos
  have hc0 : 0 ≤ cos x₀ := cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
  have hs0 : 0 ≤ sin x₀ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hcx : cos x = cos x₀ * cos (x - x₀) - sin x₀ * sin (x - x₀) := by
    rw [← cos_add]; congr 1; ring
  have hcxn : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith, hx2⟩
  set d := x - x₀ with hd
  rw [hcx] at hcxn ⊢
  rcases le_or_gt d 0 with hneg | hpos
  · have h1 : d ≤ sin d := le_sin hneg
    have h2' : cos d ≤ 1 := cos_le_one d
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr h2'), mul_nonneg hs0 (sub_nonneg.mpr h1)]
  · have hdπ : d ≤ π / 2 := by linarith
    have hsd : 0 < sin d := sin_pos_of_pos_of_lt_pi hpos (by linarith)
    have hle : sin d ≤ d := sin_le hpos.le
    have htan : d * cos d ≤ sin d := x_cos_le_sin hpos.le hdπ
    have key : 0 ≤ sin d * (cos x₀ * (1 - cos d) - sin x₀ * (d - sin d)) := by
      nlinarith [mul_nonneg hcxn (sub_nonneg.mpr hle), mul_nonneg hc0 (sub_nonneg.mpr htan)]
    have hG : 0 ≤ cos x₀ * (1 - cos d) - sin x₀ * (d - sin d) := by
      by_contra hcon
      have := mul_neg_of_pos_of_neg hsd (lt_of_not_ge hcon)
      linarith
    nlinarith

/-- **Styczna na całym `[0, π]`** dla punktu styczności `x₀ ∈ [0, π/4]` (⅛ obrotu):
`cos x ≤ cos x₀ − sin x₀ · (x − x₀)`. Na `[π/2, π]` styczna w `x₀` leży nad styczną w `π/4`
(w `π/4` z wklęsłości, dalej, bo `sin x₀ ≤ sin (π/4)`), styczna w `π/4` leży nad cięciwą
`−(2/π)(x − π/2)` (widełka `(√2/2)(3π/4 − 1) ≤ 1`), a cięciwa nad kosinusem (nierówność Jordana
`Real.mul_le_sin`). Dla `x₀ = π/3` to zdanie jest fałszywe w `x = π`. -/
lemma styczna {x₀ x : ℝ} (h0 : 0 ≤ x₀) (h4 : x₀ ≤ π / 4) (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    cos x ≤ cos x₀ - sin x₀ * (x - x₀) := by
  have hπ := pi_pos
  rcases le_or_gt x (π / 2) with hx2 | hx2
  · exact styczna_wklesla h0 (by linarith) hx0 hx2
  · have hA : cos (π / 4) ≤ cos x₀ - sin x₀ * (π / 4 - x₀) :=
      styczna_wklesla h0 (by linarith) (by positivity) (by linarith)
    have hB : sin x₀ ≤ sin (π / 4) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h4
    rw [cos_pi_div_four] at hA
    rw [sin_pi_div_four] at hB
    have hJ : 2 / π * (x - π / 2) ≤ sin (x - π / 2) := mul_le_sin (by linarith) (by linarith)
    rw [sin_sub_pi_div_two] at hJ
    have hr2 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hr0 : 0 < √2 / 2 := by positivity
    have hr71 : √2 / 2 < 0.71 := by nlinarith
    have hπ315 := pi_lt_d2
    have hπ3 := pi_gt_three
    set r := √2 / 2 with hr
    set u := 2 / π * (x - π / 2) with hu
    have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (by norm_num) hπ.le) (by linarith)
    have hu1 : u ≤ 1 := by
      calc u = 2 / π * (x - π / 2) := rfl
        _ ≤ 2 / π * (π / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := by field_simp
    have hxu : x = π / 2 * (1 + u) := by rw [hu]; field_simp; ring
    have hstep : r - r * (x - π / 4) ≤ cos x₀ - sin x₀ * (x - x₀) := by
      have : sin x₀ * (x - π / 4) ≤ r * (x - π / 4) :=
        mul_le_mul_of_nonneg_right hB (by linarith)
      nlinarith
    have hnum : r * (3 * π / 4 - 1) ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr71.le) (by linarith : (0 : ℝ) ≤ 3 * π / 4 - 1)]
    have hfin : -u ≤ r - r * (x - π / 4) := by
      rw [hxu]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu1)
          (mul_nonneg hr0.le (by linarith : (0 : ℝ) ≤ 1 - π / 4)),
        mul_nonneg hu0 (sub_nonneg.mpr hnum)]
    linarith

/-- **Rdzeń dla n ≥ 4.** Jeśli `xᵢ ∈ [0, π]` i `Σ xᵢ ≥ π`, to `Σ cos xᵢ ≤ n · cos (π/n)`:
suma stycznych w `π/n` daje `n·cos(π/n) − sin(π/n)·(Σxᵢ − π)`. To priorytet (i) zadania,
nawet z warunkiem `Σ xᵢ ≥ π` zamiast `Σ xᵢ = π`. -/
lemma rdzen {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxπ : ∀ i, x i ≤ π)
    (hsum : π ≤ ∑ i, x i) : ∑ i, cos (x i) ≤ n * cos (π / n) := by
  have hπ := pi_pos
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx₀0 : 0 ≤ π / n := by positivity
  have hx₀4 : π / n ≤ π / 4 := div_le_div_of_nonneg_left hπ.le (by norm_num) hn4
  have hnx : (n : ℝ) * (π / n) = π := by field_simp
  have hs0 : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi hx₀0 (by linarith)
  calc ∑ i, cos (x i) ≤ ∑ i, (cos (π / n) - sin (π / n) * (x i - π / n)) :=
        Finset.sum_le_sum fun i _ => styczna hx₀0 hx₀4 (hx0 i) (hxπ i)
    _ = n * cos (π / n) - sin (π / n) * (∑ i, x i - n * (π / n)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ n * cos (π / n) := by rw [hnx]; nlinarith

/-! ## Twierdzenie główne: pętla n ogniw z holonomią ½ -/

/-- **Pętla n ogniw, warunek modulo pełny obrót** (rozdz. 14, l. 1706; `odratowanie.md` #125).
Relacje faz `αᵢ` na ogniwach pętli, która dokłada pół obrotu modulo pełny obrót
(`Σ αᵢ = π + 2π·m`): łączna zgodność `Σ cos αᵢ` nie przekracza `n · cos (π/n)`
(`π/n` = 1/(2n) obrotu). Kąty dowolne rzeczywiste, `n` dowolne (`n = 0`: `0 ≤ 0`; `n = 1`:
`cos π = −1`; `n = 2`: suma 0; `n = 3`: suma kwadratów; `n ≥ 4`: redukcja i `rdzen`). -/
theorem petla_n_cos_le_mod {n : ℕ} (α : Fin n → ℝ) (m : ℤ) (h : ∑ i, α i = π + 2 * π * m) :
    ∑ i, cos (α i) ≤ n * cos (π / n) := by
  have hπ := pi_pos
  obtain rfl | rfl | rfl | rfl | h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · simp
  · rw [Fin.sum_univ_one] at h ⊢
    rw [h, show π + 2 * π * (m : ℝ) = π + m * (2 * π) by ring, cos_add_int_mul_two_pi]
    simp
  · rw [Fin.sum_univ_two] at h ⊢
    have h1 : α 1 = π - α 0 + m * (2 * π) := by linarith
    rw [h1, cos_add_int_mul_two_pi, cos_pi_sub]
    norm_num
  · rw [Fin.sum_univ_three] at h ⊢
    have h2 : α 2 = π - (α 0 + α 1) + m * (2 * π) := by linarith
    rw [h2, cos_add_int_mul_two_pi, cos_pi_sub, cos_add]
    norm_num [cos_pi_div_three]
    nlinarith [sq_nonneg (1 - cos (α 0) - cos (α 1)), sq_nonneg (sin (α 0) - sin (α 1)),
      sin_sq_add_cos_sq (α 0), sin_sq_add_cos_sq (α 1)]
  · -- reszty βᵢ ∈ (−π, π]: to samo cos, a Σβᵢ to nieparzysta wielokrotność π
    have hred : ∀ i, ∃ (b : ℝ) (j : ℤ), b = α i - j * (2 * π) ∧ -π < b ∧ b ≤ π := fun i =>
      ⟨toIocMod two_pi_pos (-π) (α i), toIocDiv two_pi_pos (-π) (α i),
        by rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul],
        (toIocMod_mem_Ioc two_pi_pos (-π) (α i)).1,
        by linarith [(toIocMod_mem_Ioc two_pi_pos (-π) (α i)).2]⟩
    choose β k hβ hlo hhi using hred
    have hcos : ∀ i, cos |β i| = cos (α i) := fun i => by
      rw [cos_abs, hβ i, cos_sub_int_mul_two_pi]
    have habs : ∀ i, |β i| ≤ π := fun i => abs_le.mpr ⟨(hlo i).le, hhi i⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = m - ∑ i, k i := ⟨_, rfl⟩
    have hsumβ : ∑ i, β i = π * (1 + 2 * (N : ℝ)) := by
      simp only [hβ, Finset.sum_sub_distrib, ← Finset.sum_mul, h, hN]
      push_cast
      ring
    have hodd : (1 : ℝ) ≤ |1 + 2 * (N : ℝ)| := by
      have hz : (1 : ℤ) ≤ |1 + 2 * N| := Int.one_le_abs (by omega)
      exact_mod_cast hz
    have hge : π ≤ ∑ i, |β i| :=
      calc π = π * 1 := (mul_one π).symm
        _ ≤ π * |1 + 2 * (N : ℝ)| := mul_le_mul_of_nonneg_left hodd hπ.le
        _ = |∑ i, β i| := by rw [hsumβ, abs_mul, abs_of_pos hπ]
        _ ≤ ∑ i, |β i| := Finset.abs_sum_le_sum_abs _ _
    calc ∑ i, cos (α i) = ∑ i, cos |β i| := by simp only [hcos]
      _ ≤ n * cos (π / n) := rdzen h4 (fun i => |β i|) (fun i => abs_nonneg _) habs hge

/-- **Pętla n ogniw** (twierdzenie główne, rozdz. 14, l. 1706): jeśli relacje faz na ogniwach
sumują się do pół obrotu, `Σ αᵢ = π`, to `Σ cos αᵢ ≤ n · cos (π/n)`. Dla dowolnych kątów
rzeczywistych i każdego `n` (w książce `n ≥ 2`). Szczególny przypadek `m = 0`. -/
theorem petla_n_cos_le {n : ℕ} (α : Fin n → ℝ) (h : ∑ i, α i = π) :
    ∑ i, cos (α i) ≤ n * cos (π / n) :=
  petla_n_cos_le_mod α 0 (by simpa using h)

/-- **Równość przy rozłożeniu po równo:** `αᵢ = π/n` (każde ogniwo bierze 1/(2n) obrotu)
sumuje się do pół obrotu i daje dokładnie `n · cos (π/n)`. -/
theorem petla_n_cos_rowne {n : ℕ} (hn : n ≠ 0) :
    ∑ _i : Fin n, π / n = π ∧ ∑ _i : Fin n, cos (π / n) = n * cos (π / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Maksimum:** `n · cos (π/n)` to największa łączna zgodność pętli `n ≥ 1` ogniw, która
dokłada pół obrotu (osiągana przy `αᵢ = π/n`). -/
theorem petla_n_max {n : ℕ} (hn : n ≠ 0) :
    IsGreatest {s : ℝ | ∃ α : Fin n → ℝ, ∑ i, α i = π ∧ s = ∑ i, cos (α i)}
      (n * cos (π / n)) := by
  refine ⟨⟨fun _ => π / n, (petla_n_cos_rowne hn).1, (petla_n_cos_rowne hn).2.symm⟩, ?_⟩
  rintro s ⟨α, hα, rfl⟩
  exact petla_n_cos_le α hα

/-! ## Trzy i cztery ogniwa -/

/-- **n = 3 daje 3/2:** trzy ogniwa z holonomią ½ mają łączną zgodność najwyżej
`3·cos(⅙ obrotu) = 3/2`, osiąganą przy `αᵢ = π/3`. -/
theorem petla_3 :
    (∀ α : Fin 3 → ℝ, ∑ i, α i = π → ∑ i, cos (α i) ≤ 3 / 2) ∧
    ∑ _i : Fin 3, cos (π / 3) = 3 / 2 := by
  refine ⟨fun α h => ?_, ?_⟩
  · have := petla_n_cos_le α h
    norm_num [cos_pi_div_three] at this
    linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      cos_pi_div_three]
    norm_num

/-- **n = 4 daje 2√2:** cztery ogniwa z holonomią ½ mają łączną zgodność najwyżej
`4·cos(⅛ obrotu) = 2√2`, osiąganą przy `αᵢ = π/4`. -/
theorem petla_4 :
    (∀ α : Fin 4 → ℝ, ∑ i, α i = π → ∑ i, cos (α i) ≤ 2 * √2) ∧
    ∑ _i : Fin 4, cos (π / 4) = 2 * √2 := by
  refine ⟨fun α h => ?_, ?_⟩
  · have := petla_n_cos_le α h
    norm_num [cos_pi_div_four] at this
    linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      cos_pi_div_four]
    norm_num
    ring

/-! ## Ostry odczyt: każde ogniwo zgodnie albo naprzeciw -/

/-- **Ostry odczyt** (wersja dyskretna): znaki `εᵢ = ±1` (zgodnie albo naprzeciw) z iloczynem
`−1` (pętla dokłada pół obrotu). Któreś ogniwo musi stać naprzeciw, więc `Σ εᵢ ≤ n − 2`.
Dla `n = 4` to granica 2 gotowych planów z rozdz. 14 (`IV_14_8`). -/
theorem petla_n_znaki {n : ℕ} (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h : ∏ i, ε i = -1) : ∑ i, ε i ≤ n - 2 := by
  obtain ⟨j, hj⟩ : ∃ j, ε j = -1 := by
    by_contra hne
    have h1 : ∀ i, ε i = 1 := fun i => (hε i).resolve_right fun hi => hne ⟨i, hi⟩
    rw [Finset.prod_eq_one (fun i _ => h1 i)] at h
    norm_num at h
  have hle : ∑ i ∈ Finset.univ.erase j, ε i ≤ ∑ i ∈ Finset.univ.erase j, (1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by rcases hε i with h' | h' <;> omega
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  have hn : 0 < n := j.pos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj]
  omega

/-- **Ostry odczyt, równość:** całe pół obrotu zapłacone w jednym ogniwie `j`
(`εⱼ = −1`, reszta `+1`) daje iloczyn `−1` i sumę dokładnie `n − 2`. -/
theorem petla_n_znaki_rowne {n : ℕ} (j : Fin n) :
    ∏ i, (if i = j then (-1 : ℤ) else 1) = -1 ∧
    ∑ i, (if i = j then (-1 : ℤ) else 1) = n - 2 := by
  have hn : 0 < n := j.pos
  have herase : ∀ i ∈ Finset.univ.erase j, (if i = j then (-1 : ℤ) else 1) = 1 :=
    fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  constructor
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.prod_eq_one herase,
      ite_eq_left rfl]
    norm_num
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl herase,
      ite_eq_left rfl, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega

/-- **Po równo wygrywa z ostrym odczytem** dla `n ≥ 3`: `n − 2 < n · cos (π/n)`
(`n = 3`: 1 < 3/2; `n = 4`: 2 < 2√2). Dowód: `cos x ≥ 1 − x²/2` i `π² < 12 ≤ 4n`. -/
theorem petla_n_znaki_lt {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) - 2 < n * cos (π / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc := one_sub_sq_div_two_le_cos (x := π / n)
  have hπ := pi_lt_d2
  have hπ0 := pi_pos
  have h1 : (n : ℝ) * (1 - (π / n) ^ 2 / 2) = n - π ^ 2 / (2 * n) := by field_simp
  have h2 : π ^ 2 / (2 * n) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hn0.le]

/-! ## Spójność z rozdz. 16 (`V_16_4`) i rozdz. 14 (`chsh_cos_le`) -/

/-- **Trzy wskazówki z rozdz. 16 z pętli trzech ogniw.** Człon (1) twierdzenia `V_16_4`
(koszt `Σ (1 + cos(θᵢ − θⱼ)) ≥ 3/2`, każda para woli stać naprzeciw) wyprowadzony z `petla_3`:
relacje `θ₁ − θ₂ + π`, `θ₂ − θ₃ + π`, `θ₃ − θ₁ − π` sumują się do pół obrotu, a każde
przesunięcie o pół obrotu zmienia znak kosinusa.
Łańcuch: petla_3 ⇒ V_16_4 (człon 1)  [dokładnie] -/
theorem petla_3_daje_koszt : ∀ θ1 θ2 θ3 : ℝ, 3 / 2 ≤ Czesc5.kosztTr θ1 θ2 θ3 := by
  intro θ1 θ2 θ3
  have h := petla_3.1 ![θ1 - θ2 + π, θ2 - θ3 + π, θ3 - θ1 - π]
    (by simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring)
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cos_add_pi, cos_sub_pi] at h
  unfold Czesc5.kosztTr
  linarith

/-- **Gra Bella z rozdz. 14 z pętli czterech ogniw.** Kosinusowa granica Cirelsona
`chsh_cos_le` (`cos(a₀−b₀) + cos(a₀−b₁) + cos(a₁−b₀) − cos(a₁−b₁) ≤ 2√2`) wyprowadzona z
`petla_4`: obejście `a₀ → b₀ → a₁ → b₁ → a₀` z minusem przy `(a₁, b₁)` to pętla czterech
ogniw z relacjami `a₀ − b₀`, `b₀ − a₁`, `a₁ − b₁ + π`, `b₁ − a₀`, które sumują się do pół obrotu.
Łańcuch: petla_4 ⇒ chsh_cos_le  [dokładnie] -/
theorem petla_4_daje_chsh : type_of% @Czesc4.chsh_cos_le := by
  intro a0 a1 b0 b1
  have h := petla_4.1 ![a0 - b0, b0 - a1, a1 - b1 + π, b1 - a0]
    (by simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring)
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cos_add_pi] at h
  rw [show b0 - a1 = -(a1 - b0) by ring, show b1 - a0 = -(a0 - b1) by ring, cos_neg,
    cos_neg] at h
  linarith

end LekcjaModulo.PetlaN

#print axioms LekcjaModulo.PetlaN.x_cos_le_sin
#print axioms LekcjaModulo.PetlaN.styczna_wklesla
#print axioms LekcjaModulo.PetlaN.styczna
#print axioms LekcjaModulo.PetlaN.rdzen
#print axioms LekcjaModulo.PetlaN.petla_n_cos_le_mod
#print axioms LekcjaModulo.PetlaN.petla_n_cos_le
#print axioms LekcjaModulo.PetlaN.petla_n_cos_rowne
#print axioms LekcjaModulo.PetlaN.petla_n_max
#print axioms LekcjaModulo.PetlaN.petla_3
#print axioms LekcjaModulo.PetlaN.petla_4
#print axioms LekcjaModulo.PetlaN.petla_n_znaki
#print axioms LekcjaModulo.PetlaN.petla_n_znaki_rowne
#print axioms LekcjaModulo.PetlaN.petla_n_znaki_lt
#print axioms LekcjaModulo.PetlaN.petla_3_daje_koszt
#print axioms LekcjaModulo.PetlaN.petla_4_daje_chsh
