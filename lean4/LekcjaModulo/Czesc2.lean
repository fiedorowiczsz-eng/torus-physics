/-
# „Lekcja modulo” — formalizacja przejść: Część II („Ukryty zegar”)

Numery linii według `szkic.md` z 21 listopada 2026 (po dopisaniu ramki w prologu).
Nazwa twierdzenia = ID przejścia z mapy `lean-przejscia/czesc-1-2.md`.
Zasady: bez `sorry`/`admit`/własnych aksjomatów; na końcu `#print axioms`.
Rachunki liczbowe: `decide` / `decide +kernel` (jądro Lean, bez `native_decide`).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Probability.Moments.Variance
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace LekcjaModulo.Czesc2

instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Okrąg jako `ℝ/ℤ` (położenie = ułamek obrotu). -/
abbrev Okrag := AddCircle (1 : ℝ)

/-! ## Rozdział 5. Pięć minut przed wygraną -/

/-- **II-05.2** (l. 471) „Kto zna regułę i odgadnie, w którym miejscu jest licznik, ten zna
przyszłość.”  MODEL: generator = stała reguła `f` iterowana od stanu; ten sam stan daje tę samą
przyszłość. -/
theorem II_05_2 {α : Type*} (f : α → α) (x y : α) (h : x = y) (n : ℕ) :
    f^[n] x = f^[n] y := by rw [h]

/-- **II-05.4** (l. 483) „Talię 52 kart można ułożyć na około 8·10⁶⁷ sposobów. To liczba
z sześćdziesięcioma ośmioma cyframi.” -/
theorem II_05_4 :
    8 * 10 ^ 67 ≤ Nat.factorial 52 ∧ Nat.factorial 52 < 9 * 10 ^ 67 ∧
    10 ^ 67 ≤ Nat.factorial 52 ∧ Nat.factorial 52 < 10 ^ 68 := by
  decide +kernel

open MeasureTheory ProbabilityTheory in
/-- **II-05.7** (l. 497; Rachunek II) „żeby wynik był dziesięć razy dokładniejszy, trzeba rozegrać
sto razy więcej partii.” / „Błąd metody Monte Carlo maleje jak 1/√n”.  Wariancja średniej z `n`
niezależnych prób o wariancji `σ²` wynosi `σ²/n` (`IndepFun.variance_sum`, `variance_smul`). -/
theorem II_05_7 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ)
    (σ2 : ℝ) (hv : ∀ i, variance (X i) μ = σ2) (n : ℕ) (hn : 0 < n) :
    variance ((1 / (n : ℝ)) • ∑ i ∈ Finset.range n, X i) μ = σ2 / n := by
  rw [variance_smul, IndepFun.variance_sum (fun i _ => hX i)
    (fun i _ j _ hij => hind i j hij)]
  simp only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **II-05.7'** Odchylenie standardowe: `√(σ²/(100n)) = √(σ²/n) / 10`; oraz `1/13 ≈ 7,69%`. -/
theorem II_05_7' (σ2 : ℝ) (n : ℝ) (hn : 0 < n) :
    Real.sqrt (σ2 / (100 * n)) = Real.sqrt (σ2 / n) / 10 ∧
    (0.0769 : ℝ) < 1 / 13 ∧ (1 / 13 : ℝ) < 0.077 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [show σ2 / (100 * n) = (σ2 / n) / 10 ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

/-- Generator środkowego kwadratu na czterech cyfrach. -/
def ms (x : ℕ) : ℕ := x ^ 2 / 100 % 10000

/-- **II-05.9** (l. 505) „2137 do kwadratu to 4 566 769. … Środek to 5667. Potem 1148, 3179, 1060,
1236…” -/
theorem II_05_9 : 2137 * 2137 = 4566769 ∧ ms 2137 = 5667 ∧ ms 5667 = 1148 ∧ ms 1148 = 3179 ∧
    ms 3179 = 1060 ∧ ms 1060 = 1236 := by decide

/-- **II-05.10** (l. 507; też l. 545 i Rachunek II) „Prędzej czy później maszyna musi trafić na
liczbę, którą już raz miała, a od tej chwili powtarza wszystko po kolei, w kółko.”
Każda reguła na skończonym zbiorze stanów: powtórka najpóźniej po `|stanów|` krokach,
potem okresowość (szufladki). -/
theorem II_05_10 {α : Type*} [Fintype α] (f : α → α) (x : α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ f^[i] x = f^[j] x ∧
      ∀ k, f^[i + k] x = f^[j + k] x := by
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card α + 1) => f^[k] x) (by simp)
  have key : ∀ i j : ℕ, f^[i] x = f^[j] x → ∀ k, f^[i + k] x = f^[j + k] x := by
    intro i j h k
    rw [add_comm, Function.iterate_add_apply, h, ← Function.iterate_add_apply, add_comm]
  have ha := a.isLt
  have hb := b.isLt
  have hne : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact ⟨a, b, h', by omega, h, key _ _ h⟩
  · exact ⟨b, a, h', by omega, h.symm, key _ _ h.symm⟩

/-- Pułapki generatora środkowego kwadratu: osiem pętli. -/
def pulapki : List ℕ :=
  [0, 100, 2500, 3792, 7600, 540, 2916, 5030, 3009, 1600, 5600, 3600, 9600, 2100, 4100, 8100,
    6100]

set_option maxRecDepth 100000 in
/-- **II-05.11** (l. 507) „zaczynając od 2137, po 43 krokach wpadamy w pętlę 4100 → 8100 → 6100 →
2100 → 4100. … Każdy kończy w jednej z zaledwie ośmiu pułapek. … 1968 na 10 000, kończy w zerze,
które już na zawsze daje zero. Najdłuższa droga przed wpadnięciem w pętlę ma 107 kroków.”
(osiem pułapek = 5 punktów stałych + 3 pętle długości 4, razem 17 stanów w `pulapki`) -/
theorem II_05_11 :
    -- osiem pętli
    (ms 0 = 0 ∧ ms 100 = 100 ∧ ms 2500 = 2500 ∧ ms 3792 = 3792 ∧ ms 7600 = 7600 ∧
      ms 540 = 2916 ∧ ms 2916 = 5030 ∧ ms 5030 = 3009 ∧ ms 3009 = 540 ∧
      ms 1600 = 5600 ∧ ms 5600 = 3600 ∧ ms 3600 = 9600 ∧ ms 9600 = 1600 ∧
      ms 4100 = 8100 ∧ ms 8100 = 6100 ∧ ms 6100 = 2100 ∧ ms 2100 = 4100) ∧
    -- start 2137: wejście w pętlę dokładnie w kroku 43, na 4100
    (ms^[43] 2137 = 4100 ∧ pulapki.contains (ms^[42] 2137) = false) ∧
    -- najdłuższa droga: start 6239 jest jeszcze poza pułapkami po 106 krokach
    pulapki.contains (ms^[106] 6239) = false ∧ pulapki.contains (ms^[107] 6239) = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩
-- (część „dla wszystkich 10 000 startów” — twierdzenie II_05_11_pelne niżej)

/-- **II-05.14** (l. 525) Twierdzenie Bella (w postaci CHSH): „dają wyniki skorelowane mocniej, niż
pozwala na to jakikolwiek zegar ukryty w środku, pod dwoma warunkami: że ten zegar nie wie z góry,
o co go zapytamy, i nie dogaduje się z drugim”.
MODEL: ukryty stan `l` ze skończonego zbioru z rozkładem `w` (niezależnym od ustawień — wolny
wybór), wyniki `±1` zależą tylko od własnego ustawienia i `l` (lokalność). Wtedy `|S| ≤ 2`. -/
theorem II_05_14 {Λ : Type*} [Fintype Λ] (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (A0 A1 B0 B1 : Λ → ℝ)
    (hA0 : ∀ l, A0 l = 1 ∨ A0 l = -1) (hA1 : ∀ l, A1 l = 1 ∨ A1 l = -1)
    (hB0 : ∀ l, B0 l = 1 ∨ B0 l = -1) (hB1 : ∀ l, B1 l = 1 ∨ B1 l = -1) :
    |∑ l, w l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| ≤ 2 := by
  have pt : ∀ l, |A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l| ≤ 2 := by
    intro l
    rcases hA0 l with h1 | h1 <;> rcases hA1 l with h2 | h2 <;> rcases hB0 l with h3 | h3 <;>
      rcases hB1 l with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num
  calc |∑ l, w l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)|
      ≤ ∑ l, |w l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, w l * 2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul, abs_of_nonneg (hw l)]
        exact mul_le_mul_of_nonneg_left (pt l) (hw l)
    _ = 2 := by rw [← Finset.sum_mul, hs, one_mul]

/-- **II-05.14'** (l. 525) Strona kwantowa: dla korelacji singletu `E(a,b) = −cos(2π(a−b))` (wzór
fizyczny, przyjęty; ustawienia `a, b` w obrotach) i ustawień `0, 1/4` obrotu oraz `1/8, −1/8` obrotu
mamy `|S| = 2√2 > 2`. -/
theorem II_05_14' :
    let E : ℝ → ℝ → ℝ := fun a b => -Real.cos (2 * Real.pi * (a - b))
    |E 0 (1 / 8) + E 0 (-(1 / 8)) + E (1 / 4) (1 / 8) - E (1 / 4) (-(1 / 8))| = 2 * Real.sqrt 2 ∧
      2 < 2 * Real.sqrt 2 := by
  intro E
  have h1 : Real.cos (2 * Real.pi * (0 - 1 / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * Real.pi * (0 - 1 / 8) = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  have h2 : Real.cos (2 * Real.pi * (0 - -(1 / 8))) = Real.sqrt 2 / 2 := by
    rw [show 2 * Real.pi * (0 - -(1 / 8)) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h3 : Real.cos (2 * Real.pi * (1 / 4 - 1 / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * Real.pi * (1 / 4 - 1 / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h4 : Real.cos (2 * Real.pi * (1 / 4 - -(1 / 8))) = -(Real.sqrt 2 / 2) := by
    rw [show 2 * Real.pi * (1 / 4 - -(1 / 8)) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith⟩
  simp only [E, h1, h2, h3, h4]
  rw [show -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) - -(-(Real.sqrt 2 / 2)) =
    -(2 * Real.sqrt 2) by ring, abs_neg, abs_of_pos (by positivity)]

/-! ## Rozdział 6. Generator to wskazówka na okręgu -/

/-- **II-06.2** (l. 537–539) „Xₙ₊₁ = (a·Xₙ + c) mod m … Generator *jest* wskazówką na okręgu:
wystarczy położenie X zamienić na kąt, ułamek pełnego obrotu X/m”.  `ZMod.toCircle` wysyła kreskę
`X` w punkt `exp(2πi·X/m)` okręgu; jest różnowartościowe (`ZMod.injective_toCircle`) i krok
generatora staje się obrotem okręgu: `X ↦ aX + c` przechodzi w `z ↦ zᵃ · ω_c`. -/
theorem II_06_2 (N : ℕ) [NeZero N] (a c X : ZMod N) :
    ZMod.toCircle (a * X + c) = ZMod.toCircle X ^ a.val * ZMod.toCircle c ∧
    Function.Injective (ZMod.toCircle : ZMod N → Circle) := by
  refine ⟨?_, ZMod.injective_toCircle⟩
  rw [AddChar.map_add_eq_mul]
  congr 1
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Generator z rysunku 6.1 (a = 5, c = 3, m = 32, start 1 — parametry z pliku rysunku). -/
def lcg32 (x : ℕ) : ℕ := (5 * x + 3) % 32

/-- **II-06.5** (l. 545) „Na rysunku tarcza ma 32 kreski i wskazówka odwiedza każdą dokładnie raz.
… Generator wbudowany w język Java ma ich 2⁴⁸, czyli około 281 bilionów.” -/
theorem II_06_5 :
    ((List.range 32).map (fun k => lcg32^[k] 1)).Nodup ∧ lcg32^[32] 1 = 1 ∧
    2 ^ 48 = 281474976710656 ∧ 281 * 10 ^ 12 ≤ 2 ^ 48 ∧ 2 ^ 48 < 282 * 10 ^ 12 := by
  decide +kernel

/-- Pierścień stanów generatora Javy. -/
abbrev JZ := ZMod (2 ^ 48)

/-- Krok generatora Javy (`java.util.Random`): `x ↦ 0x5DEECE66D · x + 11 (mod 2⁴⁸)`. -/
def jf (x : JZ) : JZ := 25214903917 * x + 11

/-- Odwzorowanie afiniczne zapisane parą `(A, C)`: `x ↦ A·x + C`. -/
def aff {R : Type*} [CommRing R] (p : R × R) (x : R) : R := p.1 * x + p.2

/-- Złożenie odwzorowania afinicznego z samym sobą. -/
def sqA {R : Type*} [CommRing R] (p : R × R) : R × R := (p.1 * p.1, p.1 * p.2 + p.2)

theorem aff_sqA {R : Type*} [CommRing R] (p : R × R) : aff (sqA p) = (aff p)^[2] := by
  funext x
  show p.1 * p.1 * x + (p.1 * p.2 + p.2) = p.1 * (p.1 * x + p.2) + p.2
  ring

theorem aff_iter_sqA {R : Type*} [CommRing R] (k : ℕ) (p : R × R) :
    aff (sqA^[k] p) = (aff p)^[2 ^ k] := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, aff_sqA, ← Function.iterate_mul, pow_succ']

/-- **II-06.6** (l. 545) „Tyle kroków, zanim ciąg zacznie się powtarzać.”  Generator Javy ma okres
dokładnie 2⁴⁸ (od stanu 0, a ponieważ okres = liczba stanów, orbita obejmuje wszystkie stany).
Dowód: `jf^[2⁴⁸] = id` i `jf^[2⁴⁷] 0 ≠ 0`, liczone szybkim składaniem odwzorowań afinicznych. -/
theorem II_06_6 : Function.minimalPeriod jf 0 = 2 ^ 48 := by
  have hj : jf = aff ((25214903917, 11) : JZ × JZ) := by funext x; rfl
  have c48 : sqA^[48] ((25214903917, 11) : JZ × JZ) = (1, 0) := by decide +kernel
  have c47 : aff (sqA^[47] ((25214903917, 11) : JZ × JZ)) 0 ≠ 0 := by decide +kernel
  have h48 : Function.IsPeriodicPt jf (2 ^ 48) 0 := by
    show jf^[2 ^ 48] 0 = 0
    rw [hj, ← aff_iter_sqA, c48]; simp [aff]
  have h47 : ¬ Function.IsPeriodicPt jf (2 ^ 47) 0 := by
    intro h
    apply c47
    have : jf^[2 ^ 47] 0 = 0 := h
    rw [hj, ← aff_iter_sqA] at this
    exact this
  have hd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h48
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [hk']
  by_contra hne
  have hk47 : k ≤ 47 := by
    by_contra h
    have h48' : k = 48 := by omega
    exact hne (by rw [h48'])
  apply h47
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, hk']
  exact Nat.pow_dvd_pow 2 hk47

/-- **II-06.7** (l. 549) „Stała 65 539 to 2¹⁶ + 3”. -/
theorem II_06_7 : (65539 : ℕ) = 2 ^ 16 + 3 := by decide

/-- **II-06.9** (l. 551) RANDU: „każda liczba jest wyznaczona przez dwie poprzednie, sześć razy
poprzednia minus dziewięć razy jeszcze wcześniejsza, wszystko na tarczy o 2³¹ kreskach. Przez to
wszystkie trójki leżą na zaledwie piętnastu równoległych płaszczyznach.”
Płaszczyzny: `z − 6y + 9x = K·2³¹` z `K ∈ {−5, …, 9}` (15 wartości) dla `x, y, z ∈ [0, 2³¹)`. -/
theorem II_06_9 :
    ((65539 : ZMod (2 ^ 31)) ^ 2 = 6 * 65539 - 9) ∧
    (∀ x : ℕ → ZMod (2 ^ 31), (∀ k, x (k + 1) = 65539 * x k) →
      ∀ k, x (k + 2) = 6 * x (k + 1) - 9 * x k) ∧
    (∀ X Y Z K : ℤ, 0 ≤ X → X < 2147483648 → 0 ≤ Y → Y < 2147483648 → 0 ≤ Z →
      Z < 2147483648 → Z - 6 * Y + 9 * X = K * 2147483648 → -5 ≤ K ∧ K ≤ 9) := by
  have hsq : (65539 : ZMod (2 ^ 31)) ^ 2 = 6 * 65539 - 9 := by decide +kernel
  refine ⟨hsq, fun x hx k => ?_, fun X Y Z K _ _ _ _ _ _ h => by omega⟩
  rw [hx (k + 1), hx k]
  linear_combination (x k) * hsq

/-- **II-06.13** (l. 563) „Jego okres to 2¹⁹⁹³⁷ − 1, liczba, która ma 6002 cyfry.” (liczba cyfr) -/
theorem II_06_13 : 10 ^ 6001 ≤ 2 ^ 19937 - 1 ∧ 2 ^ 19937 - 1 < 10 ^ 6002 := by decide +kernel

/-- Energia trzech wskazówek na gładkich sprężynkach. MODEL: położenia `x, y, z` w obrotach,
sprężynka `1 − cos(2π · różnica)`. -/
noncomputable def Esp (x y z : ℝ) : ℝ :=
  (1 - Real.cos (2 * Real.pi * (x - y))) + (1 - Real.cos (2 * Real.pi * (y - z)))

/-- **II-06.17** (l. 573) Ramka: „energia zależy od różnicy x − z przez wartość bezwzględną kosinusa
połowy tej różnicy. … ukryta wskazówka w tej chwili przeskakuje z jednego ustawienia na drugie”.
W obrotach: minimum po ukrytej `y` wynosi `2 − 2|cos(π(x−z))|` (kosinus połowy kąta `2π(x−z)`);
osiąga się je w `y = (x+z)/2`, gdy `cos(π(x−z)) ≥ 0`, a w `y = (x+z)/2 − 1/2`, gdy
`cos(π(x−z)) < 0` (przeskok o pół obrotu). Zero `|cos|` wypada przy `x − z = 1/2` obrotu.
(Samo „ostre załamanie” — brak pochodnej tamże — nie jest tu sformalizowane.) -/
theorem II_06_17 (x z : ℝ) :
    (∀ y, 2 - 2 * |Real.cos (Real.pi * (x - z))| ≤ Esp x y z) ∧
    (0 ≤ Real.cos (Real.pi * (x - z)) →
      Esp x ((x + z) / 2) z = 2 - 2 * |Real.cos (Real.pi * (x - z))|) ∧
    (Real.cos (Real.pi * (x - z)) < 0 →
      Esp x ((x + z) / 2 - 1 / 2) z = 2 - 2 * |Real.cos (Real.pi * (x - z))|) := by
  have key : ∀ y, Esp x y z =
      2 - 2 * (Real.cos (Real.pi * (x - z)) * Real.cos (Real.pi * (x - 2 * y + z))) := by
    intro y
    have h := Real.cos_add_cos (x := 2 * Real.pi * (x - y)) (y := 2 * Real.pi * (y - z))
    rw [show (2 * Real.pi * (x - y) + 2 * Real.pi * (y - z)) / 2 = Real.pi * (x - z) by ring,
      show (2 * Real.pi * (x - y) - 2 * Real.pi * (y - z)) / 2 = Real.pi * (x - 2 * y + z) by ring]
      at h
    simp only [Esp]; linarith
  refine ⟨fun y => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [key]
    have h1 := Real.abs_cos_le_one (Real.pi * (x - 2 * y + z))
    have : Real.cos (Real.pi * (x - z)) * Real.cos (Real.pi * (x - 2 * y + z)) ≤
        |Real.cos (Real.pi * (x - z))| := by
      calc _ ≤ |Real.cos (Real.pi * (x - z)) * Real.cos (Real.pi * (x - 2 * y + z))| :=
            le_abs_self _
        _ = |Real.cos (Real.pi * (x - z))| * |Real.cos (Real.pi * (x - 2 * y + z))| := abs_mul _ _
        _ ≤ |Real.cos (Real.pi * (x - z))| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := mul_one _
    linarith
  · rw [key, show Real.pi * (x - 2 * ((x + z) / 2) + z) = 0 by ring, Real.cos_zero, mul_one,
      abs_of_nonneg hc]
  · rw [key, show Real.pi * (x - 2 * ((x + z) / 2 - 1 / 2) + z) = Real.pi by ring, Real.cos_pi,
      abs_of_neg hc]
    ring

/-- Potęgi różnych liczb pierwszych są różne (poza `p⁰ = q⁰`). -/
theorem prime_pow_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ)
    (h : p ^ a = q ^ b) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    have : p ∣ q ^ b := by rw [← h]; exact dvd_pow_self p ha
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this))
  refine ⟨ha, ?_⟩
  by_contra hb
  have := Nat.one_lt_pow hb hq.one_lt
  rw [← h, ha, pow_zero] at this
  exact lt_irrefl _ this

/-- **II-06.24** (l. 589) „To, że rytmy log 2, log 3, log 5 i tak dalej nigdy nie wracają razem,
wynika wprost z tego, że każdą liczbę rozkłada się na czynniki pierwsze tylko w jeden sposób.”
Dla dowolnych dwóch różnych pierwszych `p, q`: nie ma chwili `t > 0`, w której obie wskazówki
(rytmy `log p`, `log q` obrotów na jednostkę czasu) wykonały całkowitą liczbę obrotów. -/
theorem II_06_24 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (t : ℝ) (ht : 0 < t) :
    ¬ ∃ m n : ℤ, t * Real.log p = m ∧ t * Real.log q = n := by
  rintro ⟨m, n, hm, hn⟩
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm0 : (0 : ℝ) < m := by rw [← hm]; positivity
  have hn0 : (0 : ℝ) < n := by rw [← hn]; positivity
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hn0' : 0 < n := by exact_mod_cast hn0
  lift m to ℕ using hm0'.le
  lift n to ℕ using hn0'.le
  push_cast at hm hn hm0
  have e : (n : ℝ) * Real.log p = m * Real.log q := by rw [← hm, ← hn]; ring
  rw [← Real.log_pow, ← Real.log_pow] at e
  have e2 : ((p : ℝ) ^ n) = (q : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (by exact_mod_cast hp.pos) n))
      (Set.mem_Ioi.mpr (pow_pos (by exact_mod_cast hq.pos) m)) e
  have e3 : p ^ n = q ^ m := by exact_mod_cast e2
  have := (prime_pow_inj hp hq hpq n m e3).2
  omega

/-- **II-06.20** (l. 585) „Niech pierwsza obraca się w rytmie log 2, a druga w rytmie log 3. Czy
kiedykolwiek obie staną jednocześnie tam, skąd wyruszyły? … jakaś dodatnia potęga dwójki równa się
jakiejś potędze trójki. Ale potęgi dwójki są parzyste, a potęgi trójki nieparzyste. Nigdy się nie
spotkają. … z czasem zamalowuje cały obwarzanek”.
Formalnie: (1) parzystość; (2) brak wspólnego powrotu; (3) `log 3 / log 2` niewymierne;
(4) przekrój śladu (położenia drugiej wskazówki w chwilach, gdy pierwsza jest na starcie) jest gęsty
w okręgu (`AddCircle.denseRange_zsmul_coe_iff`). -/
theorem II_06_20 :
    (∀ n m : ℕ, 0 < n → 2 ^ n ≠ 3 ^ m) ∧
    (∀ t : ℝ, 0 < t → ¬ ∃ m n : ℤ, t * Real.log 2 = m ∧ t * Real.log 3 = n) ∧
    Irrational (Real.log 3 / Real.log 2) ∧
    DenseRange (fun k : ℤ => k • ((Real.log 3 / Real.log 2 : ℝ) : Okrag)) := by
  have h23 : ∀ n m : ℕ, 0 < n → 2 ^ n ≠ 3 ^ m := by
    intro n m hn h
    have he : Even (2 ^ n) := (Nat.even_pow).mpr ⟨even_two, by omega⟩
    have ho : Odd (3 ^ m) := Odd.pow (by decide)
    rw [h] at he
    exact (Nat.not_even_iff_odd.mpr ho) he
  have hnr : ∀ t : ℝ, 0 < t → ¬ ∃ m n : ℤ, t * Real.log 2 = m ∧ t * Real.log 3 = n := by
    intro t ht
    have := II_06_24 Nat.prime_two Nat.prime_three (by norm_num) t ht
    simpa using this
  have hirr : Irrational (Real.log 3 / Real.log 2) := by
    rw [irrational_iff_ne_rational]
    intro a b hb h
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have e : Real.log 3 * b = a * Real.log 2 := by
      field_simp at h; linarith
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · apply hnr (-(b : ℝ) / Real.log 2) (div_pos (by
        have : (b : ℝ) < 0 := by exact_mod_cast hneg
        linarith) l2)
      refine ⟨-b, -a, by field_simp; push_cast; ring, ?_⟩
      push_cast
      field_simp
      linarith
    · apply hnr ((b : ℝ) / Real.log 2) (div_pos (by exact_mod_cast hpos) l2)
      refine ⟨b, a, by field_simp, ?_⟩
      field_simp
      linarith
  refine ⟨h23, hnr, hirr, ?_⟩
  rw [AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact hirr

/-- **II-06.22** (l. 587) „pierwsza robi pełny obrót w dwóch krokach, druga w trzech, a trzecia
w pięciu. One wracają razem po 30 krokach, bo 30 = 2 · 3 · 5.” (i nie wcześniej) -/
theorem II_06_22 : Nat.lcm (Nat.lcm 2 3) 5 = 30 ∧ (30 : ℕ) = 2 * 3 * 5 ∧
    ∀ k : ℕ, 0 < k → 2 ∣ k → 3 ∣ k → 5 ∣ k → 30 ≤ k := by
  refine ⟨by decide, by decide, fun k hk h2 h3 h5 => by omega⟩

/-! ## Rozdział 7. Pułapka zera -/

/-- **II-07.1** (l. 595) „Dwa starty, które różnią się o włos, po kilkudziesięciu krokach rozjeżdżają
się zupełnie.”  MODEL: podwajanie kąta na `ℝ/ℤ`; różnica `2^{-(n+1)}` po `n` krokach staje się
różnicą pół obrotu (największą możliwą). -/
theorem II_07_1 (x : ℝ) (n : ℕ) :
    (2 ^ n : ℕ) • (((x + 1 / 2 ^ (n + 1) : ℝ)) : Okrag) - (2 ^ n : ℕ) • ((x : ℝ) : Okrag) =
      (((1 : ℝ) / 2 : ℝ) : Okrag) := by
  rw [← nsmul_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]; push_cast
  field_simp
  ring

/-- **II-07.3** (l. 599) „Podwojenie liczby to przesunięcie wszystkich cyfr o jedno miejsce w lewo.
Cyfra, która wypada z lewej strony, to pełny obrót … z prawej strony nic nowego nie dochodzi,
tylko zera. Po mniej więcej 53 krokach z pierwotnej liczby nie zostaje nic.”
MODEL: liczba zmiennoprzecinkowa z `[0,1)` to ułamek dwójkowy `k/2^e`; dla `k` nieparzystego
podwajanie mod 1 daje zero dokładnie w kroku `e` (wcześniej nie). -/
theorem II_07_3 (k : ℤ) (e : ℕ) (hk : Odd k) :
    (2 ^ e : ℕ) • ((((k : ℝ) / 2 ^ e : ℝ)) : Okrag) = 0 ∧
    ∀ j < e, (2 ^ j : ℕ) • ((((k : ℝ) / 2 ^ e : ℝ)) : Okrag) ≠ 0 := by
  constructor
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]; push_cast
    field_simp
  · intro j hj h
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    obtain ⟨d, rfl⟩ : ∃ d, e = j + d + 1 := ⟨e - j - 1, by omega⟩
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hn
    push_cast at hn
    have h2 : (n : ℝ) * 2 ^ (d + 1) = k := by
      rw [hn]
      field_simp
      ring
    have h3 : n * 2 ^ (d + 1) = k := by exact_mod_cast h2
    have : Even k := ⟨n * 2 ^ d, by rw [← h3]; ring⟩
    exact (Int.not_even_iff_odd.mpr hk) this

/-- **II-07.4** (l. 603, 605) „Dla startu 0,1 zero pojawia się po 55 krokach, a dla przypadkowych
startów najpóźniej po 53”.  0,1 w arytmetyce podwójnej precyzji to `m/2⁵⁶` z 53-bitową mantysą
`m = 7205759403792794` (najbliższa 1/10 liczba tej postaci); `m = 2k`, `k = 3602879701896397`
nieparzyste, więc to `k/2⁵⁵`. Z II-07.3: zero dokładnie w kroku 55. Start postaci `k/2⁵³` (tak losuje
typowy generator) daje zero najpóźniej w kroku 53. -/
theorem II_07_4 :
    2 ^ 52 ≤ 7205759403792794 ∧ 7205759403792794 < 2 ^ 53 ∧
    (∀ m : ℤ, |(7205759403792794 : ℝ) / 2 ^ 56 - 1 / 10| ≤ |(m : ℝ) / 2 ^ 56 - 1 / 10|) ∧
    (7205759403792794 : ℝ) / 2 ^ 56 = ((3602879701896397 : ℤ) : ℝ) / 2 ^ 55 ∧
    Odd (3602879701896397 : ℤ) ∧
    ((2 ^ 55 : ℕ) • ((((3602879701896397 : ℤ) : ℝ) / 2 ^ 55 : ℝ) : Okrag) = 0 ∧
      ∀ j < 55, (2 ^ j : ℕ) • ((((3602879701896397 : ℤ) : ℝ) / 2 ^ 55 : ℝ) : Okrag) ≠ 0) ∧
    (∀ k : ℤ, (2 ^ 53 : ℕ) • (((k : ℝ) / 2 ^ 53 : ℝ) : Okrag) = 0) := by
  have hodd : Odd (3602879701896397 : ℤ) := ⟨1801439850948198, by norm_num⟩
  refine ⟨by norm_num, by norm_num, fun m => ?_, by norm_num, hodd, II_07_3 _ 55 hodd,
    fun k => ?_⟩
  · have key : (4 : ℤ) ≤ |10 * m - 72057594037927936| := by
      rw [le_abs]; omega
    have key' : (4 : ℝ) ≤ |10 * (m : ℝ) - 72057594037927936| := by exact_mod_cast key
    have e1 : (7205759403792794 : ℝ) / 2 ^ 56 - 1 / 10 = 4 / (10 * 2 ^ 56) := by norm_num
    have e2 : (m : ℝ) / 2 ^ 56 - 1 / 10 = (10 * (m : ℝ) - 72057594037927936) / (10 * 2 ^ 56) := by
      field_simp; norm_num
    rw [e1, e2, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < 10 * 2 ^ 56)]
    exact div_le_div_of_nonneg_right key' (by positivity)
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]; push_cast; field_simp; norm_num

/-- Mapa kota Arnolda na kracie `N × N`. -/
def kot {N : ℕ} (p : ZMod N × ZMod N) : ZMod N × ZMod N := (2 * p.1 + p.2, p.1 + p.2)

/-- Odwrotność podana w książce. -/
def kotOdw {N : ℕ} (p : ZMod N × ZMod N) : ZMod N × ZMod N := (p.1 - p.2, 2 * p.2 - p.1)

/-- **II-07.7** (l. 615) „Punkt o współrzędnych (x, y) przechodzi w punkt (2x + y, x + y), wszystko
modulo N. … Każdy krok da się też cofnąć: z punktu (u, v) wraca się do (u − v, 2v − u). Żadna
informacja nie ginie.” -/
theorem II_07_7 (N : ℕ) (p : ZMod N × ZMod N) : kotOdw (kot p) = p ∧ kot (kotOdw p) = p := by
  constructor <;> ext <;> simp [kot, kotOdw] <;> ring

/-- Macierz 2×2 zapisana czwórką `(a, b, c, d)` = `[[a, b], [c, d]]`. -/
abbrev M4 (N : ℕ) := ZMod N × ZMod N × ZMod N × ZMod N

def idM {N : ℕ} : M4 N := (1, 0, 0, 1)

def applyM {N : ℕ} (m : M4 N) (p : ZMod N × ZMod N) : ZMod N × ZMod N :=
  (m.1 * p.1 + m.2.1 * p.2, m.2.2.1 * p.1 + m.2.2.2 * p.2)

def mulM {N : ℕ} (m n : M4 N) : M4 N :=
  (m.1 * n.1 + m.2.1 * n.2.2.1, m.1 * n.2.1 + m.2.1 * n.2.2.2,
    m.2.2.1 * n.1 + m.2.2.2 * n.2.2.1, m.2.2.1 * n.2.1 + m.2.2.2 * n.2.2.2)

/-- Macierz kota `[[2,1],[1,1]]`. -/
def kotM {N : ℕ} : M4 N := (2, 1, 1, 1)

/-- Krok: mnożenie macierzy przez macierz kota z lewej. -/
def stepM {N : ℕ} (m : M4 N) : M4 N := mulM kotM m

theorem applyM_mulM {N : ℕ} (m n : M4 N) : applyM (mulM m n) = applyM m ∘ applyM n := by
  funext p; simp only [applyM, mulM, Function.comp]; ext <;> simp <;> ring

theorem applyM_idM {N : ℕ} : applyM (idM : M4 N) = id := by
  funext p; simp [applyM, idM]

theorem kot_eq {N : ℕ} : (kot : ZMod N × ZMod N → _) = applyM kotM := by
  funext p; simp [kot, applyM, kotM]

theorem applyM_inj {N : ℕ} {m n : M4 N} (h : applyM m = applyM n) : m = n := by
  have h1 := congrFun h (1, 0)
  have h2 := congrFun h (0, 1)
  simp only [applyM, mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at h1 h2
  obtain ⟨a, b, c, d⟩ := m
  obtain ⟨a', b', c', d'⟩ := n
  simp only at h1 h2
  rw [h1.1, h1.2, h2.1, h2.2]

theorem kot_iter {N : ℕ} (k : ℕ) : (kot : ZMod N × ZMod N → _)^[k] = applyM (stepM^[k] idM) := by
  induction k with
  | zero => simp [applyM_idM]
  | succ k ih =>
    rw [Function.iterate_succ', ih, Function.iterate_succ_apply', stepM, applyM_mulM, kot_eq]

/-- Szybkie potęgowanie macierzy (rekurencja po liczbie bitów, czytelna dla jądra). -/
def powM {N : ℕ} : ℕ → M4 N → ℕ → M4 N
  | 0, _, _ => idM
  | f + 1, m, e =>
    if e = 0 then idM
    else if e % 2 = 1 then mulM m (powM f (mulM m m) (e / 2)) else powM f (mulM m m) (e / 2)

theorem applyM_powM {N : ℕ} (f : ℕ) (m : M4 N) (e : ℕ) (he : e < 2 ^ f) :
    applyM (powM f m e) = (applyM m)^[e] := by
  induction f generalizing m e with
  | zero =>
    have : e = 0 := by simp at he; omega
    subst this; simp [powM, applyM_idM]
  | succ f ih =>
    have hsq : applyM (mulM m m) = (applyM m)^[2] := by
      rw [applyM_mulM]; rfl
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    simp only [powM]
    split_ifs with h0 h1
    · subst h0; simp [applyM_idM]
    · rw [applyM_mulM, ih _ _ he2, hsq, ← Function.iterate_mul, ← Function.iterate_succ']
      congr 1; omega
    · rw [ih _ _ he2, hsq, ← Function.iterate_mul]
      congr 1; omega

/-- Ogólna zasada: jeśli `fᴾ x = x`, a dla każdej pierwszej `q ∣ P` mamy `f^{P/q} x ≠ x`,
to okres minimalny wynosi dokładnie `P`. -/
theorem period_eq {α : Type*} (f : α → α) (x : α) (P : ℕ) (hP : 0 < P)
    (h : f^[P] x = x) (hq : ∀ q, q.Prime → q ∣ P → f^[P / q] x ≠ x) :
    Function.minimalPeriod f x = P := by
  have hd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h
  by_contra hne
  obtain ⟨q, hqp, hqP, hmq⟩ := Nat.exists_prime_and_dvd_and_dvd_div hd hne
  exact hq q hqp hqP (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hmq)

/-- Dzielnik pierwszy iloczynu listy liczb pierwszych jest jednym z jej elementów. -/
theorem prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ r ∈ L, r.Prime) → q ∣ L.prod → q ∈ L
  | [], _, h => by simp at h; exact absurd h hq.ne_one
  | r :: L, hL, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).mp h1
      simp [this]
    · exact List.mem_cons_of_mem r (prime_dvd_list_prod hq L (fun s hs => hL s (by simp [hs])) h1)

/-- **II-07.9** (l. 621, podpis Rys. 7.2) „Na kracie 89 na 89 po jedenastu krokach obraz wraca
obrócony o pół obrotu, do góry nogami, a po dwudziestu dwóch wraca dokładnie taki, jaki był.”
(i nie wcześniej: okres mapy jako przekształcenia całej kraty wynosi dokładnie 22) -/
theorem II_07_9 :
    (∀ p : ZMod 89 × ZMod 89, kot^[11] p = -p) ∧
    (kot : ZMod 89 × ZMod 89 → _)^[22] = id ∧
    Function.minimalPeriod (stepM : M4 89 → M4 89) idM = 22 ∧
    ∀ k, 0 < k → k < 22 → (kot : ZMod 89 × ZMod 89 → _)^[k] ≠ id := by
  have c11 : (stepM^[11] idM : M4 89) = (-1, 0, 0, -1) := by decide +kernel
  have c22 : (stepM^[22] idM : M4 89) = idM := by decide +kernel
  have per : Function.minimalPeriod (stepM : M4 89 → M4 89) idM = 22 := by
    apply period_eq _ _ 22 (by norm_num) c22
    intro q hq hdq
    have hq' : q ∈ [2, 11] := prime_dvd_list_prod hq [2, 11] (by
      intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num) (by simpa using hdq)
    simp at hq'
    rcases hq' with rfl | rfl <;> decide +kernel
  refine ⟨fun p => ?_, ?_, per, fun k hk hk22 h => ?_⟩
  · rw [kot_iter, c11]; ext <;> simp [applyM]
  · rw [kot_iter, c22, applyM_idM]
  · rw [kot_iter, ← applyM_idM] at h
    have hk' := applyM_inj h
    have : Function.IsPeriodicPt (stepM : M4 89 → M4 89) k idM := hk'
    rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, per] at this
    have := Nat.le_of_dvd hk this
    omega

/-- **II-07.13** (l. 629) „Orbita jednego punktu obejmuje więc co najwyżej 3N z N² punktów, czyli
ułamek 3/N”. -/
theorem II_07_13 (N : ℝ) (hN : N ≠ 0) : 3 * N / N ^ 2 = 3 / N := by
  field_simp

/-- Liczba pierwsza Mersenne'a `p = 2⁶¹ − 1`. -/
abbrev p61 : ℕ := 2305843009213693951

/-- Okres podany w dodatku B: `(p − 1)/18`. -/
abbrev P61 : ℕ := 128102389400760775

/-- **II-07.14** (l. 629) „Na kracie, której bok jest liczbą pierwszą 2⁶¹ − 1, okres ma osiemnaście
cyfr. … orbita odwiedza mniej niż jeden punkt na 10¹⁹ punktów kraty.”
Pierwszość: test Lucasa–Lehmera (`lucas_lehmer_sufficiency` + rozszerzenie `norm_num`).
Okres mapy kota (jako przekształcenia kraty) to dokładnie `P = (p−1)/18 = 128 102 389 400 760 775`:
`Aᴾ = I` i `A^{P/q} ≠ I` dla każdej pierwszej `q ∣ P` (szybkie potęgowanie w jądrze).
Uwaga: sama granica Dysona–Falka `3N` dałaby tylko `3/N ≈ 1,3·10⁻¹⁸`, za mało na „1 na 10¹⁹”. -/
theorem II_07_14 :
    (mersenne 61).Prime ∧ mersenne 61 = p61 ∧ p61 = 2 ^ 61 - 1 ∧
    P61 * 18 = p61 - 1 ∧ 10 ^ 17 ≤ P61 ∧ P61 < 10 ^ 18 ∧
    Function.minimalPeriod (stepM : M4 p61 → M4 p61) idM = P61 ∧
    (∀ k, (kot : ZMod p61 × ZMod p61 → _)^[k] = id ↔ P61 ∣ k) ∧
    P61 * 10 ^ 19 < p61 ^ 2 ∧ ¬ (3 * p61 * 10 ^ 19 < p61 ^ 2) := by
  have hmp : (mersenne 61).Prime := lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
  have hpow : ∀ e, e < 2 ^ 64 → (stepM^[e] idM : M4 p61) = powM 64 kotM e := by
    intro e he
    apply applyM_inj
    rw [← kot_iter, applyM_powM 64 _ e he, kot_eq]
  have hLp : ∀ r ∈ [5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321], Nat.Prime r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : [5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321].prod = P61 := by decide
  have cP : (powM 64 kotM P61 : M4 p61) = idM := by decide +kernel
  have cq : ([5, 7, 11, 13, 31, 41, 61, 151, 331, 1321].all
      (fun q => decide ((powM 64 kotM (P61 / q) : M4 p61) ≠ idM))) = true := by decide +kernel
  have per : Function.minimalPeriod (stepM : M4 p61 → M4 p61) idM = P61 := by
    apply period_eq _ _ P61 (by norm_num)
    · rw [hpow _ (by norm_num), cP]
    · intro q hq hdq
      have hq' := prime_dvd_list_prod hq _ hLp (by rw [hprod]; exact hdq)
      rw [hpow _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
      have := List.all_eq_true.mp cq q (by simp at hq' ⊢; omega)
      simpa using this
  refine ⟨hmp, by decide, by decide, by decide, by decide, by decide, per, fun k => ?_,
    by decide, by decide⟩
  rw [kot_iter, ← applyM_idM]
  constructor
  · intro h
    have : Function.IsPeriodicPt (stepM : M4 p61 → M4 p61) k idM := applyM_inj h
    rwa [Function.isPeriodicPt_iff_minimalPeriod_dvd, per] at this
  · intro h
    have : Function.IsPeriodicPt (stepM : M4 p61 → M4 p61) k idM := by
      rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, per]; exact h
    exact congrArg applyM this

/-! ## Rozdział 8. Sprawiedliwy, ale przewidywalny -/

/-- **II-08.4** (l. 645) „Uczciwa moneta daje tu 50%, bo przeszłość nic jej nie mówi.”
MODEL: 9 rzutów uczciwą monetą = 512 równo prawdopodobnych ciągów. Dowolna reguła zgadująca
dziewiąty rzut z ośmiu poprzednich trafia dokładnie w 256 z 512 przypadków. -/
theorem II_08_4 (g : (Fin 8 → Bool) → Bool) :
    Fintype.card {s : (Fin 8 → Bool) × Bool // g s.1 = s.2} = 2 ^ 8 ∧
    Fintype.card ((Fin 8 → Bool) × Bool) = 2 ^ 9 := by
  constructor
  · have e : {s : (Fin 8 → Bool) × Bool // g s.1 = s.2} ≃ (Fin 8 → Bool) :=
      { toFun := fun s => s.1.1
        invFun := fun x => ⟨(x, g x), rfl⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          simp only at h
          subst h; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]; simp
  · simp

/-- **II-08.5** (l. 647) „Ośmiu rzutów pod rząd można ułożyć na 256 sposobów”; (l. 649) „Dla n = 8
daje to 16” (2·8). -/
theorem II_08_5 : Fintype.card (Fin 8 → Bool) = 256 ∧ 2 * 8 = 16 := by
  refine ⟨by simp, rfl⟩

/-- **II-08.9** (l. 655) „Rozkład mówi, jak często coś wypada. Nieprzewidywalność mówi, czy da się
zgadnąć, co wypadnie następne. To dwie różne cechy i można mieć jedną bez drugiej.”
Przykład: ciąg 0,1,0,1,… ma dokładnie połowę jedynek w każdym odcinku `2k`, a następny wyraz jest
zawsze wyznaczony przez poprzedni. -/
theorem II_08_9 :
    (∀ k : ℕ, ((Finset.range (2 * k)).filter (fun n => n % 2 = 1)).card = k) ∧
    (∀ n : ℕ, (n + 1) % 2 = 1 - n % 2) := by
  refine ⟨fun k => ?_, fun n => by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.range_add_one, Finset.filter_insert,
      Finset.range_add_one, Finset.filter_insert]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ¬ (2 * k) % 2 = 1 := by omega
    rw [if_pos h1, if_neg h2, Finset.card_insert_of_notMem, ih]
    simp

/-- Sprawdzenie (jądro): mnożnik Javy nie przenosi żadnej niezerowej różnicy `d < 2¹⁶` blisko zera
modulo 2⁴⁸. -/
theorem javaOK :
    (List.range 65536).all (fun d => d = 0 ∨ (65536 ≤ (25214903917 * d) % 281474976710656 ∧
      (25214903917 * d) % 281474976710656 ≤ 281474976710656 - 65536)) = true := by
  decide +kernel

/-- **II-08.10** (l. 661, podpis Rys. 8.2) „Jego stan to 48 cyfr dwójkowych, a każda liczba, którą
pokazuje, to 32 najstarsze z nich. … jest jednym z 2¹⁶ = 65 536 kandydatów. … druga liczba zawęża je
do jednego.”  Dwa stany o tych samych 32 górnych bitach, które dają tę samą następną liczbę
(32 górne bity następnego stanu), są równe — dla każdego stanu, bez wyjątków. -/
theorem II_08_10 :
    2 ^ 16 = 65536 ∧
    ∀ s1 s2 : ℕ, s1 < 281474976710656 → s2 < 281474976710656 →
      s1 / 65536 = s2 / 65536 →
      ((25214903917 * s1 + 11) % 281474976710656) / 65536 =
        ((25214903917 * s2 + 11) % 281474976710656) / 65536 → s1 = s2 := by
  refine ⟨by norm_num, fun s1 s2 h1 h2 h3 h4 => ?_⟩
  have hok : ∀ d, d < 65536 → d = 0 ∨ (65536 ≤ (25214903917 * d) % 281474976710656 ∧
      (25214903917 * d) % 281474976710656 ≤ 281474976710656 - 65536) := by
    intro d hd
    have := List.all_eq_true.mp javaOK d (List.mem_range.mpr hd)
    simpa using this
  -- przypadek ogólny: s' = s + d, d ≠ 0, d < 2¹⁶
  have core : ∀ s d : ℕ, 0 < d → d < 65536 →
      ((25214903917 * s + 11) % 281474976710656) / 65536 =
        ((25214903917 * (s + d) + 11) % 281474976710656) / 65536 → False := by
    intro s d hd0 hd1 h4
    have hd := hok d hd1
    rw [show 25214903917 * (s + d) + 11 = (25214903917 * s + 11) + 25214903917 * d by ring] at h4
    have e1 := Nat.div_add_mod (25214903917 * s + 11) 281474976710656
    have e2 := Nat.div_add_mod ((25214903917 * s + 11) + 25214903917 * d) 281474976710656
    have e3 := Nat.div_add_mod (25214903917 * d) 281474976710656
    have m1 := Nat.mod_lt (25214903917 * s + 11) (show 0 < 281474976710656 by norm_num)
    have m2 := Nat.mod_lt ((25214903917 * s + 11) + 25214903917 * d)
      (show 0 < 281474976710656 by norm_num)
    have t1 := Nat.div_add_mod ((25214903917 * s + 11) % 281474976710656) 65536
    have t2 := Nat.div_add_mod (((25214903917 * s + 11) + 25214903917 * d) % 281474976710656) 65536
    have u1 := Nat.mod_lt ((25214903917 * s + 11) % 281474976710656) (show 0 < 65536 by norm_num)
    have u2 := Nat.mod_lt (((25214903917 * s + 11) + 25214903917 * d) % 281474976710656)
      (show 0 < 65536 by norm_num)
    generalize ((25214903917 * s + 11) % 281474976710656) % 65536 = v1 at *
    generalize (((25214903917 * s + 11) + 25214903917 * d) % 281474976710656) % 65536 = v2 at *
    generalize ((25214903917 * s + 11) % 281474976710656) / 65536 = w1 at *
    generalize (((25214903917 * s + 11) + 25214903917 * d) % 281474976710656) / 65536 = w2 at *
    generalize (25214903917 * s + 11) % 281474976710656 = r1 at *
    generalize ((25214903917 * s + 11) + 25214903917 * d) % 281474976710656 = r2 at *
    generalize (25214903917 * d) % 281474976710656 = r3 at *
    generalize (25214903917 * s + 11) / 281474976710656 = q1 at *
    generalize ((25214903917 * s + 11) + 25214903917 * d) / 281474976710656 = q2 at *
    generalize (25214903917 * d) / 281474976710656 = q3 at *
    generalize 25214903917 * s + 11 = X at *
    generalize 25214903917 * d = Y at *
    omega
  rcases lt_trichotomy s1 s2 with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, s2 = s1 + d := ⟨s2 - s1, by omega⟩
    exact absurd (core s1 d (by omega) (by omega) h4) id
  · exact h
  · obtain ⟨d, rfl⟩ : ∃ d, s1 = s2 + d := ⟨s1 - s2, by omega⟩
    exact absurd (core s2 d (by omega) (by omega) h4.symm) id

/-- **II-08.18** (l. 681) „Każda liczba pierwsza większa od pięciu kończy się na 1, 3, 7 albo 9.”
oraz (l. 681) twierdzenie Dirichleta — w każdej z tych klas jest nieskończenie wiele pierwszych
(`Nat.infinite_setOfPred_prime_and_eq_mod`). Równe *proporcje* (de la Vallée Poussin) — poza
zasięgiem, patrz mapa. -/
theorem II_08_18 :
    (∀ p : ℕ, p.Prime → 5 < p → p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9) ∧
    (∀ a : ZMod 10, IsUnit a → {p : ℕ | p.Prime ∧ (p : ZMod 10) = a}.Infinite) := by
  refine ⟨fun p hp h5 => ?_, fun a ha => Nat.infinite_setOfPred_prime_and_eq_mod ha⟩
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h5' : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h; omega
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **II-05.11** (część pełna, l. 507) „Przejrzałem wszystkie dziesięć tysięcy możliwych startów. Każdy
kończy w jednej z zaledwie ośmiu pułapek. Prawie co piąty start, 1968 na 10 000, kończy w zerze”.
Dla każdego z 10 000 startów po 107 krokach stan leży w jednej z ośmiu pętli (`pulapki`, zamkniętych
na `ms` — patrz `II_05_11`), a w zerze kończy dokładnie 1968 startów. Liczone w jądrze. -/
theorem II_05_11_pelne :
    (List.range 10000).all (fun x => pulapki.contains (ms^[107] x)) = true ∧
    ((List.range 10000).filter (fun x => ms^[107] x == 0)).length = 1968 := by
  constructor
  · decide +kernel
  · decide +kernel

end LekcjaModulo.Czesc2

/-! ## Kontrola aksjomatów -/
#print axioms LekcjaModulo.Czesc2.II_05_2
#print axioms LekcjaModulo.Czesc2.II_05_4
#print axioms LekcjaModulo.Czesc2.II_05_7
#print axioms LekcjaModulo.Czesc2.II_05_7'
#print axioms LekcjaModulo.Czesc2.II_05_9
#print axioms LekcjaModulo.Czesc2.II_05_10
#print axioms LekcjaModulo.Czesc2.II_05_11
#print axioms LekcjaModulo.Czesc2.II_05_14
#print axioms LekcjaModulo.Czesc2.II_05_14'
#print axioms LekcjaModulo.Czesc2.II_06_2
#print axioms LekcjaModulo.Czesc2.II_06_5
#print axioms LekcjaModulo.Czesc2.aff_sqA
#print axioms LekcjaModulo.Czesc2.aff_iter_sqA
#print axioms LekcjaModulo.Czesc2.II_06_6
#print axioms LekcjaModulo.Czesc2.II_06_7
#print axioms LekcjaModulo.Czesc2.II_06_9
#print axioms LekcjaModulo.Czesc2.II_06_13
#print axioms LekcjaModulo.Czesc2.II_06_17
#print axioms LekcjaModulo.Czesc2.prime_pow_inj
#print axioms LekcjaModulo.Czesc2.II_06_24
#print axioms LekcjaModulo.Czesc2.II_06_20
#print axioms LekcjaModulo.Czesc2.II_06_22
#print axioms LekcjaModulo.Czesc2.II_07_1
#print axioms LekcjaModulo.Czesc2.II_07_3
#print axioms LekcjaModulo.Czesc2.II_07_4
#print axioms LekcjaModulo.Czesc2.II_07_7
#print axioms LekcjaModulo.Czesc2.applyM_mulM
#print axioms LekcjaModulo.Czesc2.applyM_idM
#print axioms LekcjaModulo.Czesc2.kot_eq
#print axioms LekcjaModulo.Czesc2.applyM_inj
#print axioms LekcjaModulo.Czesc2.kot_iter
#print axioms LekcjaModulo.Czesc2.applyM_powM
#print axioms LekcjaModulo.Czesc2.period_eq
#print axioms LekcjaModulo.Czesc2.prime_dvd_list_prod
#print axioms LekcjaModulo.Czesc2.II_07_9
#print axioms LekcjaModulo.Czesc2.II_07_13
#print axioms LekcjaModulo.Czesc2.II_07_14
#print axioms LekcjaModulo.Czesc2.II_08_4
#print axioms LekcjaModulo.Czesc2.II_08_5
#print axioms LekcjaModulo.Czesc2.II_08_9
#print axioms LekcjaModulo.Czesc2.javaOK
#print axioms LekcjaModulo.Czesc2.II_08_10
#print axioms LekcjaModulo.Czesc2.II_08_18
#print axioms LekcjaModulo.Czesc2.II_05_11_pelne
