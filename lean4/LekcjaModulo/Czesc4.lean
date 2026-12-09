/-
# „Lekcja modulo” — Część IV „Granice korelacji” (szkic.md, linie 1138–1319)

Formalizacja przejść matematycznych (MAT), rachunków (NUM) i matematyki o modelach (MODEL).
Numery linii według szkic.md po dopisaniu 10 linii do prologu (stan 21.11.2026).
Mapa wszystkich przejść: `lean-przejscia/czesc-4-5-epilog-dodatki.md`.

Zasady: bez `sorry`, `admit`, własnych aksjomatów; na końcu `#print axioms`.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.ZMod.Basic

open Real MeasureTheory

namespace LekcjaModulo.Czesc4

/-! ## Otwarcie części IV: dwa światy -/

/-- **IV-0.1** (l. 1154) „Symetrie obu układów to ta sama grupa Lorentza, tylko z odwrotnym
znakiem odległości.”

MODEL: forma odległości `B` (np. forma Minkowskiego sygnatury (3,1)) i forma `-B` (sygnatura (1,3)).
Przekształcenie zachowuje `B` dokładnie wtedy, gdy zachowuje `-B`, więc grupy symetrii są równe.
Wierność: pełna dla zdania matematycznego (O(3,1) = O(1,3) jako zbiory przekształceń). -/
theorem IV_0_1 {V R : Type*} [Ring R] (B : V → V → R) (f : V → V) :
    (∀ x y, B (f x) (f y) = B x y) ↔ (∀ x y, -B (f x) (f y) = -B x y) := by
  constructor
  · intro h x y; rw [h]
  · intro h x y; exact neg_inj.mp (h x y)

/-! ## Rozdział 13. Zegar potrzebuje dwóch rytmów -/

/-- **IV-13.1** (l. 1170) „jeśli wszystkie procesy przyspieszą o ten sam czynnik, równania ruchu
zmienią jedynie podziałkę”.

MODEL: dowolne równanie ruchu `x' = F(x)`. Jeśli `x` je spełnia, to świat przyspieszony
`t ↦ x(c·t)` spełnia `y' = c·F(y)`: ta sama dynamika, inna podziałka czasu.
Wierność: dobra dla równań pierwszego rzędu (dla układów wektorowych dowód jest identyczny). -/
theorem IV_13_1 {F : ℝ → ℝ} {x : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (F (x t)) t) (c : ℝ) :
    ∀ t, HasDerivAt (fun s => x (c * s)) (c * F (x (c * t))) t := by
  intro t
  have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 := (hx (c * t)).comp t h1
  simpa [Function.comp_def, mul_comm] using h2

/-- **IV-13.1b** (l. 1170) „a wszystkie wzajemne relacje zostaną takie same”: stosunek dwóch
rytmów nie zmienia się, gdy oba przyspieszą o ten sam czynnik `c ≠ 0`. -/
theorem IV_13_1b (ωA ωB c : ℝ) (hc : c ≠ 0) : (c * ωB) / (c * ωA) = ωB / ωA :=
  mul_div_mul_left ωB ωA hc

/-- **IV-13.3** (l. 1174) „stan, który cały kręci swoją wspólną fazą, pozostaje dokładnie tym
samym stanem”.

MODEL: stan `ψ ∈ ℂⁿ`, dowolny pomiar opisany wektorem `χ`; amplituda `⟨χ, ψ⟩` po pomnożeniu
`ψ` przez wspólną fazę `e^{iφ}` ma ten sam moduł, więc wszystkie prawdopodobieństwa są te same.
Wierność: pełna dla skończenie wymiarowej mechaniki kwantowej. -/
theorem IV_13_3 {n : ℕ} (χ ψ : Fin n → ℂ) (φ : ℝ) :
    ‖∑ i, star (χ i) * (Complex.exp (φ * Complex.I) * ψ i)‖ = ‖∑ i, star (χ i) * ψ i‖ := by
  have h : ∑ i, star (χ i) * (Complex.exp (φ * Complex.I) * ψ i)
      = Complex.exp (φ * Complex.I) * ∑ i, star (χ i) * ψ i := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **IV-13.5** (l. 1180) „przyrost wskazań B do przyrostu wskazań A równa się stosunkowi ich
częstości, dN_B / dN_A = ω_B / ω_A”.

MODEL: zegar o częstości `ω` po czasie `t` ma `N = ω t / (2π)` obiegów (ułamkowe też się liczą).
Stosunek wskazań (i stosunek ich przyrostów `ω/(2π)`) to `ω_B/ω_A`. -/
theorem IV_13_5 (ωA ωB t : ℝ) (hA : ωA ≠ 0) (ht : t ≠ 0) :
    (ωB * t / (2 * π)) / (ωA * t / (2 * π)) = ωB / ωA ∧
    (ωB / (2 * π)) / (ωA / (2 * π)) = ωB / ωA := by
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor <;> field_simp

/-- **IV-13.6** (l. 1182) „przy blokadzie 3:1 ten stosunek jest stały jak w przekładni”.

MODEL: blokada `θ_t − 3 θ_s = C` w każdej chwili. Wtedy tempo `θ_t` jest zawsze trzykrotnością
tempa `θ_s` — stały stosunek 3, niezależnie od chwili. -/
theorem IV_13_6 {θt θs : ℝ → ℝ} {C v t : ℝ} (h : ∀ t, θt t - 3 * θs t = C)
    (hs : HasDerivAt θs v t) : HasDerivAt θt (3 * v) t := by
  have e : θt = fun t => 3 * θs t + C := funext fun t => by linarith [h t]
  rw [e]
  exact (hs.const_mul 3).add_const C

/-- **IV-13.8** (l. 1186) „tarcza zna resztę, ale nie zna liczby pełnych obrotów”.

MODEL: tarcza o 12 kreskach = `ZMod 12`. Dodanie pełnego obrotu nie zmienia wskazania,
więc ze wskazania nie da się odczytać liczby obrotów. -/
theorem IV_13_8 (n : ℤ) : ((n + 12 : ℤ) : ZMod 12) = (n : ZMod 12) := by
  have h : ((12 : ℤ) : ZMod 12) = 0 := by decide
  rw [Int.cast_add, h, add_zero]

/-- Oddychający wzorzec (breather) równania sine-Gordona `φ_tt − φ_xx + sin φ = 0`,
z częstością `0 < ω < 1`: `φ(x,t) = 4 arctan( (√(1−ω²)/ω) · sin(ωt) / cosh(√(1−ω²) x) )`. -/
noncomputable def oddech (ω x t : ℝ) : ℝ :=
  4 * arctan ((√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x))

/-- **IV-13.11** (l. 1192–1194) „Rośnie, opada, zapada się w dolinę, wraca. I tak w kółko,
w tym samym miejscu”.

Udowodnione: (1) wzorzec jest okresowy w czasie z okresem `2π/ω` (w każdym punkcie `x`);
(2) gdy `sin(ωt) > 0` jest garbem (`φ > 0`), gdy `sin(ωt) < 0` — doliną (`φ < 0`).
Niesprawdzone tutaj: że ten wzór spełnia równanie sine-Gordona (patrz mapa, 🧱). -/
theorem IV_13_11 (ω x t : ℝ) (hω : 0 < ω) (hω1 : ω < 1) :
    oddech ω x (t + 2 * π / ω) = oddech ω x t ∧
    (0 < sin (ω * t) → 0 < oddech ω x t) ∧
    (sin (ω * t) < 0 → oddech ω x t < 0) := by
  have hk : 0 < √(1 - ω ^ 2) / ω := by
    apply div_pos _ hω
    apply Real.sqrt_pos.mpr; nlinarith
  have hc : 0 < cosh (√(1 - ω ^ 2) * x) := cosh_pos _
  refine ⟨?_, ?_, ?_⟩
  · unfold oddech
    have : ω * (t + 2 * π / ω) = ω * t + 2 * π := by field_simp
    rw [this, sin_add_two_pi]
  · intro hs
    unfold oddech
    have : 0 < arctan ((√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x)) :=
      arctan_pos.mpr (div_pos (mul_pos hk hs) hc)
    linarith
  · intro hs
    unfold oddech
    have hneg : (√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hs) hc
    have : arctan ((√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x)) < 0 := by
      have := arctan_strictMono hneg
      rwa [arctan_zero] at this
    linarith

/-- **IV-13.13** (l. 1200) „dziesięć i szesnaście obiegów … czyli pięć na każde osiem …
o połowę, do pięciu i ośmiu obiegów. Stosunek ich wskazań zostaje pięć do ośmiu.”

NUM + MODEL: 10:16 = 5:8; po wspólnym spowolnieniu o dowolny czynnik `c ≠ 0` stosunek się nie
zmienia (tu `c = 2`). -/
theorem IV_13_13 :
    (10 : ℚ) / 16 = 5 / 8 ∧ (10 : ℚ) / 2 = 5 ∧ (16 : ℚ) / 2 = 8 ∧
    ∀ c : ℚ, c ≠ 0 → (10 / c) / (16 / c) = 5 / 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun c hc => ?_⟩
  field_simp; norm_num

/-- **IV-13.16** (l. 1210) „masa skraca się z równania, jak u Galileusza”.

MODEL: równanie ruchu `m · a = m · g`, w którym ta sama wielkość `m` daje bezwładność i sprzężenie
z otoczeniem (założenie zasady równoważności, wpisane na wejściu — jak mówi książka). Wtedy
`a = g` dla każdej masy `m ≠ 0`. -/
theorem IV_13_16 (m a g : ℝ) (hm : m ≠ 0) (h : m * a = m * g) : a = g :=
  mul_left_cancel₀ hm h

/-! ## Rozdział 14. Mocniej niż kwant — gra CHSH -/

/-- Warunek wygranej: lampki zgodne, chyba że oboje nacisnęli 1 (wtedy muszą się różnić).
Lampki: `true` = plus, `false` = minus; przyciski: `false` = 0, `true` = 1. -/
def wygrana (x y a b : Bool) : Bool := (xor a b) == (x && y)

/-- Liczba wygranych rund (z czterech równie częstych par przycisków) dla planu gotowego:
Ania odpowiada `fa x`, Bartek `fb y`. -/
def ileWygranych (fa fb : Bool → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Bool × Bool => wygrana p.1 p.2 (fa p.1) (fb p.2))).card

/-- **IV-14.1** (l. 1230) „Prosta strategia, »zawsze zapalaj plus«, wygrywa w trzech rundach
na cztery”. -/
theorem IV_14_1 : ileWygranych (fun _ => true) (fun _ => true) = 3 := by decide

/-- **IV-14.2a** (l. 1230) „Żaden plan ustalony z góry … nie przekroczy 75%” — plany
deterministyczne: każdy z 16 planów wygrywa najwyżej 3 z 4 par przycisków. -/
theorem IV_14_2a : ∀ fa fb : Bool → Bool, ileWygranych fa fb ≤ 3 := by decide

/-- **IV-14.2b** (l. 1230) „choćby inny w każdej kopercie” — plany losowane ze wspólnego źródła
(koperty) z dowolnymi wagami `w`: średnia częstość wygranej ≤ 3/4. -/
theorem IV_14_2b {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (fa fb : Fin n → Bool → Bool) :
    (∑ i, w i * (ileWygranych (fa i) (fb i) : ℝ)) / 4 ≤ 3 / 4 := by
  have h : ∑ i, w i * (ileWygranych (fa i) (fb i) : ℝ) ≤ ∑ i, w i * 3 := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    exact_mod_cast IV_14_2a (fa i) (fb i)
  rw [← Finset.sum_mul, hw1] at h
  linarith

/-- **IV-14.6** (l. 1236) „częstość wygranych równa się ½ + S/8”.

MODEL: `p_xy` = prawdopodobieństwo zgodnych lampek przy przyciskach `x, y` (przyciski
równie częste); korelacja `E_xy = 2 p_xy − 1`; `S = E₀₀ + E₀₁ + E₁₀ − E₁₁`. -/
theorem IV_14_6 (p00 p01 p10 p11 : ℝ) :
    (p00 + p01 + p10 + (1 - p11)) / 4 =
      1 / 2 + ((2 * p00 - 1) + (2 * p01 - 1) + (2 * p10 - 1) - (2 * p11 - 1)) / 8 := by
  ring

/-- Kluczowa nierówność punktowa (CHSH dla jednego ukrytego stanu). -/
lemma chsh_pkt {a0 a1 b0 b1 : ℝ} (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1)
    (hb1 : |b1| ≤ 1) : |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2 := by
  have e : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
  rw [e]
  have h1 : |a0 * (b0 + b1)| ≤ |b0 + b1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha0
  have h2 : |a1 * (b0 - b1)| ≤ |b0 - b1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha1
  have h3 : |b0 + b1| + |b0 - b1| ≤ 2 := by
    rw [abs_le] at hb0 hb1
    rcases abs_cases (b0 + b1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (b0 - b1) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    linarith [hb0.1, hb0.2, hb1.1, hb1.2]
  calc |a0 * (b0 + b1) + a1 * (b0 - b1)| ≤ |a0 * (b0 + b1)| + |a1 * (b0 - b1)| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- **IV-14.8** (l. 1240) „Jeśli za korelacjami stoi ukryty stan ustalony przy źródle, a gracze
wybierają przyciski swobodnie, to 75% i ani procenta więcej” — twierdzenie Bella (CHSH 1969).

MODEL (najogólniejszy lokalny): ukryty stan `ω` z dowolnym rozkładem prawdopodobieństwa `μ`
NIEZALEŻNYM od ustawień; odczyt Ani zależy tylko od `ω` i jej przycisku (`A₀, A₁`), Bartka tylko
od `ω` i jego przycisku (`B₀, B₁`); wartości w `[−1, 1]` (wolno też losować lokalnie — wtedy
`A, B` to średnie odczyty). Wtedy `|S| ≤ 2`. Wierność: pełna. -/
theorem IV_14_8 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A0 A1 B0 B1 : Ω → ℝ) (hA0 : ∀ ω, |A0 ω| ≤ 1) (hA1 : ∀ ω, |A1 ω| ≤ 1)
    (hB0 : ∀ ω, |B0 ω| ≤ 1) (hB1 : ∀ ω, |B1 ω| ≤ 1) :
    |∫ ω, (A0 ω * B0 ω + A0 ω * B1 ω + A1 ω * B0 ω - A1 ω * B1 ω) ∂μ| ≤ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 2)
    (f := fun ω => A0 ω * B0 ω + A0 ω * B1 ω + A1 ω * B0 ω - A1 ω * B1 ω)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact chsh_pkt (hA0 ω) (hA1 ω) (hB0 ω) (hB1 ω))
  simpa [Real.norm_eq_abs] using h

/-- **IV-14.8b** (l. 1236, 1240) Ta sama granica w zapisie przez cztery korelacje
`E_xy = ∫ A_x B_y dμ` (przy całkowalności, która dla ograniczonych odczytów zachodzi zawsze),
oraz częstość wygranej `½ + S/8 ≤ 3/4`. -/
theorem IV_14_8b {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A0 A1 B0 B1 : Ω → ℝ) (hA0 : ∀ ω, |A0 ω| ≤ 1) (hA1 : ∀ ω, |A1 ω| ≤ 1)
    (hB0 : ∀ ω, |B0 ω| ≤ 1) (hB1 : ∀ ω, |B1 ω| ≤ 1)
    (i00 : Integrable (fun ω => A0 ω * B0 ω) μ) (i01 : Integrable (fun ω => A0 ω * B1 ω) μ)
    (i10 : Integrable (fun ω => A1 ω * B0 ω) μ) (i11 : Integrable (fun ω => A1 ω * B1 ω) μ) :
    let S := (∫ ω, A0 ω * B0 ω ∂μ) + (∫ ω, A0 ω * B1 ω ∂μ) + (∫ ω, A1 ω * B0 ω ∂μ)
      - (∫ ω, A1 ω * B1 ω ∂μ)
    |S| ≤ 2 ∧ 1 / 2 + S / 8 ≤ 3 / 4 := by
  intro S
  have hS : S = ∫ ω, (A0 ω * B0 ω + A0 ω * B1 ω + A1 ω * B0 ω - A1 ω * B1 ω) ∂μ := by
    have j2 : Integrable (fun ω => A0 ω * B0 ω + A0 ω * B1 ω) μ := i00.add i01
    have j3 : Integrable (fun ω => A0 ω * B0 ω + A0 ω * B1 ω + A1 ω * B0 ω) μ := j2.add i10
    simp only [S]
    rw [integral_sub j3 i11, integral_add j2 i10, integral_add i00 i01]
  have h := IV_14_8 μ A0 A1 B0 B1 hA0 hA1 hB0 hB1
  rw [← hS] at h
  refine ⟨h, ?_⟩
  have := (abs_le.mp h).2
  linarith

/-- **IV-14.9** (l. 1240, 1252–1254) „Kto chce mieć ukryty zegar i 85%, musi z czegoś
zrezygnować” — żaden model lokalny z rozkładem niezależnym od ustawień nie daje `S = 2√2`
(ani niczego powyżej 2). To samo zdanie stoi za l. 1244 (wspólna faza nie przekracza 2),
l. 1254 („każdy szczebel ponad 2 kupuje się zależnością ukrytego stanu od ustawień”) i l. 1435. -/
theorem IV_14_9 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A0 A1 B0 B1 : Ω → ℝ) (hA0 : ∀ ω, |A0 ω| ≤ 1) (hA1 : ∀ ω, |A1 ω| ≤ 1)
    (hB0 : ∀ ω, |B0 ω| ≤ 1) (hB1 : ∀ ω, |B1 ω| ≤ 1) :
    ∫ ω, (A0 ω * B0 ω + A0 ω * B1 ω + A1 ω * B0 ω - A1 ω * B1 ω) ∂μ < 2 * √2 := by
  have h := (abs_le.mp (IV_14_8 μ A0 A1 B0 B1 hA0 hA1 hB0 hB1)).2
  have hs : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **IV-14.7a** (l. 1236) „Mechanika kwantowa daje najwyżej 2√2” — twierdzenie Cirelsona.

MODEL: przestrzeń Hilberta `H` (rzeczywista; zespoloną obejmuje to przez iloczyn `Re⟨·,·⟩`,
względem którego operatory samosprzężone są symetryczne), obserwable o wynikach ±1:
symetryczne `A_x, B_y` z `A² = B² = 1`, stan `v`. Wartość oczekiwana operatora CHSH
`⟨v, (A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁) v⟩ ≤ 2√2 ‖v‖²`.
Dowód: suma kwadratów `‖√2 A₀v − (B₀+B₁)v‖² + ‖√2 A₁v − (B₀−B₁)v‖² = 8‖v‖² − 2√2·S`.
Wierność: pełna dla skończenie i nieskończenie wymiarowych przestrzeni (operatory ograniczone);
przemienność `A` z `B` (lokalność) nie jest nawet potrzebna do tej nierówności. -/
theorem IV_14_7a {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A0 A1 B0 B1 : H →ₗ[ℝ] H)
    (sA0 : ∀ x y, inner ℝ (A0 x) y = inner ℝ x (A0 y))
    (sA1 : ∀ x y, inner ℝ (A1 x) y = inner ℝ x (A1 y))
    (sB0 : ∀ x y, inner ℝ (B0 x) y = inner ℝ x (B0 y))
    (sB1 : ∀ x y, inner ℝ (B1 x) y = inner ℝ x (B1 y))
    (qA0 : ∀ x, A0 (A0 x) = x) (qA1 : ∀ x, A1 (A1 x) = x)
    (qB0 : ∀ x, B0 (B0 x) = x) (qB1 : ∀ x, B1 (B1 x) = x) (v : H) :
    inner ℝ v (A0 (B0 v) + A0 (B1 v) + A1 (B0 v) - A1 (B1 v)) ≤ 2 * √2 * ‖v‖ ^ 2 := by
  set r := √2 with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 2
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  -- normy jednostkowe obserwabli
  have nrm : ∀ (T : H →ₗ[ℝ] H), (∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) →
      (∀ x, T (T x) = x) → ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro T sT qT
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sT, qT]
  have nA0 := nrm A0 sA0 qA0
  have nA1 := nrm A1 sA1 qA1
  have nB0 := nrm B0 sB0 qB0
  have nB1 := nrm B1 sB1 qB1
  -- wartość oczekiwana jako iloczyny skalarne
  have hT : inner ℝ v (A0 (B0 v) + A0 (B1 v) + A1 (B0 v) - A1 (B1 v)) =
      inner ℝ (A0 v) (B0 v) + inner ℝ (A0 v) (B1 v) + inner ℝ (A1 v) (B0 v)
        - inner ℝ (A1 v) (B1 v) := by
    rw [inner_sub_right, inner_add_right, inner_add_right, sA0, sA0, sA1, sA1]
  rw [hT]
  set p := inner ℝ (A0 v) (B0 v)
  set q := inner ℝ (A0 v) (B1 v)
  set s := inner ℝ (A1 v) (B0 v)
  set t := inner ℝ (A1 v) (B1 v)
  set c := inner ℝ (B0 v) (B1 v)
  have hX : 0 ≤ ‖r • A0 v - (B0 v + B1 v)‖ ^ 2 := sq_nonneg _
  have hY : 0 ≤ ‖r • A1 v - (B0 v - B1 v)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, real_inner_smul_left, inner_add_right,
    Real.norm_eq_abs, abs_of_nonneg hr0] at hX
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_left, inner_sub_right,
    Real.norm_eq_abs, abs_of_nonneg hr0] at hY
  have e1 : (r * ‖A0 v‖) ^ 2 = 2 * ‖v‖ ^ 2 := by rw [mul_pow, nA0, sq, hr2]
  have e2 : (r * ‖A1 v‖) ^ 2 = 2 * ‖v‖ ^ 2 := by rw [mul_pow, nA1, sq, hr2]
  rw [e1, nB0, nB1] at hX
  rw [e2, nB0, nB1] at hY
  -- 0 ≤ 8‖v‖² − 2 r (p + q + s − t)
  have h8 : 2 * r * (p + q + s - t) ≤ 8 * ‖v‖ ^ 2 := by nlinarith
  have h4 : 4 * (p + q + s - t) ≤ 8 * r * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h8 hr0
    calc 4 * (p + q + s - t) = r * (2 * r * (p + q + s - t)) := by
          rw [show r * (2 * r * (p + q + s - t)) = 2 * (r * r) * (p + q + s - t) by ring, hr2]
          ring
      _ ≤ r * (8 * ‖v‖ ^ 2) := this
      _ = 8 * r * ‖v‖ ^ 2 := by ring
  linarith

/-- **IV-14.7b** (l. 1232, 1236) „para wygrywa w około 85% rund … 2√2, czyli około 2,83”.

NUM + MODEL: przy kwantowej korelacji `E(α,β) = cos(α−β)` (wzór mechaniki kwantowej dla par
splątanych, przyjęty jako dana fizyczna) kąty `α₀=0, α₁=π/2, β₀=π/4, β₁=−π/4` (0, ¼, ⅛, −⅛ obrotu) dają `S = 2√2`;
częstość wygranej dokładnie `(2+√2)/4 = cos²(1/16 obrotu)`; widełki dziesiętne poniżej są
udowodnionymi przedziałami wymiernymi, nie wartościami;
częstość wygranej `½ + 2√2/8 = (2+√2)/4 ∈ (0,85; 0,86)`; `2√2 ∈ (2,82; 2,83)`. -/
theorem IV_14_7b :
    cos (0 - π / 4) + cos (0 - (-(π / 4))) + cos (π / 2 - π / 4) - cos (π / 2 - (-(π / 4)))
      = 2 * √2 ∧
    (0.85 : ℝ) < 1 / 2 + 2 * √2 / 8 ∧ 1 / 2 + 2 * √2 / 8 < (0.86 : ℝ) ∧
    (2.82 : ℝ) < 2 * √2 ∧ 2 * √2 < (2.83 : ℝ) := by
  have h1 : cos (0 - π / 4) = √2 / 2 := by rw [zero_sub, cos_neg, cos_pi_div_four]
  have h2 : cos (0 - (-(π / 4))) = √2 / 2 := by rw [zero_sub, neg_neg, cos_pi_div_four]
  have h3 : cos (π / 2 - π / 4) = √2 / 2 := by
    rw [show π / 2 - π / 4 = π / 4 by ring, cos_pi_div_four]
  have h4 : cos (π / 2 - (-(π / 4))) = -(√2 / 2) := by
    rw [show π / 2 - (-(π / 4)) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have hs : (1.41 : ℝ) < √2 := by
    rw [show (1.41 : ℝ) = √(1.41 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs' : √2 < (1.415 : ℝ) := by
    rw [show (1.415 : ℝ) = √(1.415 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by rw [h1, h2, h3, h4]; ring, by linarith, by linarith, by linarith, by linarith⟩

/-- Skrzynka PR: `P(a,b | x,y) = 1/2`, gdy `a ⊕ b = x ∧ y`, w przeciwnym razie 0. -/
def pr (x y a b : Bool) : ℚ := if xor a b = (x && y) then 1 / 2 else 0

/-- **IV-14.5** (l. 1234, 1236) „pudełka …, które wygrywają zawsze, a mimo to nie pozwalają
przesłać żadnej wiadomości … Idealna skrzynka daje 4”.

Udowodnione dla skrzynki PR: (1) to rozkład prawdopodobieństwa; (2) wygrana z
prawdopodobieństwem 1 przy każdej parze przycisków; (3) brak sygnału: lokalna statystyka Ani
nie zależy od przycisku Bartka i odwrotnie (zawsze 1/2); (4) `S = 4`. -/
theorem IV_14_5 :
    (∀ x y, pr x y false false + pr x y false true + pr x y true false + pr x y true true = 1) ∧
    (∀ x y, (if wygrana x y false false then pr x y false false else 0)
      + (if wygrana x y false true then pr x y false true else 0)
      + (if wygrana x y true false then pr x y true false else 0)
      + (if wygrana x y true true then pr x y true true else 0) = 1) ∧
    (∀ x y a, pr x y a false + pr x y a true = 1 / 2) ∧
    (∀ x y b, pr x y false b + pr x y true b = 1 / 2) ∧
    (let E := fun x y => pr x y false false + pr x y true true - pr x y false true - pr x y true false
     E false false + E false true + E true false - E true true = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> norm_num [pr]
  · intro x y; cases x <;> cases y <;> norm_num [pr, wygrana]
  · intro x y a; cases x <;> cases y <;> cases a <;> norm_num [pr]
  · intro x y b; cases x <;> cases y <;> cases b <;> norm_num [pr]
  · norm_num [pr]

/-- **IV-14.5b** (l. 1236) „Idealna skrzynka daje 4” — i więcej się nie da: każda korelacja
leży w `[−1, 1]`, więc `|S| ≤ 4` (granica algebraiczna). -/
theorem IV_14_5b (E00 E01 E10 E11 : ℝ) (h00 : |E00| ≤ 1) (h01 : |E01| ≤ 1) (h10 : |E10| ≤ 1)
    (h11 : |E11| ≤ 1) : |E00 + E01 + E10 - E11| ≤ 4 := by
  rw [abs_le] at *
  constructor <;> linarith [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]

/-- **IV-14.11** (l. 1246) „Dopisałem więc jeden człon: przesunięcie odczytu zależne od
ustawień obu pudełek. Od razu poszło … przy pełnym sprzężeniu w 4”.

MODEL: jeśli odczyt Bartka może zależeć od przycisku Ani (`B x y`), to `S = 4` osiąga już
odczyt bez żadnego ukrytego stanu: `A ≡ +1`, `B(x,y) = −1` tylko gdy `x = y = 1`.
To pokazuje, że „4” jest tu darmowe — z definicji nielokalne. -/
theorem IV_14_11 :
    let A : Bool → ℤ := fun _ => 1
    let B : Bool → Bool → ℤ := fun x y => if x && y then -1 else 1
    A false * B false false + A false * B false true + A true * B true false
      - A true * B true true = 4 := by
  decide

/-! ### „Zbyt łatwe”: S = 4 z dwóch minimów (l. 1266–1272) -/

/-- znak odczytu: +1 gdy argument dodatni, −1 w przeciwnym razie (jak w skrypcie
`fig_new_dwa_minima.py`). -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else -1

lemma sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := if_pos h
lemma sgn_neg {x : ℝ} (h : x < 0) : sgn x = -1 := if_neg (not_lt.mpr h.le)
lemma sgn_cases (x : ℝ) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn; split_ifs <;> simp

/-- koszt położenia ukrytego kąta `q` przy ustawieniach `a, b` (skrypt i T8:8358–8367). -/
noncomputable def koszt (a b q : ℝ) : ℝ := -cos (2 * (q - a)) - cos (2 * (q - b))

lemma koszt_eq (a b q : ℝ) : koszt a b q = -2 * cos (2 * q - a - b) * cos (a - b) := by
  unfold koszt
  have h1 : 2 * (q - a) = (2 * q - a - b) - (a - b) := by ring
  have h2 : 2 * (q - b) = (2 * q - a - b) + (a - b) := by ring
  rw [h1, h2, cos_sub, cos_add]; ring

/-- jeśli w `q*` czynnik `cos(2q*−a−b)·cos(a−b)` osiąga `|cos(a−b)|`, to `q*` jest globalnym
minimum kosztu. -/
lemma koszt_min (a b q0 : ℝ) (h : cos (2 * q0 - a - b) * cos (a - b) = |cos (a - b)|) :
    ∀ q, koszt a b q0 ≤ koszt a b q := by
  intro q
  rw [koszt_eq, koszt_eq]
  have h1 : cos (2 * q - a - b) * cos (a - b) ≤ |cos (a - b)| := by
    calc cos (2 * q - a - b) * cos (a - b) ≤ |cos (2 * q - a - b) * cos (a - b)| := le_abs_self _
      _ = |cos (2 * q - a - b)| * |cos (a - b)| := abs_mul _ _
      _ ≤ 1 * |cos (a - b)| := mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
      _ = |cos (a - b)| := one_mul _
  nlinarith

lemma cos_pi_div_eight_pos : 0 < cos (π / 8) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- **IV-14.18** (l. 1266–1272) „Ukryty stan to jeden kąt. Kąt trafia tam, gdzie jest
najtaniej, a koszt zależy od ustawień obu pudełek naraz. Odczyty są uczciwie lokalne …
A jednak wychodzi 4 … w 22,5°, 157,5°, 67,5° i 112,5°.”

MODEL (skrypt `fig_new_dwa_minima.py`): `a ∈ {0, π/2}`, `b ∈ {π/4, 3π/4}`, koszt
`C(q) = −cos 2(q−a) − cos 2(q−b)`, odczyty `A = sgn cos(q−a)`, `B = −sgn cos(q−b)`.
Kąty jako ułamek obrotu (2π = 1 obrót): ustawienia `a ∈ {0, ¼}`, `b ∈ {⅛, ⅜}` obrotu.
Udowodnione: dla każdej z czterech par kąty `π/8, 7π/8, 3π/8, 5π/8` = 1/16, 7/16, 3/16, 5/16
obrotu (odczyt: 22,5°, 157,5°, 67,5°, 112,5°) są globalnymi minimami kosztu, a korelacje w tych punktach dają
`E₀₀ − E₀₁ + E₁₀ + E₁₁ = −4`, czyli `|S| = 4` (kombinacja CHSH w konwencji skryptu). -/
theorem IV_14_18 :
    (∀ q, koszt 0 (π / 4) (π / 8) ≤ koszt 0 (π / 4) q) ∧
    (∀ q, koszt 0 (3 * π / 4) (7 * π / 8) ≤ koszt 0 (3 * π / 4) q) ∧
    (∀ q, koszt (π / 2) (π / 4) (3 * π / 8) ≤ koszt (π / 2) (π / 4) q) ∧
    (∀ q, koszt (π / 2) (3 * π / 4) (5 * π / 8) ≤ koszt (π / 2) (3 * π / 4) q) ∧
    (let E := fun a b q => sgn (cos (q - a)) * (-sgn (cos (q - b)))
     E 0 (π / 4) (π / 8) - E 0 (3 * π / 4) (7 * π / 8) + E (π / 2) (π / 4) (3 * π / 8)
       + E (π / 2) (3 * π / 4) (5 * π / 8) = -4) := by
  have c4 : 0 < cos (π / 4) := by rw [cos_pi_div_four]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply koszt_min
    rw [show 2 * (π / 8) - 0 - π / 4 = 0 by ring, show (0 : ℝ) - π / 4 = -(π / 4) by ring,
      cos_zero, cos_neg, one_mul, abs_of_pos c4]
  · apply koszt_min
    rw [show 2 * (7 * π / 8) - 0 - 3 * π / 4 = π by ring,
      show (0 : ℝ) - 3 * π / 4 = -(π - π / 4) by ring, cos_pi, cos_neg, cos_pi_sub,
      abs_neg, abs_of_pos c4]
    ring
  · apply koszt_min
    rw [show 2 * (3 * π / 8) - π / 2 - π / 4 = 0 by ring, show π / 2 - π / 4 = π / 4 by ring,
      cos_zero, one_mul, abs_of_pos c4]
  · apply koszt_min
    rw [show 2 * (5 * π / 8) - π / 2 - 3 * π / 4 = 0 by ring,
      show π / 2 - 3 * π / 4 = -(π / 4) by ring, cos_zero, cos_neg, one_mul, abs_of_pos c4]
  · intro E
    have p8 := cos_pi_div_eight_pos
    have n78 : cos (7 * π / 8 - 0) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])
    have e1 : sgn (cos (π / 8 - 0)) = 1 := by rw [sub_zero]; exact sgn_pos p8
    have e2 : sgn (cos (π / 8 - π / 4)) = 1 := by
      rw [show π / 8 - π / 4 = -(π / 8) by ring, cos_neg]; exact sgn_pos p8
    have e3 : sgn (cos (7 * π / 8 - 0)) = -1 := sgn_neg n78
    have e4 : sgn (cos (7 * π / 8 - 3 * π / 4)) = 1 := by
      rw [show 7 * π / 8 - 3 * π / 4 = π / 8 by ring]; exact sgn_pos p8
    have e5 : sgn (cos (3 * π / 8 - π / 2)) = 1 := by
      rw [show 3 * π / 8 - π / 2 = -(π / 8) by ring, cos_neg]; exact sgn_pos p8
    have e6 : sgn (cos (3 * π / 8 - π / 4)) = 1 := by
      rw [show 3 * π / 8 - π / 4 = π / 8 by ring]; exact sgn_pos p8
    have e7 : sgn (cos (5 * π / 8 - π / 2)) = 1 := by
      rw [show 5 * π / 8 - π / 2 = π / 8 by ring]; exact sgn_pos p8
    have e8 : sgn (cos (5 * π / 8 - 3 * π / 4)) = 1 := by
      rw [show 5 * π / 8 - 3 * π / 4 = -(π / 8) by ring, cos_neg]; exact sgn_pos p8
    simp only [E, e1, e2, e3, e4, e5, e6, e7, e8]
    norm_num

/-- **IV-14.18b** (l. 1272) „Gdy ten sam kąt ustalić z góry, zanim ktokolwiek wybierze
przycisk, wychodzi dokładnie 2, dla każdego kąta.”

Udowodnione: dla każdego ustalonego `q` (i dowolnych kątów ustawień) `|S(q)| = 2` dokładnie.
Uwaga o brzmieniu: dosłownie wychodzi `S = ±2` (dla części kątów −2); poprawnie `|S| = 2`,
jak w ramce „Rachunek części IV” (l. 1305). -/
theorem IV_14_18b (a0 a1 b0 b1 q : ℝ) :
    let E := fun a b => sgn (cos (q - a)) * (-sgn (cos (q - b)))
    |E a0 b0 - E a0 b1 + E a1 b0 + E a1 b1| = 2 := by
  intro E
  simp only [E]
  rcases sgn_cases (cos (q - a0)) with h1 | h1 <;>
  rcases sgn_cases (cos (q - a1)) with h2 | h2 <;>
  rcases sgn_cases (cos (q - b0)) with h3 | h3 <;>
  rcases sgn_cases (cos (q - b1)) with h4 | h4 <;>
  · rw [h1, h2, h3, h4]; norm_num

lemma sgn_mul_pos {k x : ℝ} (hk : 0 < k) : sgn (k * x) = sgn x := by
  unfold sgn
  by_cases h : 0 < x
  · rw [if_pos (mul_pos hk h), if_pos h]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (pos_of_mul_pos_right h' hk.le)

/-- **IV-14.18c** (l. 1266, 1272) Ten sam model co w IV-14.18, kąt `q` ustalony z góry (taki sam
dla wszystkich par ustawień): kombinacja ze skryptu wynosi DOKŁADNIE −2 dla każdego `q`, a przy
kątach wybranych przez pary (IV-14.18) −4. Po jednej lokalnej zmianie konwencji (odwrócenie
znaku lampki Bartka) to dokładnie „2 dla każdego kąta” i „4” z książki — oba zdania są
prawdziwe w jednej, wspólnej konwencji. -/
theorem IV_14_18c (q : ℝ) :
    sgn (cos (q - 0)) * (-sgn (cos (q - π / 4))) - sgn (cos (q - 0)) * (-sgn (cos (q - 3 * π / 4)))
      + sgn (cos (q - π / 2)) * (-sgn (cos (q - π / 4)))
      + sgn (cos (q - π / 2)) * (-sgn (cos (q - 3 * π / 4))) = -2 := by
  have hk : (0 : ℝ) < √2 / 2 := by positivity
  have h1 : cos (q - 0) = cos q := by rw [sub_zero]
  have h2 : cos (q - π / 2) = sin q := cos_sub_pi_div_two q
  have h3 : cos (q - π / 4) = √2 / 2 * (cos q + sin q) := by
    rw [cos_sub, cos_pi_div_four, sin_pi_div_four]; ring
  have h4 : cos (q - 3 * π / 4) = √2 / 2 * (sin q - cos q) := by
    have c34 : cos (3 * π / 4) = -(√2 / 2) := by
      rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
    have s34 : sin (3 * π / 4) = √2 / 2 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
    rw [cos_sub, c34, s34]; ring
  rw [h1, h2, h3, h4, sgn_mul_pos hk, sgn_mul_pos hk]
  unfold sgn
  split_ifs <;> (try simp only [not_lt] at *) <;> first | (exfalso; linarith) | norm_num

/-- `cos a cos b`-owa postać CHSH: dla dowolnych kątów
`cos(a₀−b₀) + cos(a₀−b₁) + cos(a₁−b₀) − cos(a₁−b₁) ≤ 2√2`. -/
lemma chsh_cos_le (a0 a1 b0 b1 : ℝ) :
    cos (a0 - b0) + cos (a0 - b1) + cos (a1 - b0) - cos (a1 - b1) ≤ 2 * √2 := by
  set r := √2
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 2
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [cos_sub]
  set S := cos a0 * cos b0 + sin a0 * sin b0 + (cos a0 * cos b1 + sin a0 * sin b1) +
    (cos a1 * cos b0 + sin a1 * sin b0) - (cos a1 * cos b1 + sin a1 * sin b1) with hS
  have key : 0 ≤ (r * cos a0 - (cos b0 + cos b1)) ^ 2 + (r * sin a0 - (sin b0 + sin b1)) ^ 2
      + (r * cos a1 - (cos b0 - cos b1)) ^ 2 + (r * sin a1 - (sin b0 - sin b1)) ^ 2 := by
    positivity
  have h8 : 2 * r * S ≤ 8 := by
    nlinarith [sin_sq_add_cos_sq a0, sin_sq_add_cos_sq a1, sin_sq_add_cos_sq b0,
      sin_sq_add_cos_sq b1]
  have : 4 * S ≤ 8 * r := by
    have := mul_le_mul_of_nonneg_left h8 hr0
    calc 4 * S = r * (2 * r * S) := by
          rw [show r * (2 * r * S) = 2 * (r * r) * S by ring, hr2]; ring
      _ ≤ r * 8 := this
      _ = 8 * r := by ring
  linarith

/-- **IV-14.19** (l. 1274) „Raz próbowaliśmy »rozmyć« odczyt kosinusem … Wyszło co najwyżej
√2, około 1,41, czyli mniej niż w świecie klasycznym.”

MODEL: ukryty kąt `λ` jednostajny na okręgu (niezależny od ustawień), odczyt rozmyty kosinusem:
średni odczyt `cos(λ−a)` u Ani i `cos(λ−b)` u Bartka (np. ±1 z prawdopodobieństwem
`(1 ± cos)/2`). Udowodnione: (1) korelacja `E(a,b) = cos(a−b)/2`; (2) `S ≤ √2` dla wszystkich
kątów; (3) `√2` jest osiągane; (4) `√2 < 2`. -/
theorem IV_14_19 :
    (∀ a b : ℝ, (∫ l in (0 : ℝ)..2 * π, cos (l - a) * cos (l - b)) / (2 * π) = cos (a - b) / 2) ∧
    (∀ a0 a1 b0 b1 : ℝ,
      (cos (a0 - b0) + cos (a0 - b1) + cos (a1 - b0) - cos (a1 - b1)) / 2 ≤ √2) ∧
    (cos (0 - π / 4) + cos (0 - (-(π / 4))) + cos (π / 2 - π / 4) - cos (π / 2 - (-(π / 4)))) / 2
      = √2 ∧
    √2 < 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have hpt : ∀ l, cos (l - a) * cos (l - b) = cos (a - b) / 2 + cos (2 * l - (a + b)) / 2 := by
      intro l
      have := cos_add_cos (a - b) (2 * l - (a + b))
      rw [show (a - b + (2 * l - (a + b))) / 2 = l - b by ring,
        show (a - b - (2 * l - (a + b))) / 2 = -(l - a) by ring, cos_neg] at this
      linarith
    simp_rw [hpt]
    have hc : ∫ l in (0 : ℝ)..2 * π, cos (2 * l - (a + b)) = 0 := by
      rw [intervalIntegral.integral_comp_mul_sub (fun x => cos x) (by norm_num : (2 : ℝ) ≠ 0),
        integral_cos]
      have : sin (2 * (2 * π) - (a + b)) = sin (2 * 0 - (a + b)) := by
        rw [show 2 * (2 * π) - (a + b) = (2 * 0 - (a + b)) + 2 * π + 2 * π by ring,
          sin_add_two_pi, sin_add_two_pi]
      rw [this, sub_self, smul_zero]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_div, intervalIntegral.integral_div, hc,
      intervalIntegral.integral_const]
    have hπ : (2 * π) ≠ 0 := by positivity
    simp only [smul_eq_mul, sub_zero, zero_div, add_zero]
    field_simp
  · intro a0 a1 b0 b1
    have := chsh_cos_le a0 a1 b0 b1
    linarith
  · rw [(IV_14_7b).1]; ring
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **IV-14.14** (l. 1254) „przy samym szczycie około 1,8 bitu” — kontrola spójności liczby:
ukryty stan może „wiedzieć” o ustawieniach najwyżej tyle, ile jest ich par (4), czyli
`log₂ 4 = 2` bity; 1,8 < 2, więc liczba jest możliwa. (Samej wartości 1,8 nie sprawdzamy: 📊.) -/
theorem IV_14_14 : Real.log 4 / Real.log 2 = 2 ∧ (1.8 : ℝ) < Real.log 4 / Real.log 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log 4 / Real.log 2 = 2 := by rw [h]; field_simp
  exact ⟨e, by rw [e]; norm_num⟩

/-- **IV-14.21** (l. 1280) „Pomnóż cztery korelacje … Jeśli lampki wynikają z jednego gotowego
planu, … wynik zawsze wynosi +1. Dla skrzynki PR wynosi −1.”

MODEL: plan = cztery odpowiedzi ±1 (`a₀, a₁, b₀, b₁`); korelacja `E_xy = a_x b_y`.
Dla skrzynki PR `E₀₀ = E₀₁ = E₁₀ = 1`, `E₁₁ = −1` (z IV-14.5). Wniosek: skrzynka PR nie ma
gotowego planu. -/
theorem IV_14_21 :
    (∀ a0 a1 b0 b1 : Bool,
      let s : Bool → ℤ := fun z => if z then 1 else -1
      (s a0 * s b0) * (s a0 * s b1) * (s a1 * s b0) * (s a1 * s b1) = 1) ∧
    ((1 : ℤ) * 1 * 1 * (-1) = -1) ∧
    ¬ ∃ a0 a1 b0 b1 : Bool,
      let s : Bool → ℤ := fun z => if z then 1 else -1
      s a0 * s b0 = 1 ∧ s a0 * s b1 = 1 ∧ s a1 * s b0 = 1 ∧ s a1 * s b1 = -1 := by
  decide

end LekcjaModulo.Czesc4

open LekcjaModulo.Czesc4 in
section
#print axioms IV_0_1
#print axioms IV_13_1
#print axioms IV_13_1b
#print axioms IV_13_3
#print axioms IV_13_5
#print axioms IV_13_6
#print axioms IV_13_8
#print axioms IV_13_11
#print axioms IV_13_13
#print axioms IV_13_16
#print axioms IV_14_1
#print axioms IV_14_2a
#print axioms IV_14_2b
#print axioms IV_14_5
#print axioms IV_14_5b
#print axioms IV_14_6
#print axioms IV_14_7a
#print axioms IV_14_7b
#print axioms IV_14_8
#print axioms IV_14_8b
#print axioms IV_14_9
#print axioms IV_14_11
#print axioms IV_14_14
#print axioms IV_14_18
#print axioms IV_14_18b
#print axioms IV_14_18c
#print axioms IV_14_19
#print axioms IV_14_21
end
