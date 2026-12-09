import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeriesComplex

/-!
# „Lekcja modulo” — Część III („Gdzie milknie dzeta”) i „Próg”

Formalizacja przejść logicznych z `szkic.md`, linie 729–1137 (numeracja po dopisaniu
10 linii do prologu). Mapa przejść: `lean-przejscia/czesc-3.md`.

Zasady: bez `sorry`, `admit`, własnych aksjomatów i bez `native_decide`
(rachunki skończone idą przez jądro: `decide +kernel`). Na końcu `#print axioms`.

Nazwa twierdzenia = ID przejścia (np. `III_09_21` = rozdz. 9, przejście 21; `PR_1` = Próg).
-/

open scoped Real ComplexConjugate
open Finset

namespace LekcjaModulo.Czesc3


/-! ## Zanim zaczniemy: cztery obrazy -/

/-- III-00.1 (l. 747) „Dwa ćwierćobroty dają pół obrotu, czyli minus: *i* razy *i* to −1.” -/
theorem III_00_1 : Complex.I * Complex.I = -1 := Complex.I_mul_I

/-- III-00.2 (l. 747) „Na zegarze o pięciu stanach 3 + 4 wskazuje 2.”
MODEL: zegar o pięciu stanach = `ZMod 5`. Wierność: pełna. -/
theorem III_00_2 : (3 + 4 : ZMod 5) = 2 := by decide

/-! ## Rozdział 9. Dzeta wychodzi z liczenia -/

/-- Pomocnicze: `exp(2πik) = 1` dokładnie dla całkowitych `k`. -/
lemma exp_two_pi_I_mul_eq_one (k : ℝ) :
    Complex.exp (2 * π * Complex.I * k) = 1 ↔ ∃ m : ℤ, k = m := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hne : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h : (2 * π * Complex.I) * (k : ℂ) = (2 * π * Complex.I) * (n : ℂ) := by
      rw [hn]; ring
    have := mul_left_cancel₀ hne h
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

/-- Fala płaska na kwadracie o boku 1: `m`-krotność w jedną stronę, `n` w drugą. -/
noncomputable def fala (k l x y : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (k * x + l * y))

/-- III-09.1 (l. 761) „Fala, która ucieka w prawo, wraca z lewej. Żeby nie pokłóciła się sama
ze sobą, musi obiec obwarzanek pełną liczbę razy … Każde dozwolone drganie to para liczb
całkowitych.”

MODEL: drganie = fala płaska `exp(2πi(kx + ly))` na kwadracie o boku 1; sklejenie brzegów =
okresowość `f(x+1,y) = f(x,y)`, `f(x,y+1) = f(x,y)`. Twierdzenie: fala jest zgodna ze
sklejeniem ⇔ `k, l` całkowite. Wierność: dobra (pomijamy fakt, że każde drganie jest
kombinacją fal płaskich — to szereg Fouriera). -/
theorem III_09_1 (k l : ℝ) :
    (∀ x y : ℝ, fala k l (x + 1) y = fala k l x y ∧ fala k l x (y + 1) = fala k l x y) ↔
      ∃ m n : ℤ, k = m ∧ l = n := by
  have key : ∀ x y : ℝ, fala k l (x + 1) y = fala k l x y * Complex.exp (2 * π * Complex.I * k)
      ∧ fala k l x (y + 1) = fala k l x y * Complex.exp (2 * π * Complex.I * l) := by
    intro x y
    simp only [fala, ← Complex.exp_add]
    constructor <;> congr 1 <;> push_cast <;> ring
  have hne : ∀ x y : ℝ, fala k l x y ≠ 0 := fun x y => Complex.exp_ne_zero _
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 0 0
    rw [(key 0 0).1] at h1
    rw [(key 0 0).2] at h2
    have e1 : Complex.exp (2 * π * Complex.I * k) = 1 := by
      have := hne 0 0
      field_simp at h1
      exact h1
    have e2 : Complex.exp (2 * π * Complex.I * l) = 1 := by
      have := hne 0 0
      field_simp at h2
      exact h2
    obtain ⟨m, hm⟩ := (exp_two_pi_I_mul_eq_one k).1 e1
    obtain ⟨n, hn⟩ := (exp_two_pi_I_mul_eq_one l).1 e2
    exact ⟨m, n, hm, hn⟩
  · rintro ⟨m, n, hm, hn⟩ x y
    have e1 : Complex.exp (2 * π * Complex.I * k) = 1 := (exp_two_pi_I_mul_eq_one k).2 ⟨m, hm⟩
    have e2 : Complex.exp (2 * π * Complex.I * l) = 1 := (exp_two_pi_I_mul_eq_one l).2 ⟨n, hn⟩
    rw [(key x y).1, (key x y).2, e1, e2, mul_one]
    exact ⟨rfl, rfl⟩

/-- III-09.2 (l. 765) „dwa razy gęstsza fala to cztery razy większy koszt. Dla pary (m, n)
koszt wynosi m² + n²”.
MODEL: koszt = `m² + n²` (wartość własna −Δ/4π² dla fali `exp(2πi(mx+ny))`).
Twierdzenie: `k` razy gęstsza fala kosztuje `k²` razy więcej; dla `k = 2` — cztery razy. -/
theorem III_09_2 (m n k : ℤ) :
    (k * m) ^ 2 + (k * n) ^ 2 = k ^ 2 * (m ^ 2 + n ^ 2) ∧
      (2 * m) ^ 2 + (2 * n) ^ 2 = 4 * (m ^ 2 + n ^ 2) := by
  constructor <;> ring

/-- Liczba punktów kratki `(m, n) ∈ ℤ²` na okręgu `m² + n² = N` (dosłownie: wszystkie punkty;
pudełko `|m|, |n| ≤ √N` zawiera każde rozwiązanie, bo `m² ≤ N`). -/
def r2 (N : ℕ) : ℕ :=
  ((Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N) ×ˢ Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = N)).card

/-- III-09.3 (l. 771) „Energię 1 mają cztery drgania … Energię 2 też cztery. Energii 3 nie ma
żadne … Energię 5 ma osiem drgań: (±1, ±2) i (±2, ±1).” -/
theorem III_09_3 :
    r2 1 = 4 ∧ r2 2 = 4 ∧ r2 3 = 0 ∧ r2 5 = 8 ∧
    ((Icc (-2 : ℤ) 2 ×ˢ Icc (-2 : ℤ) 2).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = 5)) =
      {(1, 2), (1, -2), (-1, 2), (-1, -2), (2, 1), (2, -1), (-2, 1), (-2, -1)} := by
  decide +kernel

/-- III-09.4 (l. 771) „3 nie da się zapisać jako sumy dwóch kwadratów” (dla wszystkich
liczb całkowitych, nie tylko w pudełku). -/
theorem III_09_4 : ∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 3 := by
  intro a b h
  have h1 : a ^ 2 ≤ 3 := by nlinarith [sq_nonneg b]
  have h2 : b ^ 2 ≤ 3 := by nlinarith [sq_nonneg a]
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at h

/-- Charakter modulo 4 zapisany jawnie (zgodny z `ZMod.χ₄`, zob. `chi4_eq`). -/
def chi4 (d : ℕ) : ℤ := if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1

lemma chi4_eq (d : ℕ) : chi4 d = ZMod.χ₄ (d : ZMod 4) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  rfl

/-- III-09.5a (l. 781) „Z(s) = 4 · ζ(s) · β(s)” — CZĘŚĆ SPRAWDZALNA.
Tożsamość jest równoważna (przez mnożenie szeregów Dirichleta) wzorowi na współczynniki
`r₂(N) = 4 · Σ_{d ∣ N} χ₄(d)`. Ten wzór sprawdzamy w jądrze dla `1 ≤ N ≤ 40`.
Pełny wzór (dla wszystkich `N`) wymaga jednoznaczności rozkładu w ℤ[i] — w Mathlib go nie ma
(🧱). Krok „szereg Dirichleta splotu = iloczyn szeregów” jest w Mathlib (`III_09_5b`). -/
theorem III_09_5a :
    ∀ N ∈ Icc 1 40, (r2 N : ℤ) = 4 * ∑ d ∈ N.divisors, chi4 d := by
  decide +kernel

/-- β jako charakter Dirichleta modulo 4 o wartościach zespolonych. -/
noncomputable def χ₄ℂ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma χ₄ℂ_apply (n : ℕ) : χ₄ℂ (n : ZMod 4) = ((chi4 n : ℤ) : ℂ) := by
  simp [χ₄ℂ, chi4_eq]

/-- III-09.5b (l. 781) Druga połowa rachunku `Z = 4ζβ`: szereg Dirichleta o współczynnikach
`Σ_{d∣N} χ₄(d)` jest iloczynem dzety i funkcji L charakteru χ₄ (czyli β), dla `Re s > 1`.
Razem z pełnym wzorem `r₂(N) = 4 Σ_{d∣N} χ₄(d)` dałoby to `Z(s) = 4ζ(s)β(s)`.
📚 Mathlib: `LSeries_convolution'`, `LSeries_one_eq_riemannZeta`,
`DirichletCharacter.LFunction_eq_LSeries`. -/
theorem III_09_5b {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ∑ d ∈ n.divisors, ((chi4 d : ℤ) : ℂ)) s =
      riemannZeta s * DirichletCharacter.LFunction χ₄ℂ s := by
  rw [← LSeries_one_eq_riemannZeta hs, DirichletCharacter.LFunction_eq_LSeries _ hs,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄ℂ hs)]
  apply LSeries_congr
  intro n _
  rw [LSeries.convolution_def]
  simp only
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (1 : ℕ → ℂ) a * χ₄ℂ (b : ZMod 4))]
  simp [χ₄ℂ_apply]

/-- III-09.24 (l. 813) „Matematycy nazywają taki zegar *charakterem*, a funkcję β funkcją L
Dirichleta dla charakteru modulo 4.” Dla `Re s > 1` funkcja L Dirichleta charakteru χ₄
(przedłużona w Mathlib na całą płaszczyznę) równa się szeregowi `1 − 1/3ˢ + 1/5ˢ − …`.
📚 Mathlib: `DirichletCharacter.LFunction_eq_LSeries`. -/
theorem III_09_24 {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ₄ℂ s = LSeries (fun n => ((chi4 n : ℤ) : ℂ)) s := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  congr 1
  funext n
  exact χ₄ℂ_apply n

/-- III-09.9 (l. 787) „Iloczyn ζ · β to przywilej kratki kwadratowej” — ❌ w dosłownym
brzmieniu („przywilej” = tylko ona). Kontrprzykład: prostokątny obwarzanek o bokach 1 i √2,
energia `m² + 2n²`. Klasycznie (Dirichlet; forma o liczbie klas 1)
`Σ' (m²+2n²)^{-s} = 2 · ζ(s) · L(s, χ₋₈)` — też iloczyn dzety i funkcji L.
Lean sprawdza współczynniki `r_{1,2}(N) = 2 Σ_{d∣N} χ₋₈(d)` dla `1 ≤ N ≤ 40`
(pełny wzór, jak w III-09.5, poza zasięgiem dziś). -/
def r12 (N : ℕ) : ℕ :=
  ((Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N) ×ˢ Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + 2 * p.2 ^ 2 = N)).card

/-- Charakter χ₋₈ (symbol (−2/d)). -/
def chi8m (d : ℕ) : ℤ :=
  if d % 8 = 1 ∨ d % 8 = 3 then 1 else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0

/-- III-09.9 — zob. docstring `r12`. -/
theorem III_09_9 : ∀ N ∈ Icc 1 40, (r12 N : ℤ) = 2 * ∑ d ∈ N.divisors, chi8m d := by
  decide +kernel

/-- III-09.11 (l. 793) „ile wynosi 1 + 1/4 + 1/9 + 1/16 + … Wyszło π²/6.”
📚 Mathlib: `hasSum_zeta_two`. -/
theorem III_09_11 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two

/-- III-09.12 (l. 795) „Każdą liczbę większą od jedynki da się złożyć z liczb pierwszych tylko
w jeden sposób, jeśli nie liczyć kolejności czynników.”
📚 Mathlib: `Nat.prod_primeFactorsList`, `Nat.primeFactorsList_unique`. -/
theorem III_09_12 (n : ℕ) (hn : 1 < n) :
    (∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n) ∧
      ∀ l₁ l₂ : List ℕ, (∀ p ∈ l₁, p.Prime) → l₁.prod = n →
        (∀ p ∈ l₂, p.Prime) → l₂.prod = n → l₁.Perm l₂ := by
  refine ⟨⟨n.primeFactorsList, fun p hp => Nat.prime_of_mem_primeFactorsList hp,
    Nat.prod_primeFactorsList (by omega)⟩, ?_⟩
  intro l₁ l₂ h₁ p₁ h₂ p₂
  exact (Nat.primeFactorsList_unique p₁ h₁).trans (Nat.primeFactorsList_unique p₂ h₂).symm

/-- III-09.13 (l. 795) „Dlatego sumę po wszystkich liczbach można zapisać jako iloczyn po
samych pierwszych, po jednym czynniku na każdą pierwszą.” (dla `Re s > 1`)
📚 Mathlib: `zeta_eq_tsum_one_div_nat_cpow`, `riemannZeta_eulerProduct_tprod`. -/
theorem III_09_13 {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, 1 / (n : ℂ) ^ s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [riemannZeta_eulerProduct_tprod hs, zeta_eq_tsum_one_div_nat_cpow hs]

/-- III-09.15 (l. 801) „Leży na nim punkt (2, 1), bo 2² + 1² = 5.” -/
theorem III_09_15 : (2 : ℤ) ^ 2 + 1 ^ 2 = 5 := by norm_num

/-- III-09.16 (l. 803) „5 = (2 + *i*) · (2 − *i*) … Jej „długość do kwadratu” wynosi
2² + 1² = 5.” W ℤ[i] (liczby całkowite Gaussa) i w ℂ. -/
theorem III_09_16 :
    ((⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5) ∧ Complex.normSq (2 + Complex.I) = 5 := by
  constructor
  · decide
  · rw [Complex.normSq_apply]; simp; norm_num

/-- III-09.17 (l. 803) „Policzyć drgania o energii 5 to policzyć, na ile sposobów da się
zapisać piątkę jako iloczyn liczby a + b*i* i jej lustrzanej pary a − b*i*.”
Ogólnie: punkt `(a, b)` leży na okręgu `N` ⇔ `(a + bi)(a − bi) = N` w ℤ[i]; odwzorowanie
`(a,b) ↦ a + bi` jest bijekcją, więc liczności się zgadzają. -/
theorem III_09_17 (a b : ℤ) (N : ℕ) :
    (⟨a, b⟩ : GaussianInt) * star ⟨a, b⟩ = (N : GaussianInt) ↔ a ^ 2 + b ^ 2 = N := by
  rw [← Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_def]
  constructor
  · intro h
    have := congrArg Zsqrtd.re h
    simp at this
    linarith
  · intro h
    have : a * a - (-1) * b * b = (N : ℤ) := by linarith
    rw [this]
    simp

/-- III-09.19 (l. 811) „2 = 1 + 1, 5 = 4 + 1, 13 = 9 + 4, 17 = 16 + 1.” -/
theorem III_09_19 : (2 = 1 + 1) ∧ (5 = 4 + 1) ∧ (13 = 9 + 4) ∧ (17 = 16 + 1) := by norm_num

/-- Pomocnicze: suma dwóch kwadratów nigdy nie daje reszty 3 z dzielenia przez 4. -/
lemma sq_add_sq_mod_four_ne_three (a b : ℕ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have ha := Nat.mod_lt a (show 4 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 4 > 0 by norm_num)
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> decide

/-- III-09.21 (l. 811) „Które pierwsze pękają? Te, które są sumą dwóch kwadratów … liczba
pierwsza nieparzysta pęka wtedy i tylko wtedy, gdy przy dzieleniu przez 4 daje resztę 1.”
MODEL: „pęka” = przestaje być pierwsza w ℤ[i] (rozkłada się jak 5 = (2+i)(2−i)).
Trzy części: (a) pęka ⇔ suma dwóch kwadratów; (b) suma dwóch kwadratów ⇔ reszta ≠ 3;
(c) dla nieparzystej: pęka ⇔ reszta 1.
📚 Mathlib: `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`, `Nat.Prime.sq_add_sq`. -/
theorem III_09_21 (p : ℕ) [hp : Fact p.Prime] :
    ((¬ Prime (p : GaussianInt)) ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧
    ((∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 ≠ 3) ∧
    (p % 2 = 1 → ((¬ Prime (p : GaussianInt)) ↔ p % 4 = 1)) := by
  have hsq : (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 ≠ 3 := by
    constructor
    · rintro ⟨a, b, h⟩
      rw [← h]; exact sq_add_sq_mod_four_ne_three a b
    · intro h
      obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h
      exact ⟨a, b, hab⟩
  have hg := GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p
  refine ⟨?_, hsq, ?_⟩
  · rw [hsq, hg]
  · intro hodd
    rw [hg]
    omega

/-- III-09.20 (l. 811) „A 3, 7, 11, 19 nie pękają nigdy, bo ich pierścienie są puste.”
Pierścienie puste (`r₂ = 0`) i liczby te pozostają pierwsze w ℤ[i]. -/
theorem III_09_20 :
    (r2 3 = 0 ∧ r2 7 = 0 ∧ r2 11 = 0 ∧ r2 19 = 0) ∧
    (Prime ((3 : ℕ) : GaussianInt) ∧ Prime ((7 : ℕ) : GaussianInt) ∧
      Prime ((11 : ℕ) : GaussianInt) ∧ Prime ((19 : ℕ) : GaussianInt)) := by
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Fact.mk (by decide : Nat.Prime 3)
    exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).2 (by norm_num)
  · have := Fact.mk (by decide : Nat.Prime 7)
    exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 7).2 (by norm_num)
  · have := Fact.mk (by decide : Nat.Prime 11)
    exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 11).2 (by norm_num)
  · have := Fact.mk (by decide : Nat.Prime 19)
    exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 19).2 (by norm_num)

/-- III-09.22 (l. 813) „Jej znaki, plus, zero, minus, zero, powtarzają się co cztery liczby.” -/
theorem III_09_22 :
    (ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 ∧ ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 ∧
      ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 ∧ ZMod.χ₄ ((4 : ℕ) : ZMod 4) = 0) ∧
    ∀ n : ℕ, ZMod.χ₄ ((n + 4 : ℕ) : ZMod 4) = ZMod.χ₄ (n : ZMod 4) := by
  refine ⟨by decide, ?_⟩
  intro n
  have : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
  rw [Nat.cast_add, this, add_zero]

/-- III-09.23 (l. 813) „Liczba 5 daje resztę 1, więc dostaje plus i pęka. Liczba 7 daje resztę
3, więc dostaje minus i nie pęka … Siostra dzety zapisuje dokładnie to, które pierwsze
rozkładają się jak piątka.” Ogólnie: dla nieparzystej pierwszej `p`,
`χ₄(p) = 1 ⇔ p pęka w ℤ[i]` oraz `χ₄(p) = −1 ⇔ p zostaje pierwsza w ℤ[i]`. -/
theorem III_09_23 (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1) :
    (ZMod.χ₄ (p : ZMod 4) = 1 ↔ ¬ Prime (p : GaussianInt)) ∧
    (ZMod.χ₄ (p : ZMod 4) = -1 ↔ Prime (p : GaussianInt)) := by
  have hg := GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h13 with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, hg]
    refine ⟨by simp only [true_iff]; omega, ?_⟩
    constructor
    · intro hh; norm_num at hh
    · intro hh; omega
  · rw [ZMod.χ₄_nat_three_mod_four h, hg]
    refine ⟨?_, by simp [h]⟩
    constructor
    · intro hh; norm_num at hh
    · intro hh; exact absurd h hh

/-- III-09.26 (l. 813) „dla s = 1 jej szereg daje π/4, czyli słynny szereg Leibniza.”
📚 Mathlib: `Real.tendsto_sum_pi_div_four`. -/
theorem III_09_26 :
    Filter.Tendsto (fun k => ∑ i ∈ range k, (-1 : ℝ) ^ i / (2 * i + 1)) Filter.atTop
      (nhds (π / 4)) := Real.tendsto_sum_pi_div_four

/-- III-09.27 (l. 817) „Kolejne potęgi dwójki to 2, 4, 8, 16, czyli na tym zegarze 2, 4, 3, 1.
Po czterech krokach dwójka wraca do jedynki.” (i nie wcześniej: rząd dwójki to 4) -/
theorem III_09_27 :
    ((2 : ZMod 5) ^ 1 = 2 ∧ (2 : ZMod 5) ^ 2 = 4 ∧ (2 : ZMod 5) ^ 3 = 3 ∧ (2 : ZMod 5) ^ 4 = 1) ∧
      orderOf (2 : ZMod 5) = 4 := by
  refine ⟨by decide, ?_⟩
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm h0
  interval_cases m <;> decide

/-- Charakter modulo 5 z ramki: 1 ↦ 1, 2 ↦ i, 4 ↦ −1, 3 ↦ −i (i 0 ↦ 0). -/
noncomputable def chi5 : ZMod 5 → ℂ := ![0, 1, Complex.I, -Complex.I, -1]

/-- III-09.28 (l. 817) „Przypisz każdemu krokowi ćwierćobrót: 1 to brak obrotu, 2 to *i*, 4 to
−1, a 3 to −*i*. Mnożenie reszt zamienia się w składanie ćwierćobrotów. To też jest charakter.”
Twierdzenie: przypisanie jest multiplikatywne i `2ᵏ ↦ iᵏ`. -/
theorem III_09_28 :
    (∀ a b : ZMod 5, chi5 (a * b) = chi5 a * chi5 b) ∧ chi5 1 = 1 ∧
      ∀ k : ℕ, chi5 (2 ^ k) = Complex.I ^ k := by
  have hmul : ∀ a b : ZMod 5, chi5 (a * b) = chi5 a * chi5 b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [chi5, Matrix.cons_val_zero, Matrix.cons_val_one] <;> rfl
  refine ⟨hmul, rfl, ?_⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, hmul, ih, pow_succ]; rfl

/-- III-09.29 (l. 817) „Dirichlet w 1837 roku udowodnił, że w każdym rozsądnym ciągu reszt, na
przykład wśród liczb dających resztę 2 przy dzieleniu przez 5, liczb pierwszych jest
nieskończenie wiele.” („rozsądny” = reszta względnie pierwsza z modułem.)
📚 Mathlib: `Nat.infinite_setOfPred_prime_and_eq_mod` (twierdzenie Dirichleta). -/
theorem III_09_29 : {p : ℕ | p.Prime ∧ (p : ZMod 5) = 2}.Infinite := by
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  exact Nat.infinite_setOfPred_prime_and_eq_mod (q := 5) (a := 2) h2

/-- Liczba punktów kratki ℤ⁴ na „sferze” `a² + b² + c² + d² = N` (pudełko `|·| ≤ √N`
zawiera wszystkie rozwiązania). -/
def r4 (N : ℕ) : ℕ :=
  let B := Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)
  ((B ×ˢ B ×ˢ B ×ˢ B).filter
    (fun p : ℤ × ℤ × ℤ × ℤ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = N)).card

/-- III-09.30 (l. 823) „Dla N = 2 wyszło 24, dla 3 wyszło 32, dla 5 wyszło 48, dla 7 wyszło 64.
Za każdym razem osiem razy liczba o jeden większa od N.” -/
theorem III_09_30 :
    r4 2 = 24 ∧ r4 3 = 32 ∧ r4 5 = 48 ∧ r4 7 = 64 ∧
      24 = 8 * (2 + 1) ∧ 32 = 8 * (3 + 1) ∧ 48 = 8 * (5 + 1) ∧ 64 = 8 * (7 + 1) := by
  decide +kernel

/-- III-09.32 (l. 823) „Dla czwórki, szóstki i dziewiątki ta równość się sypała.”
(`r₄(4) = 24 ≠ 40`, `r₄(6) = 96 ≠ 56`, `r₄(9) = 104 ≠ 80`.) -/
theorem III_09_32 :
    r4 4 = 24 ∧ r4 6 = 96 ∧ r4 9 = 104 ∧
      r4 4 ≠ 8 * (4 + 1) ∧ r4 6 ≠ 8 * (6 + 1) ∧ r4 9 ≠ 8 * (9 + 1) := by
  decide +kernel

/-- Pierwszość w postaci rozstrzygalnej dla jądra (dzielniki do `√p`). -/
def pierwszaB (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m ∈ Icc 2 (Nat.sqrt p), ¬ m ∣ p

instance : DecidablePred pierwszaB := fun p => by unfold pierwszaB; infer_instance

lemma pierwszaB_iff (p : ℕ) : pierwszaB p ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]; simp [pierwszaB, Finset.mem_Icc]

/-- III-09.33 (l. 823; ramka l. 1084) „liczba punktów wynosi dokładnie 8(N + 1) wtedy i tylko
wtedy, gdy N jest pierwsza.” Sprawdzone w jądrze dla `1 ≤ N ≤ 15` (książka: do 10⁶ —
poza zasięgiem jądra bez `native_decide`). -/
theorem III_09_33 : ∀ N ∈ Icc 1 15, (r4 N = 8 * (N + 1) ↔ N.Prime) := by
  intro N hN
  rw [← pierwszaB_iff]
  revert N
  decide +kernel

/-- Suma dzielników `N` niepodzielnych przez 4 (prawa strona twierdzenia Jacobiego). -/
def sigmaStar (N : ℕ) : ℕ := ∑ d ∈ N.divisors.filter (fun d => ¬ 4 ∣ d), d

/-- III-09.34 (l. 825) „Jego twierdzenie o czterech kwadratach mówi, że liczba punktów to osiem
razy suma tych dzielników N, które nie dzielą się przez 4.”
Pełne twierdzenie Jacobiego nie jest w Mathlib (🧱; Mathlib ma tylko Lagrange'a:
`Nat.sum_four_squares`). Sprawdzone w jądrze dla `1 ≤ N ≤ 15`. -/
theorem III_09_34 : ∀ N ∈ Icc 1 15, r4 N = 8 * sigmaStar N := by
  decide +kernel

/-- III-09.35 (l. 825) „Liczba pierwsza ma tylko dwa dzielniki, 1 i siebie, więc wychodzi
8(N + 1).” Krok arytmetyczny: dla pierwszej `p`, `σ*(p) = p + 1`. -/
theorem III_09_35 (p : ℕ) (hp : p.Prime) : sigmaStar p = p + 1 := by
  unfold sigmaStar
  rw [hp.divisors]
  have h4 : ¬ 4 ∣ p := by
    intro h
    have h2 : 2 ∣ p := dvd_trans (by norm_num) h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    subst this
    norm_num at h
  have h1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  rw [Finset.filter_insert, if_pos (by norm_num), Finset.filter_singleton, if_pos h4,
    Finset.sum_insert (by simpa using h1), Finset.sum_singleton]
  ring

/-- III-09.36 (l. 825) „Druga połowa, że liczby złożone nigdy nie dają 8(N + 1), jest prawie tak
samo prosta, bo złożona ma więcej dzielników.” Udowodnione dla `N` niepodzielnych przez 4:
`σ*(N) = N + 1 ⇒ N pierwsza`. (Dla wielokrotności 4 — zob. III-09.37, 🧱.) -/
theorem III_09_36 (N : ℕ) (_hN : 1 ≤ N) (h4 : ¬ 4 ∣ N) (h : sigmaStar N = N + 1) :
    N.Prime := by
  have hfilter : N.divisors.filter (fun d => ¬ 4 ∣ d) = N.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd h4d
    exact h4 (dvd_trans h4d (Nat.dvd_of_mem_divisors hd))
  unfold sigmaStar at h
  rw [hfilter, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.sum_properDivisors_eq_one_iff_prime.1 (by omega)

/-- III-09.39 (l. 833) „Żeby stwierdzić, że 13 daje 112 punktów, trzeba policzyć punkty dla 13.”
(`112 = 8 · 14`.) -/
theorem III_09_39 : r4 13 = 112 ∧ 112 = 8 * (13 + 1) := by decide +kernel

/-! ## Lustro skali: funkcja theta kratki kwadratowej (rozdz. 9 „Lustro w lupie”, rozdz. 10) -/

/-- Suma drgań kratki kwadratowej tłumionych wykładniczo w skali `t`:
`Θ(t) = Σ_{(m,n) ∈ ℤ²} exp(−π t (m² + n²))`. -/
noncomputable def Θ (t : ℝ) : ℂ :=
  ∑' p : ℤ × ℤ, Complex.exp (-π * t * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))

lemma jacobiTheta_I_mul (t : ℝ) :
    jacobiTheta (Complex.I * t) = ∑' n : ℤ, Complex.exp (-π * t * (n : ℂ) ^ 2) := by
  unfold jacobiTheta
  refine tsum_congr (fun n => ?_)
  congr 1
  rw [show (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * t)
      = (Complex.I * Complex.I) * π * t * (n : ℂ) ^ 2 by ring, Complex.I_mul_I]
  ring

/-- Θ to kwadrat jednowymiarowej theta Jacobiego (sumy po kratce rozkładają się na iloczyn). -/
lemma Θ_eq (t : ℝ) (ht : 0 < t) : Θ t = jacobiTheta (Complex.I * t) ^ 2 := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  have hs : Summable (fun n : ℤ => Complex.exp (-π * t * (n : ℂ) ^ 2)) := by
    have := (summable_jacobiTheta₂_term_iff 0 (Complex.I * t)).2 him
    convert this using 2 with n
    simp only [jacobiTheta₂_term, mul_zero, zero_add]
    congr 1
    rw [show (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * t)
        = (Complex.I * Complex.I) * π * t * (n : ℂ) ^ 2 by ring, Complex.I_mul_I]
    ring
  have hn : Summable (fun n : ℤ => ‖Complex.exp (-π * t * (n : ℂ) ^ 2)‖) :=
    (summable_norm_iff (E := ℂ)).2 hs
  rw [jacobiTheta_I_mul, sq, tsum_mul_tsum_of_summable_norm hn hn]
  unfold Θ
  refine tsum_congr (fun p => ?_)
  rw [← Complex.exp_add]; congr 1; ring

/-- Jednowymiarowe równanie funkcyjne theta w zmiennej rzeczywistej. -/
lemma jacobiTheta_inv (t : ℝ) (ht : 0 < t) :
    jacobiTheta (Complex.I * ((1 / t : ℝ) : ℂ)) =
      ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * jacobiTheta (Complex.I * t) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  have h := jacobiTheta_S_smul ⟨Complex.I * t, him⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  simp only at h
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e1 : (-(Complex.I * (t : ℂ)))⁻¹ = Complex.I * ((1 / t : ℝ) : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    rw [show -(Complex.I * (t : ℂ)) * (Complex.I * (1 / (t : ℂ)))
        = -(Complex.I * Complex.I) * ((t : ℂ) * (1 / t)) by ring, Complex.I_mul_I,
        mul_one_div_cancel ht']
    ring
  have e2 : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
    rw [show -Complex.I * (Complex.I * (t : ℂ)) = -(Complex.I * Complex.I) * t by ring,
      Complex.I_mul_I]; ring
  rw [e1, e2] at h
  rw [h, Complex.ofReal_cpow ht.le]
  push_cast
  ring_nf

/-- III-10.1 (l. 849; zapowiedź l. 839) „Suma drgań oglądana przez lupę w skali t równa się tej
samej sumie oglądanej przez lunetę w skali 1/t, pomnożonej przez czynnik 1/t.”
Sumowanie Poissona dla kratki kwadratowej. 📚 Mathlib: `jacobiTheta_S_smul`. -/
theorem III_10_1 (t : ℝ) (ht : 0 < t) : Θ t = ((1 / t : ℝ) : ℂ) * Θ (1 / t) := by
  rw [Θ_eq t ht, Θ_eq (1 / t) (by positivity), jacobiTheta_inv t ht, mul_pow]
  have hsq : ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = (t : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [hsq]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp

/-- III-10.2 (l. 851) „Podzielić czynnik po równo. Każda strona bierze swoją połowę, czyli
pierwiastek. Po takim uczciwym podziale lupa i luneta stają się dokładnymi odbiciami.”
`√t · Θ(t) = √(1/t) · Θ(1/t)`. -/
theorem III_10_2 (t : ℝ) (ht : 0 < t) :
    ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Θ t = (((1 / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Θ (1 / t) := by
  rw [III_10_1 t ht]
  have h1 : ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) = (((1 / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow]
    have hpos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    have : t = t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    field_simp
    nth_rewrite 2 [this]
    ring
  rw [← mul_assoc, h1]

lemma Θ_two_ne_zero : Θ 2 ≠ 0 := by
  rw [Θ_eq 2 (by norm_num)]
  apply pow_ne_zero
  intro h0
  have him : 0 < (Complex.I * ((2 : ℝ) : ℂ)).im := by simp
  have hb := norm_jacobiTheta_sub_one_le him
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have him2 : (Complex.I * ((2 : ℝ) : ℂ)).im = 2 := by simp
  rw [him2] at hb
  have hq : Real.exp (-π * 2) < 1 / 3 := by
    have h1 : Real.exp (-π * 2) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h2 : (3 : ℝ) < Real.exp 2 := by
      have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
    have h3 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [h3] at h1
    have : (Real.exp 2)⁻¹ < 1 / 3 := by
      rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; norm_num; linarith
    linarith
  have hqpos : 0 < Real.exp (-π * 2) := Real.exp_pos _
  have hden : 0 < 1 - Real.exp (-π * 2) := by linarith
  have : 2 / (1 - Real.exp (-π * 2)) * Real.exp (-π * 2) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hden]; linarith
  linarith

/-- III-10.3 (l. 853) „Połówka wzięła się z uczciwego podziału. Nikt jej nie wybierał dlatego,
że zna hipotezę Riemanna.” Twierdzenie: ½ jest JEDYNYM wykładnikiem `α`, przy którym
`t^α Θ(t)` jest dokładnie symetryczne względem `t ↦ 1/t`. -/
theorem III_10_3 (α : ℝ) :
    (∀ t : ℝ, 0 < t → ((t ^ α : ℝ) : ℂ) * Θ t = (((1 / t) ^ α : ℝ) : ℂ) * Θ (1 / t)) ↔
      α = 1 / 2 := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    have e := III_10_1 2 (by norm_num)
    have e' : Θ (1 / 2) = 2 * Θ 2 := by rw [e]; push_cast; ring
    rw [e'] at h2
    have hne := Θ_two_ne_zero
    have h3 : ((2 ^ α : ℝ) : ℂ) = (((1 / 2) ^ α : ℝ) : ℂ) * 2 := by
      apply mul_right_cancel₀ hne; rw [h2]; ring
    have h4 : (2 : ℝ) ^ α = (1 / 2) ^ α * 2 := by exact_mod_cast h3
    have h5 := congrArg Real.log h4
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num)] at h5
    have hl : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hl] at h5
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h6 : (2 * α - 1) * Real.log 2 = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · linarith
  · rintro rfl t ht
    exact III_10_2 t ht

/-! ## Rozdział 10. Lustro skali i trójkąt strzałek (ciąg dalszy) -/

/-- III-10.5 (l. 859) „Riemann przedłużył dzetę na całą płaszczyznę” — w Mathlib
`riemannZeta` jest określona na całym ℂ i różniczkowalna wszędzie poza biegunem `s = 1`.
📚 Mathlib: `differentiableAt_riemannZeta`. -/
theorem III_10_5 {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

/-- Funkcja ξ Riemanna: `ξ(s) = ½ s (s − 1) π^{−s/2} Γ(s/2) ζ(s) = ½ s (s − 1) Λ(s)`,
gdzie `Λ = completedRiemannZeta` (to są „proste czynniki” z książki). -/
noncomputable def ξ (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta s

/-- III-10.6 (l. 861) „Po dopisaniu kilku prostych czynników dostajemy funkcję oznaczaną literą ξ,
która jest dokładnie symetryczna: ξ(s) = ξ(1 − s)”.
📚 Mathlib: `completedRiemannZeta_one_sub` (równanie funkcyjne). -/
theorem III_10_6 (s : ℂ) : ξ (1 - s) = ξ s := by
  unfold ξ; rw [completedRiemannZeta_one_sub]; ring

/-- Odbicie płaszczyzny w pionowej prostej `Re s = ½`: `s ↦ 1 − s̄`. -/
noncomputable def lustro (s : ℂ) : ℂ := 1 - conj s

/-- III-10.7 (l. 863) ❌ „Punkt s i punkt 1 − s leżą symetrycznie względem pionowej prostej, na
której część rzeczywista wynosi ½.” FAŁSZ w dosłownym brzmieniu: odbiciem `s` w tej prostej
jest `1 − s̄`, a `1 − s` mu równe tylko dla rzeczywistych `s` (kontrprzykład `s = i`).
Prawda: `s` i `1 − s` są symetryczne względem PUNKTU ½ (środek odcinka to ½).
(Zbiór zer dzety jest mimo to symetryczny względem prostej — zob. III-11.12.) -/
theorem III_10_7 :
    (¬ ∀ s : ℂ, 1 - s = lustro s) ∧ (∀ s : ℂ, 1 - s = lustro s ↔ s.im = 0) ∧
      (∀ s : ℂ, (s + (1 - s)) / 2 = 1 / 2) := by
  have key : ∀ s : ℂ, 1 - s = lustro s ↔ s.im = 0 := by
    intro s
    unfold lustro
    simp only [Complex.ext_iff, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im]
    constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact ⟨by simp, by linarith⟩
  refine ⟨?_, key, fun s => by ring⟩
  intro h
  have := (key Complex.I).1 (h Complex.I)
  simp at this

/-- III-10.8 (l. 863; ramka l. 1074) „to zbiór punktów, które się nie ruszają, kiedy odbijemy
płaszczyznę w tym lustrze i jednocześnie zamienimy górę z dołem … zostawia na miejscu całą
prostą.” Zbiór punktów stałych `s ↦ 1 − s̄` to dokładnie prosta `Re s = ½`. -/
theorem III_10_8 : {s : ℂ | lustro s = s} = {s : ℂ | s.re = 1 / 2} := by
  ext s
  simp only [Set.mem_setOf_eq, lustro, Complex.ext_iff, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith

/-- III-10.9 (l. 863) „Samo odbicie s na 1 − s ma tylko jeden nieruchomy punkt, s = ½.” -/
theorem III_10_9 : {s : ℂ | 1 - s = s} = {1 / 2} := by
  ext s
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h; linear_combination (-1 / 2 : ℂ) * h
  · rintro rfl; ring

/-- III-10.12 (l. 869) „Funkcja z rozdziału 9 … jej zera to zera dzety i zera β razem.”
(Iloczyn znika ⇔ znika któryś czynnik; tu dla przedłużeń: `4 · ζ · L(χ₄)`.) -/
theorem III_10_12 (s : ℂ) :
    4 * riemannZeta s * DirichletCharacter.LFunction χ₄ℂ s = 0 ↔
      riemannZeta s = 0 ∨ DirichletCharacter.LFunction χ₄ℂ s = 0 := by
  simp

/-- III-10.13 (l. 859, 873) „Część rzeczywista σ mówi, jak mocno ściszamy … Część urojona ω mówi,
jak szybko kręci się faza … Pokrętło ω obraca strzałkę n z prędkością log n. Pokrętło σ zmienia
ich długość.” Strzałka `n^{−s}`, `s = σ + iω`: długość `n^{−σ}`, kąt `−ω log n`. -/
theorem III_10_13 (n : ℕ) (hn : 0 < n) (σ ω : ℝ) :
    ‖(n : ℂ) ^ (-((σ : ℂ) + ω * Complex.I))‖ = (n : ℝ) ^ (-σ) ∧
    (n : ℂ) ^ (-((σ : ℂ) + ω * Complex.I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-((ω : ℂ) * Real.log n) * Complex.I) := by
  constructor
  · rw [Complex.norm_natCast_cpow_of_pos hn]; simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log,
      Real.rpow_def_of_pos (by exact_mod_cast hn), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Pomocnicze: stosunek długości strzałki do „uczciwej długości” `n^{−1/2}`. -/
lemma stosunek (n : ℕ) (hn : 0 < n) (σ ω : ℝ) :
    ‖(n : ℂ) ^ (-((σ : ℂ) + ω * Complex.I))‖ / (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      (n : ℝ) ^ (1 / 2 - σ) := by
  rw [(III_10_13 n hn σ ω).1, ← Real.rpow_sub (by exact_mod_cast hn)]
  congr 1; ring

/-- III-10.15 (l. 875) „każdą porównaj z jej uczciwą długością … Na prostej krytycznej
porównanie wypada zawsze tak samo: idąc od liczby do liczby, strzałka tylko się obraca.”
MODEL: uczciwa długość = `n^{−1/2}` (z podziału czynnika w lustrze). Twierdzenie: stosunek
długości do uczciwej długości jest równy 1 dla wszystkich `n` ⇔ `σ = ½`. -/
theorem III_10_15 (σ : ℝ) :
    (∀ n : ℕ, 2 ≤ n → ∀ ω : ℝ,
      ‖(n : ℂ) ^ (-((σ : ℂ) + ω * Complex.I))‖ / (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1) ↔ σ = 1 / 2 := by
  constructor
  · intro h
    have h2 := h 2 le_rfl 0
    rw [stosunek 2 (by norm_num)] at h2
    have h3 := congrArg Real.log h2
    rw [Real.log_rpow (by norm_num), Real.log_one] at h3
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases mul_eq_zero.1 (by exact_mod_cast h3 : (1 / 2 - σ) * Real.log ((2 : ℕ) : ℝ) = 0)
      with h4 | h4
    · linarith
    · norm_num at h4
  · rintro rfl n hn ω
    rw [stosunek n (by omega)]
    simp

/-- III-10.16 (l. 875) „Zejdź z prostej w prawo albo w lewo, a obrót zacznie się zwijać w
spiralę: kolejne strzałki będą względem swojej uczciwej długości coraz krótsze albo coraz
dłuższe.” Dla `σ > ½` stosunek `n^{½−σ}` maleje ściśle, dla `σ < ½` rośnie ściśle. -/
theorem III_10_16 (σ : ℝ) (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    (1 / 2 < σ → (n : ℝ) ^ (1 / 2 - σ) < (m : ℝ) ^ (1 / 2 - σ)) ∧
    (σ < 1 / 2 → (m : ℝ) ^ (1 / 2 - σ) < (n : ℝ) ^ (1 / 2 - σ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  constructor
  · intro h; exact Real.rpow_lt_rpow_of_neg hm0 hmn' (by linarith)
  · intro h; exact Real.rpow_lt_rpow hm0.le hmn' (by linarith)

/-- Pomocnicze: `a · log 2 = b · log 3` z `b > 0` jest niemożliwe (2ᵃ ≠ 3ᵇ). -/
lemma log_two_three (a b : ℕ) (hb : 0 < b) : (a : ℝ) * Real.log 2 ≠ b * Real.log 3 := by
  intro h
  have h1 : Real.log ((2 : ℝ) ^ a) = Real.log ((3 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow]; exact h
  have h2 : (2 : ℝ) ^ a = 3 ^ b :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h1
  have h3 : (2 : ℕ) ^ a = 3 ^ b := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have : 3 ≤ 3 ^ b := Nat.le_self_pow hb.ne' 3
    simp at h3; omega
  · have e : 2 ∣ 3 ^ b := by rw [← h3]; exact dvd_pow_self 2 ha.ne'
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two e
    omega

/-- III-10.17 (l. 883) „strzałka dwójki i strzałka trójki nigdy nie wracają razem, bo żadna
dodatnia potęga dwójki nie równa się potędze trójki.” Dla `ω ≠ 0` strzałki `2^{−iω}` i
`3^{−iω}` nigdy nie są jednocześnie równe 1. -/
theorem III_10_17 (ω : ℝ) (hω : ω ≠ 0) :
    ¬ (Complex.exp (-((ω : ℂ) * Real.log 2) * Complex.I) = 1 ∧
        Complex.exp (-((ω : ℂ) * Real.log 3) * Complex.I) = 1) := by
  rintro ⟨h2, h3⟩
  rw [Complex.exp_eq_one_iff] at h2 h3
  obtain ⟨k, hk⟩ := h2
  obtain ⟨l, hl⟩ := h3
  have hk2 : ((-(ω * Real.log 2) : ℝ) : ℂ) * Complex.I = ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [hk]; ring
  have hl2 : ((-(ω * Real.log 3) : ℝ) : ℂ) * Complex.I = ((l * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [hl]; ring
  have hk3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk2)
  have hl3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hl2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : (l : ℝ) * Real.log 2 = k * Real.log 3 := by
    have : (2 * π) * ((l : ℝ) * Real.log 2) = (2 * π) * (k * Real.log 3) := by
      linear_combination (Real.log 3) * hk3 - (Real.log 2) * hl3
    exact mul_left_cancel₀ (by positivity) this
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk3
    rcases hk3 with h | h
    · exact hω h
    · linarith
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hl0 : l < 0 := by
      by_contra hc
      push_neg at hc
      have h1 : (0 : ℝ) ≤ l * Real.log 2 := mul_nonneg (by exact_mod_cast hc) hlog2.le
      have h2 : (k : ℝ) * Real.log 3 < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hlog3
      linarith
    apply log_two_three (-l).toNat (-k).toNat (by omega)
    have h1 : (((-l).toNat : ℕ) : ℝ) = -(l : ℝ) := by
      have : (((-l).toNat : ℤ) : ℝ) = ((-l : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this ⊢; exact this
    have h2 : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
      have : (((-k).toNat : ℤ) : ℝ) = ((-k : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this ⊢; exact this
    rw [h1, h2]; linarith
  · have hl0 : 0 < l := by
      by_contra hc
      push_neg at hc
      have h1 : (l : ℝ) * Real.log 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) hlog2.le
      have h2 : 0 < (k : ℝ) * Real.log 3 := mul_pos (by exact_mod_cast hpos) hlog3
      linarith
    apply log_two_three l.toNat k.toNat (by omega)
    have h1 : ((l.toNat : ℕ) : ℝ) = (l : ℝ) := by
      have : ((l.toNat : ℤ) : ℝ) = (l : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this ⊢; exact this
    have h2 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this ⊢; exact this
    rw [h1, h2]; exact e

/-- III-10.18 (l. 885) „Weź trzy jednakowe strzałki obrócone względem siebie o trzecią część
obrotu. Przyłóż je jedną za drugą … suma wynosi zero.” -/
theorem III_10_18 :
    1 + Complex.exp (2 * π * Complex.I / 3) + Complex.exp (2 * π * Complex.I / 3) ^ 2 = 0 ∧
      ‖Complex.exp (2 * π * Complex.I / 3)‖ = 1 := by
  have hp := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h := hp.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  push_cast at h
  refine ⟨h, ?_⟩
  rw [Complex.norm_exp]
  simp

/-- III-10.19 (l. 887) „Na prostej krytycznej zwykła suma strzałek się nie zbiega”.
Wersja Lean: szereg `Σ n^{−s}` nie jest (bezwzględnie) sumowalny dla `Re s = ½`.
📚 Mathlib: `Complex.summable_one_div_nat_cpow`. (Książka mówi o zwykłej zbieżności — też
prawda, ale tego mocniejszego zdania tu nie dowodzimy.) -/
theorem III_10_19 (s : ℂ) (hs : s.re = 1 / 2) : ¬ Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
  rw [Complex.summable_one_div_nat_cpow, hs]; norm_num

/-- III-10.22 (l. 889) „Wkłady skierowane w jedną stronę dają razem +0,158, a skierowane w
przeciwną stronę dają −0,158. To akurat oczywiste, bo suma zero oznacza, że plusy równoważą
minusy”. Część logiczna (liczby 0,158 zależą od konstrukcji krzywej — 🧱). -/
theorem III_10_22 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s.filter (fun i => 0 < f i), f i = -∑ i ∈ s.filter (fun i => f i < 0), f i := by
  have h1 := Finset.sum_filter_add_sum_filter_not s (fun i => 0 < f i) f
  have h2 : ∑ i ∈ s.filter (fun i => ¬ 0 < f i), f i = ∑ i ∈ s.filter (fun i => f i < 0), f i := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : 0 < f i
    · have hb : ¬ f i < 0 := by linarith
      simp [ha, hb]
    · by_cases hb : f i < 0
      · simp [ha, hb]
      · have : f i = 0 := le_antisymm (not_lt.mp ha) (not_lt.mp hb)
        simp [ha, hb, this]
  linarith

/-- III-10.24 (l. 893) „Na prostej krytycznej jedna z nich zeruje się sama … ich przesunięcia w
pionie znoszą się parami, zawsze, przy każdym ω.”
MODEL: koniec krzywej = `ξ(½ + iω)` (porównanie liczbowe z książką: stosunek
|ξ(0,55 + 14,1347i)| / ξ(½) ≈ 1,39 · 10⁻⁴ — zgodny z „0,00014”; sprawdzone poza Lean).
Twierdzenie: na prostej krytycznej `ξ` i `Λ` są rzeczywiste (część urojona = 0).
📚 Mathlib: `completedRiemannZeta_half_add_mul_I_im`. -/
theorem III_10_24 (t : ℝ) :
    (completedRiemannZeta (1 / 2 + t * Complex.I)).im = 0 ∧ (ξ (1 / 2 + t * Complex.I)).im = 0 := by
  refine ⟨completedRiemannZeta_half_add_mul_I_im t, ?_⟩
  have ha : ((1 / 2 + t * Complex.I) * (1 / 2 + t * Complex.I - 1) / 2 : ℂ).im = 0 := by
    simp [Complex.mul_im, Complex.mul_re, Complex.div_ofNat_im] <;> ring
  unfold ξ
  rw [Complex.mul_im, ha, completedRiemannZeta_half_add_mul_I_im]
  ring

/-- III-10.25 (l. 893) „przesunięcie w poziomie zeruje się tylko przy wybranych ω. Te wybrane ω
to właśnie wysokości zer.” 📚 Mathlib: `hardyZ_eq_zero_iff` (Z Hardy'ego = rzeczywista
„odpowiedź” na prostej). -/
theorem III_10_25 (t : ℝ) : hardyZ t = 0 ↔ riemannZeta (1 / 2 + t * Complex.I) = 0 :=
  hardyZ_eq_zero_iff t

/-! ## Rozdział 11. Pierwsze jako interferencja zegarów -/

/-- III-11.1 (l. 911) „2, 3, 5, 7, 11, 13, 17, 19, 23, 29” — to dokładnie pierwsze poniżej 30. -/
theorem III_11_1 :
    (range 30).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29} := by
  rw [Finset.filter_congr (fun x _ => (pierwszaB_iff x).symm)]
  decide +kernel

/-- III-11.3 (l. 917) „w każdej liczbie pierwszej p robię krok w górę o wysokość log p … Robię też
krok w potęgach pierwszych: w 4, 8, 16 o log 2, w 9 i 27 o log 3. Wychodzą schodki …ψ.”
📚 Mathlib: `ArithmeticFunction.vonMangoldt` (Λ), `Chebyshev.psi`. -/
theorem III_11_3 :
    ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧
    ArithmeticFunction.vonMangoldt 4 = Real.log 2 ∧
    ArithmeticFunction.vonMangoldt 8 = Real.log 2 ∧
    ArithmeticFunction.vonMangoldt 16 = Real.log 2 ∧
    ArithmeticFunction.vonMangoldt 9 = Real.log 3 ∧
    ArithmeticFunction.vonMangoldt 27 = Real.log 3 ∧
    (∀ n : ℕ, ArithmeticFunction.vonMangoldt n ≠ 0 ↔ IsPrimePow n) ∧
    (∀ x : ℝ, Chebyshev.psi x = ∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) := by
  have p2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
  have p3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]; norm_num
  refine ⟨p2, ?_, ?_, ?_, ?_, ?_, ?_, fun x => rfl⟩
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), p2]
  · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), p2]
  · rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), p2]
  · rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), p3]
  · rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), p3]
  · intro n; rw [Ne, ArithmeticFunction.vonMangoldt_eq_zero_iff, not_not]

/-- III-11.5 (l. 921) „Schodki ψ rosną mniej więcej jak prosta: do x zbierają około x.”
To jest twierdzenie o liczbach pierwszych w postaci `ψ(x)/x → 1`.
📚 Mathlib: `Chebyshev.tendsto_psi_div_atTop`. -/
theorem III_11_5 :
    Filter.Tendsto (fun x => Chebyshev.psi x / x) Filter.atTop (nhds 1) :=
  Chebyshev.tendsto_psi_div_atTop

/-- III-11.6b (l. 929) ❌ (sformułowanie) „Litera ρ to zero dzety, a suma biegnie po wszystkich
zerach”. Jeśli wliczyć zera trywialne `ρ = −2, −4, −6, …`, to ich wkład `Σ x^ρ/ρ` jest
DOKŁADNIE równy `½ log(1 − 1/x²)` — czyli ostatni wyraz wzoru zostałby policzony dwa razy.
Suma ma biec po zerach NIETRYWIALNYCH. Lemat: dla `x > 1`
`Σ_{n ≥ 0} x^{−2(n+1)} / (−2(n+1)) = ½ · log(1 − x^{−2})`. -/
theorem III_11_6b (x : ℝ) (hx : 1 < x) :
    HasSum (fun n : ℕ => ((x ^ 2)⁻¹) ^ (n + 1) / (-2 * ((n : ℝ) + 1)))
      ((1 / 2) * Real.log (1 - (x ^ 2)⁻¹)) := by
  have hy0 : 0 < (x ^ 2)⁻¹ := by positivity
  have hy1 : (x ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (x ^ 2)⁻¹) (by rw [abs_of_pos hy0]; exact hy1)
  convert h.mul_left (-1 / 2) using 1
  · funext n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · ring

/-- III-11.7 (l. 931) „Pierwsza para zer, ta przy ω ≈ 14,13, daje falę, która powtarza się za
każdym razem, gdy x urośnie mniej więcej półtora raza.” (a) Fala `x^{iγ}` jest okresowa w
`log x`: mnożenie `x` przez `e^{2π/γ}` jej nie zmienia. (b) Dla `γ = 14,1347`:
`1,55 < e^{2π/γ} < 1,57` (≈ 1,56 — „mniej więcej półtora raza”). -/
theorem III_11_7 (γ x : ℝ) (hγ : γ ≠ 0) (hx : 0 < x) :
    ((x * Real.exp (2 * π / γ) : ℝ) : ℂ) ^ ((γ : ℂ) * Complex.I) = (x : ℂ) ^ ((γ : ℂ) * Complex.I) := by
  have hy : 0 < x * Real.exp (2 * π / γ) := by positivity
  have hγ' : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hx.le,
    Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [show ((Real.log x + 2 * π / γ : ℝ) : ℂ) * (γ * Complex.I)
      = Real.log x * (γ * Complex.I) + 2 * π * Complex.I by push_cast; field_simp]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- III-11.7b — zob. III-11.7 (część liczbowa). -/
theorem III_11_7b : 1.55 < Real.exp (2 * π / 14.1347) ∧ Real.exp (2 * π / 14.1347) < 1.57 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hx1 : 0.44 < 2 * π / 14.1347 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  have hx2 : 2 * π / 14.1347 < 0.45 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  constructor
  · have hb := Real.exp_bound (x := 0.44) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 8) (by norm_num)
    have hb' := abs_sub_le_iff.mp hb
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb'
    have := Real.exp_lt_exp.2 hx1
    linarith [hb'.2]
  · have hb := Real.exp_bound (x := 0.45) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 8) (by norm_num)
    have hb' := abs_sub_le_iff.mp hb
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb'
    have := Real.exp_lt_exp.2 hx2
    linarith [hb'.1]

/-- III-11.8 (l. 931; też l. 947) „wysokość fali maleje jak jeden przez odległość zera od
początku … Wysokość fali od zera ρ rośnie jak x podniesione do potęgi równej części rzeczywistej
ρ. Na prostej krytycznej … wszystkie fale rosną więc jak √x.” -/
theorem III_11_8 (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
    ‖(x : ℂ) ^ ρ / ρ‖ = x ^ ρ.re / ‖ρ‖ ∧ (ρ.re = 1 / 2 → ‖(x : ℂ) ^ ρ‖ = Real.sqrt x) := by
  constructor
  · rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  · intro h; rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, h, Real.sqrt_eq_rpow]

/-- III-11.9 (l. 937) „Przy stu parach zer, w punkcie x = 30,5, krzywa daje 28,255, a prawdziwe
schodki 28,476.” Część o prawdziwych schodkach: `ψ(30,5) = log lcm(1,…,30)
= log 2 329 089 562 800 ∈ (28,476; 28,477)`. (Wartość 28,255 z setki zer — 🧱.)
📚 Mathlib: `Chebyshev.psi_eq_log_lcmUpto`. -/
theorem III_11_9 :
    Chebyshev.psi 30.5 = Real.log 2329089562800 ∧
      28.476 < Chebyshev.psi 30.5 ∧ Chebyshev.psi 30.5 < 28.477 := by
  have hf : ⌊(30.5 : ℝ)⌋₊ = 30 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hpsi : Chebyshev.psi 30.5 = Chebyshev.psi ((30 : ℕ) : ℝ) := by
    unfold Chebyshev.psi; rw [hf, Nat.floor_natCast]
  have hl : Nat.lcmUpto 30 = 2329089562800 := by decide +kernel
  have h1 : Chebyshev.psi 30.5 = Real.log 2329089562800 := by
    rw [hpsi, Chebyshev.psi_eq_log_lcmUpto, hl]; norm_num
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  refine ⟨h1, ?_, ?_⟩ <;> rw [h1]
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have e : Real.exp 28.476 = Real.exp 1 ^ 28 * Real.exp 0.476 := by
      rw [Real.exp_one_pow, ← Real.exp_add]; norm_num
    rw [e]
    have hb := Real.exp_bound (x := 0.476) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 8) (by norm_num)
    have hb' := abs_sub_le_iff.mp hb
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb'
    have h28 : Real.exp 1 ^ 28 ≤ 2.7182818286 ^ 28 := pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 28
    have hm := mul_le_mul_of_nonneg_right h28 (Real.exp_pos 0.476).le
    nlinarith [hb'.1, Real.exp_pos 0.476]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have e : Real.exp 28.477 = Real.exp 1 ^ 28 * Real.exp 0.477 := by
      rw [Real.exp_one_pow, ← Real.exp_add]; norm_num
    rw [e]
    have hb := Real.exp_bound (x := 0.477) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 8) (by norm_num)
    have hb' := abs_sub_le_iff.mp hb
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb'
    have h28 : (2.7182818283 : ℝ) ^ 28 ≤ Real.exp 1 ^ 28 := pow_le_pow_left₀ (by norm_num) e2.le 28
    have hm := mul_le_mul_of_nonneg_right h28 (Real.exp_pos 0.477).le
    nlinarith [hb'.2, Real.exp_pos 0.477]

/-- III-11.12 (l. 949) „Gdyby któreś zero zeszło z prostej, pojawiłaby się para fal, bo zera poza
prostą przychodzą parami, symetrycznie względem lustra. Jedna z tych fal rosłaby szybciej niż
√x”. Dla zera w pasie `0 < Re s < 1`: odbicie `1 − s̄` (ta sama wysokość) też jest zerem, a
jeśli `Re s ≠ ½`, to większa z części rzeczywistych przekracza ½.
📚 Mathlib: `completedRiemannZeta_one_sub`, `completedRiemannZeta_conj`,
`riemannZeta_def_of_ne_zero`. -/
theorem III_11_12 (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (lustro s) = 0 ∧ (lustro s).im = s.im ∧
      (s.re ≠ 1 / 2 → 1 / 2 < max s.re (lustro s).re) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at h0
  have hΛ : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
    exact hz.resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
  have hre : (lustro s).re = 1 - s.re := by simp [lustro]
  have hl0 : lustro s ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  refine ⟨?_, by simp [lustro], ?_⟩
  · rw [riemannZeta_def_of_ne_zero hl0]
    have : completedRiemannZeta (lustro s) = 0 := by
      unfold lustro
      rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj, hΛ, map_zero]
    rw [this, zero_div]
  · intro hne
    rw [hre, lt_max_iff]
    rcases lt_or_gt_of_ne hne with h | h
    · right; linarith
    · left; linarith

/-- III-11.14 (l. 951) „Hadamard i de la Vallée Poussin niezależnie udowodnili twierdzenie o
liczbach pierwszych: do x jest ich mniej więcej x/ln x.”
📚 Mathlib: `Nat.isEquivalent_primeCounting`. -/
theorem III_11_14 :
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ))
      (fun x => x / Real.log x) :=
  Nat.isEquivalent_primeCounting

/-- III-11.15 (l. 951) „na samym brzegu, tam, gdzie część rzeczywista wynosi 1, nie ma żadnego
zera.” 📚 Mathlib: `riemannZeta_ne_zero_of_one_le_re`. -/
theorem III_11_15 (t : ℝ) : riemannZeta (1 + t * Complex.I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp)

/-- III-11.19 (l. 957) „Do 100 000 jest 9 592 liczb pierwszych. Model wylosował 9 534. Prawie co
do procenta.” (różnica 58, czyli ok. 0,6% < 1%). -/
theorem III_11_19 : ((9592 : ℝ) - 9534) / 9592 < 1 / 100 := by norm_num

/-- III-11.20 (l. 957) „w oknie od 10 000 do 10 200, gdzie stoją 23 prawdziwe pierwsze”. -/
theorem III_11_20 : ((Icc 10000 10200).filter Nat.Prime).card = 23 := by
  rw [Finset.filter_congr (fun x _ => (pierwszaB_iff x).symm)]
  decide +kernel

/-! ## Rozdział 12. Gdzie intuicja pęka -/

/-- III-12.4 (l. 987) „Para punktów, jeden przy części rzeczywistej 0,3, drugi przy 0,7, na tej
samej wysokości, idealnie szanuje lustro. Żaden z nich na nim nie stoi.” -/
theorem III_12_4 (t : ℝ) :
    lustro (((3 / 10 : ℝ) : ℂ) + t * Complex.I) = ((7 / 10 : ℝ) : ℂ) + t * Complex.I ∧
    lustro (((7 / 10 : ℝ) : ℂ) + t * Complex.I) = ((3 / 10 : ℝ) : ℂ) + t * Complex.I ∧
    (((3 / 10 : ℝ) : ℂ) + t * Complex.I).re ≠ 1 / 2 ∧
    (((7 / 10 : ℝ) : ℂ) + t * Complex.I).re ≠ 1 / 2 := by
  unfold lustro
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  · simp; norm_num
  · simp; norm_num

/-- Zabawka z rozdziału 12: `F(z) = 3 + e^{4z} + e^{−4z}` (oś lustra: `Re z = 0`). -/
noncomputable def F (z : ℂ) : ℂ := 3 + Complex.exp (4 * z) + Complex.exp (-(4 * z))

/-- III-12.5 (l. 993) „Zabawka ma dokładnie tę samą symetrię co dzeta: odbicie nic w niej nie
zmienia.” `F(−z) = F(z)` (odpowiednik `s ↦ 1 − s`) i `F(z̄) = conj F(z)` (odpowiednik
sprzężenia); razem: `F` szanuje odbicie w osi `Re z = 0`. -/
theorem III_12_5 (z : ℂ) : F (-z) = F z ∧ F (conj z) = conj (F z) := by
  constructor
  · simp only [F, mul_neg, neg_neg]; ring
  · simp only [F, map_add, ← Complex.exp_conj, map_mul, map_neg, map_ofNat]

/-- III-12.6 (l. 993) „Ma też obroty, bo zależy od ω okresowo.” (okres π/2) -/
theorem III_12_6 (z : ℂ) : F (z + (π / 2 : ℝ) * Complex.I) = F z := by
  unfold F
  have e1 : 4 * (z + ((π / 2 : ℝ) : ℂ) * Complex.I) = 4 * z + 2 * π * Complex.I := by
    push_cast; ring
  have e2 : -(4 * (z + ((π / 2 : ℝ) : ℂ) * Complex.I))
      = -(4 * z) + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
  rw [e2, e1, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- III-12.8 (l. 993) „Na samej osi nie ma żadnego, bo tam F wynosi 3 plus dwa razy kosinus, a to
nigdy nie jest mniej niż 1.” -/
theorem III_12_8 (ω : ℝ) :
    F (ω * Complex.I) = ((3 + 2 * Real.cos (4 * ω) : ℝ) : ℂ) ∧ 1 ≤ 3 + 2 * Real.cos (4 * ω) := by
  constructor
  · unfold F
    have a1 : 4 * ((ω : ℂ) * Complex.I) = ((4 : ℂ) * ω) * Complex.I := by ring
    have a2 : -(4 * ((ω : ℂ) * Complex.I)) = -((4 : ℂ) * ω) * Complex.I := by ring
    rw [a2, a1]
    push_cast
    rw [Complex.two_cos]
    ring
  · linarith [Real.neg_one_le_cos (4 * ω)]

/-- `a = (3 + √5)/2`; zera `F` to `e^{4z} = −a` lub `e^{4z} = −1/a`. -/
noncomputable def aF : ℝ := (3 + Real.sqrt 5) / 2

/-- Odchylenie zer zabawki od osi: `c = log((3 + √5)/2) / 4`. -/
noncomputable def cF : ℝ := Real.log aF / 4

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma aF_gt_one : 1 < aF := by
  unfold aF; have := Real.sqrt_nonneg 5; linarith

lemma aF_pos : 0 < aF := by have := aF_gt_one; linarith

lemma aF_inv : aF⁻¹ = (3 - Real.sqrt 5) / 2 := by
  have h5 := sqrt5_sq
  apply inv_eq_of_mul_eq_one_right
  unfold aF
  linear_combination (-1 / 4 : ℝ) * h5

lemma aF_add_inv : aF + aF⁻¹ = 3 := by rw [aF_inv]; unfold aF; ring

lemma F_eq_zero_iff (z : ℂ) :
    F z = 0 ↔ Complex.exp (4 * z) = -(aF : ℂ) ∨ Complex.exp (4 * z) = -((aF : ℂ)⁻¹) := by
  set w := Complex.exp (4 * z) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have ha0 : (aF : ℂ) ≠ 0 := by exact_mod_cast aF_pos.ne'
  have hsum : (aF : ℂ) + (aF : ℂ)⁻¹ = 3 := by exact_mod_cast aF_add_inv
  have hF : F z = 3 + w + w⁻¹ := by
    unfold F; rw [Complex.exp_neg]
  have key : (w + aF) * (w + (aF : ℂ)⁻¹) = w * F z := by
    rw [hF]
    calc (w + aF) * (w + (aF : ℂ)⁻¹) = w ^ 2 + ((aF : ℂ) + (aF : ℂ)⁻¹) * w + aF * (aF : ℂ)⁻¹ := by
          ring
      _ = w ^ 2 + 3 * w + 1 := by rw [hsum, mul_inv_cancel₀ ha0]
      _ = w * (3 + w + w⁻¹) := by rw [mul_add, mul_add, mul_inv_cancel₀ hw0]; ring
  constructor
  · intro h
    rw [h, mul_zero] at key
    rcases mul_eq_zero.1 key with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · intro h
    have : w * F z = 0 := by
      rw [← key]
      rcases h with h1 | h1
      · rw [h1]; ring
      · rw [h1]; ring
    exact (mul_eq_zero.1 this).resolve_left hw0

/-- III-12.7 (l. 993) „I ma zera. Wszystkie leżą poza osią, przy odchyleniu 0,2406 w lewo i w
prawo.” Każde zero ma `|Re z| = c`, gdzie `c = ¼ log((3+√5)/2)`, zera po obu stronach istnieją
i `0,2406 < c < 0,2407`. -/
theorem III_12_7 :
    (∀ z : ℂ, F z = 0 → |z.re| = cF) ∧
    F (cF + (π / 4 : ℝ) * Complex.I) = 0 ∧ F (-cF + (π / 4 : ℝ) * Complex.I) = 0 ∧
    0.2406 < cF ∧ cF < 0.2407 := by
  have hlog : 0 < Real.log aF := Real.log_pos aF_gt_one
  have hc : 0 < cF := by unfold cF; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hn : ∀ r : ℝ, 0 < r → Complex.exp (4 * z) = -(r : ℂ) → 4 * z.re = Real.log r := by
      intro r hr h
      have h1 := congrArg norm h
      rw [Complex.norm_exp, norm_neg, Complex.norm_of_nonneg hr.le] at h1
      have h2 : (4 * z).re = 4 * z.re := by simp
      rw [h2] at h1
      rw [← h1, Real.log_exp]
    rcases (F_eq_zero_iff z).1 hz with h | h
    · have := hn aF aF_pos h
      have : z.re = cF := by unfold cF; linarith
      rw [this, abs_of_pos hc]
    · have h' : Complex.exp (4 * z) = -((aF⁻¹ : ℝ) : ℂ) := by rw [h]; push_cast; ring
      have := hn aF⁻¹ (inv_pos.2 aF_pos) h'
      rw [Real.log_inv] at this
      have : z.re = -cF := by unfold cF; linarith
      rw [this, abs_neg, abs_of_pos hc]
  · rw [F_eq_zero_iff]; left
    rw [show 4 * ((cF : ℂ) + ((π / 4 : ℝ) : ℂ) * Complex.I) = ((4 * cF : ℝ) : ℂ) + π * Complex.I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]
    have : 4 * cF = Real.log aF := by unfold cF; ring
    rw [this, Real.exp_log aF_pos]; ring
  · rw [F_eq_zero_iff]; right
    rw [show 4 * (-(cF : ℂ) + ((π / 4 : ℝ) : ℂ) * Complex.I) = ((-(4 * cF) : ℝ) : ℂ) + π * Complex.I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]
    have : -(4 * cF) = -Real.log aF := by unfold cF; ring
    rw [this, Real.exp_neg, Real.exp_log aF_pos]; push_cast; ring
  · -- 0,2406 < c ⇔ e^{0,9624} < a
    have hs : (2.2360679 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hb := Real.exp_bound (x := 0.9624) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 8) (by norm_num)
    have hb' := abs_sub_le_iff.mp hb
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb'
    have : (0.9624 : ℝ) < Real.log aF := by
      rw [Real.lt_log_iff_exp_lt aF_pos]; unfold aF; linarith [hb'.1]
    unfold cF; linarith
  · have hs : Real.sqrt 5 < 2.236068 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hb := Real.exp_bound (x := 0.9628) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 8) (by norm_num)
    have hb' := abs_sub_le_iff.mp hb
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb'
    have : Real.log aF < 0.9628 := by
      rw [Real.log_lt_iff_lt_exp aF_pos]; unfold aF; linarith [hb'.2]
    unfold cF; linarith

/-- III-12.9 (l. 993) „przy odpowiednich fazach dwa boczne wkłady ustawiają się przeciwko
środkowemu i razem dają dokładnie −3, choć mają różne długości.” -/
theorem III_12_9 (z : ℂ) (hz : F z = 0) :
    Complex.exp (4 * z) + Complex.exp (-(4 * z)) = -3 ∧
      ‖Complex.exp (4 * z)‖ ≠ ‖Complex.exp (-(4 * z))‖ := by
  constructor
  · unfold F at hz; linear_combination hz
  · rw [Complex.norm_exp, Complex.norm_exp]
    intro h
    have h1 := Real.exp_injective h
    have h2 : z.re = 0 := by simp at h1; linarith
    have h3 := (III_12_7.1 z hz)
    rw [h2, abs_zero] at h3
    have hlog : 0 < Real.log aF := Real.log_pos aF_gt_one
    have : 0 < cF := by unfold cF; positivity
    linarith

/-- III-12.10 (l. 999) „Zabawka pokazuje tylko, czego sama symetria nie wymusza.” Istnieje
funkcja z symetrią lustra (`F(−z) = F(z)`, `F(z̄) = conj F(z)`), okresowa w ω, która ma zera,
ale żadnego na osi. -/
theorem III_12_10 :
    ∃ G : ℂ → ℂ, (∀ z, G (-z) = G z ∧ G (conj z) = conj (G z)) ∧ (∃ z, G z = 0) ∧
      ∀ ω : ℝ, G (ω * Complex.I) ≠ 0 := by
  refine ⟨F, fun z => III_12_5 z, ⟨_, III_12_7.2.1⟩, ?_⟩
  intro ω h
  rw [(III_12_8 ω).1] at h
  have := (III_12_8 ω).2
  have h' : (3 + 2 * Real.cos (4 * ω) : ℝ) = 0 := by exact_mod_cast h
  linarith

/-- Pętla nawinięta `k` razy na okrąg. -/
noncomputable def petla (k : ℤ) (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * k * t)

/-- III-12.11 (l. 1003) „na tym samym okręgu można wykonać jeden obieg, dwa, trzy, sto. Wszystkie
kończą się w punkcie startu i wszystkie są różne.”
MODEL: obieg `k`-krotny = `t ↦ e^{2πikt}`, `t ∈ [0,1]`. Wierność: częściowa — dowodzimy, że
pętle są różne jako drogi; że są różne „topologicznie” (nie da się jednej zdeformować w drugą,
π₁(S¹) = ℤ) — 🧱 w tym pliku. -/
theorem III_12_11 :
    (∀ k : ℤ, petla k 1 = petla k 0) ∧ ∀ j k : ℤ, j ≠ k → petla j ≠ petla k := by
  constructor
  · intro k
    unfold petla
    rw [show 2 * (π : ℂ) * Complex.I * k * ((1 : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp
  · intro j k hjk h
    have h1 := congrFun h (1 / (2 * ((j : ℝ) - k)))
    unfold petla at h1
    have hd : ((j : ℂ) - k) ≠ 0 := by
      intro h0; apply hjk; exact_mod_cast sub_eq_zero.1 h0
    have e : 2 * (π : ℂ) * Complex.I * j * ((1 / (2 * ((j : ℝ) - k)) : ℝ) : ℂ)
        - 2 * π * Complex.I * k * ((1 / (2 * ((j : ℝ) - k)) : ℝ) : ℂ) = π * Complex.I := by
      push_cast; field_simp
    have h2 : Complex.exp (π * Complex.I) = 1 := by
      rw [← e, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_pi_mul_I] at h2
    norm_num at h2

/-- III-12.12 (l. 1003) „Długości z poprzednich rozdziałów, log 2, log 3, log 1000, nie mają
górnej granicy.” -/
theorem III_12_12 : ¬ BddAbove (Set.range (fun n : ℕ => Real.log n)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  have h1 : Real.log n ≤ M := hM ⟨n, rfl⟩
  have hpos : (0 : ℝ) < n := lt_trans (Real.exp_pos M) hn
  have : M < Real.log n := (Real.lt_log_iff_exp_lt hpos).2 hn
  linarith

/-- III-12.14 (l. 1009) „Załóżmy, że istnieje obrót, który niczego nie zmniejsza ani nie
powiększa, tylko obraca. Załóżmy, że każde odejście od prostej dokłada do każdego obiegu lekkie
osłabienie albo wzmocnienie. Jeśli zero oznacza, że coś po pełnym obiegu wraca dokładnie do
siebie, to zero musi leżeć na prostej … To poprawne twierdzenie, choć proste.”
MODEL: obieg = `v ↦ r^{σ−½} · R v`, `R` zachowuje długość, `r > 1`. Powrót `U v = v`, `v ≠ 0`
⇒ `σ = ½`. Wierność: dobra (to dokładnie „proste twierdzenie” z książki). -/
theorem III_12_14 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : V → V) (hR : ∀ v, ‖R v‖ = ‖v‖) (r : ℝ) (hr : 1 < r) (σ : ℝ) (v : V) (hv : v ≠ 0)
    (h : (r ^ (σ - 1 / 2)) • R v = v) : σ = 1 / 2 := by
  have hn := congrArg norm h
  rw [norm_smul, hR, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at hn
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 : r ^ (σ - 1 / 2) = 1 := mul_right_cancel₀ hv' (hn.trans (one_mul _).symm)
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow (by linarith), Real.log_one] at h2
  have : 0 < Real.log r := Real.log_pos hr
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

open scoped InnerProductSpace in
/-- III-12.15 (l. 1015) „Jeśli są prostopadłe, cień wynosi zero … kwadrat odległości między
profilem a jego obrotem wynosi wtedy 2, dokładnie tyle co dla dwóch prostopadłych strzałek
długości jeden. Przy powrocie wynosiłby 0 … Gdyby profil wrócił, odpowiedź w tym punkcie nie
byłaby zerem, tylko liczbą dodatnią.” MODEL: odpowiedź = iloczyn skalarny profilu i jego obrotu.
(Że dla konkretnej konstrukcji z książki zero oznacza prostopadłość — 🧱, konstrukcja nie jest
w książce zdefiniowana.) -/
theorem III_12_15 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (⟪u, v⟫_𝕜 = 0 → ‖u - v‖ ^ 2 = 2) ∧ (u = v → ‖u - v‖ ^ 2 = 0) ∧ (u = v → ⟪u, v⟫_𝕜 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [@norm_sub_sq 𝕜, h, map_zero, hu, hv]; norm_num
  · rintro rfl; simp
  · rintro rfl
    rw [inner_self_eq_norm_sq_to_K, hu]; simp

/-- III-12.18 (l. 1035) „znajdźmy układ, którego naturalnymi częstotliwościami są dokładnie
wysokości zer dzety, i to taki, w którym częstotliwości muszą być liczbami rzeczywistymi. Wtedy
zera musiałyby stać na prostej.” (Program Hilberta–Pólyi: krok warunkowy.) Jeśli `γ` jest
wartością własną operatora symetrycznego, to `ρ = ½ + iγ` ma `Re ρ = ½`.
📚 Mathlib: `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`. -/
theorem III_12_18 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (γ : ℂ) (v : E) (hv : v ≠ 0) (hTv : T v = γ • v) :
    (1 / 2 + Complex.I * γ).re = 1 / 2 := by
  have hev : Module.End.HasEigenvalue T γ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv⟩
  have hc := hT.conj_eigenvalue_eq_self hev
  have him : γ.im = 0 := Complex.conj_eq_iff_im.mp hc
  simp [him]

/-- III-12.19 (l. 1037) „Riemann zapisał swoje przypuszczenie w 1859 roku. Przez następne sto
sześćdziesiąt siedem lat, do jesieni 2026 roku”. -/
theorem III_12_19 : (2026 : ℕ) - 1859 = 167 := by norm_num

/-- III-12.21 (l. 1055) „Owiń okrąg dwa razy, a potem wynik owiń trzy razy, i dostaniesz
owinięcie sześciokrotne.” MODEL: owinięcie `k`-krotne = `z ↦ zᵏ` na okręgu jednostkowym. -/
theorem III_12_21 (θ : ℝ) :
    (Complex.exp (θ * Complex.I) ^ 2) ^ 3 = Complex.exp ((6 * θ : ℝ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- III-12.22 (l. 1055) „łuk dwójki i łuk trójki położone jeden za drugim lądują dokładnie w
szóstce, przy każdym ustawieniu pokrętła.” `2^{iω} · 3^{iω} = 6^{iω}` dla każdego ω. -/
theorem III_12_22 (ω : ℝ) :
    (2 : ℂ) ^ ((ω : ℂ) * Complex.I) * (3 : ℂ) ^ ((ω : ℂ) * Complex.I) =
      (6 : ℂ) ^ ((ω : ℂ) * Complex.I) := by
  rw [show (6 : ℂ) = ((2 : ℕ) : ℂ) * ((3 : ℕ) : ℂ) by norm_num, Complex.natCast_mul_natCast_cpow]
  norm_num

/-- III-12.23 (l. 1055) „A 2 + 3 = 5 nie ma na tarczy rytmów żadnego prostego przepisu. Piątka
stoi gdzie indziej. Kiedy kręcisz pokrętłem, odjeżdża od szóstki … i tylko w pojedynczych
chwilach przelatuje przez to samo miejsce.” Twierdzenie: `5^{iω} = 6^{iω}` dokładnie dla
`ω · log(6/5) ∈ 2πℤ` (zbiór dyskretny), a np. dla `ω = π / log(6/5)` piątka jest gdzie indziej.
(Zdanie „nie ma żadnego prostego przepisu” w pełnej sile — 🧱.) -/
theorem III_12_23 :
    (∀ ω : ℝ, (5 : ℂ) ^ ((ω : ℂ) * Complex.I) = (6 : ℂ) ^ ((ω : ℂ) * Complex.I) ↔
      ∃ k : ℤ, ω * (Real.log 6 - Real.log 5) = 2 * π * k) ∧
    ∃ ω : ℝ, (5 : ℂ) ^ ((ω : ℂ) * Complex.I) ≠ (6 : ℂ) ^ ((ω : ℂ) * Complex.I) := by
  have l5 : Complex.log 5 = (Real.log 5 : ℂ) := by rw [Complex.ofReal_log (by norm_num)]; norm_num
  have l6 : Complex.log 6 = (Real.log 6 : ℂ) := by rw [Complex.ofReal_log (by norm_num)]; norm_num
  have key : ∀ ω : ℝ, (5 : ℂ) ^ ((ω : ℂ) * Complex.I) = (6 : ℂ) ^ ((ω : ℂ) * Complex.I) ↔
      ∃ k : ℤ, ω * (Real.log 6 - Real.log 5) = 2 * π * k := by
    intro ω
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num), l5, l6,
      Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      have h' : ((Real.log 5 * ω - Real.log 6 * ω - n * (2 * π) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; linear_combination hn
      rcases mul_eq_zero.1 h' with h | h
      · have := Complex.ofReal_eq_zero.1 h
        push_cast; linarith
      · exact absurd h Complex.I_ne_zero
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have hk' : ((ω * (Real.log 6 - Real.log 5) : ℝ) : ℂ) = ((2 * π * k : ℝ) : ℂ) := by rw [hk]
      push_cast at hk' ⊢
      linear_combination (-Complex.I) * hk'
  refine ⟨key, ?_⟩
  have hd : 0 < Real.log 6 - Real.log 5 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) < 6); linarith
  refine ⟨π / (Real.log 6 - Real.log 5), ?_⟩
  intro h
  obtain ⟨k, hk⟩ := (key _).1 h
  rw [div_mul_cancel₀ _ hd.ne'] at hk
  have h2 : (1 : ℝ) = 2 * k := by
    have hp := Real.pi_pos
    field_simp at hk
    nlinarith
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-! ## Próg -/

/-- PR-1 (l. 1116) „Weź wskazówkę, która obraca się równo, i przesuwaj ją wzdłuż prostej. Jej
koniec kreśli spiralę. Poświeć z boku: cień spirali na ścianie jest falą.”
MODEL: wskazówka `e^{it}`; cień = rzut na oś urojoną = `sin t`. -/
theorem PR_1 (t : ℝ) : (Complex.exp (t * Complex.I)).im = Real.sin t :=
  Complex.exp_ofReal_mul_I_im t


/-! ## Kontrola aksjomatów (dopuszczalne: propext, Classical.choice, Quot.sound) -/

#print axioms III_00_1
#print axioms III_00_2
#print axioms III_09_1
#print axioms III_09_2
#print axioms III_09_3
#print axioms III_09_4
#print axioms III_09_5a
#print axioms III_09_5b
#print axioms III_09_24
#print axioms III_09_9
#print axioms III_09_11
#print axioms III_09_12
#print axioms III_09_13
#print axioms III_09_15
#print axioms III_09_16
#print axioms III_09_17
#print axioms III_09_19
#print axioms III_09_21
#print axioms III_09_20
#print axioms III_09_22
#print axioms III_09_23
#print axioms III_09_26
#print axioms III_09_27
#print axioms III_09_28
#print axioms III_09_29
#print axioms III_09_30
#print axioms III_09_32
#print axioms III_09_33
#print axioms III_09_34
#print axioms III_09_35
#print axioms III_09_36
#print axioms III_09_39
#print axioms III_10_1
#print axioms III_10_2
#print axioms III_10_3
#print axioms III_10_5
#print axioms III_10_6
#print axioms III_10_7
#print axioms III_10_8
#print axioms III_10_9
#print axioms III_10_12
#print axioms III_10_13
#print axioms III_10_15
#print axioms III_10_16
#print axioms III_10_17
#print axioms III_10_18
#print axioms III_10_19
#print axioms III_10_22
#print axioms III_10_24
#print axioms III_10_25
#print axioms III_11_1
#print axioms III_11_3
#print axioms III_11_5
#print axioms III_11_6b
#print axioms III_11_7
#print axioms III_11_7b
#print axioms III_11_8
#print axioms III_11_9
#print axioms III_11_12
#print axioms III_11_14
#print axioms III_11_15
#print axioms III_11_19
#print axioms III_11_20
#print axioms III_12_4
#print axioms III_12_5
#print axioms III_12_6
#print axioms III_12_8
#print axioms III_12_7
#print axioms III_12_9
#print axioms III_12_10
#print axioms III_12_11
#print axioms III_12_12
#print axioms III_12_14
#print axioms III_12_15
#print axioms III_12_18
#print axioms III_12_19
#print axioms III_12_21
#print axioms III_12_22
#print axioms III_12_23
#print axioms PR_1

end LekcjaModulo.Czesc3
