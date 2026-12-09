import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# „Lekcja modulo” — naprawy przejść niepotwierdzonych przez Lean

Mapa: `lean-przejscia/naprawy.md`. Dla przejść ze statusem ❌ (fałsz dosłowny) albo 🧱
(poza zasięgiem) proponujemy NAPRAWIONE brzmienie i — gdzie się da — formalizujemy właśnie
naprawioną wersję. Nazwa twierdzenia = ID przejścia + `_naprawa` (kropki i myślniki → `_`).

Zasady: bez `sorry`, `admit`, własnych aksjomatów, bez `native_decide`, bez typu `Float`.
Fazy w ułamkach obrotu (okrąg `AddCircle 1` = ℝ/ℤ), liczby niewymierne tylko jako dokładne
wyrażenia; rozwinięcia dziesiętne wyłącznie w komentarzach jako odczyt „≈”.
Plik jest samodzielny (nie importuje `Czesc1`–`Czesc5`, których nie wolno ruszać); kilka
lematów pomocniczych powtarza krótko tamte konstrukcje.
-/

open scoped Real ComplexConjugate
open Finset

namespace LekcjaModulo.Naprawy

/-! ## Część I–II -/

/-- Kratka Gaussa w płaszczyźnie (jak `Czesc1.kratka`). -/
def kratka : Set ℂ := Set.range GaussianInt.toComplex

/-- **I-04.23 — naprawa.** Brzmienie w książce („przenoszą tę kratkę samą na siebie”) jest
fałszywe dosłownie. Naprawione: „Mnożenia, które nie wyprowadzają żadnego punktu kratki poza
kratkę, to dokładnie liczby całkowite Gaussa; te, które przenoszą ją na całą siebie, to tylko
cztery ćwierćobroty 1, i, −1, −i (0, ¼, ½, ¾ obrotu).” -/
theorem I_04_23_naprawa (α : ℂ) :
    ((∀ w ∈ kratka, α * w ∈ kratka) ↔ α ∈ kratka) ∧
    (((∀ w ∈ kratka, α * w ∈ kratka) ∧ (∀ w ∈ kratka, ∃ v ∈ kratka, α * v = w)) ↔
      (α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I)) := by
  have into : (∀ w ∈ kratka, α * w ∈ kratka) ↔ α ∈ kratka := by
    constructor
    · intro h
      have := h 1 ⟨1, GaussianInt.toComplex_one⟩
      simpa using this
    · rintro ⟨a, rfl⟩ w ⟨b, rfl⟩
      exact ⟨a * b, GaussianInt.toComplex_mul a b⟩
  refine ⟨into, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := into.mp h1
    obtain ⟨v, ⟨b, rfl⟩, hv⟩ := h2 1 ⟨1, GaussianInt.toComplex_one⟩
    have hab : a * b = 1 := by
      rw [← GaussianInt.toComplex_mul, ← GaussianInt.toComplex_one] at hv
      exact GaussianInt.toComplex_injective hv
    have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), Zsqrtd.norm_def] at hu
    have hre' : -1 ≤ a.re ∧ a.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.im]
    have him' : -1 ≤ a.im ∧ a.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.re]
    obtain ⟨r, i⟩ := a
    simp only at hre' him' hu
    obtain ⟨hr1, hr2⟩ := hre'
    obtain ⟨hi1, hi2⟩ := him'
    rw [GaussianInt.toComplex_def']
    interval_cases r <;> interval_cases i <;> first | (norm_num at hu; done) | norm_num
  · have hunit : ∀ u v : GaussianInt, u * v = 1 →
        (∀ w ∈ kratka, (u : ℂ) * w ∈ kratka) ∧ (∀ w ∈ kratka, ∃ x ∈ kratka, (u : ℂ) * x = w) := by
      intro u v huv
      refine ⟨fun w ⟨b, hb⟩ => ⟨u * b, by rw [GaussianInt.toComplex_mul, hb]⟩, ?_⟩
      rintro w ⟨b, rfl⟩
      refine ⟨(v * b : GaussianInt), ⟨v * b, rfl⟩, ?_⟩
      rw [← GaussianInt.toComplex_mul, ← mul_assoc, huv, one_mul]
    rintro (rfl | rfl | rfl | rfl)
    · simpa using hunit 1 1 (by decide)
    · simpa using hunit (-1) (-1) (by decide)
    · have := hunit ⟨0, 1⟩ ⟨0, -1⟩ (by decide)
      simpa [GaussianInt.toComplex_def'] using this
    · have := hunit ⟨0, -1⟩ ⟨0, 1⟩ (by decide)
      simpa [GaussianInt.toComplex_def'] using this

/-- Lemat (jak `Czesc1.I_03_9`): koszt jednorodny stopnia 2 i dodatni poza (0, 0) ma
najtańszy obieg o liczbach okrążeń bez wspólnego dzielnika. -/
theorem najtanszy_nwd (E : ℤ → ℤ → ℝ) (hom : ∀ d n m : ℤ, E (d * n) (d * m) = (d : ℝ) ^ 2 * E n m)
    (pos : ∀ n m : ℤ, (n, m) ≠ (0, 0) → 0 < E n m)
    (n m : ℤ) (hnm : (n, m) ≠ (0, 0))
    (hmin : ∀ n' m' : ℤ, (n', m') ≠ (0, 0) → E n m ≤ E n' m') : Int.gcd n m = 1 := by
  have hdn := Int.gcd_dvd_left (a := n) (b := m)
  have hdm := Int.gcd_dvd_right (a := n) (b := m)
  generalize hg : Int.gcd n m = g at hdn hdm ⊢
  obtain ⟨n', hn'⟩ := hdn
  obtain ⟨m', hm'⟩ := hdm
  have hne : (n', m') ≠ (0, 0) := by
    intro h
    simp only [Prod.mk.injEq] at h
    apply hnm
    rw [hn', hm', h.1, h.2]; simp
  have hE : E n m = (g : ℝ) ^ 2 * E n' m' := by
    rw [hn', hm']; exact_mod_cast hom g n' m'
  have hpos := pos n' m' hne
  have hle := hmin n' m' hne
  rw [hE] at hle
  have hg1 : (g : ℝ) ^ 2 ≤ 1 := by
    by_contra h; push Not at h
    nlinarith
  have hg1' : g ^ 2 ≤ 1 := by exact_mod_cast hg1
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Int.gcd_eq_zero_iff] at hg
    exact hnm (by rw [hg.1, hg.2])
  have : g ≤ 1 := by nlinarith
  omega

/-- **R-I.11 — naprawa.** W ramce: „(twierdzenie działa dla każdego kosztu kwadratowego)” — ❌
(kontrprzykład `(m − 2n)²`). Naprawione: „twierdzenie działa dla każdego kosztu kwadratowego,
który jest dodatni dla każdego prawdziwego obiegu (n, m) ≠ (0, 0)”. Formalizacja dla dowolnej
formy kwadratowej `A n² + B n m + C m²` dodatniej poza zerem. -/
theorem R_I_11_naprawa (A B C : ℝ)
    (pos : ∀ n m : ℤ, (n, m) ≠ (0, 0) → 0 < A * n ^ 2 + B * n * m + C * m ^ 2)
    (n m : ℤ) (hnm : (n, m) ≠ (0, 0))
    (hmin : ∀ n' m' : ℤ, (n', m') ≠ (0, 0) →
      A * n ^ 2 + B * n * m + C * m ^ 2 ≤ A * n' ^ 2 + B * n' * m' + C * m' ^ 2) :
    Int.gcd n m = 1 :=
  najtanszy_nwd (fun n m => A * n ^ 2 + B * n * m + C * m ^ 2)
    (fun d n m => by push_cast; ring) pos n m hnm hmin

/-- **I-04.15 / D-B.9b — naprawa.** „nachylona pod kątem około 26,6 stopnia” — liczba bez postaci
dokładnej. Naprawione: „pod kątem, którego tangens to 1/2, czyli arctg(1/2)/(2π) obrotu
(≈ 0,0738 obrotu, ok. 26,6°); to niewymierny ułamek obrotu: strzałka 2 + i żadną potęgą nie
wraca na oś”. Lean: żadna dodatnia potęga `(2 + i)ⁿ` nie leży na osi rzeczywistej, więc kąt
nie jest wymiernym ułamkiem obrotu (gdyby był p/q obrotu, `(2+i)^q` byłoby rzeczywiste).
Dowód: gdyby `Im (2+i)ⁿ = 0`, to `(2+i)ⁿ = (2−i)ⁿ`; homomorfizm `ℤ[i] → ℤ/5` z `i ↦ 2`
daje `4ⁿ = 0` w `ℤ/5` — sprzeczność. -/
theorem I_04_15_naprawa (n : ℕ) (hn : 0 < n) : ((⟨2, 1⟩ : GaussianInt) ^ n).im ≠ 0 := by
  intro him
  set z : GaussianInt := ⟨2, 1⟩
  have hstar : star z ^ n = z ^ n := by
    rw [← star_pow]
    ext
    · rw [Zsqrtd.re_star]
    · rw [Zsqrtd.im_star, him, neg_zero]
  let f : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩
  have hfz : f z = 4 := by
    simp only [f, Zsqrtd.lift_apply_apply, z]
    decide
  have hfs : f (star z) = 0 := by
    simp only [f, Zsqrtd.lift_apply_apply, z, Zsqrtd.re_star, Zsqrtd.im_star]
    decide
  have h := congrArg f hstar
  rw [map_pow, map_pow, hfz, hfs, zero_pow hn.ne'] at h
  have ne4 : (4 : ZMod 5) ≠ 0 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ne4 ((pow_eq_zero_iff hn.ne').mp h.symm)

/-- **II-06.18 — naprawa (formalizacja).** „Przy różnicy równej pół obrotu prawo ma ostre
załamanie.” Prawo ukrytej wskazówki to `2 − 2·|cos(π·d)|` (d = różnica w obrotach). Lean:
`d ↦ |cos(π·d)|` nie ma pochodnej w `d = ½` obrotu. (Lewa pochodna to −π, a minimum wymusza 0.) -/
theorem II_06_18_naprawa :
    ¬ DifferentiableAt ℝ (fun d : ℝ => |Real.cos (π * d)|) (1 / 2) := by
  intro hd
  set f : ℝ → ℝ := fun d => |Real.cos (π * d)|
  have hc0 : Real.cos (π * (1 / 2)) = 0 := by
    rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
  have hmin : IsLocalMin f (1 / 2) :=
    Filter.Eventually.of_forall fun y => by simp only [f, hc0, abs_zero]; exact abs_nonneg _
  have h0 : deriv f (1 / 2) = 0 := hmin.deriv_eq_zero
  have hcos : HasDerivAt (fun d : ℝ => Real.cos (π * d)) (-Real.sin (π * (1 / 2)) * (π * 1))
      (1 / 2) := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul π).cos
  rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two] at hcos
  have heq : Set.EqOn f (fun d : ℝ => Real.cos (π * d)) (Set.Icc 0 (1 / 2)) := by
    intro d hd
    simp only [f]
    apply abs_of_nonneg
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [Real.pi_pos, hd.1]
    · nlinarith [Real.pi_pos, hd.2]
  have h1 : HasDerivWithinAt f (-1 * (π * 1)) (Set.Icc 0 (1 / 2)) (1 / 2) :=
    hcos.hasDerivWithinAt.congr heq (heq ⟨by norm_num, le_refl _⟩)
  have h2 : HasDerivWithinAt f (deriv f (1 / 2)) (Set.Icc 0 (1 / 2)) (1 / 2) :=
    hd.hasDerivAt.hasDerivWithinAt
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 / 2 by norm_num) (1 / 2) ⟨by norm_num, le_refl _⟩
  have := hu.eq_deriv _ h1 h2
  rw [h0] at this
  linarith [Real.pi_pos]

/-! ## Część III -/

/-- **III-00.3 / A-15 — naprawa (formalizacja).** „Taki kwadrat to rozcięty i rozłożony płasko
obwarzanek.” Naprawione brzmienie (dokładne): „Kwadrat [0, 1) × [0, 1), w którym punkty różniące
się o pełny obieg w poziomie albo w pionie uznajemy za ten sam, to obwarzanek: każdy punkt
obwarzanka ma w kwadracie dokładnie jednego przedstawiciela.” Lean: (a) na okręgu ℝ/ℤ dwa
punkty są tym samym ⇔ różnią się o całkowitą liczbę obiegów; (b) kwadrat `[0,1)²` ↔ torus
`ℝ/ℤ × ℝ/ℤ` jest bijekcją. -/
theorem III_00_3_naprawa :
    (∀ x y : ℝ, ((x : AddCircle (1 : ℝ)) = y ↔ ∃ k : ℤ, x - y = k)) ∧
    Function.Bijective (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 =>
      (((p.1 : ℝ) : AddCircle (1 : ℝ)), ((p.2 : ℝ) : AddCircle (1 : ℝ)))) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simp at hk; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by simp; linarith⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h
    simp only [Prod.mk.injEq] at h
    have ha' : a ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ha
    have hb' : b ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hb
    have hc' : c ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hc
    have hd' : d ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hd
    have e1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha' hc').mp h.1
    have e2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hb' hd').mp h.2
    subst e1; subst e2; rfl
  · rintro ⟨u, v⟩
    refine ⟨⟨⟨(AddCircle.equivIco (1 : ℝ) 0 u : ℝ), by simpa using (AddCircle.equivIco (1 : ℝ) 0 u).2⟩,
      ⟨(AddCircle.equivIco (1 : ℝ) 0 v : ℝ), by simpa using (AddCircle.equivIco (1 : ℝ) 0 v).2⟩⟩, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨AddCircle.coe_equivIco, AddCircle.coe_equivIco⟩

/-- **III-09.6 / D-B.29 — naprawa (postać dokładna).** „suma po kratce daje 4,658914” — liczba
bez postaci dokładnej. Naprawione: „Z(3) = 4·ζ(3)·β(3) = ζ(3)·π³/8 ≈ 4,658914”, bo
β(3) = π³/32 (Euler). Lean: `4·β(3) = π³/8` dokładnie (`β(3) = Σ sin(πn/2)/n³`, a
`sin(πn/2) = χ₄(n)`: plus, zero, minus, zero co ćwierć obrotu). Widełki dla ζ(3) — 🧱. -/
theorem III_09_6_naprawa :
    HasSum (fun n : ℕ => 4 * ((1 : ℝ) / (n : ℝ) ^ 3 * Real.sin (π * n / 2))) (π ^ 3 / 8) := by
  have := hasSum_L_function_mod_four_eval_three.mul_left 4
  convert this using 1
  ring

/-- Liczba punktów kratki sześciokątnej `m² + mn + n² = N` (pudełko `|m|, |n| ≤ 2√N + 1`
wystarcza, bo `m² + mn + n² ≥ ¾·max(|m|,|n|)²`). -/
def rHex (N : ℕ) : ℕ :=
  ((Icc (-(2 * Nat.sqrt N + 1 : ℤ)) (2 * Nat.sqrt N + 1) ×ˢ
      Icc (-(2 * Nat.sqrt N + 1 : ℤ)) (2 * Nat.sqrt N + 1)).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = N)).card

/-- Charakter χ₋₃ (reszta modulo 3: 1 ↦ +1, 2 ↦ −1, 0 ↦ 0). -/
def chi3m (d : ℕ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

/-- Liczba punktów kratki `m² + 5n² = N`. -/
def r5 (N : ℕ) : ℕ :=
  ((Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N) ×ˢ Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + 5 * p.2 ^ 2 = N)).card

/-- **III-09.9 / III-09.8 / RC-4 — naprawa.** „Iloczyn ζ · β to przywilej kratki kwadratowej” —
❌ („przywilej” = tylko ona). Naprawione: „Iloczyn dzety i funkcji L (a z nim iloczyn po
pierwszych) mają tylko szczególne, bardzo symetryczne kratki — kwadratowa, sześciokątna i kilka
innych. Zwykła kratka go nie ma: już dla m² + 5n² liczby drgań nie mnożą się (r(6)·r(1) ≠
r(2)·r(3)), więc iloczynu po pierwszych nie będzie.” Lean: (a) kratka sześciokątna:
`r(N) = 6·Σ_{d∣N} χ₋₃(d)` dla `1 ≤ N ≤ 30` (klasycznie dla wszystkich N, czyli `6ζ(s)L(s,χ₋₃)`);
(b) kratka `m² + 5n²`: współczynniki nie są multiplikatywne. -/
theorem III_09_9_naprawa :
    (∀ N ∈ Icc 1 30, (rHex N : ℤ) = 6 * ∑ d ∈ N.divisors, chi3m d) ∧
    (r5 1 = 2 ∧ r5 2 = 0 ∧ r5 3 = 0 ∧ r5 6 = 4) ∧
    ¬ (∀ a b : ℕ, Nat.Coprime a b → r5 (a * b) * r5 1 = r5 a * r5 b) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have := h 2 3 (by decide)
  revert this
  decide +kernel

/-- **III-10.7 — naprawa.** „Punkt s i punkt 1 − s leżą symetrycznie względem pionowej prostej
Re = ½” — ❌. Naprawione: „Punkt s i punkt 1 − s leżą symetrycznie względem PUNKTU ½ (to obrót
płaszczyzny o pół obrotu wokół ½). Ponieważ zera przychodzą też w parach góra–dół (sprzężenie),
cały zbiór zer jest symetryczny względem pionowej prostej Re = ½: odbiciem w niej jest
s ↦ 1 − s̄.” Lean: (a) środek s i 1 − s to ½; (b) `1 − s̄` ma odbitą część rzeczywistą i tę samą
urojoną; (c) zera Λ (pełnej dzety) są zamknięte na odbicie w prostej; (d) to samo dla zer ζ w
pasie krytycznym. -/
theorem III_10_7_naprawa :
    (∀ s : ℂ, (s + (1 - s)) / 2 = 1 / 2) ∧
    (∀ s : ℂ, (1 - conj s).re - 1 / 2 = -(s.re - 1 / 2) ∧ (1 - conj s).im = s.im) ∧
    (∀ s : ℂ, completedRiemannZeta s = 0 → completedRiemannZeta (1 - conj s) = 0) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → riemannZeta (1 - conj s) = 0) := by
  have hΛ : ∀ s : ℂ, completedRiemannZeta s = 0 → completedRiemannZeta (1 - conj s) = 0 := by
    intro s h
    rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj, h, map_zero]
  refine ⟨fun s => by ring, fun s => ⟨by simp; ring, by simp⟩, hΛ, ?_⟩
  intro s h0 h1 hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at h0
  have hc : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
    exact hz.resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
  have hre : (1 - conj s).re = 1 - s.re := by simp
  have hl0 : (1 - conj s) ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  rw [riemannZeta_def_of_ne_zero hl0, hΛ s hc, zero_div]

/-- **III-10.19 — naprawa (częściowa).** „Na prostej krytycznej zwykła suma strzałek się nie
zbiega” (📚 tylko brak zbieżności bezwzględnej). Naprawione: „Na prostej krytycznej suma
strzałek nie zbiega się nawet wtedy, gdy wszystkie mierzymy po długości; w samym punkcie s = ½
wszystkie strzałki stoją na zero obrotu i suma rośnie bez końca.” Lean: `Σ 1/√n` jest
rozbieżny. -/
theorem III_10_19_naprawa : ¬ Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  rw [Real.summable_one_div_nat_rpow]; norm_num

/-- **III-11.6b — naprawa.** „Litera ρ to zero dzety, a suma biegnie po wszystkich zerach” — ❌.
Naprawione (dwie równoważne wersje): „ρ to NIETRYWIALNE zero dzety …; zera trywialne −2, −4, …
dają razem dokładnie ostatni wyraz −½·log(1 − 1/x²)” albo: wzór bez ostatniego wyrazu z sumą po
wszystkich zerach. Lean: `Σ_{n ≥ 1} x^{−2n}/(−2n) = ½·log(1 − x^{−2})` dla `x > 1`. -/
theorem III_11_6b_naprawa (x : ℝ) (hx : 1 < x) :
    HasSum (fun n : ℕ => ((x ^ 2)⁻¹) ^ (n + 1) / (-2 * ((n : ℝ) + 1)))
      ((1 / 2) * Real.log (1 - (x ^ 2)⁻¹)) := by
  have hy0 : 0 < (x ^ 2)⁻¹ := by positivity
  have hy1 : (x ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (x ^ 2)⁻¹)
    (by rw [abs_of_pos hy0]; exact hy1)
  convert h.mul_left (-1 / 2) using 1
  · funext n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · ring

/-- **III-12.11 — naprawa.** „jeden obieg, dwa, trzy, sto. Wszystkie kończą się w punkcie startu i
wszystkie są różne.” (✅ tylko jako drogi; różność topologiczna 🧱). Naprawione: „… i żadnego
z nich nie da się ciągle przerobić na inny: liczba obiegów to nawinięcie, którego nie zmienisz
bez rozerwania.” Lean: pętle n-krotna i m-krotna na okręgu ℝ/ℤ są w tej samej klasie grupy
podstawowej ⇔ n = m (Mathlib: `AddCircle.windingNumber_zsmulLoop`). -/
theorem III_12_11_naprawa (n m : ℤ) :
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 n)) :
        FundamentalGroup (AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 m)) ↔
      n = m) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  constructor
  · intro h
    have := congrArg AddCircle.windingNumber h
    simpa [AddCircle.windingNumber_zsmulLoop] using this
  · rintro rfl; rfl

/-- Pomocniczo: wartość 2-, 3-, 5-adyczna liczby naturalnej niepodzielnej przez p to 0. -/
theorem vR_zero (p n : ℕ) [Fact p.Prime] (h : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  simp [h]

/-- **III-12.23 — naprawa (mocna wersja).** „Piątka stoi gdzie indziej … nie ma żadnego prostego
przepisu” (✅ tylko słaba wersja; niezależność log 2, log 3, log 5 — 🧱). Naprawione: „tempa
log 2, log 3 i log 5 są niezależne: żadna całkowita kombinacja a·log 2 + b·log 3 + c·log 5 nie
daje zera poza a = b = c = 0. Dlatego obrót piątki nigdy nie złoży się z obrotów dwójki i
trójki.” Lean: wprost z jednoznaczności rozkładu (wartości p-adyczne). -/
theorem III_12_23_naprawa (a b c : ℤ)
    (h : a * Real.log 2 + b * Real.log 3 + c * Real.log 5 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set q : ℚ := ((2 : ℕ) : ℚ) ^ a * ((3 : ℕ) : ℚ) ^ b * ((5 : ℕ) : ℚ) ^ c with hq
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h3 : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h5 : ((5 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hqR : ((q : ℚ) : ℝ) = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c := by
    simp [hq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c := by positivity
  have hlog : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c) = 0 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, Real.log_zpow, Real.log_zpow]
    exact h
  have h1R := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
  have hq1 : q = 1 := by
    have : ((q : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [hqR, h1R]; simp
    exact_mod_cast this
  have val : ∀ (p : ℕ) [Fact p.Prime],
      padicValRat p q = a * padicValRat p ((2 : ℕ) : ℚ) + b * padicValRat p ((3 : ℕ) : ℚ) +
        c * padicValRat p ((5 : ℕ) : ℚ) := by
    intro p _
    rw [hq, padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by positivity),
      padicValRat.zpow, padicValRat.zpow, padicValRat.zpow]
  have one0 : ∀ (p : ℕ) [Fact p.Prime], padicValRat p q = 0 := by
    intro p _; rw [hq1]; exact padicValRat.one
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have e2 := (val 2).symm.trans (one0 2)
  have e3 := (val 3).symm.trans (one0 3)
  have e5 := (val 5).symm.trans (one0 5)
  rw [padicValRat.self (by norm_num), vR_zero 2 3 (by decide), vR_zero 2 5 (by decide)] at e2
  rw [padicValRat.self (by norm_num), vR_zero 3 2 (by decide), vR_zero 3 5 (by decide)] at e3
  rw [padicValRat.self (by norm_num), vR_zero 5 2 (by decide), vR_zero 5 3 (by decide)] at e5
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Część IV–V i dodatki -/

/-- **V-18.9 / A-24 / V-R.6 — naprawa (formalizacja).** „Dla takiego deszczu współczynnik wynosi
1.” (🧱: brak lematu o wariancji Poissona). Naprawione brzmienie bez zmian treści, z dokładnym
uzasadnieniem: „Dla deszczu Poissona o średniej r średnia liczba kropli to r, średni kwadrat to
r² + r, więc wariancja to r i współczynnik Fano r/r = 1.” Lean: dwa szeregi
`Σ n·e^{−r}rⁿ/n! = r` i `Σ n²·e^{−r}rⁿ/n! = r² + r` (dla każdego rzeczywistego r). -/
theorem V_18_9_naprawa (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-r) * r ^ n / (n.factorial : ℝ))) r ∧
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (Real.exp (-r) * r ^ n / (n.factorial : ℝ))) (r ^ 2 + r) := by
  have hE : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (r ^ n / (n.factorial : ℝ))) (r * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    convert hE.mul_left r using 1
    funext n
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring
  have h2 : HasSum (fun n : ℕ => ((n : ℝ) * ((n : ℝ) - 1)) * (r ^ n / (n.factorial : ℝ)))
      (r ^ 2 * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, zero_mul, sub_self, mul_zero, zero_add, sub_zero]
    convert hE.mul_left (r ^ 2) using 1
    funext n
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast
    field_simp
    ring
  have hexp : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  constructor
  · convert h1.mul_left (Real.exp (-r)) using 1
    · funext n; ring
    · rw [← mul_assoc, mul_comm (Real.exp (-r)) r, mul_assoc, hexp, mul_one]
  · convert (h2.add h1).mul_left (Real.exp (-r)) using 1
    · funext n; ring
    · rw [← add_mul, mul_comm, mul_assoc, mul_comm (Real.exp r), hexp, mul_one]


end LekcjaModulo.Naprawy

#print axioms LekcjaModulo.Naprawy.I_04_23_naprawa
#print axioms LekcjaModulo.Naprawy.R_I_11_naprawa
#print axioms LekcjaModulo.Naprawy.I_04_15_naprawa
#print axioms LekcjaModulo.Naprawy.II_06_18_naprawa
#print axioms LekcjaModulo.Naprawy.III_00_3_naprawa
#print axioms LekcjaModulo.Naprawy.III_09_6_naprawa
#print axioms LekcjaModulo.Naprawy.III_09_9_naprawa
#print axioms LekcjaModulo.Naprawy.III_10_7_naprawa
#print axioms LekcjaModulo.Naprawy.III_10_19_naprawa
#print axioms LekcjaModulo.Naprawy.III_11_6b_naprawa
#print axioms LekcjaModulo.Naprawy.III_12_11_naprawa
#print axioms LekcjaModulo.Naprawy.III_12_23_naprawa
#print axioms LekcjaModulo.Naprawy.V_18_9_naprawa
