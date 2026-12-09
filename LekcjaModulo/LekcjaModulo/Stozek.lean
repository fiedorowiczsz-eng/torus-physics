/-
# Stożek — „Gdzie stożek domyka się w okrąg” (ramka „Lekcji modulo”, 22.11.2026)

Trzy bloki, wszystkie przy c = 1 (prędkość mierzona w ułamkach prędkości światła):

1. **Składanie pochyleń.** Pochylenie ramy opisuje kąt hiperboliczny η (szybkość, ang. *rapidity*);
   prędkość ramy to `tanh η`. Szybkości się dodają, a prędkości składają wzorem
   `(u + v)/(1 + u·v)`. Żaden skończony łańcuch ram nie dochodzi do prędkości 1, choć n ram o tej
   samej szybkości η > 0 zbliża się do 1 bez końca (nożyczki zamykają się, ale nie domykają).
   Szybkość jako kąt hiperboliczny w geometrii Łobaczewskiego: V. Varićak, *Anwendung der
   Lobatschefskijschen Geometrie in der Relativtheorie*, Physikalische Zeitschrift 11 (1910) 93–96;
   nazwa *rapidity*: A. A. Robb, *Optical Geometry of Motion* (1911). Wzór składania prędkości:
   A. Einstein, Annalen der Physik 17 (1905) 891–921 ✅.
2. **Pochylenie jako macierz.** `B η = [[cosh η, sinh η], [sinh η, cosh η]]`: `B a · B b = B (a + b)`,
   zachowuje formę `t² − x²`, jest różnowartościowe w η (nigdy nie wraca). Podstawienie η = i·θ
   (czas urojony, t = −i·t_E) zamienia je w obrót `R θ = [[cos θ, −sin θ], [sin θ, cos θ]]`
   (twierdzenie `wick`, na ℂ), który zachowuje `t_E² + x²` i domyka się po pełnym obrocie:
   `R (θ + 2π) = R θ`, a `R θ = 1` dokładnie przy całkowitej liczbie obrotów. Zasada 11: obrót
   mierzony w ułamkach obrotu r (`Robr r = R (2π·r)`) żyje na okręgu `AddCircle 1`; ułamek wymierny
   p/q domyka się po q krokach, niewymierny nigdy.
3. **Okres czasu urojonego (część geometryczna efektu Unruha).** Dla a > 0 i ρ > 0 odwzorowanie
   `τ ↦ (ρ·cos(a·τ), ρ·sin(a·τ))` ma okresy dokładnie `k·(2π/a)`, k ∈ ℤ; najmniejszy dodatni to
   `L = 2π/a`, a `1/L = a/(2π)` = tempo fazy euklidesowej w obrotach na jednostkę czasu urojonego.
   Rzeczywista orbita `τ ↦ (ρ·cosh(a·τ), ρ·sinh(a·τ))` (obserwator o stałym przyspieszeniu)
   nie ma żadnego niezerowego okresu.
   Literatura: W. G. Unruh, *Notes on black-hole evaporation*, Phys. Rev. D 14 (1976) 870–892;
   G. W. Gibbons, S. W. Hawking, *Action integrals and partition functions in quantum gravity*,
   Phys. Rev. D 15 (1977) 2752–2756 (okresowość czasu urojonego ↔ temperatura); także
   S. A. Fulling (1973), P. C. W. Davies (1975), J. J. Bisognano, E. H. Wichmann (1975–76) ✅.

**Czego tu NIE dowodzimy** (poza Leanem): (a) że okres czasu urojonego jest odwrotnością
temperatury — to fizyka stanów termicznych (warunek KMS, całka po drogach, Gibbons–Hawking);
tu `T = 1/L` jest definicją; (b) że okres 2π/a jest *wymuszony* gładkością metryki euklidesowej
`dρ² + ρ²a²dτ²` w ρ = 0 (brak stożkowej osobliwości) — to argument geometrii różniczkowej;
dowodzimy tylko, że współrzędne biegunowe z kątem a·τ mają okres 2π/a i że to najmniejszy okres;
(c) przelicznik wymiaru `T = ħa/(2π·c·k_B)` (zasada 4: wymiar na końcu).

Zasada 11: bez `Float`; arytmetyka dokładna (ℝ, ℂ z dowodami). Bez `sorry`, `admit`, własnych
`axiom`, `native_decide`. Przy twierdzeniach `#print axioms` (na końcu pliku).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace LekcjaModulo.Stozek

open Real Filter Topology Matrix

/-! ## 1. Składanie pochyleń -/

section Skladanie

/-- **Składanie szybkości** (relatywistyczne składanie prędkości): szybkości się dodają,
prędkości `tanh` składają się wzorem `(u + v)/(1 + u·v)`. -/
theorem tanh_dodaj (x y : ℝ) :
    tanh (x + y) = (tanh x + tanh y) / (1 + tanh x * tanh y) := by
  have hx := cosh_pos x
  have hy := cosh_pos y
  have hxy : cosh x * cosh y + sinh x * sinh y ≠ 0 := by
    rw [← cosh_add]; exact (cosh_pos _).ne'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  rw [div_add_div _ _ hx.ne' hy.ne', div_mul_div_comm, one_add_div (by positivity),
    div_div_div_cancel_right₀ (by positivity)]

/-- **Wersja prędkości:** dwie prędkości mniejsze od światła składają się w prędkość mniejszą
od światła. -/
theorem sklad_predkosci {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    |(u + v) / (1 + u * v)| < 1 := by
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  obtain ⟨hv1, hv2⟩ := abs_lt.mp hv
  have hp : 0 < (1 + u) * (1 + v) := mul_pos (by linarith) (by linarith)
  have hm : 0 < (1 - u) * (1 - v) := mul_pos (by linarith) (by linarith)
  have hd : 0 < 1 + u * v := by nlinarith
  rw [abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
  constructor <;> nlinarith

/-- Składanie prędkości wzdłuż łańcucha ram: `sklad [u₁, …, uₙ] = u₁ ⊕ (u₂ ⊕ (… ⊕ uₙ))`,
gdzie `u ⊕ w = (u + w)/(1 + u·w)`; rama zerowa (pusty łańcuch) ma prędkość 0. -/
noncomputable def sklad : List ℝ → ℝ
  | [] => 0
  | u :: l => (u + sklad l) / (1 + u * sklad l)

/-- Łańcuch ram o szybkościach `η₁, …, ηₙ`: złożona prędkość to `tanh (η₁ + … + ηₙ)`. -/
theorem sklad_tanh (l : List ℝ) : sklad (l.map tanh) = tanh l.sum := by
  induction l with
  | nil => simp [sklad]
  | cons x l ih => simp only [List.map_cons, sklad, ih, List.sum_cons, tanh_dodaj]

/-- **Żaden łańcuch ram prędkości mniejszych od światła nie przekracza światła.** -/
theorem sklad_lt_one (l : List ℝ) (h : ∀ u ∈ l, |u| < 1) : |sklad l| < 1 := by
  induction l with
  | nil => simp [sklad]
  | cons x l ih =>
    simp only [sklad]
    exact sklad_predkosci (h x (by simp)) (ih fun u hu => h u (by simp [hu]))

/-- **Łańcuch szybkości:** dla dowolnej skończonej listy szybkości `|tanh (Σ η)| < 1`. -/
theorem lancuch_ram (l : List ℝ) : |tanh l.sum| < 1 := abs_tanh_lt_one _

/-- To samo zdanie, czytane przez składanie prędkości ram. -/
theorem lancuch_ram_predkosci (l : List ℝ) : |sklad (l.map tanh)| < 1 := by
  rw [sklad_tanh]; exact abs_tanh_lt_one _

lemma jeden_minus_tanh (x : ℝ) : 1 - tanh x = 2 / (exp (2 * x) + 1) := by
  have h1 := exp_pos x
  have h2 : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
  rw [tanh_eq, exp_neg, h2]
  field_simp
  ring

/-- `n` ram o tej samej szybkości `η`: prędkość `tanh (n·η)` jest zawsze mniejsza od 1. -/
theorem nozyczki_lt_one (η : ℝ) (n : ℕ) : tanh (n * η) < 1 := tanh_lt_one _

/-- … i rośnie z każdą kolejną ramą (przy η > 0): nożyczki zamykają się bez końca. -/
theorem nozyczki_rosna {η : ℝ} (hη : 0 < η) (n : ℕ) :
    tanh (n * η) < tanh ((n + 1 : ℕ) * η) := by
  have hs : 0 < tanh η := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr hη) (cosh_pos η)
  have hs1 := tanh_lt_one η
  obtain ⟨ht1, ht2⟩ := abs_lt.mp (abs_tanh_lt_one ((n : ℝ) * η))
  push_cast
  rw [add_mul, one_mul, tanh_dodaj]
  set t := tanh ((n : ℝ) * η)
  set s := tanh η
  have hd : 0 < 1 + t * s := by nlinarith
  rw [lt_div_iff₀ hd]
  nlinarith [mul_pos hs (mul_pos (by linarith : (0 : ℝ) < 1 - t) (by linarith : (0 : ℝ) < 1 + t))]

/-- **Granica:** `tanh (n·η) → 1` przy `n → ∞` (η > 0). -/
theorem nozyczki_granica {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => tanh (n * η)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * η)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hη).const_mul_atTop two_pos
  have h2 : Tendsto (fun n : ℕ => exp (2 * ((n : ℝ) * η)) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_exp_atTop.comp h1)
  have h3 : Tendsto (fun n : ℕ => 2 / (exp (2 * ((n : ℝ) * η)) + 1)) atTop (𝓝 0) := by
    have := h2.inv_tendsto_atTop.const_mul 2
    simpa [div_eq_mul_inv] using this
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  rw [sub_zero] at h4
  refine h4.congr (fun n => ?_)
  rw [← jeden_minus_tanh]; ring

end Skladanie

/-! ## 2. Pochylenie jako macierz; czas urojony zamienia je w obrót -/

section Macierze

/-- Macierz pochylenia ramy (boost) o szybkości `η`. -/
noncomputable def B (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cosh η, sinh η; sinh η, cosh η]

/-- Macierz obrotu o kąt `θ`. -/
noncomputable def R (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

/-- Forma Minkowskiego `t² − x²` jako macierz `J = diag(1, −1)`. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Forma Minkowskiego `t² − x²` wektora `v = (t, x)`. -/
def formaM (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 - v 1 ^ 2

/-- Forma euklidesowa `t_E² + x²`. -/
def formaE (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- **Pochylenia się składają:** `B a · B b = B (a + b)`. -/
theorem B_mul (a b : ℝ) : B a * B b = B (a + b) := by
  simp only [B, mul_fin_two, cosh_add, sinh_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem B_transpose (η : ℝ) : (B η)ᵀ = B η := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem B_zero : B 0 = 1 := by
  simp only [B, cosh_zero, sinh_zero]; exact (one_fin_two).symm

/-- **Pochylenie zachowuje formę** `t² − x²` (zapis macierzowy `Bᵀ J B = J`). -/
theorem B_zachowuje_J (η : ℝ) : (B η)ᵀ * J * B η = J := by
  have h := cosh_sq_sub_sinh_sq η
  rw [B_transpose]
  simp only [B, J, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | linear_combination h | linear_combination -h | ring

/-- **Pochylenie zachowuje formę** `t² − x²` (zapis wektorowy). -/
theorem B_zachowuje (η : ℝ) (v : Fin 2 → ℝ) : formaM (B η *ᵥ v) = formaM v := by
  have h := cosh_sq_sub_sinh_sq η
  simp only [formaM, B, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination (v 0 ^ 2 - v 1 ^ 2) * h

/-- **Pochylenie nigdy nie wraca:** `B` jest różnowartościowe w η. -/
theorem B_injective : Function.Injective B := by
  intro a b h
  have := congrFun (congrFun h 0) 1
  simp only [B, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at this
  exact sinh_injective this

/-- W szczególności `B η = 1` tylko przy `η = 0`, a `B` nie ma żadnego niezerowego okresu. -/
theorem B_eq_one_iff (η : ℝ) : B η = 1 ↔ η = 0 := by
  rw [← B_zero]; exact B_injective.eq_iff

theorem B_nieokresowe {T : ℝ} (hT : T ≠ 0) : ¬ Function.Periodic B T := by
  intro h
  have := h 0
  rw [zero_add] at this
  exact hT (B_injective this)

/-- **Obroty się składają:** `R a · R b = R (a + b)`. -/
theorem R_mul (a b : ℝ) : R a * R b = R (a + b) := by
  simp only [R, mul_fin_two, cos_add, sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Obrót odwrotny to obrót o kąt przeciwny: `(R θ)ᵀ = R (−θ)`. -/
theorem R_transpose (θ : ℝ) : (R θ)ᵀ = R (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R]

theorem R_zero : R 0 = 1 := by
  simp only [R, cos_zero, sin_zero, neg_zero]; exact (one_fin_two).symm

/-- **Obrót zachowuje formę euklidesową** (zapis macierzowy `Rᵀ R = 1`). -/
theorem R_ortogonalna (θ : ℝ) : (R θ)ᵀ * R θ = 1 := by
  have h := sin_sq_add_cos_sq θ
  rw [R_transpose, one_fin_two]
  simp only [R, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | linear_combination h | linear_combination -h | ring

/-- **Obrót zachowuje formę** `t_E² + x²`. -/
theorem R_zachowuje (θ : ℝ) (v : Fin 2 → ℝ) : formaE (R θ *ᵥ v) = formaE v := by
  have h := sin_sq_add_cos_sq θ
  simp only [formaE, R, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

/-- **Domknięcie po pełnym obrocie:** `R (θ + 2π) = R θ`. -/
theorem R_okres : Function.Periodic R (2 * π) := by
  intro θ; simp only [R, cos_add_two_pi, sin_add_two_pi]

/-- `R θ = 1` dokładnie przy całkowitej liczbie pełnych obrotów. -/
theorem R_eq_one_iff (θ : ℝ) : R θ = 1 ↔ ∃ k : ℤ, θ = k * (2 * π) := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp only [R, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
      one_apply_eq] at this
    obtain ⟨k, hk⟩ := (cos_eq_one_iff θ).mp this
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    rw [R_okres.int_mul_eq, R_zero]

/-- Potęga obrotu: `R θ ^ n = R (n·θ)`. -/
theorem R_pow (θ : ℝ) (n : ℕ) : R θ ^ n = R (n * θ) := by
  induction n with
  | zero => simp [R_zero]
  | succ n ih => rw [pow_succ, ih, R_mul]; push_cast; ring_nf

/-! ### Czas urojony: η = i·θ zamienia pochylenie w obrót (na ℂ) -/

/-- Pochylenie o zespolonej szybkości `z`. -/
noncomputable def Bc (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cosh z, Complex.sinh z; Complex.sinh z, Complex.cosh z]

/-- Na osi rzeczywistej `Bc` to zwykłe pochylenie. -/
theorem Bc_rzeczywiste (η : ℝ) : Bc η = (B η).map (↑) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bc, B, Complex.ofReal_cosh, Complex.ofReal_sinh]

/-- Składanie pochyleń zostaje na ℂ: `Bc z · Bc w = Bc (z + w)`. -/
theorem Bc_mul (z w : ℂ) : Bc z * Bc w = Bc (z + w) := by
  simp only [Bc, mul_fin_two, Complex.cosh_add, Complex.sinh_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Zamiana zmiennej czasu `t = −i·t_E` (czas urojony): `(t, x) = D·(t_E, x)`. -/
noncomputable def D : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, 1]

/-- **Czas urojony zamienia pochylenie w obrót:** `Bc (i·θ) · D = D · R θ`, tzn. w zmiennych
`(t_E, x)` pochylenie o szybkości `i·θ` działa jak obrót o kąt θ. -/
theorem wick (θ : ℝ) : Bc (θ * Complex.I) * D = D * (R θ).map (↑) := by
  have hR : (R θ).map (fun x : ℝ => (x : ℂ)) =
      !![Complex.cos θ, -Complex.sin θ; Complex.sin θ, Complex.cos θ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hR]
  simp only [Bc, D, Complex.cosh_mul_I, Complex.sinh_mul_I, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · ring
  · linear_combination -Complex.sin θ * Complex.I_sq

/-- Forma `t² − x²` na ℂ. -/
def formaMc (w : Fin 2 → ℂ) : ℂ := w 0 ^ 2 - w 1 ^ 2

/-- **Forma po zamianie czasu:** `t² − x²` przy `t = −i·t_E` to `−(t_E² + x²)`;
stożek Minkowskiego staje się (z minusem) okręgiem. -/
theorem forma_wick (v : Fin 2 → ℝ) :
    formaMc (D *ᵥ (fun i => (v i : ℂ))) = -((formaE v : ℝ) : ℂ) := by
  simp only [formaMc, formaE, D, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-! ### Zasada 11: obrót mierzony w ułamkach obrotu -/

/-- Obrót o ułamek `r` pełnego obrotu: `Robr r = R (2π·r)`. -/
noncomputable def Robr (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := R (2 * π * r)

/-- Pełny obrót to jedność ułamka: `Robr (r + 1) = Robr r`. -/
theorem Robr_okres : Function.Periodic Robr 1 := by
  intro r; simp only [Robr, mul_add, mul_one, R_okres (2 * π * r)]

/-- Obrót jako funkcja na okręgu ułamków obrotu `AddCircle 1 = ℝ/ℤ` (modulo). -/
noncomputable def Rkolo : AddCircle (1 : ℝ) → Matrix (Fin 2) (Fin 2) ℝ := Robr_okres.lift

theorem Rkolo_coe (r : ℝ) : Rkolo r = Robr r := Robr_okres.lift_coe r

theorem Robr_add (r s : ℝ) : Robr (r + s) = Robr r * Robr s := by
  simp only [Robr, R_mul, mul_add]

/-- Składanie obrotów to dodawanie ułamków modulo 1. -/
theorem Rkolo_add (x y : AddCircle (1 : ℝ)) : Rkolo (x + y) = Rkolo x * Rkolo y := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    induction y using QuotientAddGroup.induction_on with
    | H s =>
      rw [← QuotientAddGroup.mk_add]
      exact (Rkolo_coe (r + s)).trans (Robr_add r s)

/-- `Robr r = 1` dokładnie wtedy, gdy `r` jest całkowitą liczbą obrotów. -/
theorem Robr_eq_one_iff (r : ℝ) : Robr r = 1 ↔ ∃ k : ℤ, r = k := by
  rw [Robr, R_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hπ : (2 * π) ≠ 0 := by positivity
    have : (2 * π) * r = (2 * π) * k := by rw [hk]; ring
    exact mul_left_cancel₀ hπ this
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

/-- Na okręgu ułamków: obrót jest jednością dokładnie w zerze (wierne działanie okręgu). -/
theorem Rkolo_eq_one_iff (x : AddCircle (1 : ℝ)) : Rkolo x = 1 ↔ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [Rkolo_coe, Robr_eq_one_iff, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩

/-- **Ułamek wymierny p/q domyka się po q krokach.** -/
theorem Robr_wymierny (p : ℤ) (q : ℕ) (hq : q ≠ 0) : Robr (p / q) ^ q = 1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [Robr, R_pow, show (q : ℝ) * (2 * π * (p / q)) = 2 * π * p by field_simp, ← Robr,
    Robr_eq_one_iff]
  exact ⟨p, rfl⟩

/-- **Ułamek niewymierny nigdy się nie domyka.** -/
theorem Robr_niewymierny {r : ℝ} (hr : Irrational r) (n : ℕ) (hn : n ≠ 0) :
    Robr r ^ n ≠ 1 := by
  intro h
  rw [Robr, R_pow, show (n : ℝ) * (2 * π * r) = 2 * π * (n * r) by ring, ← Robr,
    Robr_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  exact (hr.natCast_mul hn).ne_int k hk

end Macierze

/-! ## 3. Okres czasu urojonego (część geometryczna efektu Unruha) -/

section Unruh

/-- Współrzędne euklidesowe `(ρ·cos(a·τ), ρ·sin(a·τ))`: czas urojony τ jako kąt a·τ. -/
noncomputable def euklid (a ρ τ : ℝ) : ℝ × ℝ := (ρ * cos (a * τ), ρ * sin (a * τ))

/-- Współrzędne Rindlera `(ρ·cosh(a·τ), ρ·sinh(a·τ))`: rzeczywista orbita obserwatora
o stałym przyspieszeniu (czas własny τ na `ρ = 1/a`). -/
noncomputable def rindler (a ρ τ : ℝ) : ℝ × ℝ := (ρ * cosh (a * τ), ρ * sinh (a * τ))

/-- Orbita euklidesowa to obrót punktu `(ρ, 0)` o kąt `a·τ`. -/
theorem euklid_obrot (a ρ τ : ℝ) :
    euklid a ρ τ = ((R (a * τ) *ᵥ ![ρ, 0]) 0, (R (a * τ) *ᵥ ![ρ, 0]) 1) := by
  simp [euklid, R, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Orbita Rindlera to pochylenie punktu `(ρ, 0)` o szybkość `a·τ`. -/
theorem rindler_pochylenie (a ρ τ : ℝ) :
    rindler a ρ τ = ((B (a * τ) *ᵥ ![ρ, 0]) 0, (B (a * τ) *ᵥ ![ρ, 0]) 1) := by
  simp [rindler, B, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- `2π/a` jest okresem w τ. -/
theorem euklid_okres (a ρ : ℝ) (ha : a ≠ 0) : Function.Periodic (euklid a ρ) (2 * π / a) := by
  intro τ
  simp only [euklid, mul_add, mul_div_cancel₀ _ ha, cos_add_two_pi, sin_add_two_pi]

/-- **Wszystkie okresy:** przy `a > 0`, `ρ > 0` liczba `T` jest okresem dokładnie wtedy, gdy
`T = k·(2π/a)` dla całkowitego k. -/
theorem euklid_okresy {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (T : ℝ) :
    Function.Periodic (euklid a ρ) T ↔ ∃ k : ℤ, T = k * (2 * π / a) := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst (h 0)
    simp only [euklid, zero_add, mul_zero, cos_zero, mul_one] at h0
    have hc : cos (a * T) = 1 := by
      have := mul_left_cancel₀ hρ.ne' (h0.trans (mul_one ρ).symm)
      exact this
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp hc
    refine ⟨k, ?_⟩
    field_simp
    linarith
  · rintro ⟨k, rfl⟩
    exact (euklid_okres a ρ ha.ne').int_mul k

/-- **Najmniejszy dodatni okres** to `L = 2π/a`: obwód okręgu czasu urojonego. -/
theorem euklid_najmniejszy {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (euklid a ρ) T} (2 * π / a) := by
  refine ⟨⟨by positivity, euklid_okres a ρ ha.ne'⟩, ?_⟩
  rintro T ⟨hT, hper⟩
  obtain ⟨k, rfl⟩ := (euklid_okresy ha hρ T).mp hper
  have hL : 0 < 2 * π / a := by positivity
  have hk : (0 : ℝ) < k := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by exact_mod_cast hk)
  nlinarith

/-- **Temperatura jako odwrotność obwodu:** `T = 1/L = a/(2π)`. -/
theorem temperatura (a : ℝ) : 1 / (2 * π / a) = a / (2 * π) := one_div_div _ _

/-- Faza euklidesowa w ułamkach obrotu: `φ(τ) = a·τ/(2π)`; orbita to obrót o ułamek `φ(τ)`. -/
theorem euklid_ulamek (a ρ τ : ℝ) :
    euklid a ρ τ = (ρ * cos (2 * π * (a * τ / (2 * π))), ρ * sin (2 * π * (a * τ / (2 * π)))) := by
  have : 2 * π * (a * τ / (2 * π)) = a * τ := by field_simp
  rw [this]; rfl

/-- **Tempo fazy w obrotach:** na jednostkę czasu urojonego faza przesuwa się o `a/(2π)`
obrotu, czyli o `1/L` — to liczba, którą czytamy jako temperaturę. -/
theorem tempo_fazy (a τ : ℝ) : a * (τ + 1) / (2 * π) - a * τ / (2 * π) = a / (2 * π) := by
  ring

/-- **Rzeczywista orbita nigdy nie wraca:** przy `a ≠ 0`, `ρ ≠ 0` orbita Rindlera nie ma
niezerowego okresu (pochylenie jest różnowartościowe). -/
theorem rindler_nieokresowy {a ρ T : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hT : T ≠ 0) :
    ¬ Function.Periodic (rindler a ρ) T := by
  intro h
  have h0 := congrArg Prod.snd (h 0)
  simp only [rindler, zero_add, mul_zero, sinh_zero] at h0
  have hs : sinh (a * T) = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hρ
    · exact h1
  have : a * T = 0 := sinh_injective (hs.trans sinh_zero.symm)
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ha h1
  · exact hT h1

end Unruh

end LekcjaModulo.Stozek

#print axioms LekcjaModulo.Stozek.tanh_dodaj
#print axioms LekcjaModulo.Stozek.sklad_predkosci
#print axioms LekcjaModulo.Stozek.sklad_tanh
#print axioms LekcjaModulo.Stozek.sklad_lt_one
#print axioms LekcjaModulo.Stozek.lancuch_ram
#print axioms LekcjaModulo.Stozek.lancuch_ram_predkosci
#print axioms LekcjaModulo.Stozek.jeden_minus_tanh
#print axioms LekcjaModulo.Stozek.nozyczki_lt_one
#print axioms LekcjaModulo.Stozek.nozyczki_rosna
#print axioms LekcjaModulo.Stozek.nozyczki_granica
#print axioms LekcjaModulo.Stozek.B_mul
#print axioms LekcjaModulo.Stozek.B_zero
#print axioms LekcjaModulo.Stozek.B_transpose
#print axioms LekcjaModulo.Stozek.B_zachowuje_J
#print axioms LekcjaModulo.Stozek.B_zachowuje
#print axioms LekcjaModulo.Stozek.B_injective
#print axioms LekcjaModulo.Stozek.B_eq_one_iff
#print axioms LekcjaModulo.Stozek.B_nieokresowe
#print axioms LekcjaModulo.Stozek.R_mul
#print axioms LekcjaModulo.Stozek.R_zero
#print axioms LekcjaModulo.Stozek.R_transpose
#print axioms LekcjaModulo.Stozek.R_ortogonalna
#print axioms LekcjaModulo.Stozek.R_zachowuje
#print axioms LekcjaModulo.Stozek.R_okres
#print axioms LekcjaModulo.Stozek.R_eq_one_iff
#print axioms LekcjaModulo.Stozek.R_pow
#print axioms LekcjaModulo.Stozek.Bc_rzeczywiste
#print axioms LekcjaModulo.Stozek.Bc_mul
#print axioms LekcjaModulo.Stozek.wick
#print axioms LekcjaModulo.Stozek.forma_wick
#print axioms LekcjaModulo.Stozek.Robr_okres
#print axioms LekcjaModulo.Stozek.Rkolo_coe
#print axioms LekcjaModulo.Stozek.Robr_add
#print axioms LekcjaModulo.Stozek.Rkolo_add
#print axioms LekcjaModulo.Stozek.Robr_eq_one_iff
#print axioms LekcjaModulo.Stozek.Rkolo_eq_one_iff
#print axioms LekcjaModulo.Stozek.Robr_wymierny
#print axioms LekcjaModulo.Stozek.Robr_niewymierny
#print axioms LekcjaModulo.Stozek.euklid_obrot
#print axioms LekcjaModulo.Stozek.rindler_pochylenie
#print axioms LekcjaModulo.Stozek.euklid_okres
#print axioms LekcjaModulo.Stozek.euklid_okresy
#print axioms LekcjaModulo.Stozek.euklid_najmniejszy
#print axioms LekcjaModulo.Stozek.temperatura
#print axioms LekcjaModulo.Stozek.euklid_ulamek
#print axioms LekcjaModulo.Stozek.tempo_fazy
#print axioms LekcjaModulo.Stozek.rindler_nieokresowy
