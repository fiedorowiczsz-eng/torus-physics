/-
# Pętla Lean — partia 4, runda 1 (+ runda 2: sekcje CzescF_IV, CzescF)

Sprawdzacz Lean dla pozycji z `lean-przejscia/petla-pozycje.json` (partia 4: IV-14.20, IV-14.23,
IV-14.25, IV-14.39, IV-R.2, IV-R.3, IV-R.11, V-15.4, V-15.5, V-15.13, V-15.16, V-15.21, V-16.13,
V-17.5, V-17.8). Nazwy twierdzeń: ID pozycji z podkreślnikami + `_petla`.
Zasada 11: bez `Float`; arytmetyka dokładna (ℚ w modelu `M_κ`), kąty jako ułamki obrotu
(π = pół obrotu), liczby niewymierne tylko jako dokładne wyrażenia.
Bez `sorry`, `admit`, `axiom`, `native_decide`; na końcu `#print axioms`.

Pozycje bez twierdzenia (liczby z symulacji bez modelu w książce): IV-R.11 (lista 📊),
V-15.16, V-17.5 — patrz raport sprawdzacza.
-/
import LekcjaModulo.Czesc4
import LekcjaModulo.Czesc5
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace LekcjaModulo.Petla.P4

section CzescA
open Real

/-! ## IV-14.20 / IV-14.25: model wagi historii `M_κ` (dodatek B), arytmetyka dokładna w ℚ -/

/-- odczyt lampki: ukryta faza `λ = (2k+1)/32` obrotu… tu w jednostkach 1/32 obrotu:
`λ = (2k+1)/32`, ustawienie `a = a16/16 = 2·a16/32`; plus, gdy |λ − a| < ¼ obrotu (mod obrót). -/
def odczyt (k : Fin 16) (a16 : ℕ) : ℤ :=
  if (2 * k.val + 1 + 32 - 2 * a16) % 32 < 8 ∨ 24 < (2 * k.val + 1 + 32 - 2 * a16) % 32
  then 1 else -1

/-- lampka Ani: `a₀ = 0`, `a₁ = ¼` obrotu (= 4/16). -/
def lA (x : Bool) (k : Fin 16) : ℤ := odczyt k (if x then 4 else 0)
/-- lampka Bartka: `b₀ = ⅛` (= 2/16), `b₁ = ⅞` (= 14/16) obrotu. -/
def lB (y : Bool) (k : Fin 16) : ℤ := odczyt k (if y then 14 else 2)
/-- znak pary przycisków w `S`: −1 dla (1,1). -/
def sg (x y : Bool) : ℤ := if x && y then -1 else 1

/-- waga historii `p(λ)·(1 + κ·s·A·B)`. -/
def wg (p : Fin 16 → ℚ) (κ : ℚ) (x y : Bool) (k : Fin 16) : ℚ :=
  p k * (1 + κ * (sg x y : ℚ) * (lA x k : ℚ) * (lB y k : ℚ))

def Ekor (p : Fin 16 → ℚ) (κ : ℚ) (x y : Bool) : ℚ :=
  (∑ k, wg p κ x y k * (lA x k : ℚ) * (lB y k : ℚ)) / ∑ k, wg p κ x y k

def Sbell (p : Fin 16 → ℚ) (κ : ℚ) : ℚ := ∑ x : Bool, ∑ y : Bool, (sg x y : ℚ) * Ekor p κ x y

/-- P(lampka Ani = +1 | x, y). -/
def PA (p : Fin 16 → ℚ) (κ : ℚ) (x y : Bool) : ℚ :=
  (∑ k ∈ Finset.univ.filter (fun k => lA x k = 1), wg p κ x y k) / ∑ k, wg p κ x y k
/-- P(lampka Bartka = +1 | x, y). -/
def PB (p : Fin 16 → ℚ) (κ : ℚ) (x y : Bool) : ℚ :=
  (∑ k ∈ Finset.univ.filter (fun k => lB y k = 1), wg p κ x y k) / ∑ k, wg p κ x y k

def unif : Fin 16 → ℚ := fun _ => 1 / 16
/-- źródło krzywe: 3/32 na pierwszej połowie okręgu, 1/32 na drugiej. -/
def krzywe : Fin 16 → ℚ := fun k => if k.val < 8 then 3 / 32 else 1 / 32

lemma lA_pm (x : Bool) (k : Fin 16) : lA x k = 1 ∨ lA x k = -1 := by
  revert x k; decide
lemma lB_pm (y : Bool) (k : Fin 16) : lB y k = 1 ∨ lB y k = -1 := by
  revert y k; decide
lemma sumAB (x y : Bool) : ∑ k, lA x k * lB y k = 8 * sg x y := by
  revert x y; decide
lemma lA_add8 (x : Bool) (k : Fin 16) : lA x (k + 8) = - lA x k := by
  revert x k; decide
lemma lB_add8 (y : Bool) (k : Fin 16) : lB y (k + 8) = - lB y k := by
  revert y k; decide
lemma istnieje_zgodna (x y : Bool) : ∃ k, sg x y * lA x k * lB y k = 1 := by
  revert x y; decide

lemma sq_AB (x y : Bool) (k : Fin 16) : ((lA x k : ℚ) * (lB y k : ℚ)) ^ 2 = 1 := by
  rcases lA_pm x k with h | h <;> rcases lB_pm y k with h' | h' <;> simp [h, h']

lemma suma_wg (p : Fin 16 → ℚ) (κ : ℚ) (x y : Bool) :
    ∑ k, wg p κ x y k = ∑ k, p k + κ * sg x y * ∑ k, p k * ((lA x k : ℚ) * (lB y k : ℚ)) := by
  simp only [wg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

lemma suma_wgAB (p : Fin 16 → ℚ) (κ : ℚ) (x y : Bool) :
    ∑ k, wg p κ x y k * (lA x k : ℚ) * (lB y k : ℚ) =
      ∑ k, p k * ((lA x k : ℚ) * (lB y k : ℚ)) + κ * sg x y * ∑ k, p k := by
  simp only [wg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  linear_combination (κ * sg x y * p k) * sq_AB x y k

lemma unif_AB (x y : Bool) : ∑ k, unif k * ((lA x k : ℚ) * (lB y k : ℚ)) = sg x y / 2 := by
  have h : ∑ k, ((lA x k : ℚ) * (lB y k : ℚ)) = 8 * sg x y := by exact_mod_cast sumAB x y
  simp only [unif, ← Finset.mul_sum, h]; ring

lemma unif_sum : ∑ k, unif k = 1 := by simp [unif]

lemma sg_sq (x y : Bool) : ((sg x y : ℚ)) ^ 2 = 1 := by cases x <;> cases y <;> simp [sg]

lemma Ekor_unif (κ : ℚ) (hκ : 0 ≤ κ) (x y : Bool) :
    Ekor unif κ x y = sg x y * (1 + 2 * κ) / (2 + κ) := by
  rw [Ekor, suma_wg, suma_wgAB, unif_AB, unif_sum]
  have h2 := sg_sq x y
  have hd : (2 + κ) ≠ 0 := by positivity
  have hd' : (1 + κ * sg x y * (sg x y / 2)) = (2 + κ) / 2 := by linear_combination (κ / 2) * h2
  rw [hd']
  field_simp

/-- **IV-14.20 (1)**: przy jednostajnym źródle `S = 4(1 + 2κ)/(2 + κ)` dokładnie. -/
theorem S_unif (κ : ℚ) (hκ : 0 ≤ κ) : Sbell unif κ = 4 * (1 + 2 * κ) / (2 + κ) := by
  simp only [Sbell, Fintype.sum_bool, Ekor_unif κ hκ]
  simp only [sg, Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and]
  norm_num
  have hd : (2 + κ) ≠ 0 := by positivity
  field_simp
  ring

/-- symetria źródła `p(λ + ½) = p(λ)`: lampka Ani świeci plus dokładnie w połowie wagi. -/
lemma polowa_A (p : Fin 16 → ℚ) (hs : ∀ k, p (k + 8) = p k) (κ : ℚ) (x y : Bool) :
    2 * ∑ k ∈ Finset.univ.filter (fun k => lA x k = 1), wg p κ x y k = ∑ k, wg p κ x y k := by
  have hw : ∀ k, wg p κ x y (k + 8) = wg p κ x y k := by
    intro k; simp only [wg, hs, lA_add8, lB_add8]; push_cast; ring
  rw [Finset.sum_filter]
  have e : ∑ k, (if lA x k = 1 then wg p κ x y k else 0) =
      ∑ k, (if lA x k = -1 then wg p κ x y k else 0) := by
    rw [← Equiv.sum_comp (Equiv.addRight (8 : Fin 16))]
    apply Finset.sum_congr rfl; intro k _
    simp only [Equiv.coe_addRight, lA_add8, hw]
    rcases lA_pm x k with h | h <;> simp [h]
  rw [two_mul]; nth_rewrite 2 [e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rcases lA_pm x k with h | h <;> simp [h]

lemma polowa_B (p : Fin 16 → ℚ) (hs : ∀ k, p (k + 8) = p k) (κ : ℚ) (x y : Bool) :
    2 * ∑ k ∈ Finset.univ.filter (fun k => lB y k = 1), wg p κ x y k = ∑ k, wg p κ x y k := by
  have hw : ∀ k, wg p κ x y (k + 8) = wg p κ x y k := by
    intro k; simp only [wg, hs, lA_add8, lB_add8]; push_cast; ring
  rw [Finset.sum_filter]
  have e : ∑ k, (if lB y k = 1 then wg p κ x y k else 0) =
      ∑ k, (if lB y k = -1 then wg p κ x y k else 0) := by
    rw [← Equiv.sum_comp (Equiv.addRight (8 : Fin 16))]
    apply Finset.sum_congr rfl; intro k _
    simp only [Equiv.coe_addRight, lB_add8, hw]
    rcases lB_pm y k with h | h <;> simp [h]
  rw [two_mul]; nth_rewrite 2 [e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rcases lB_pm y k with h | h <;> simp [h]

lemma suma_wg_pos (p : Fin 16 → ℚ) (hp : ∀ k, 0 < p k) (κ : ℚ) (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (x y : Bool) : 0 < ∑ k, wg p κ x y k := by
  have hnn : ∀ k, 0 ≤ wg p κ x y k := by
    intro k
    have : -1 ≤ (sg x y : ℚ) * (lA x k : ℚ) * (lB y k : ℚ) := by
      have hs : sg x y = 1 ∨ sg x y = -1 := by cases x <;> cases y <;> simp [sg]
      rcases hs with h | h <;> rcases lA_pm x k with h' | h' <;> rcases lB_pm y k with h'' | h'' <;>
        simp [h, h', h'']
    have : 0 ≤ 1 + κ * (sg x y : ℚ) * (lA x k : ℚ) * (lB y k : ℚ) := by nlinarith
    exact mul_nonneg (hp k).le this
  obtain ⟨k0, hk0⟩ := istnieje_zgodna x y
  apply Finset.sum_pos' (fun k _ => hnn k) ⟨k0, Finset.mem_univ _, ?_⟩
  have : ((sg x y : ℚ) * (lA x k0 : ℚ) * (lB y k0 : ℚ)) = 1 := by exact_mod_cast hk0
  simp only [wg]
  have : 1 + κ * (sg x y : ℚ) * (lA x k0 : ℚ) * (lB y k0 : ℚ) = 1 + κ := by
    linear_combination κ * this
  rw [this]; exact mul_pos (hp k0) (by linarith)

lemma chsh16 (k : Fin 16) :
    |lA false k * lB false k + lA false k * lB true k + lA true k * lB false k -
      lA true k * lB true k| ≤ 2 := by
  revert k; decide

/-- przy `κ = 0` (waga niezależna od ustawień) `|S| ≤ 2` dla każdego źródła `p ≥ 0` (Bell). -/
lemma bell_kappa0 (p : Fin 16 → ℚ) (hp : ∀ k, 0 ≤ p k) : |Sbell p 0| ≤ 2 := by
  have hw0 : ∀ x y k, wg p 0 x y k = p k := by intro x y k; simp [wg]
  set c : Fin 16 → ℚ := fun k => ((lA false k * lB false k + lA false k * lB true k +
      lA true k * lB false k - lA true k * lB true k : ℤ) : ℚ) with hc
  have key : Sbell p 0 = (∑ k, p k * c k) / ∑ k, p k := by
    simp only [Sbell, Ekor, hw0, Fintype.sum_bool, sg, hc]
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      if_true, Bool.false_eq_true, if_false]
    push_cast
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_assoc]
    ring
  rw [key]
  have hD : 0 ≤ ∑ k, p k := Finset.sum_nonneg fun k _ => hp k
  rcases hD.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ k, p k * c k| ≤ ∑ k, |p k * c k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, p k * 2 := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (hp k)]
          apply mul_le_mul_of_nonneg_left _ (hp k)
          have := chsh16 k
          simp only [hc]; exact_mod_cast this
      _ = 2 * ∑ k, p k := by rw [← Finset.sum_mul]; ring

/-- waga przy źródle krzywym i κ = ½, pomnożona przez 64, jest całkowita. -/
def wz (x y : Bool) (k : Fin 16) : ℤ := (if k.val < 8 then 3 else 1) * (2 + sg x y * lA x k * lB y k)

lemma wg_krzywe (x y : Bool) (k : Fin 16) : wg krzywe (1 / 2) x y k = (wz x y k : ℚ) / 64 := by
  unfold wg krzywe wz; split_ifs <;> push_cast <;> ring

lemma PA_krzywe (x y : Bool) : PA krzywe (1 / 2) x y =
    ((∑ k ∈ Finset.univ.filter (fun k => lA x k = 1), wz x y k : ℤ) : ℚ) / ((∑ k, wz x y k : ℤ) : ℚ) := by
  simp only [PA, wg_krzywe, ← Finset.sum_div]; push_cast
  rw [div_div_div_cancel_right₀ (by norm_num : (64 : ℚ) ≠ 0)]

/-- źródło krzywe, κ = ½: P(lampka Ani = +1) zależy od przycisku Bartka: 11/20 wobec 9/20. -/
lemma krzywe_sygnal : PA krzywe (1 / 2) false false = 11 / 20 ∧ PA krzywe (1 / 2) false true = 9 / 20 := by
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => lA false k = 1), wz false false k) = 44 := by decide
  have h2 : (∑ k, wz false false k) = 80 := by decide
  have h3 : (∑ k ∈ Finset.univ.filter (fun k => lA false k = 1), wz false true k) = 36 := by decide
  have h4 : (∑ k, wz false true k) = 80 := by decide
  rw [PA_krzywe, PA_krzywe, h1, h2, h3, h4]; norm_num

/-- **IV-14.20** (rozdz. 14 + dodatek B) w modelu `M_κ`. -/
theorem IV_14_20_petla :
    (∀ κ : ℚ, 0 ≤ κ → κ ≤ 1 → Sbell unif κ = 4 * (1 + 2 * κ) / (2 + κ)) ∧
    (Sbell unif 0 = 2 ∧ Sbell unif 1 = 4 ∧ StrictMonoOn (Sbell unif) (Set.Icc 0 1)) ∧
    (∀ p : Fin 16 → ℚ, (∀ k, 0 < p k) → (∀ k, p (k + 8) = p k) →
      ∀ κ : ℚ, 0 ≤ κ → κ ≤ 1 → ∀ x y, PA p κ x y = 1 / 2 ∧ PB p κ x y = 1 / 2) ∧
    (PA krzywe (1 / 2) false false = 11 / 20 ∧ PA krzywe (1 / 2) false true = 9 / 20) ∧
    (∀ p : Fin 16 → ℚ, (∀ k, 0 ≤ p k) → |Sbell p 0| ≤ 2) := by
  refine ⟨fun κ h0 _ => S_unif κ h0, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [S_unif 0 le_rfl]; norm_num
  · rw [S_unif 1 zero_le_one]; norm_num
  · intro a ha b hb hab
    rw [S_unif a ha.1, S_unif b hb.1]
    rw [div_lt_div_iff₀ (by linarith [ha.1]) (by linarith [hb.1])]
    nlinarith
  · intro p hp hs κ h0 h1 x y
    have hpos := suma_wg_pos p hp κ h0 h1 x y
    constructor
    · rw [PA, div_eq_iff hpos.ne', ← polowa_A p hs κ x y]; ring
    · rw [PB, div_eq_iff hpos.ne', ← polowa_B p hs κ x y]; ring
  · exact krzywe_sygnal
  · exact bell_kappa0

/-- **IV-14.25** w modelu `M_κ` (jedna ukryta faza na 16 położeniach, bez rytmu i częstości):
`S > 3` dokładnie wtedy, gdy waga historii zależy od ustawień dość mocno, `κ > 2/5`.
(Druga część zdania — jeden ukryty kąt znający ustawienia daje 4 — to `Czesc4.IV_14_18`.) -/
theorem IV_14_25_petla (κ : ℚ) (h0 : 0 ≤ κ) : 3 < Sbell unif κ ↔ 2 / 5 < κ := by
  rw [S_unif κ h0, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end CzescA

section CzescB
open Real

/-! ## IV-14.23: więcej niż 2 bity ukryty stan o czterech parach ustawień wiedzieć nie może -/

theorem IV_14_23_petla {Ω : Type*} [Fintype Ω] (P : Ω → Fin 4 → ℝ) (hP : ∀ ω c, 0 ≤ P ω c)
    (hc : ∀ c, ∑ ω, P ω c = 1 / 4) :
    (∑ ω, ∑ c, P ω c * Real.log (P ω c / ((∑ c', P ω c') * (1 / 4)))) / Real.log 2 ≤ 2 := by
  have hterm : ∀ ω c, P ω c * Real.log (P ω c / ((∑ c', P ω c') * (1 / 4))) ≤
      P ω c * Real.log 4 := by
    intro ω c
    rcases (hP ω c).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · apply mul_le_mul_of_nonneg_left _ (hP ω c)
      have hm : P ω c ≤ ∑ c', P ω c' :=
        Finset.single_le_sum (fun c' _ => hP ω c') (Finset.mem_univ c)
      have hmpos : 0 < ∑ c', P ω c' := lt_of_lt_of_le hpos hm
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hsum : ∑ ω, ∑ c, P ω c * Real.log 4 = Real.log 4 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc]
    simp
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [div_le_iff₀ h2]
  calc _ ≤ ∑ ω, ∑ c, P ω c * Real.log 4 :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun c _ => hterm ω c
    _ = 2 * Real.log 2 := by rw [hsum, h4]

/-! ## IV-R.2: granica szybkości (sprawdzalne wersje Mandelstama–Tamma), ħ = 1 -/

/-- amplituda powrotu `⟨ψ(0)|ψ(t)⟩ = Σ p_k e^{−i E_k t}`. -/
noncomputable def ampl {n : ℕ} (p E : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑ k, (p k : ℂ) * Complex.exp (-(E k * t : ℝ) * Complex.I)

/-- **IV-R.2 (a)**: dopóki `ΔE²·t² < 2` (czyli `t < √2/ΔE`), stan nie jest rozróżnialny
od wyjściowego (amplituda powrotu ≠ 0), dla dowolnego układu o skończenie wielu poziomach. -/
theorem IV_R_2a_petla {n : ℕ} (p E : Fin n → ℝ) (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1)
    (t : ℝ) (h : (∑ k, p k * (E k - ∑ j, p j * E j) ^ 2) * t ^ 2 < 2) : ampl p E t ≠ 0 := by
  intro hA
  set m := ∑ j, p j * E j
  have hre : (Complex.exp ((m * t : ℝ) * Complex.I) * ampl p E t).re =
      ∑ k, p k * Real.cos ((m - E k) * t) := by
    rw [ampl, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [mul_left_comm, ← Complex.exp_add]
    have : (m * t : ℝ) * Complex.I + -(E k * t : ℝ) * Complex.I = (((m - E k) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hA, mul_zero, Complex.zero_re] at hre
  have hge : ∑ k, p k * (1 - ((m - E k) * t) ^ 2 / 2) ≤ ∑ k, p k * Real.cos ((m - E k) * t) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (Real.one_sub_sq_div_two_le_cos (x := (m - E k) * t)) (hp k)
  have heq : ∑ k, p k * (1 - ((m - E k) * t) ^ 2 / 2) =
      ∑ k, p k - (∑ k, p k * (E k - m) ^ 2) * t ^ 2 / 2 := by
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [heq, h1, ← hre] at hge
  linarith

/-- **IV-R.2 (b)**: dwa poziomy `E = ∓ΔE` z wagami ½: rozrzut energii jest dokładnie `ΔE`,
amplituda powrotu to `cos(ΔE·t)`, zeruje się w `t = π/(2ΔE)` (pierwszy raz), a wtedy względna
faza poziomów `(E₁ − E₀)·t` wynosi `π`, czyli pół obrotu (znak minus). -/
theorem IV_R_2b_petla (ΔE : ℝ) (hΔ : 0 < ΔE) :
    (∑ k, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k *
        ((![-ΔE, ΔE] : Fin 2 → ℝ) k - ∑ j, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j * (![-ΔE, ΔE] : Fin 2 → ℝ) j) ^ 2
        = ΔE ^ 2) ∧
    (∀ t, ampl ![1 / 2, 1 / 2] ![-ΔE, ΔE] t = (Real.cos (ΔE * t) : ℂ)) ∧
    ampl ![1 / 2, 1 / 2] ![-ΔE, ΔE] (π / (2 * ΔE)) = 0 ∧
    (∀ t, 0 ≤ t → t < π / (2 * ΔE) → ampl ![1 / 2, 1 / 2] ![-ΔE, ΔE] t ≠ 0) ∧
    (ΔE - (-ΔE)) * (π / (2 * ΔE)) = π := by
  have hc : ∀ t, ampl ![1 / 2, 1 / 2] ![-ΔE, ΔE] t = (Real.cos (ΔE * t) : ℂ) := by
    intro t
    rw [ampl, Fin.sum_univ_two, Complex.ofReal_cos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    unfold Complex.cos
    push_cast
    ring_nf
  refine ⟨?_, hc, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]; ring
  · rw [hc]
    have : ΔE * (π / (2 * ΔE)) = π / 2 := by field_simp
    rw [this, Real.cos_pi_div_two]; simp
  · intro t ht0 ht
    rw [hc]
    have hlt : ΔE * t < π / 2 := by
      rw [lt_div_iff₀ (by positivity)] at ht; nlinarith
    have hpos : 0 < Real.cos (ΔE * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hlt⟩
    exact_mod_cast hpos.ne'
  · field_simp; ring

/-! ## IV-14.39: łańcuch niezależnych ogniw -/

/-- przesunięcie ogniwa w jednostkach 1/q obrotu: −1, 0, +1. -/
def przes : Fin 3 → ℤ := ![-1, 0, 1]
/-- waga ogniwa: 1, 2, 1. -/
def wOgn : Fin 3 → ℝ := ![1, 2, 1]

/-- korelacja końców ⟨cos(różnica faz)⟩ łańcucha `N` ogniw (pełny obrót = 2π). -/
noncomputable def Clan (q N : ℕ) : ℝ :=
  (∑ d : Fin N → Fin 3, (∏ i, wOgn (d i)) * Real.cos (2 * π * (∑ i, (przes (d i) : ℝ)) / q)) /
    ∑ d : Fin N → Fin 3, ∏ i, wOgn (d i)

lemma suma_wag (N : ℕ) : ∑ d : Fin N → Fin 3, ∏ i, wOgn (d i) = 4 ^ N := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [wOgn, Fin.sum_univ_three]; norm_num

lemma licznik (q N : ℕ) :
    ∑ d : Fin N → Fin 3, (∏ i, wOgn (d i)) * Real.cos (2 * π * (∑ i, (przes (d i) : ℝ)) / q) =
      (2 + 2 * Real.cos (2 * π / q)) ^ N := by
  have hterm : ∀ d : Fin N → Fin 3,
      (∏ i, wOgn (d i)) * Real.cos (2 * π * (∑ i, (przes (d i) : ℝ)) / q) =
      (∏ i, ((wOgn (d i) : ℂ) * Complex.exp (((2 * π * przes (d i) / q : ℝ) : ℂ) * Complex.I))).re := by
    intro d
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div]
  simp only [hterm]
  rw [← Complex.re_sum, ← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun _ δ => (wOgn δ : ℂ) * Complex.exp (((2 * π * przes δ / q : ℝ) : ℂ) * Complex.I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : ∑ δ : Fin 3, (wOgn δ : ℂ) * Complex.exp (((2 * π * przes δ / q : ℝ) : ℂ) * Complex.I) =
      ((2 + 2 * Real.cos (2 * π / q) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_three]
    simp only [wOgn, przes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast
    unfold Complex.cos
    rw [show (2 * (π : ℂ) * -1 / (q : ℂ) * Complex.I) = -(2 * (π : ℂ) / (q : ℂ)) * Complex.I by ring,
      show (2 * (π : ℂ) * 0 / (q : ℂ) * Complex.I) = 0 by ring,
      show (2 * (π : ℂ) * 1 / (q : ℂ) * Complex.I) = (2 * (π : ℂ) / (q : ℂ)) * Complex.I by ring,
      Complex.exp_zero]
    ring
  rw [h3, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **IV-14.39** (dodatek B): korelacja końców łańcucha `N` niezależnych ogniw wynosi dokładnie
`cos^{2N}(π/q)`; każde ogniwo mnoży ją przez ten sam czynnik `cos²(π/q) ∈ (0, 1)`, więc maleje
ściśle z liczbą ogniw (π/q = 1/(2q) obrotu). -/
theorem IV_14_39_petla (q : ℕ) (hq : 3 ≤ q) :
    (∀ N, Clan q N = Real.cos (π / q) ^ (2 * N)) ∧
    0 < Real.cos (π / q) ^ 2 ∧ Real.cos (π / q) ^ 2 < 1 ∧
    (∀ N, Clan q (N + 1) = Real.cos (π / q) ^ 2 * Clan q N) ∧ StrictAnti (Clan q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hx0 : 0 < π / q := div_pos Real.pi_pos hq0
  have hx1 : π / q < π / 2 := by
    rw [div_lt_div_iff₀ hq0 (by norm_num)]; nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos (π / q) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hsin : 0 < Real.sin (π / q) := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hC : ∀ N, Clan q N = Real.cos (π / q) ^ (2 * N) := by
    intro N
    rw [Clan, licznik, suma_wag]
    have : 2 + 2 * Real.cos (2 * π / q) = 4 * Real.cos (π / q) ^ 2 := by
      have : 2 * π / q = 2 * (π / q) := by ring
      rw [this, Real.cos_two_mul]; ring
    rw [this, mul_pow, pow_mul]; field_simp
  have hc1 : Real.cos (π / q) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (π / q)]
  refine ⟨hC, by positivity, hc1, ?_, ?_⟩
  · intro N; rw [hC, hC]; ring
  · have : Clan q = fun N => (Real.cos (π / q) ^ 2) ^ N := by
      funext N; rw [hC, pow_mul]
    rw [this]; exact pow_right_strictAnti₀ (by positivity) hc1

/-! ## V-17.8: pierścień z drogami 3 i 5 -/

/-- **V-17.8** pierścień 8 węzłów, A = 0, B = 3 (drogi 3 i 5): opór 15/8. -/
theorem V_17_8_petla : Czesc5.JestOporem Czesc5.E_pierscien8 0 3 (15 / 8) := by
  have := Czesc5.opor_z_certyfikatu Czesc5.E_pierscien8 8 0 3 8 [15, 10, 5, 0, 3, 6, 9, 12]
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  have e : (([15, 10, 5, 0, 3, 6, 9, 12] : List ℤ).getD 0 0 -
      ([15, 10, 5, 0, 3, 6, 9, 12] : List ℤ).getD 3 0 : ℤ) = 15 := by decide +kernel
  rw [e] at this; norm_num at this; exact this

/-- **IV-R.2** obie sprawdzalne wersje razem: (a) słabsza granica √2/ΔE dla każdego skończonego
układu, (b) dwa poziomy osiągają π/(2ΔE) dokładnie (względna faza: pół obrotu). -/
theorem IV_R_2_petla :
    (∀ {n : ℕ} (p E : Fin n → ℝ), (∀ k, 0 ≤ p k) → ∑ k, p k = 1 → ∀ t : ℝ,
      (∑ k, p k * (E k - ∑ j, p j * E j) ^ 2) * t ^ 2 < 2 → ampl p E t ≠ 0) ∧
    (∀ ΔE : ℝ, 0 < ΔE →
      ampl ![1 / 2, 1 / 2] ![-ΔE, ΔE] (π / (2 * ΔE)) = 0 ∧
      (∀ t, 0 ≤ t → t < π / (2 * ΔE) → ampl ![1 / 2, 1 / 2] ![-ΔE, ΔE] t ≠ 0)) :=
  ⟨fun p E hp h1 t h => IV_R_2a_petla p E hp h1 t h,
   fun ΔE hΔ => ⟨(IV_R_2b_petla ΔE hΔ).2.2.1, (IV_R_2b_petla ΔE hΔ).2.2.2.1⟩⟩

end CzescB

section CzescC
open Matrix SimpleGraph

/-! ## V-16.13: przełączanie orientacji i stan najtańszy -/

/-- liczba styków przeciwnych orientacji (koszt przy danych etykietach = 3·H, V_16_8). -/
def H (S : List (ℕ × ℕ)) (σ : ℕ → Bool) : ℕ := (S.filter fun e => σ e.1 != σ e.2).length

def przelacz (σ : ℕ → Bool) (v : ℕ) : ℕ → Bool := Function.update σ v (!σ v)

theorem V_16_13a_petla (S : List (ℕ × ℕ)) (hS : ∀ e ∈ S, e.1 ≠ e.2) (σ : ℕ → Bool) (v : ℕ) :
    (3 * H S (przelacz σ v) : ℤ) - 3 * H S σ =
      3 * ((S.filter fun e => decide ((e.1 = v ∨ e.2 = v) ∧ σ e.1 = σ e.2)).length -
        ((S.filter fun e => decide ((e.1 = v ∨ e.2 = v) ∧ σ e.1 ≠ σ e.2)).length : ℤ)) := by
  induction S with
  | nil => simp [H]
  | cons e S ih =>
    have he := hS e List.mem_cons_self
    have ih := ih (fun e' h' => hS e' (List.mem_cons_of_mem _ h'))
    simp only [H, ← List.countP_eq_length_filter, List.countP_cons] at ih ⊢
    push_cast
    have key : ((if (przelacz σ v e.1 != przelacz σ v e.2) = true then 1 else 0 : ℕ) : ℤ) -
        ((if (σ e.1 != σ e.2) = true then 1 else 0 : ℕ) : ℤ) =
        ((if decide ((e.1 = v ∨ e.2 = v) ∧ σ e.1 = σ e.2) = true then 1 else 0 : ℕ) : ℤ) -
        ((if decide ((e.1 = v ∨ e.2 = v) ∧ σ e.1 ≠ σ e.2) = true then 1 else 0 : ℕ) : ℤ) := by
      obtain ⟨a, b⟩ := e
      simp only at he ⊢
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := fun h => he h.symm
        simp only [przelacz, Function.update_self, Function.update_of_ne hb, true_or, true_and]
        cases σ a <;> cases σ b <;> simp
      · by_cases hb : b = v
        · subst hb
          simp only [przelacz, Function.update_self, Function.update_of_ne ha, or_true, true_and]
          cases σ a <;> cases σ b <;> simp
        · simp [przelacz, Function.update_of_ne ha, Function.update_of_ne hb, ha, hb]
    push_cast at key
    linear_combination ih + 3 * key

/-- węzły sieci styków. -/
def wezly (S : List (ℕ × ℕ)) : List ℕ := S.flatMap fun e => [e.1, e.2]

/-- dwa trójkąty stykają się. -/
def styk (S : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ S ∨ (b, a) ∈ S

theorem V_16_13b_petla (S : List (ℕ × ℕ))
    (hconn : ∀ u ∈ wezly S, ∀ v ∈ wezly S, Relation.ReflTransGen (styk S) u v) (σ : ℕ → Bool) :
    H S σ = 0 ↔ ∀ u ∈ wezly S, ∀ v ∈ wezly S, σ u = σ v := by
  have hH : H S σ = 0 ↔ ∀ e ∈ S, σ e.1 = σ e.2 := by
    simp [H, List.filter_eq_nil_iff]
  rw [hH]
  constructor
  · intro h u hu v hv
    have aux : ∀ a b, Relation.ReflTransGen (styk S) a b → σ a = σ b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hbc ih =>
        rcases hbc with hb | hb
        · exact ih.trans (h _ hb)
        · exact ih.trans (h _ hb).symm
    exact aux u v (hconn u hu v hv)
  · intro h e he
    apply h <;> simp only [wezly, List.mem_flatMap] <;> exact ⟨e, he, by simp⟩

/-! ## V-15.4: prawa Kirchhoffa mają w spójnej sieci rozwiązanie, jedno z dokładnością do stałej -/

section Kirchhoff
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- suma wartości jako funkcjonał liniowy. -/
def sumaL : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

lemma ker_lap (hG : G.Connected) :
    LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ)) = Submodule.span ℝ {(1 : V → ℝ)} := by
  obtain ⟨v0⟩ := hG.nonempty
  ext x
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, lapMatrix_mulVec_eq_zero_iff_forall_reachable,
    Submodule.mem_span_singleton]
  constructor
  · intro h; refine ⟨x v0, funext fun i => ?_⟩
    simp [h v0 i (hG.preconnected v0 i)]
  · rintro ⟨a, rfl⟩ i j _; simp

lemma suma_lap (x : V → ℝ) : ∑ i, (G.lapMatrix ℝ *ᵥ x) i = 0 := by
  have : ∑ i, (G.lapMatrix ℝ *ᵥ x) i = (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    simp [dotProduct]
  rw [this, dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
    lapMatrix_mulVec_one_eq_zero, zero_dotProduct]

lemma obraz_lap (hG : G.Connected) :
    LinearMap.range (Matrix.toLin' (G.lapMatrix ℝ)) = LinearMap.ker (sumaL (V := V)) := by
  obtain ⟨v0⟩ := hG.nonempty
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact suma_lap G x
  · have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (G.lapMatrix ℝ))
    have h2 := LinearMap.finrank_range_add_finrank_ker (sumaL (V := V))
    rw [ker_lap G hG, finrank_span_singleton (by
      intro h; have := congrFun h v0; simp at this)] at h1
    have hr : LinearMap.range (sumaL (V := V)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y; refine ⟨Pi.single v0 y, ?_⟩
      simp [sumaL]
    rw [hr, finrank_top, Module.finrank_self] at h2
    omega

/-- **V-15.4** sieć z jednakowych drutów: istnienie i jednoznaczność (z dokładnością do
stałej potencjału) rozwiązania praw Kirchhoffa przy prądzie `D` z `A` do `B`. -/
theorem V_15_4_petla (hG : G.Connected) (A B : V) (D : ℝ) :
    (∃ φ : V → ℝ, G.lapMatrix ℝ *ᵥ φ = fun u => (if u = A then D else 0) - (if u = B then D else 0)) ∧
    (∀ φ ψ : V → ℝ, G.lapMatrix ℝ *ᵥ φ = G.lapMatrix ℝ *ᵥ ψ → ∃ c : ℝ, ∀ u, φ u = ψ u + c) := by
  constructor
  · have hb : (fun u => (if u = A then D else 0) - (if u = B then D else 0)) ∈
        LinearMap.ker (sumaL (V := V)) := by
      rw [LinearMap.mem_ker]
      simp [sumaL, Finset.sum_sub_distrib]
    rw [← obraz_lap G hG] at hb
    obtain ⟨φ, hφ⟩ := hb
    exact ⟨φ, by rw [← Matrix.toLin'_apply]; exact hφ⟩
  · intro φ ψ h
    obtain ⟨v0⟩ := hG.nonempty
    have h0 : G.lapMatrix ℝ *ᵥ (φ - ψ) = 0 := by rw [mulVec_sub, h, sub_self]
    rw [lapMatrix_mulVec_eq_zero_iff_forall_reachable] at h0
    refine ⟨φ v0 - ψ v0, fun u => ?_⟩
    have := h0 u v0 (hG.preconnected u v0)
    simp only [Pi.sub_apply] at this
    linarith

/-! ## V-15.5: opór jest odległością (sieć z jednakowych drutów) -/

/-- `φ` to potencjał jednostkowego prądu wpływającego w `A` i wypływającego w `B`. -/
def Pot (A B : V) (φ : V → ℝ) : Prop :=
  G.lapMatrix ℝ *ᵥ φ = fun u => (if u = A then 1 else 0) - (if u = B then 1 else 0)

/-- dyskretna zasada minimum: potencjał ma minimum w ujściu. -/
lemma pot_min (hG : G.Connected) {A B : V} {φ : V → ℝ} (hφ : Pot G A B φ) (u : V) :
    φ B ≤ φ u := by
  obtain ⟨v0⟩ := hG.nonempty
  obtain ⟨u0, -, hu0⟩ := Finset.exists_min_image Finset.univ φ ⟨v0, Finset.mem_univ _⟩
  set m := φ u0
  have hmin : ∀ w, m ≤ φ w := fun w => hu0 w (Finset.mem_univ _)
  have krok : ∀ w, w ≠ B → φ w = m → ∀ w', G.Adj w w' → φ w' = m := by
    intro w hwB hw w' hadj
    have hL := congrFun hφ w
    rw [lapMatrix_mulVec_apply'] at hL
    simp only [hwB, if_false, sub_zero] at hL
    have hnp : ∀ i ∈ G.neighborFinset w, φ w - φ i ≤ 0 := by
      intro i _; rw [hw]; linarith [hmin i]
    have hs0 : ∑ i ∈ G.neighborFinset w, (φ w - φ i) = 0 := by
      apply le_antisymm (Finset.sum_nonpos hnp)
      rw [hL]; split_ifs <;> norm_num
    have := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hs0 w' (by simpa using hadj)
    linarith
  have hwalk : ∀ w w' (p : G.Walk w w'), w' = B → φ w = m → φ B = m := by
    intro w w' p
    induction p with
    | nil => intro h1 h2; rw [← h1]; exact h2
    | @cons a b c hab p ih =>
      intro hc ha
      by_cases haB : a = B
      · rw [← haB]; exact ha
      · exact ih hc (krok a haB ha b hab)
  obtain ⟨p⟩ := hG.preconnected u0 B
  rw [hwalk u0 B p rfl rfl]; exact hmin u

/-- **V-15.5** opór `R(A,B) = φ_A − φ_B` spełnia aksjomaty odległości. -/
theorem V_15_5_petla (hG : G.Connected) :
    (∀ A (φ : V → ℝ), Pot G A A φ → φ A - φ A = 0) ∧
    (∀ A B (φ : V → ℝ), A ≠ B → Pot G A B φ → 0 < φ A - φ B) ∧
    (∀ A B (φ ψ : V → ℝ), Pot G A B φ → Pot G B A ψ → φ A - φ B = ψ B - ψ A) ∧
    (∀ A B C (φ ψ χ : V → ℝ), Pot G A B φ → Pot G B C ψ → Pot G A C χ →
      χ A - χ C ≤ (φ A - φ B) + (ψ B - ψ C)) := by
  obtain ⟨v0⟩ := hG.nonempty
  have uniq := (V_15_4_petla G hG v0 v0 0).2
  refine ⟨fun _ _ _ => sub_self _, ?_, ?_, ?_⟩
  · intro A B φ hAB hφ
    have hdot : φ ⬝ᵥ (G.lapMatrix ℝ *ᵥ φ) = φ A - φ B := by
      rw [hφ]; simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hnn : 0 ≤ φ ⬝ᵥ (G.lapMatrix ℝ *ᵥ φ) := by
      rw [← Matrix.toLinearMap₂'_apply', lapMatrix_toLinearMap₂']; positivity
    rcases hnn.eq_or_lt with h0 | hlt
    · exfalso
      have h0' : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) φ φ = 0 := by
        rw [Matrix.toLinearMap₂'_apply']; exact h0.symm
      rw [lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable] at h0'
      have hz : G.lapMatrix ℝ *ᵥ φ = 0 := by
        rw [lapMatrix_mulVec_eq_zero_iff_forall_reachable]; exact h0'
      have := congrFun hφ A
      rw [hz] at this; simp [hAB] at this
    · rwa [hdot] at hlt
  · intro A B φ ψ hφ hψ
    obtain ⟨c, hc⟩ := uniq φ (-ψ) (by
      rw [hφ, mulVec_neg, hψ]; funext u; simp only [Pi.neg_apply]; ring)
    simp only [Pi.neg_apply] at hc
    rw [hc A, hc B]; ring
  · intro A B C φ ψ χ hφ hψ hχ
    obtain ⟨c, hc⟩ := uniq χ (φ + ψ) (by
      rw [hχ, mulVec_add, hφ, hψ]; funext u; simp only [Pi.add_apply]; ring)
    simp only [Pi.add_apply] at hc
    have h1 := pot_min G hG hφ C
    have hψ' : Pot G C B (-ψ) := by
      unfold Pot; rw [mulVec_neg, hψ]; funext u; simp only [Pi.neg_apply]; ring
    have h2 := pot_min G hG hψ' A
    simp only [Pi.neg_apply] at h2
    rw [hc A, hc C]; linarith

/-! ## V-15.21: pierwszy ślad ruchu w B i liczba najkrótszych dróg -/

lemma lap_pow_walk (A : V) : ∀ (n : ℕ) (u : V), (∀ p : G.Walk u A, n ≤ p.length) →
    (G.lapMatrix ℤ ^ n) u A = (-1) ^ n * (G.adjMatrix ℤ ^ n) u A := by
  intro n
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    have hnone : (G.adjMatrix ℤ ^ n) u A = 0 := by
      rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
      exact ⟨fun p => by have h1 := hu p.1; have h2 : p.1.length = n := p.2; omega⟩
    have hu0 : (G.lapMatrix ℤ ^ n) u A = 0 := by
      rw [ih u (fun p => by have := hu p; omega), hnone, mul_zero]
    rw [pow_succ' (G.lapMatrix ℤ) n, pow_succ' (G.adjMatrix ℤ) n]
    set M := G.lapMatrix ℤ ^ n with hM
    have e : (G.lapMatrix ℤ * M) u A = G.degree u * M u A - (G.adjMatrix ℤ * M) u A := by
      rw [SimpleGraph.lapMatrix, sub_mul, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_mul]
    rw [e, hu0, mul_zero, zero_sub, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : G.Adj u w
    · rw [ih w (fun q => by have := hu (SimpleGraph.Walk.cons hw q); simp at this; omega)]
      ring
    · simp [hw]

/-- **V-15.21** (mechanizm): jeśli najkrótsza droga z `u` do `A` ma `d` kroków, to
`(Lⁿ)_{uA} = 0` dla `n < d`, a `(L^d)_{uA} = (−1)^d · (liczba dróg długości d)`. W rozwinięciu
`x_B(t) = Σ (−1)ⁿ t^{2n}/(2n)! (Lⁿ)_{BA}` pierwszy niezerowy wyraz to więc
`(liczba najkrótszych dróg) · t^{2d}/(2d)!`. -/
theorem V_15_21_petla (A u : V) (d : ℕ) (hd : ∀ p : G.Walk u A, d ≤ p.length) :
    (∀ n < d, (G.lapMatrix ℤ ^ n) u A = 0) ∧
    (-1) ^ d * (G.lapMatrix ℤ ^ d) u A = Fintype.card {p : G.Walk u A | p.length = d} := by
  constructor
  · intro n hn
    rw [lap_pow_walk G A n u (fun p => le_trans hn.le (hd p)), adjMatrix_pow_apply_eq_card_walk]
    have : Fintype.card {p : G.Walk u A | p.length = n} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun p => by have h1 := hd p.1; have h2 : p.1.length = n := p.2; omega⟩
    rw [this, Nat.cast_zero, mul_zero]
  · rw [lap_pow_walk G A d u hd, adjMatrix_pow_apply_eq_card_walk, ← mul_assoc, ← mul_pow,
      show ((-1 : ℤ) * -1) = 1 by norm_num, one_pow, one_mul]

end Kirchhoff

/-- **V-16.13** obie części razem. -/
theorem V_16_13_petla :
    (∀ (S : List (ℕ × ℕ)), (∀ e ∈ S, e.1 ≠ e.2) → ∀ (σ : ℕ → Bool) (v : ℕ),
      (3 * H S (przelacz σ v) : ℤ) - 3 * H S σ =
        3 * ((S.filter fun e => decide ((e.1 = v ∨ e.2 = v) ∧ σ e.1 = σ e.2)).length -
          ((S.filter fun e => decide ((e.1 = v ∨ e.2 = v) ∧ σ e.1 ≠ σ e.2)).length : ℤ))) ∧
    (∀ (S : List (ℕ × ℕ)), (∀ u ∈ wezly S, ∀ v ∈ wezly S, Relation.ReflTransGen (styk S) u v) →
      ∀ σ : ℕ → Bool, H S σ = 0 ↔ ∀ u ∈ wezly S, ∀ v ∈ wezly S, σ u = σ v) :=
  ⟨V_16_13a_petla, V_16_13b_petla⟩

end CzescC

section CzescD

/-! ## V-15.13: k rozłącznych dróg po najwyżej L kroków dają opór najwyżej L/k -/

/-- `l` (ciąg indeksów krawędzi) to łańcuch od `a` do `b`: kolejne krawędzie stykają się,
w dowolnej orientacji. -/
def Lancuch (E : List (ℕ × ℕ)) : ℕ → ℕ → List (Fin E.length) → Prop
  | a, b, [] => a = b
  | a, b, i :: l => ((E.get i).1 = a ∧ Lancuch E (E.get i).2 b l) ∨
      ((E.get i).2 = a ∧ Lancuch E (E.get i).1 b l)

/-- kwadrat różnicy faz na krawędzi `i`. -/
noncomputable def dkw (E : List (ℕ × ℕ)) (ψ : ℕ → ℝ) (i : Fin E.length) : ℝ :=
  (ψ (E.get i).1 - ψ (E.get i).2) ^ 2

/-- Cauchy–Schwarz wzdłuż łańcucha. -/
lemma lancuch_cs (E : List (ℕ × ℕ)) (ψ : ℕ → ℝ) :
    ∀ (l : List (Fin E.length)) (a b : ℕ), Lancuch E a b l →
      (ψ a - ψ b) ^ 2 ≤ l.length * (l.map (dkw E ψ)).sum := by
  intro l
  induction l with
  | nil => intro a b h; simp only [Lancuch] at h; subst h; simp
  | cons i l ih =>
    intro a b h
    have hQ : 0 ≤ (l.map (dkw E ψ)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact sq_nonneg _)
    have hm : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hy := ih _ b h2
      set x := ψ a - ψ (E.get i).2
      have hd : dkw E ψ i = x ^ 2 := by simp only [dkw, x, h1]
      rw [hd]
      have e : ψ a - ψ b = x + (ψ (E.get i).2 - ψ b) := by ring
      rw [e]
      set y := ψ (E.get i).2 - ψ b
      rcases hm.eq_or_lt with h0 | hpos
      · rw [← h0] at hy ⊢; have : y = 0 := by nlinarith [sq_nonneg y]
        rw [this]; nlinarith [hQ]
      · have : (l.length : ℝ) * (x + y) ^ 2 ≤
            (l.length : ℝ) * (((l.length : ℝ) + 1) * (x ^ 2 + (l.map (dkw E ψ)).sum)) := by
          nlinarith [sq_nonneg ((l.length : ℝ) * x - y)]
        exact le_of_mul_le_mul_left this hpos
    · have hy := ih _ b h2
      set x := ψ a - ψ (E.get i).1
      have hd : dkw E ψ i = x ^ 2 := by simp only [dkw, x, h1]; ring
      rw [hd]
      have e : ψ a - ψ b = x + (ψ (E.get i).1 - ψ b) := by ring
      rw [e]
      set y := ψ (E.get i).1 - ψ b
      rcases hm.eq_or_lt with h0 | hpos
      · rw [← h0] at hy ⊢; have : y = 0 := by nlinarith [sq_nonneg y]
        rw [this]; nlinarith [hQ]
      · have : (l.length : ℝ) * (x + y) ^ 2 ≤
            (l.length : ℝ) * (((l.length : ℝ) + 1) * (x ^ 2 + (l.map (dkw E ψ)).sum)) := by
          nlinarith [sq_nonneg ((l.length : ℝ) * x - y)]
        exact le_of_mul_le_mul_left this hpos

lemma energia_fin (E : List (ℕ × ℕ)) (ψ : ℕ → ℝ) :
    2 * Czesc5.energia E ψ = ∑ i : Fin E.length, dkw E ψ i := by
  have := Fin.sum_univ_fun_getElem E (fun e => (ψ e.1 - ψ e.2) ^ 2)
  simp only [dkw, List.get_eq_getElem]
  rw [this, Czesc5.energia, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro e _; ring

/-- **V-15.13** (reguła dróg rozłącznych, prawo Rayleigha): jeśli z `A` do `B` prowadzi `k`
dróg bez wspólnych połączeń, każda najwyżej po `L` krokach, to opór `R ≤ L/k`. -/
theorem V_15_13_petla (E : List (ℕ × ℕ)) (A B : ℕ) (R : ℝ) (hR : 0 < R)
    (hJ : Czesc5.JestOporem E A B R) (k L : ℕ) (hk : 0 < k) (P : Fin k → List (Fin E.length))
    (hlan : ∀ j, Lancuch E A B (P j)) (hdl : ∀ j, (P j).length ≤ L)
    (hrozl : (List.ofFn P).flatten.Nodup) : R ≤ L / k := by
  obtain ⟨ψ, hψ1, hψE⟩ := hJ.2 1
  have hj : ∀ j, (1 : ℝ) ≤ L * ((P j).map (dkw E ψ)).sum := by
    intro j
    have h := lancuch_cs E ψ (P j) A B (hlan j)
    rw [hψ1, one_pow] at h
    have hQ : 0 ≤ ((P j).map (dkw E ψ)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact sq_nonneg _)
    have : ((P j).length : ℝ) ≤ L := by exact_mod_cast hdl j
    nlinarith
  have hsum : ∑ j, ((P j).map (dkw E ψ)).sum ≤ 2 * Czesc5.energia E ψ := by
    rw [energia_fin]
    have e1 : ∑ j, ((P j).map (dkw E ψ)).sum = (((List.ofFn P).flatten).map (dkw E ψ)).sum := by
      rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [e1, ← List.sum_toFinset _ hrozl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)
  rw [hψE] at hsum
  have hkL : (k : ℝ) ≤ L * (1 / R) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at this
    have h2 : 2 * (1 ^ 2 / (2 * R)) = 1 / R := by field_simp
    rw [h2] at hsum
    calc (k : ℝ) ≤ L * ∑ j, ((P j).map (dkw E ψ)).sum := this
      _ ≤ L * (1 / R) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  rw [mul_one_div, le_div_iff₀ hR] at hkL
  linarith

end CzescD

section CzescE
open Real

/-! ## IV-R.3: oddychający wzorzec spełnia równanie sine-Gordona -/

lemma sin_cztery_arctan (u : ℝ) : sin (4 * arctan u) = 4 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
  have h4 : 4 * arctan u = 2 * (2 * arctan u) := by ring
  have ht : sin (arctan u) = u * cos (arctan u) := by
    have := tan_arctan u
    rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos u).ne'] at this
    exact this
  have hc2 := cos_sq_arctan u
  rw [h4, sin_two_mul, sin_two_mul, cos_two_mul, ht]
  have e : 2 * (2 * (u * cos (arctan u)) * cos (arctan u)) * (2 * cos (arctan u) ^ 2 - 1) =
      4 * u * cos (arctan u) ^ 2 * (2 * cos (arctan u) ^ 2 - 1) := by ring
  rw [e, hc2]
  have : (1 + u ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma dd_arctan {g g1 g2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt g (g1 s) s)
    (h2 : ∀ s, HasDerivAt g1 (g2 s) s) (s : ℝ) :
    deriv (fun s => deriv (fun s => 4 * arctan (g s)) s) s =
      4 * (g2 s * (1 + g s ^ 2) - 2 * g s * g1 s ^ 2) / (1 + g s ^ 2) ^ 2 := by
  have hden : ∀ s, 1 + g s ^ 2 ≠ 0 := fun s => by positivity
  have hd1 : deriv (fun s => 4 * arctan (g s)) = fun s => 4 * (g1 s / (1 + g s ^ 2)) := by
    funext s
    rw [(((h1 s).arctan).const_mul 4).deriv]
    field_simp
  have hp : HasDerivAt (fun y => 1 + g y ^ 2) (2 * g s * g1 s) s := by
    have := ((h1 s).mul (h1 s)).const_add 1
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  have hq : HasDerivAt (fun y => 4 * (g1 y / (1 + g y ^ 2)))
      (4 * ((g2 s * (1 + g s ^ 2) - g1 s * (2 * g s * g1 s)) / (1 + g s ^ 2) ^ 2)) s :=
    ((h2 s).div hp (hden s)).const_mul 4
  rw [hd1]
  beta_reduce
  rw [hq.deriv]
  field_simp

/-- czysta algebra (po pomnożeniu przez `cosh⁵`): tożsamość, która zostaje po podstawieniu. -/
lemma algebra_oddechu (a b w s c C Sh : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hch : C ^ 2 - Sh ^ 2 = 1)
    (hab : a * w = b) (hb : b ^ 2 = 1 - w ^ 2) :
    C ^ 4 * a * b ^ 2 * s - C ^ 4 * a * s * w ^ 2 + C ^ 4 * a * s - 2 * C ^ 2 * Sh ^ 2 * a * b ^ 2 * s
      + C ^ 2 * a ^ 3 * b ^ 2 * s ^ 3 - 2 * C ^ 2 * a ^ 3 * c ^ 2 * s * w ^ 2
      - C ^ 2 * a ^ 3 * s ^ 3 * w ^ 2 - C ^ 2 * a ^ 3 * s ^ 3 = 0 := by
  linear_combination (-2 * C ^ 2 * a ^ 3 * s * w ^ 2) * hsc + (2 * C ^ 2 * a * b ^ 2 * s) * hch +
    (-2 * C ^ 2 * a ^ 2 * s * w - 2 * C ^ 2 * a * b * s) * hab +
    (-C ^ 4 * a * s + C ^ 2 * a ^ 3 * s ^ 3) * hb

lemma glowna (a b w s c C Sh : ℝ) (hC : C ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (hch : C ^ 2 - Sh ^ 2 = 1)
    (hab : a * w = b) (hb : b ^ 2 = 1 - w ^ 2) :
    4 * (a * (-s * w * w) / C * (1 + (a * s / C) ^ 2) - 2 * (a * s / C) * (a * (c * w) / C) ^ 2) -
      4 * (-(a * s * b) * (C * b * C ^ 2 - Sh * (2 * C * (Sh * b))) / (C ^ 2) ^ 2 *
        (1 + (a * s / C) ^ 2) - 2 * (a * s / C) * (-(a * s * b) * Sh / C ^ 2) ^ 2) +
      4 * (a * s / C) * (1 - (a * s / C) ^ 2) = 0 := by
  have h := algebra_oddechu a b w s c C Sh hsc hch hab hb
  rw [show 4 * (a * (-s * w * w) / C * (1 + (a * s / C) ^ 2) - 2 * (a * s / C) * (a * (c * w) / C) ^ 2) -
      4 * (-(a * s * b) * (C * b * C ^ 2 - Sh * (2 * C * (Sh * b))) / (C ^ 2) ^ 2 *
        (1 + (a * s / C) ^ 2) - 2 * (a * s / C) * (-(a * s * b) * Sh / C ^ 2) ^ 2) +
      4 * (a * s / C) * (1 - (a * s / C) ^ 2) =
      4 * (C ^ 4 * a * b ^ 2 * s - C ^ 4 * a * s * w ^ 2 + C ^ 4 * a * s - 2 * C ^ 2 * Sh ^ 2 * a * b ^ 2 * s
      + C ^ 2 * a ^ 3 * b ^ 2 * s ^ 3 - 2 * C ^ 2 * a ^ 3 * c ^ 2 * s * w ^ 2
      - C ^ 2 * a ^ 3 * s ^ 3 * w ^ 2 - C ^ 2 * a ^ 3 * s ^ 3) / C ^ 5 by field_simp; ring, h]
  simp

/-- **IV-R.3** (ramka, = IV-13.12b): oddychający wzorzec jest dokładnym rozwiązaniem równania
sine-Gordona `φ_tt − φ_xx + sin φ = 0`, jest zlokalizowany (≤ 4K/cosh(√(1−ω²)·x) ≤
8K·e^{−√(1−ω²)|x|}, K = √(1−ω²)/ω) i okresowy z okresem 2π/ω (pełny obieg fazy ωt). -/
theorem IV_R_3_petla (ω : ℝ) (hω : 0 < ω) (hω1 : ω < 1) :
    (∀ x t, deriv (fun t => deriv (fun t => Czesc4.oddech ω x t) t) t -
        deriv (fun x => deriv (fun x => Czesc4.oddech ω x t) x) x + sin (Czesc4.oddech ω x t) = 0) ∧
    (∀ x t, |Czesc4.oddech ω x t| ≤ 4 * (√(1 - ω ^ 2) / ω) / cosh (√(1 - ω ^ 2) * x)) ∧
    (∀ x, 4 * (√(1 - ω ^ 2) / ω) / cosh (√(1 - ω ^ 2) * x) ≤
        8 * (√(1 - ω ^ 2) / ω) * exp (-(√(1 - ω ^ 2) * |x|))) ∧
    (∀ x t, Czesc4.oddech ω x (t + 2 * π / ω) = Czesc4.oddech ω x t) := by
  set b := √(1 - ω ^ 2) with hbdef
  set K := b / ω with hK
  have hb2 : b ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (by nlinarith)
  have hKw : K * ω = b := by rw [hK]; field_simp
  have hK0 : 0 < K := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hω
  refine ⟨?_, ?_, ?_, fun x t => (Czesc4.IV_13_11 ω x t hω hω1).1⟩
  · intro x t
    set C := cosh (b * x) with hC
    have hC0 : 0 < C := cosh_pos _
    -- pochodne po czasie
    have ht1 : ∀ s, HasDerivAt (fun s => K * sin (ω * s) / C) (K * (cos (ω * s) * ω) / C) s := by
      intro s
      have := ((((hasDerivAt_id' s).const_mul ω).sin).const_mul K).div_const C
      convert this using 1; ring
    have ht2 : ∀ s, HasDerivAt (fun s => K * (cos (ω * s) * ω) / C)
        (K * (-(sin (ω * s)) * ω * ω) / C) s := by
      intro s
      have := (((((hasDerivAt_id' s).const_mul ω).cos).mul_const ω).const_mul K).div_const C
      convert this using 1; ring
    have hT := dd_arctan ht1 ht2 t
    beta_reduce at hT
    -- pochodne po położeniu
    set M := K * sin (ω * t) with hM
    have hx1 : ∀ y, HasDerivAt (fun y => M / cosh (b * y))
        (-(M * b) * sinh (b * y) / cosh (b * y) ^ 2) y := by
      intro y
      have := (hasDerivAt_const y M).div (((hasDerivAt_id' y).const_mul b).cosh) (cosh_pos _).ne'
      convert this using 1; ring
    have hx2 : ∀ y, HasDerivAt (fun y => -(M * b) * sinh (b * y) / cosh (b * y) ^ 2)
        (-(M * b) * ((cosh (b * y) * b) * cosh (b * y) ^ 2 -
          sinh (b * y) * (2 * cosh (b * y) * (sinh (b * y) * b))) / (cosh (b * y) ^ 2) ^ 2) y := by
      intro y
      have h1 := (((hasDerivAt_id' y).const_mul b).sinh).const_mul (-(M * b))
      have hc := ((hasDerivAt_id' y).const_mul b).cosh
      have h2 : HasDerivAt (fun y => cosh (b * y) ^ 2)
          (2 * cosh (b * y) * (sinh (b * y) * b)) y := by
        convert hc.mul hc using 1
        · funext z; simp only [Pi.mul_apply]; ring
        · ring
      have := h1.div h2 (pow_ne_zero 2 (cosh_pos _).ne')
      convert this using 1
      ring
    have hX := dd_arctan hx1 hx2 x
    beta_reduce at hX
    have eT : (fun t => Czesc4.oddech ω x t) = fun s => 4 * arctan (K * sin (ω * s) / C) := by
      funext s; simp only [Czesc4.oddech, hK, hC, hbdef]
    have eX : (fun y => Czesc4.oddech ω y t) = fun y => 4 * arctan (M / cosh (b * y)) := by
      funext y; simp only [Czesc4.oddech, hM, hK, hbdef]
    have eO : Czesc4.oddech ω x t = 4 * arctan (M / C) := by
      simp only [Czesc4.oddech, hM, hK, hC, hbdef]
    rw [eT, eX, hT, hX, eO, sin_cztery_arctan]
    have hsc := sin_sq_add_cos_sq (ω * t)
    have hch : C ^ 2 - sinh (b * x) ^ 2 = 1 := by rw [hC]; exact cosh_sq_sub_sinh_sq _
    have key := glowna K b ω (sin (ω * t)) (cos (ω * t)) C (sinh (b * x)) hC0.ne' hsc hch hKw hb2
    rw [← hC, hM]
    have hden : (1 + (K * sin (ω * t) / C) ^ 2) ≠ 0 := by positivity
    linear_combination (1 / (1 + (K * sin (ω * t) / C) ^ 2) ^ 2) * key
  · intro x t
    have hy : |K * sin (ω * t) / cosh (b * x)| ≤ K / cosh (b * x) := by
      rw [abs_div, abs_of_pos (cosh_pos _), abs_mul, abs_of_pos hK0]
      apply div_le_div_of_nonneg_right _ (cosh_pos _).le
      exact mul_le_of_le_one_right hK0.le (abs_sin_le_one _)
    have harc : ∀ y : ℝ, |arctan y| ≤ |y| := by
      intro y
      rw [abs_le]
      rcases le_or_gt 0 y with h | h
      · have := arctan_le_self h
        have := arctan_nonneg.mpr h
        constructor <;> linarith [abs_of_nonneg h]
      · have := self_le_arctan h.le
        have : arctan y < 0 := by have := arctan_strictMono h; rwa [arctan_zero] at this
        constructor <;> linarith [abs_of_neg h]
    show |4 * arctan (K * sin (ω * t) / cosh (b * x))| ≤ 4 * K / cosh (b * x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * |arctan (K * sin (ω * t) / cosh (b * x))| ≤ 4 * (K / cosh (b * x)) := by
          gcongr; exact (harc _).trans hy
      _ = 4 * K / cosh (b * x) := by ring
  · intro x
    have hcosh : exp (b * |x|) / 2 ≤ cosh (b * x) := by
      rw [cosh_eq]
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]; linarith [exp_pos (-(b * x))]
      · rw [abs_of_neg h]
        have : b * -x = -(b * x) := by ring
        rw [this]; linarith [exp_pos (b * x)]
    have hpos : 0 < exp (b * |x|) / 2 := by positivity
    show 4 * K / cosh (b * x) ≤ 8 * K * exp (-(b * |x|))
    rw [div_le_iff₀ (cosh_pos _)]
    have he : exp (-(b * |x|)) * (exp (b * |x|) / 2) = 1 / 2 := by
      rw [← mul_div_assoc, ← exp_add]; simp
    calc 4 * K = 8 * K * (exp (-(b * |x|)) * (exp (b * |x|) / 2)) := by
          rw [he]; ring
      _ ≤ 8 * K * exp (-(b * |x|)) * cosh (b * x) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hcosh (by positivity)

end CzescE

section CzescF_IV
/-! ## Runda 2, IV-14.20: dwa uzupełnienia do brzmienia
(1) „brak sygnału przy źródle symetrycznym” nie odwraca się: przy `κ = 0` źródło krzywe
(niesymetryczne) też nie daje sygnału;
(2) w przykładzie krzywym sygnał widać tylko, gdy Ania wciska 0: przy przycisku 1 lampka Ani
świeci plus z częstością 3/4 bez względu na przycisk Bartka. -/

theorem IV_14_20_bez_odwrotnosci_petla :
    krzywe (0 + 8) ≠ krzywe 0 ∧
    (∀ x, PA krzywe 0 x false = PA krzywe 0 x true) ∧
    (∀ y, PB krzywe 0 false y = PB krzywe 0 true y) := by
  refine ⟨by simp [krzywe]; norm_num, fun x => ?_, fun y => ?_⟩ <;> simp [PA, PB, wg]

theorem IV_14_20_ania1_petla :
    PA krzywe (1 / 2) true false = 3 / 4 ∧ PA krzywe (1 / 2) true true = 3 / 4 := by
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => lA true k = 1), wz true false k) = 60 := by decide
  have h2 : (∑ k, wz true false k) = 80 := by decide
  have h3 : (∑ k ∈ Finset.univ.filter (fun k => lA true k = 1), wz true true k) = 60 := by decide
  have h4 : (∑ k, wz true true k) = 80 := by decide
  rw [PA_krzywe, PA_krzywe, h1, h2, h3, h4]; norm_num

end CzescF_IV

section CzescF
/-! ## Runda 2: V-15.4 dla dowolnych oporów, V-15.21 dla samego ruchu `x″ = −L·x`,
IV-14.20 uzupełnienia (przykład bez odwrotności, przycisk Ani 1). -/

section KirchhoffWagi
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- prąd wypływający z węzła `u` przy przewodnościach `c` (prawo Ohma: c = 1/opór). -/
def LcW (c : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x u := ∑ v, c u v * (x u - x v)
  map_add' x y := by funext u; simp [← Finset.sum_add_distrib]; apply sum_congr rfl; intro v _; ring
  map_smul' a x := by funext u; simp [Finset.mul_sum]; apply sum_congr rfl; intro v _; ring

def sumaW : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

lemma suma_LcW (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (x : V → ℝ) :
    ∑ u, LcW c x u = 0 := by
  have h : ∑ u, LcW c x u = ∑ u, ∑ v, c u v * (x u - x v) := rfl
  have h2 : ∑ u, ∑ v, c u v * (x u - x v) = - ∑ u, ∑ v, c u v * (x u - x v) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; apply sum_congr rfl; intro u _
    rw [← Finset.sum_neg_distrib]; apply sum_congr rfl; intro v _
    rw [hs v u]; ring
  rw [h]; linarith

lemma energia_LcW (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (x : V → ℝ) :
    2 * ∑ u, x u * LcW c x u = ∑ u, ∑ v, c u v * (x u - x v) ^ 2 := by
  have h : ∑ u, x u * LcW c x u = ∑ u, ∑ v, c u v * x u * (x u - x v) := by
    apply sum_congr rfl; intro u _
    show x u * ∑ v, c u v * (x u - x v) = _
    rw [Finset.mul_sum]; apply sum_congr rfl; intro v _; ring
  have h2 : ∑ u, ∑ v, c u v * x u * (x u - x v) = ∑ u, ∑ v, - (c u v * x v * (x u - x v)) := by
    rw [Finset.sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    rw [hs v u]; ring
  rw [h, two_mul]; nth_rewrite 2 [h2]
  rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro u _
  rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro v _; ring

variable (G : SimpleGraph V)

lemma ker_LcW (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (h0 : ∀ u v, 0 ≤ c u v)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hG : G.Connected) :
    LinearMap.ker (LcW c) = Submodule.span ℝ {(1 : V → ℝ)} := by
  obtain ⟨v0⟩ := hG.nonempty
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hE := energia_LcW c hs x
    rw [hx] at hE; simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hE
    have hnn : ∀ u v, 0 ≤ c u v * (x u - x v) ^ 2 := fun u v => mul_nonneg (h0 u v) (sq_nonneg _)
    have hz : ∀ u v, c u v * (x u - x v) ^ 2 = 0 := by
      intro u v
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Finset.sum_nonneg
        (fun v _ => hnn u v))).mp hE.symm u (mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnn u v)).mp hu v (mem_univ _)
    have hadj : ∀ u v, G.Adj u v → x u = x v := by
      intro u v huv
      have := hz u v
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hpos u v huv).ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
    have hwalk : ∀ u w (p : G.Walk u w), x u = x w := by
      intro u w p
      induction p with
      | nil => rfl
      | cons hab _ ih => exact (hadj _ _ hab).trans ih
    refine ⟨x v0, funext fun i => ?_⟩
    obtain ⟨p⟩ := hG.preconnected i v0
    simp [hwalk i v0 p]
  · rintro ⟨a, rfl⟩
    funext u; show ∑ v, c u v * ((a • (1 : V → ℝ)) u - (a • (1 : V → ℝ)) v) = 0
    simp

lemma obraz_LcW (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (h0 : ∀ u v, 0 ≤ c u v)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hG : G.Connected) :
    LinearMap.range (LcW c) = LinearMap.ker (sumaW (V := V)) := by
  obtain ⟨v0⟩ := hG.nonempty
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]; exact suma_LcW c hs x
  · have h1 := LinearMap.finrank_range_add_finrank_ker (LcW c)
    have h2 := LinearMap.finrank_range_add_finrank_ker (sumaW (V := V))
    rw [ker_LcW G c hs h0 hpos hG, finrank_span_singleton (by
      intro h; have := congrFun h v0; simp at this)] at h1
    have hr : LinearMap.range (sumaW (V := V)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y; refine ⟨Pi.single v0 y, ?_⟩
      simp [sumaW]
    rw [hr, finrank_top, Module.finrank_self] at h2
    omega

/-- **V-15.4** (dowolne opory): spójna sieć, każdy drut `u–v` ma przewodność `c u v > 0`
(opór `1 / c u v`), symetryczną. Wpychamy prąd `D` w `A` i wyjmujemy w `B`. Prawa Kirchhoffa
z prawem Ohma (suma prądów `c u v (φ u − φ v)` wypływających z węzła = prąd zewnętrzny) mają
rozwiązanie, jedno z dokładnością do wspólnej stałej potencjału. -/
theorem V_15_4_wagi_petla (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (h0 : ∀ u v, 0 ≤ c u v)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hG : G.Connected) (A B : V) (D : ℝ) :
    (∃ φ : V → ℝ, ∀ u, ∑ v, c u v * (φ u - φ v) =
        (if u = A then D else 0) - (if u = B then D else 0)) ∧
    (∀ φ ψ : V → ℝ, (∀ u, ∑ v, c u v * (φ u - φ v) = ∑ v, c u v * (ψ u - ψ v)) →
        ∃ k : ℝ, ∀ u, φ u = ψ u + k) ∧
    (∀ φ ψ : V → ℝ, (∀ u, ∑ v, c u v * (φ u - φ v) = ∑ v, c u v * (ψ u - ψ v)) →
        ∀ u v, c u v * (φ u - φ v) = c u v * (ψ u - ψ v)) := by
  have jedn : ∀ φ ψ : V → ℝ, (∀ u, ∑ v, c u v * (φ u - φ v) = ∑ v, c u v * (ψ u - ψ v)) →
      ∃ k : ℝ, ∀ u, φ u = ψ u + k := by
    intro φ ψ h
    have hk : φ - ψ ∈ LinearMap.ker (LcW c) := by
      rw [LinearMap.mem_ker, map_sub]; funext u
      simp only [Pi.sub_apply, Pi.zero_apply]
      exact sub_eq_zero.mpr (h u)
    rw [ker_LcW G c hs h0 hpos hG, Submodule.mem_span_singleton] at hk
    obtain ⟨a, ha⟩ := hk
    refine ⟨a, fun u => ?_⟩
    have := congrFun ha u
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at this
    linarith
  refine ⟨?_, jedn, ?_⟩
  · have hb : (fun u => (if u = A then D else 0) - (if u = B then D else 0)) ∈
        LinearMap.ker (sumaW (V := V)) := by
      rw [LinearMap.mem_ker]
      simp [sumaW, Finset.sum_sub_distrib]
    rw [← obraz_LcW G c hs h0 hpos hG] at hb
    obtain ⟨φ, hφ⟩ := hb
    exact ⟨φ, fun u => congrFun hφ u⟩
  · intro φ ψ h u v
    obtain ⟨k, hk⟩ := jedn φ ψ h
    rw [hk u, hk v]; ring

end KirchhoffWagi

section RuchSieci
open Matrix SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma ruch_mulVec_hasDerivAt (M : Matrix V V ℝ) {y : ℝ → V → ℝ} {y' : V → ℝ} {t : ℝ}
    (h : HasDerivAt y y' t) : HasDerivAt (fun s => M *ᵥ y s) (M *ᵥ y') t := by
  rw [hasDerivAt_pi]; intro u
  simp only [Matrix.mulVec, dotProduct]
  apply HasDerivAt.fun_sum; intro w _
  exact (hasDerivAt_pi.mp h w).const_mul (M u w)

lemma ruch_iter (L : Matrix V V ℝ) (x v : ℝ → V → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-(L *ᵥ x t)) t) (n : ℕ) :
    iteratedDeriv (2 * n) x = (fun t => (-L) ^ n *ᵥ x t) ∧
    iteratedDeriv (2 * n + 1) x = (fun t => (-L) ^ n *ᵥ v t) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add, iteratedDeriv_one, pow_zero, one_mulVec]
    funext t; exact (hx t).deriv
  | succ n ih =>
    have e1 : iteratedDeriv (2 * (n + 1)) x = (fun t => (-L) ^ (n + 1) *ᵥ x t) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, iteratedDeriv_succ, ih.2]
      funext t
      rw [(ruch_mulVec_hasDerivAt ((-L) ^ n) (hv t)).deriv, pow_succ, ← mulVec_mulVec, neg_mulVec]
    refine ⟨e1, ?_⟩
    rw [iteratedDeriv_succ, e1]
    funext t
    exact (ruch_mulVec_hasDerivAt ((-L) ^ (n + 1)) (hx t)).deriv

lemma ruch_neg_pow_apply (M : Matrix V V ℝ) (n : ℕ) (i j : V) :
    ((-M) ^ n) i j = (-1) ^ n * (M ^ n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ (-M) n, Matrix.mul_apply, pow_succ M n, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [ih, Matrix.neg_apply]; ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma lap_pow_walkR (A : V) : ∀ (n : ℕ) (u : V), (∀ p : G.Walk u A, n ≤ p.length) →
    (G.lapMatrix ℝ ^ n) u A = (-1) ^ n * (G.adjMatrix ℝ ^ n) u A := by
  intro n
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    have hnone : (G.adjMatrix ℝ ^ n) u A = 0 := by
      rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
      exact ⟨fun p => by have h1 := hu p.1; have h2 : p.1.length = n := p.2; omega⟩
    have hu0 : (G.lapMatrix ℝ ^ n) u A = 0 := by
      rw [ih u (fun p => by have := hu p; omega), hnone, mul_zero]
    rw [pow_succ' (G.lapMatrix ℝ) n, pow_succ' (G.adjMatrix ℝ) n]
    set M := G.lapMatrix ℝ ^ n with hM
    have e : (G.lapMatrix ℝ * M) u A = G.degree u * M u A - (G.adjMatrix ℝ * M) u A := by
      rw [SimpleGraph.lapMatrix, sub_mul, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_mul]
    rw [e, hu0, mul_zero, zero_sub, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : G.Adj u w
    · rw [ih w (fun q => by have := hu (SimpleGraph.Walk.cons hw q); simp at this; omega)]
      ring
    · simp [hw]

lemma ruch_iter_hasDeriv (L : Matrix V V ℝ) (x v : ℝ → V → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-(L *ᵥ x t)) t) (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k x) (iteratedDeriv (k + 1) x t) t := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [(ruch_iter L x v hx hv n).1, (ruch_iter L x v hx hv n).2]
    exact ruch_mulVec_hasDerivAt _ (hx t)
  · rw [(ruch_iter L x v hx hv n).2, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      (ruch_iter L x v hx hv (n + 1)).1]
    have := ruch_mulVec_hasDerivAt ((-L) ^ n) (hv t)
    simp only at this ⊢
    rwa [pow_succ, ← mulVec_mulVec, neg_mulVec]

lemma ruch_iter_skladowa (L : Matrix V V ℝ) (x v : ℝ → V → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-(L *ᵥ x t)) t) (B : V) (k : ℕ) :
    iteratedDeriv k (fun t => x t B) = fun t => iteratedDeriv k x t B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; funext t
    exact ((hasDerivAt_pi.mp (ruch_iter_hasDeriv L x v hx hv k t)) B).deriv

theorem V_15_21_ruch_petla (A B : V) (d : ℕ) (hd : ∀ p : G.Walk B A, d ≤ p.length)
    (x v : ℝ → V → ℝ) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(G.lapMatrix ℝ *ᵥ x t)) t)
    (hx0 : x 0 = Pi.single A 1) (hv0 : v 0 = 0) :
    (∀ n, iteratedDeriv (2 * n + 1) (fun t => x t B) 0 = 0) ∧
    (∀ n < d, iteratedDeriv (2 * n) (fun t => x t B) 0 = 0) ∧
    iteratedDeriv (2 * d) (fun t => x t B) 0 = Fintype.card {p : G.Walk B A | p.length = d} := by
  have hpar : ∀ n, iteratedDeriv (2 * n) (fun t => x t B) 0 = ((-G.lapMatrix ℝ) ^ n) B A := by
    intro n
    rw [ruch_iter_skladowa _ x v hx hv B, (ruch_iter _ x v hx hv n).1]
    simp only [hx0, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rw [ruch_iter_skladowa _ x v hx hv B, (ruch_iter _ x v hx hv n).2]
    simp [hv0]
  · intro n hn
    rw [hpar, ruch_neg_pow_apply, lap_pow_walkR G A n B (fun p => le_trans hn.le (hd p)),
      adjMatrix_pow_apply_eq_card_walk]
    have : Fintype.card {p : G.Walk B A | p.length = n} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun p => by have h1 := hd p.1; have h2 : p.1.length = n := p.2; omega⟩
    rw [this]; simp
  · rw [hpar, ruch_neg_pow_apply, lap_pow_walkR G A d B hd, adjMatrix_pow_apply_eq_card_walk,
      ← mul_assoc, ← mul_pow]
    norm_num

end RuchSieci

end CzescF

section CzescG_R11
/-! ## Runda 3, IV-R.11: kreska ✅ ramki „Policzyliśmy” części IV, złożona w jedno twierdzenie
(1) Bell: ukryty stan `ω` niezależny od ustawień (miara probabilistyczna `μ`), lampki lokalne
`A_x(ω)`, `B_y(ω)` z `|·| ≤ 1` ⇒ `|S| ≤ 2` (`Czesc4.IV_14_8b`);
(2) model wagi historii z dodatku B: `S = 4(1 + 2κ)/(2 + κ)` od 2 do 4 rosnąco, `|S| ≤ 2` przy
`κ = 0` dla każdego źródła, brak sygnału przy źródle symetrycznym, sygnał `1/10` przy źródle
krzywym, gdy Ania wciska 0. -/
open MeasureTheory

theorem IV_R_11_petla :
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A0 A1 B0 B1 : Ω → ℝ), (∀ ω, |A0 ω| ≤ 1) → (∀ ω, |A1 ω| ≤ 1) →
      (∀ ω, |B0 ω| ≤ 1) → (∀ ω, |B1 ω| ≤ 1) →
      Integrable (fun ω => A0 ω * B0 ω) μ → Integrable (fun ω => A0 ω * B1 ω) μ →
      Integrable (fun ω => A1 ω * B0 ω) μ → Integrable (fun ω => A1 ω * B1 ω) μ →
      |(∫ ω, A0 ω * B0 ω ∂μ) + (∫ ω, A0 ω * B1 ω ∂μ) + (∫ ω, A1 ω * B0 ω ∂μ)
        - (∫ ω, A1 ω * B1 ω ∂μ)| ≤ 2) ∧
    (∀ κ : ℚ, 0 ≤ κ → κ ≤ 1 → Sbell unif κ = 4 * (1 + 2 * κ) / (2 + κ)) ∧
    (Sbell unif 0 = 2 ∧ Sbell unif 1 = 4 ∧ StrictMonoOn (Sbell unif) (Set.Icc 0 1)) ∧
    (∀ p : Fin 16 → ℚ, (∀ k, 0 ≤ p k) → |Sbell p 0| ≤ 2) ∧
    (∀ p : Fin 16 → ℚ, (∀ k, 0 < p k) → (∀ k, p (k + 8) = p k) →
      ∀ κ : ℚ, 0 ≤ κ → κ ≤ 1 → ∀ x y, PA p κ x y = 1 / 2 ∧ PB p κ x y = 1 / 2) ∧
    PA krzywe (1 / 2) false false - PA krzywe (1 / 2) false true = 1 / 10 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := IV_14_20_petla
  refine ⟨?_, h1, h2, h5, h3, ?_⟩
  · intro Ω _ μ _ A0 A1 B0 B1 hA0 hA1 hB0 hB1 i00 i01 i10 i11
    exact (Czesc4.IV_14_8b μ A0 A1 B0 B1 hA0 hA1 hB0 hB1 i00 i01 i10 i11).1
  · rw [h4.1, h4.2]; norm_num

end CzescG_R11

end LekcjaModulo.Petla.P4

#print axioms LekcjaModulo.Petla.P4.IV_14_20_petla
#print axioms LekcjaModulo.Petla.P4.IV_14_25_petla
#print axioms LekcjaModulo.Petla.P4.IV_14_23_petla
#print axioms LekcjaModulo.Petla.P4.IV_14_39_petla
#print axioms LekcjaModulo.Petla.P4.IV_R_2a_petla
#print axioms LekcjaModulo.Petla.P4.IV_R_2b_petla
#print axioms LekcjaModulo.Petla.P4.IV_R_2_petla
#print axioms LekcjaModulo.Petla.P4.IV_R_3_petla
#print axioms LekcjaModulo.Petla.P4.V_15_4_petla
#print axioms LekcjaModulo.Petla.P4.V_15_5_petla
#print axioms LekcjaModulo.Petla.P4.V_15_13_petla
#print axioms LekcjaModulo.Petla.P4.V_15_21_petla
#print axioms LekcjaModulo.Petla.P4.V_16_13a_petla
#print axioms LekcjaModulo.Petla.P4.V_16_13b_petla
#print axioms LekcjaModulo.Petla.P4.V_16_13_petla
#print axioms LekcjaModulo.Petla.P4.V_17_8_petla
#print axioms LekcjaModulo.Petla.P4.IV_14_20_bez_odwrotnosci_petla
#print axioms LekcjaModulo.Petla.P4.IV_14_20_ania1_petla
#print axioms LekcjaModulo.Petla.P4.V_15_4_wagi_petla
#print axioms LekcjaModulo.Petla.P4.V_15_21_ruch_petla
#print axioms LekcjaModulo.Petla.P4.IV_R_11_petla
