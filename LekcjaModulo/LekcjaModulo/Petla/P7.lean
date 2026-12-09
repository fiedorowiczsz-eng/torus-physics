/-
# Pętla Lean — partia 7, runda 1

Sprawdzacz Lean dla pozycji z `lean-przejscia/petla-pozycje.json` (partia 7: D-B.24b, D-B.26,
D-B.27, D-B.31b, D-B.32, D-B.33, D-B.38, D-B.44, D-B.46, D-B.51, D-B.52, D-B.58, D-C.2, D-C.3,
D-C.4, D-C.5). Nazwy twierdzeń: ID pozycji z podkreślnikami + `_petla`.
Zasada 11: bez `Float`; arytmetyka dokładna (ℚ w modelu `M_κ`), kąty jako ułamki obrotu
(π = pół obrotu, 2π = pełny obrót), liczby niewymierne tylko jako dokładne wyrażenia z widełkami.
Bez `sorry`, `admit`, `axiom`, `native_decide`; na końcu `#print axioms`.

Twierdzenia:
* `DB_52_petla` — zegar sprzężony ze skrętem w M_pętla: S(2) = 0, S(3) = S(1), S(4) = S(0), S(n+4) = S(n).
* `DB_44_petla` — gdy różnica faz końców nie jest skorelowana (jądro stałe), S = 0.
* `DB_38_info_petla` — M_κ przy κ = 1: wspólna informacja ukrytego stanu i ustawień = 2 − log₂ 3 bitu.
* `DB_32_psi_petla` — ψ(30,5) = log nww(1, …, 30) = log 2 329 089 562 800 ∈ (28,476; 28,477).
* `DB_32_fala_petla` — dla 14,134725 < γ < 14,134726: 1,559 < e^(2π/γ) < 1,561.
* `DB_31b_petla` — dla każdego N niepodzielnego przez 4: σ*(N) = N + 1 ⇔ N pierwsza.
* `DB_31b_warunkowo_petla` (runda 2) — przy wzorze Jacobiego jako założeniu: dla N niepodzielnego przez 4
  r₄(N) = 8(N + 1) ⇔ N pierwsza (część dla wielokrotności 4: `III_09_37_petla` w `Petla/P2.lean`).
* `DC_2_petla` — M(Zf)(s) = ζ(s)·Mf(s) dla Re s > 1, o ile ∫ t^(Re s − 1)|f(t)| dt < ∞.
* `DC_3a_petla`, `DC_3_pole_petla` — profil (x⁴ − 3x²/(2π))e^(−πx²): M(Zf)(s) = s(s−1)/2·Γℝ(s)·ζ(s)/(4π²)
  dla Re s > 1; pole profilu 0.

Pozycje bez twierdzenia (literatura spoza Mathlib, liczby z symulacji bez modelu, numeryka
certyfikowana poza zasięgiem): D-B.24b, D-B.26, D-B.27, D-B.33, D-B.46, D-B.51, D-B.58, D-C.3 (b),
D-C.4, D-C.5 — patrz raport sprawdzacza.
-/
import LekcjaModulo.Petla.P4
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

namespace LekcjaModulo.Petla.P7

section MPetla
open Real MeasureTheory

/-! ## Model M_pętla (kopia definicji i lematów z `Petla/P5.lean`, bez zmian; P5 nie ma zbudowanego .olean) -/

noncomputable def ustA (x : Bool) : ℝ := if x then π / 2 else 0
noncomputable def ustB (y : Bool) : ℝ := if y then 7 * π / 4 else π / 4
noncomputable def odczyt (q c : ℝ) : ℝ := Real.sign (Real.cos (q - c))
noncomputable def ρ (W : ℝ → ℝ) (κ : ℝ) (x y : Bool) (qA qB : ℝ) : ℝ :=
  W (qB - qA) * Real.exp (κ * Real.cos (2 * (qA - ustA x)) + κ * Real.cos (2 * (qB - ustB y)))
noncomputable def calka2 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ qA in (0:ℝ)..2 * π, ∫ qB in (0:ℝ)..2 * π, f qA qB
noncomputable def Ekor (W : ℝ → ℝ) (κ : ℝ) (x y : Bool) : ℝ :=
  calka2 (fun qA qB => ρ W κ x y qA qB * odczyt qA (ustA x) * odczyt qB (ustB y)) /
    calka2 (ρ W κ x y)
def sg (x y : Bool) : ℝ := if x && y then -1 else 1
noncomputable def Sbell (W : ℝ → ℝ) (κ : ℝ) : ℝ := ∑ x : Bool, ∑ y : Bool, sg x y * Ekor W κ x y
noncomputable def Wpierscien (K₁ K₂ : ℝ → ℝ) (Φ Δ : ℝ) : ℝ := K₁ Δ * K₂ (Δ - Φ)
noncomputable def Wtheta (K : ℝ → ℝ) (Φ₁ Φ₂ Δ : ℝ) : ℝ := K Δ * K (Δ - Φ₁) * K (Δ - Φ₂)

/-! ### Całki okresowe: przesunięcie i odbicie -/

lemma calka_przes (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (c : ℝ) :
    ∫ q in (0:ℝ)..2 * π, g (q + c) = ∫ q in (0:ℝ)..2 * π, g q := by
  rw [intervalIntegral.integral_comp_add_right]
  have := hg.intervalIntegral_add_eq c 0
  simpa [add_comm] using this

lemma calka_odb (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (c : ℝ) :
    ∫ q in (0:ℝ)..2 * π, g (c - q) = ∫ q in (0:ℝ)..2 * π, g q := by
  rw [intervalIntegral.integral_comp_sub_left]
  have := hg.intervalIntegral_add_eq (c - 2 * π) 0
  simpa using this

/-- funkcja dwóch faz okresowa w obu (2π). -/
def Okr2 (F : ℝ → ℝ → ℝ) : Prop := (∀ a b, F (a + 2 * π) b = F a b) ∧ (∀ a b, F a (b + 2 * π) = F a b)

/-- zamiana zmiennych `(a, b) ↦ (σa + cA, σ'b + cB)`, σ, σ' = ±1. -/
lemma calka2_zamiana (F : ℝ → ℝ → ℝ) (hF : Okr2 F) (sA sB : Bool) (cA cB : ℝ) :
    calka2 (fun a b => F ((if sA then -a else a) + cA) ((if sB then -b else b) + cB)) = calka2 F := by
  unfold calka2
  have hin : ∀ a', ∫ b in (0:ℝ)..2 * π, F a' ((if sB then -b else b) + cB) =
      ∫ b in (0:ℝ)..2 * π, F a' b := by
    intro a'
    have hp : Function.Periodic (F a') (2 * π) := fun b => hF.2 a' b
    cases sB
    · simpa using calka_przes _ hp cB
    · have := calka_odb _ hp cB
      simpa [neg_add_eq_sub] using this
  simp_rw [hin]
  have hp : Function.Periodic (fun a => ∫ b in (0:ℝ)..2 * π, F a b) (2 * π) := by
    intro a; simp only [hF.1]
  cases sA
  · simpa using calka_przes _ hp cA
  · have := calka_odb _ hp cA
    simpa [neg_add_eq_sub] using this

/-! ### okresowość składników -/

lemma cos2_okr (q c : ℝ) : Real.cos (2 * (q + 2 * π - c)) = Real.cos (2 * (q - c)) := by
  have : 2 * (q + 2 * π - c) = 2 * (q - c) + (2:ℕ) * (2 * π) := by push_cast; ring
  rw [this, Real.cos_add_nat_mul_two_pi]

lemma odczyt_okr (q c : ℝ) : odczyt (q + 2 * π) c = odczyt q c := by
  unfold odczyt
  have : q + 2 * π - c = (q - c) + 2 * π := by ring
  rw [this, Real.cos_add_two_pi]

lemma ρ_okr (W : ℝ → ℝ) (hW : Function.Periodic W (2 * π)) (κ : ℝ) (x y : Bool) :
    Okr2 (ρ W κ x y) := by
  constructor <;> intro a b <;> unfold ρ
  · rw [cos2_okr, show b - (a + 2 * π) = (b - a) - 2 * π by ring, hW.sub_eq]
  · rw [cos2_okr, show b + 2 * π - a = (b - a) + 2 * π by ring, hW]

lemma Okr2_mul (F G : ℝ → ℝ → ℝ) (hF : Okr2 F) (hG : Okr2 G) : Okr2 (fun a b => F a b * G a b) :=
  ⟨fun a b => by simp only [hF.1, hG.1], fun a b => by simp only [hF.2, hG.2]⟩

lemma Okr2_A (c : ℝ) : Okr2 (fun a _ => odczyt a c) := ⟨fun a b => odczyt_okr a c, fun _ _ => rfl⟩
lemma Okr2_B (c : ℝ) : Okr2 (fun _ b => odczyt b c) := ⟨fun _ _ => rfl, fun a b => odczyt_okr b c⟩

/-! ### przesunięcie o pół obrotu odwraca odczyt -/

lemma odczyt_pol (q c : ℝ) : odczyt (q + π) c = - odczyt q c := by
  unfold odczyt
  rw [show q + π - c = (q - c) + π by ring, Real.cos_add_pi, Real.sign_neg]

lemma cos2_pol (q c : ℝ) : Real.cos (2 * (q + π - c)) = Real.cos (2 * (q - c)) := by
  rw [show 2 * (q + π - c) = 2 * (q - c) + 2 * π by ring, Real.cos_add_two_pi]

theorem V_17_9_kopia (W : ℝ → ℝ) (hW : Function.Periodic W (2 * π)) (κ : ℝ) (x y : Bool) :
    calka2 (fun qA qB => ρ W κ x y qA qB * odczyt qA (ustA x)) = 0 := by
  set F := fun qA qB => ρ W κ x y qA qB * odczyt qA (ustA x) with hFdef
  have hF : Okr2 F := Okr2_mul _ _ (ρ_okr W hW κ x y) (Okr2_A _)
  have h := calka2_zamiana F hF false false π π
  have hpt : (fun a b => F ((if false = true then -a else a) + π) ((if false = true then -b else b) + π))
      = fun a b => - F a b := by
    funext a b
    simp only [Bool.false_eq_true, ite_false, hFdef, ρ, odczyt_pol, cos2_pol,
      show b + π - (a + π) = b - a by ring]
    ring
  rw [hpt] at h
  have hneg : calka2 (fun a b => - F a b) = - calka2 F := by
    unfold calka2; simp [intervalIntegral.integral_neg]
  linarith [hneg]


/-! ### warianty zamiany zmiennych -/

lemma calka2_neg (F : ℝ → ℝ → ℝ) (hF : Okr2 F) : calka2 (fun a b => F (-a) (-b)) = calka2 F := by
  simpa using calka2_zamiana F hF true true 0 0

lemma calka2_negpi (F : ℝ → ℝ → ℝ) (hF : Okr2 F) :
    calka2 (fun a b => F (-a) (-b + π)) = calka2 F := by
  simpa using calka2_zamiana F hF true true 0 π

lemma calka2_przB (F : ℝ → ℝ → ℝ) (hF : Okr2 F) : calka2 (fun a b => F a (b + π)) = calka2 F := by
  simpa using calka2_zamiana F hF false false 0 π

lemma calka2_smul (c : ℝ) (F : ℝ → ℝ → ℝ) : calka2 (fun a b => c * F a b) = c * calka2 F := by
  unfold calka2; simp [intervalIntegral.integral_const_mul]

lemma cosper (u v : ℝ) (k : ℤ) (h : u = v + k * (2 * π)) : Real.cos u = Real.cos v := by
  rw [h, Real.cos_add_int_mul_two_pi]

lemma hA_cos (x : Bool) (a : ℝ) : Real.cos (2 * (-a - ustA x)) = Real.cos (2 * (a - ustA x)) := by
  cases x <;> simp only [ustA, Bool.false_eq_true, ite_false, ite_true]
  · rw [← Real.cos_neg]; ring_nf
  · rw [← Real.cos_neg]; exact cosper _ _ 1 (by push_cast; ring)

lemma cosperN (u v : ℝ) (k : ℤ) (h : u = -v + k * (2 * π)) : Real.cos u = Real.cos v := by
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_neg]

lemma hB_cos (y : Bool) (b : ℝ) : Real.cos (2 * (-b - ustB y)) = Real.cos (2 * (b - ustB (!y))) := by
  cases y <;> simp only [ustB, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true]
  · exact cosperN _ _ (-2) (by push_cast; ring)
  · exact cosperN _ _ (-2) (by push_cast; ring)

lemma hB_cos_pi (y : Bool) (b : ℝ) :
    Real.cos (2 * (-b + π - ustB y)) = Real.cos (2 * (b - ustB (!y))) := by
  cases y <;> simp only [ustB, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true]
  · exact cosperN _ _ (-1) (by push_cast; ring)
  · exact cosperN _ _ (-1) (by push_cast; ring)

/-- znak odbicia odczytu A: przy ustawieniu ¼ obrotu odbicie odwraca odczyt. -/
def epsA (x : Bool) : ℝ := if x then -1 else 1

lemma hA_odc (x : Bool) (a : ℝ) : odczyt (-a) (ustA x) = epsA x * odczyt a (ustA x) := by
  unfold odczyt epsA
  cases x <;> simp only [ustA, Bool.false_eq_true, ite_false, ite_true]
  · rw [sub_zero, sub_zero, Real.cos_neg, one_mul]
  · rw [show -a - π / 2 = -(a - π / 2) - π by ring, Real.cos_sub_pi, Real.cos_neg, Real.sign_neg]
    ring

lemma hB_odc (y : Bool) (b : ℝ) : odczyt (-b) (ustB y) = odczyt b (ustB (!y)) := by
  unfold odczyt
  cases y <;> simp only [ustB, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true]
  · exact congrArg Real.sign (cosperN _ _ (-1) (by push_cast; ring))
  · exact congrArg Real.sign (cosperN _ _ (-1) (by push_cast; ring))

lemma hB_odc_pi (y : Bool) (b : ℝ) : odczyt (-b + π) (ustB y) = - odczyt b (ustB (!y)) := by
  unfold odczyt
  rw [← Real.sign_neg, ← Real.cos_add_pi]
  cases y <;> simp only [ustB, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true]
  · exact congrArg Real.sign (cosperN _ _ 0 (by push_cast; ring))
  · exact congrArg Real.sign (cosperN _ _ 0 (by push_cast; ring))

lemma ρ_neg (W W' : ℝ → ℝ) (hW : ∀ Δ, W' (-Δ) = W Δ) (κ : ℝ) (x y : Bool) (a b : ℝ) :
    ρ W' κ x y (-a) (-b) = ρ W κ x (!y) a b := by
  unfold ρ; rw [show -b - -a = -(b - a) by ring, hW, hA_cos, hB_cos]

lemma ρ_negpi (W W' : ℝ → ℝ) (hW : ∀ Δ, W' (π - Δ) = W Δ) (κ : ℝ) (x y : Bool) (a b : ℝ) :
    ρ W' κ x y (-a) (-b + π) = ρ W κ x (!y) a b := by
  unfold ρ; rw [show -b + π - -a = π - (b - a) by ring, hW, hA_cos, hB_cos_pi]

lemma calka2_ρ_okr (W : ℝ → ℝ) (hW : Function.Periodic W (2 * π)) (κ : ℝ) (x y : Bool) :
    Okr2 (fun a b => ρ W κ x y a b * odczyt a (ustA x) * odczyt b (ustB y)) :=
  Okr2_mul _ _ (Okr2_mul _ _ (ρ_okr W hW κ x y) (Okr2_A _)) (Okr2_B _)

lemma Sbell_rozpis (W : ℝ → ℝ) (κ : ℝ) :
    Sbell W κ = Ekor W κ false false + Ekor W κ false true + Ekor W κ true false
      - Ekor W κ true true := by
  unfold Sbell sg; simp only [Fintype.sum_bool, Bool.and_true, Bool.and_false, ite_true,
    Bool.false_eq_true, ite_false]; ring

lemma Wp_okr (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (Φ : ℝ) :
    Function.Periodic (Wpierscien K K Φ) (2 * π) := by
  intro Δ; unfold Wpierscien; rw [hK, show Δ + 2 * π - Φ = (Δ - Φ) + 2 * π by ring, hK]

lemma Wt_okr (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (Φ₁ Φ₂ : ℝ) :
    Function.Periodic (Wtheta K Φ₁ Φ₂) (2 * π) := by
  intro Δ; unfold Wtheta
  rw [hK, show Δ + 2 * π - Φ₁ = (Δ - Φ₁) + 2 * π by ring, hK,
    show Δ + 2 * π - Φ₂ = (Δ - Φ₂) + 2 * π by ring, hK]

theorem V_17_17_kopia (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (hKe : ∀ Δ, K (-Δ) = K Δ)
    (κ : ℝ) :
    (∀ x y, Ekor (Wpierscien K K π) κ x y = 0) ∧
    (∀ Φ, Sbell (Wpierscien K K (Φ + 2 * π)) κ = Sbell (Wpierscien K K Φ) κ) ∧
    (∀ Φ, Sbell (Wpierscien K K (-Φ)) κ = Sbell (Wpierscien K K Φ) κ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    set W := Wpierscien K K π
    set G := fun a b => ρ W κ x y a b * odczyt a (ustA x) * odczyt b (ustB y) with hG
    have hW : ∀ Δ, W (Δ + π) = W Δ := by
      intro Δ; simp only [W, Wpierscien]
      rw [show Δ + π - π = Δ by ring, show Δ + π = (Δ - π) + 2 * π by ring, hK]; ring
    have h := calka2_przB G (calka2_ρ_okr W (Wp_okr K hK π) κ x y)
    have hpt : (fun a b => G a (b + π)) = fun a b => (-1) * G a b := by
      funext a b
      simp only [hG, ρ, odczyt_pol, cos2_pol, show b + π - a = (b - a) + π by ring, hW]
      ring
    rw [hpt, calka2_smul] at h
    have h0 : calka2 G = 0 := by linarith
    unfold Ekor; rw [show (fun qA qB => ρ W κ x y qA qB * odczyt qA (ustA x) * odczyt qB (ustB y))
      = G from rfl, h0, zero_div]
  · intro Φ
    have : Wpierscien K K (Φ + 2 * π) = Wpierscien K K Φ := by
      funext Δ; unfold Wpierscien; rw [show Δ - (Φ + 2 * π) = (Δ - Φ) - 2 * π by ring, hK.sub_eq]
    rw [this]
  · intro Φ
    have hW : ∀ Δ, Wpierscien K K (-Φ) (-Δ) = Wpierscien K K Φ Δ := by
      intro Δ; unfold Wpierscien
      rw [hKe, show -Δ - -Φ = -(Δ - Φ) by ring, hKe]
    have hE : ∀ x y, Ekor (Wpierscien K K (-Φ)) κ x y = epsA x * Ekor (Wpierscien K K Φ) κ x (!y) := by
      intro x y
      have hN := calka2_neg _ (calka2_ρ_okr _ (Wp_okr K hK (-Φ)) κ x y)
      have hD := calka2_neg _ (ρ_okr _ (Wp_okr K hK (-Φ)) κ x y)
      have e1 : (fun a b => ρ (Wpierscien K K (-Φ)) κ x y (-a) (-b) * odczyt (-a) (ustA x) *
          odczyt (-b) (ustB y)) = fun a b => epsA x *
          (ρ (Wpierscien K K Φ) κ x (!y) a b * odczyt a (ustA x) * odczyt b (ustB (!y))) := by
        funext a b; rw [ρ_neg _ _ hW, hA_odc, hB_odc]; ring
      have e2 : (fun a b => ρ (Wpierscien K K (-Φ)) κ x y (-a) (-b)) =
          ρ (Wpierscien K K Φ) κ x (!y) := by
        funext a b; rw [ρ_neg _ _ hW]
      rw [e1, calka2_smul] at hN
      rw [e2] at hD
      unfold Ekor; rw [← hN, ← hD]; ring
    rw [Sbell_rozpis, Sbell_rozpis, hE, hE, hE, hE]
    simp only [epsA, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]; ring


theorem DB_52_petla (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (hKe : ∀ Δ, K (-Δ) = K Δ)
    (κ : ℝ) :
    let S : ℝ → ℝ := fun n => Sbell (Wpierscien K K (n * (π / 2))) κ
    S 2 = 0 ∧ S 3 = S 1 ∧ S 4 = S 0 ∧ ∀ n : ℕ, S (n + 4) = S n := by
  intro S
  obtain ⟨h0, hper, hpar⟩ := V_17_17_kopia K hK hKe κ
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Sbell (Wpierscien K K (2 * (π / 2))) κ = 0
    rw [show (2 : ℝ) * (π / 2) = π by ring]
    unfold Sbell; simp [h0]
  · show Sbell (Wpierscien K K (3 * (π / 2))) κ = Sbell (Wpierscien K K (1 * (π / 2))) κ
    rw [show (3 : ℝ) * (π / 2) = -(1 * (π / 2)) + 2 * π by ring, hper, hpar]
  · show Sbell (Wpierscien K K (4 * (π / 2))) κ = Sbell (Wpierscien K K (0 * (π / 2))) κ
    rw [show (4 : ℝ) * (π / 2) = 0 * (π / 2) + 2 * π by ring, hper]
  · intro n
    show Sbell (Wpierscien K K (((n : ℝ) + 4) * (π / 2))) κ = Sbell (Wpierscien K K (n * (π / 2))) κ
    rw [show ((n : ℝ) + 4) * (π / 2) = n * (π / 2) + 2 * π by ring, hper]

/-- D-B.44 (ii): gdy różnica faz końców nie jest skorelowana (jądro `W` stałe), każda korelacja
znika, więc `S = 0`; przesunięcie `q_A` o pół obrotu odwraca odczyt w A, a wagi nie zmienia. -/
theorem DB_44_petla (c κ : ℝ) :
    (∀ x y, Ekor (fun _ => c) κ x y = 0) ∧ Sbell (fun _ => c) κ = 0 := by
  have hE : ∀ x y, Ekor (fun _ => c) κ x y = 0 := by
    intro x y
    set W : ℝ → ℝ := fun _ => c
    have hWp : Function.Periodic W (2 * π) := fun _ => rfl
    set G := fun a b => ρ W κ x y a b * odczyt a (ustA x) * odczyt b (ustB y) with hG
    have h := calka2_zamiana G (calka2_ρ_okr W hWp κ x y) false false π 0
    have hpt : (fun a b => G ((if false = true then -a else a) + π)
        ((if false = true then -b else b) + 0)) = fun a b => (-1) * G a b := by
      funext a b
      simp only [Bool.false_eq_true, ite_false, add_zero, hG, ρ, W, odczyt_pol, cos2_pol]
      ring
    rw [hpt, calka2_smul] at h
    have h0 : calka2 G = 0 := by linarith
    unfold Ekor
    rw [show (fun qA qB => ρ W κ x y qA qB * odczyt qA (ustA x) * odczyt qB (ustB y)) = G from rfl,
      h0, zero_div]
  exact ⟨hE, by unfold Sbell; simp [hE]⟩

end MPetla

section MKappa
open Real

/-- iloczyn znaków w wadze historii `M_κ`. -/
def tAB (x y : Bool) (k : Fin 16) : ℤ := P4.sg x y * P4.lA x k * P4.lB y k

lemma tAB_pm (x y : Bool) (k : Fin 16) : tAB x y k = 1 ∨ tAB x y k = -1 := by
  revert x y k; decide

lemma tAB_licz (k : Fin 16) :
    (∑ x : Bool, ∑ y : Bool, if tAB x y k = 1 then (1 : ℕ) else 0) = 3 := by
  revert k; decide

lemma wg_unif1 (x y : Bool) (k : Fin 16) :
    P4.wg P4.unif 1 x y k = if tAB x y k = 1 then 1 / 8 else 0 := by
  have h : ((P4.sg x y : ℚ) * (P4.lA x k : ℚ) * (P4.lB y k : ℚ)) = (tAB x y k : ℚ) := by
    simp [tAB]
  unfold P4.wg P4.unif
  rw [show (1 : ℚ) + 1 * (P4.sg x y : ℚ) * (P4.lA x k : ℚ) * (P4.lB y k : ℚ)
      = 1 + (tAB x y k : ℚ) by rw [← h]; ring]
  rcases tAB_pm x y k with h1 | h1 <;> rw [h1] <;> norm_num

lemma suma_wg_unif1 (x y : Bool) : ∑ k, P4.wg P4.unif 1 x y k = 3 / 2 := by
  rw [P4.suma_wg, P4.unif_sum, P4.unif_AB]
  cases x <;> cases y <;> simp [P4.sg] <;> norm_num

/-- **D-B.38** (rozdz. 14, dodatek B): w modelu `M_κ` przy `κ = 1` (źródło równomierne, cztery pary
ustawień po ¼) wspólna informacja ukrytego stanu `k` i pary ustawień `(x, y)` wynosi dokładnie
`2 − log₂ 3` bitu. -/
theorem DB_38_info_petla :
    let P : Bool → Bool → Fin 16 → ℝ := fun x y k =>
      (1 / 4) * ((P4.wg P4.unif 1 x y k : ℝ) / ∑ k', (P4.wg P4.unif 1 x y k' : ℝ))
    let Pk : Fin 16 → ℝ := fun k => ∑ x, ∑ y, P x y k
    (∑ x, ∑ y, ∑ k, P x y k * Real.logb 2 (P x y k / ((1 / 4) * Pk k))) = 2 - Real.logb 2 3 := by
  intro P Pk
  have hS : ∀ x y, ∑ k', (P4.wg P4.unif 1 x y k' : ℝ) = 3 / 2 := by
    intro x y
    rw [← Rat.cast_sum, suma_wg_unif1]; norm_num
  have hP : ∀ x y k, P x y k = if tAB x y k = 1 then 1 / 48 else 0 := by
    intro x y k
    simp only [P]
    rw [hS x y, wg_unif1]
    split_ifs <;> norm_num
  have hPk : ∀ k, Pk k = 1 / 16 := by
    intro k
    simp only [Pk, hP]
    have h := tAB_licz k
    have : (∑ x : Bool, ∑ y : Bool, if tAB x y k = 1 then (1 / 48 : ℝ) else 0) =
        (1 / 48) * ((∑ x : Bool, ∑ y : Bool, if tAB x y k = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      simp only [Finset.mul_sum]
      congr 1; funext x; congr 1; funext y; split_ifs <;> norm_num
    rw [this, h]; norm_num
  have hterm : ∀ x y k, P x y k * Real.logb 2 (P x y k / ((1 / 4) * Pk k)) =
      (Real.logb 2 (4 / 3) / 48) * ((if tAB x y k = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    intro x y k
    rw [hPk, hP]
    split_ifs
    · norm_num; ring_nf
    · simp
  simp only [hterm]
  have hc : (∑ x : Bool, ∑ y : Bool, ∑ k : Fin 16, if tAB x y k = 1 then (1 : ℕ) else 0) = 48 := by
    decide
  have hsum : (∑ x : Bool, ∑ y : Bool, ∑ k : Fin 16,
      (Real.logb 2 (4 / 3) / 48) * ((if tAB x y k = 1 then (1 : ℕ) else 0 : ℕ) : ℝ)) =
      (Real.logb 2 (4 / 3) / 48) *
        ((∑ x : Bool, ∑ y : Bool, ∑ k : Fin 16, if tAB x y k = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast; simp only [Finset.mul_sum]
  rw [hsum, hc]
  push_cast
  rw [Real.logb_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

end MKappa

section Schodki
open Real Finset

lemma nww30 : (Finset.Icc 1 30).lcm id = 2329089562800 := by decide

lemma exp_dol : Real.exp (28476 / 1000) < 2329089562800 := by
  have h1 : Real.exp (28476 / 1000) = Real.exp 1 ^ 28 * Real.exp (476 / 1000) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have h2 : Real.exp 1 ^ 28 < (2.7182818286 : ℝ) ^ 28 := by
    gcongr; exact Real.exp_one_lt_d9
  have h3 := Real.exp_bound' (x := 476 / 1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  have h4 : (∑ m ∈ Finset.range 10, (476 / 1000 : ℝ) ^ m / m.factorial) +
      (476 / 1000 : ℝ) ^ 10 * (10 + 1) / (Nat.factorial 10 * 10) < 16097 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [h1]
  calc Real.exp 1 ^ 28 * Real.exp (476 / 1000)
      < (2.7182818286 : ℝ) ^ 28 * (16097 / 10000) := by
        apply mul_lt_mul h2 (by linarith) (Real.exp_pos _) (by positivity)
    _ < 2329089562800 := by norm_num

lemma exp_gor : (2329089562800 : ℝ) < Real.exp (28477 / 1000) := by
  have h1 : Real.exp (28477 / 1000) = Real.exp 1 ^ 28 * Real.exp (477 / 1000) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 28 < Real.exp 1 ^ 28 := by
    gcongr; exact Real.exp_one_gt_d9
  have h3 := Real.sum_le_exp_of_nonneg (x := 477 / 1000) (by norm_num) 10
  have h4 : (16112 / 10000 : ℝ) < ∑ i ∈ Finset.range 10, (477 / 1000 : ℝ) ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [h1]
  calc (2329089562800 : ℝ) < (2.7182818283 : ℝ) ^ 28 * (16112 / 10000) := by norm_num
    _ < Real.exp 1 ^ 28 * Real.exp (477 / 1000) := by
        apply mul_lt_mul h2 (by linarith) (by norm_num) (by positivity)

/-- **D-B.32** (część sprawdzalna, rozdz. 11): schodki przy x = 30,5 to dokładnie
ψ(30,5) = log nww(1, …, 30) = log 2 329 089 562 800, a ta liczba leży w (28,476; 28,477). -/
theorem DB_32_psi_petla :
    (Finset.Icc 1 30).lcm id = 2329089562800 ∧
    Chebyshev.psi (61 / 2) = Real.log 2329089562800 ∧
    (28476 / 1000 : ℝ) < Real.log 2329089562800 ∧ Real.log 2329089562800 < 28477 / 1000 := by
  refine ⟨nww30, ?_, ?_, ?_⟩
  · have hf : ⌊(61 / 2 : ℝ)⌋₊ = 30 := by
      rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [Chebyshev.psi_eq_psi_coe_floor, hf, Chebyshev.psi_eq_log_lcmUpto, Nat.lcmUpto,
      nww30]
    norm_num
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact exp_dol
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact exp_gor

/-- D-B.32, wiersz „≈ 1,56-krotny wzrost x”: dla każdego γ z widełek literaturowych pierwszego zera
dzety, 14,134725 < γ < 14,134726, mamy 1,559 < e^(2π/γ) < 1,561. -/
theorem DB_32_fala_petla (γ : ℝ) (h1 : 14134725 / 1000000 < γ) (h2 : γ < 14134726 / 1000000) :
    1559 / 1000 < Real.exp (2 * π / γ) ∧ Real.exp (2 * π / γ) < 1561 / 1000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hγ : 0 < γ := by linarith
  have hx1 : (4445 / 10000 : ℝ) < 2 * π / γ := by
    rw [lt_div_iff₀ hγ]; nlinarith
  have hx2 : 2 * π / γ < (4446 / 10000 : ℝ) := by
    rw [div_lt_iff₀ hγ]; nlinarith
  constructor
  · have h3 := Real.sum_le_exp_of_nonneg (x := 4445 / 10000) (by norm_num) 8
    have h4 : (1559 / 1000 : ℝ) < ∑ i ∈ Finset.range 8, (4445 / 10000 : ℝ) ^ i / i.factorial := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le h4 (h3.trans (Real.exp_le_exp.2 hx1.le))
  · have h3 := Real.exp_bound' (x := 4446 / 10000) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    have h4 : (∑ m ∈ Finset.range 8, (4446 / 10000 : ℝ) ^ m / m.factorial) +
        (4446 / 10000 : ℝ) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8) < 1561 / 1000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact lt_of_le_of_lt (Real.exp_le_exp.2 hx2.le) (lt_of_le_of_lt h3 h4)

end Schodki

section Jacobi

/-- σ*(N): suma dzielników N niepodzielnych przez 4 (jak `P2.sigmaStar`). -/
def sigmaStar (N : ℕ) : ℕ := ∑ d ∈ N.divisors.filter (fun d => ¬ 4 ∣ d), d

/-- **D-B.31b** (rozdz. 9), część „dla N niepodzielnych przez 4 wprost”: dla każdego N
niepodzielnego przez 4 (bez górnej granicy) σ*(N) = N + 1 dokładnie wtedy, gdy N jest pierwsza. -/
theorem DB_31b_petla (N : ℕ) (h4 : ¬ 4 ∣ N) : sigmaStar N = N + 1 ↔ N.Prime := by
  constructor
  · intro h
    have hfilter : N.divisors.filter (fun d => ¬ 4 ∣ d) = N.divisors := by
      apply Finset.filter_true_of_mem
      intro d hd h4d
      exact h4 (dvd_trans h4d (Nat.dvd_of_mem_divisors hd))
    unfold sigmaStar at h
    rw [hfilter, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    exact Nat.sum_properDivisors_eq_one_iff_prime.1 (by omega)
  · intro hp
    unfold sigmaStar
    rw [hp.divisors]
    have h1 : (1 : ℕ) ≠ N := hp.one_lt.ne
    rw [Finset.filter_insert, if_pos (by norm_num), Finset.filter_singleton, if_pos h4,
      Finset.sum_insert (by simpa using h1), Finset.sum_singleton]
    omega

/-- Liczba punktów kratki ℤ⁴ na „sferze” `a² + b² + c² + d² = N` (kopia z `Czesc3.lean`). -/
def r4 (N : ℕ) : ℕ :=
  let B := Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)
  ((B ×ˢ B ×ˢ B ×ˢ B).filter
    (fun p : ℤ × ℤ × ℤ × ℤ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = N)).card

/-- **D-B.31b** (runda 2), krok „stąd” przeniesiony na punkty kratki: przy wzorze Jacobiego (1834)
jako założeniu `hJ` (r₄(N) = 8·σ*(N), poza Mathlib) dla każdego N niepodzielnego przez 4,
bez górnej granicy, liczba punktów wynosi 8(N + 1) dokładnie wtedy, gdy N jest pierwsza. -/
theorem DB_31b_warunkowo_petla (hJ : ∀ N, 1 ≤ N → r4 N = 8 * sigmaStar N)
    (N : ℕ) (h4 : ¬ 4 ∣ N) : r4 N = 8 * (N + 1) ↔ N.Prime := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd (dvd_zero 4) h4
    · exact h
  rw [hJ N hN, ← DB_31b_petla N h4]
  omega

end Jacobi

section Mellin
open MeasureTheory Set Real

/-- suma skal: `Zf(x) = f(x) + f(2x) + f(3x) + …`. -/
noncomputable def Z (f : ℝ → ℂ) (x : ℝ) : ℂ := ∑' n : ℕ, f ((n + 1 : ℝ) * x)

lemma calka_norm_skala (f : ℝ → ℂ) (σ : ℝ) (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), t ^ (σ - 1) * ‖f (b * t)‖ =
      b ^ (-σ) * ∫ t in Ioi (0:ℝ), t ^ (σ - 1) * ‖f t‖ := by
  have h1 : ∀ t ∈ Ioi (0:ℝ), t ^ (σ - 1) * ‖f (b * t)‖ =
      b ^ (1 - σ) * ((b * t) ^ (σ - 1) * ‖f (b * t)‖) := by
    intro t ht
    rw [Real.mul_rpow hb.le (le_of_lt ht), ← mul_assoc, ← mul_assoc, ← Real.rpow_add hb]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u => u ^ (σ - 1) * ‖f u‖) 0 hb, mul_zero, smul_eq_mul,
    ← mul_assoc]
  congr 1
  rw [show -σ = (1 - σ) + (-1) by ring, Real.rpow_add hb, Real.rpow_neg_one]

/-- **D-C.2** (dodatek C, krok 2): odczyt Mellina sumy skal to dzeta razy odczyt profilu,
`M(Zf)(s) = ζ(s)·Mf(s)`, dla każdego `s` o części rzeczywistej > 1, o ile odczyt profilu wziętego
bez znaku, `∫₀^∞ t^(Re s − 1)·|f(t)| dt`, jest skończony. -/
theorem DC_2_petla (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (s : ℂ) (hs : 1 < s.re)
    (hint : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * ‖f t‖) (Ioi 0)) :
    mellin (Z f) s = riemannZeta s * mellin f s := by
  -- zbieżność odczytu profilu
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t)
      (volume.restrict (Ioi 0)) :=
    ((Complex.measurable_ofReal.pow_const _).aestronglyMeasurable).smul hf
  have hmc : MellinConvergent f s := by
    refine Integrable.mono' hint hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  set F : ℕ → ℝ → ℂ := fun n t => (t : ℂ) ^ (s - 1) • f ((n + 1 : ℝ) * t) with hF
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℝ) := fun n => by positivity
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    (MellinConvergent.comp_mul_left (f := f) (s := s) (hpos n)).2 hmc
  have hFnorm : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ =
      ((n + 1 : ℝ)) ^ (-s.re) * ∫ t in Ioi (0:ℝ), t ^ (s.re - 1) * ‖f t‖ := by
    intro n
    rw [← calka_norm_skala f s.re _ (hpos n)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hF, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re]
  have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ := by
    simp only [hFnorm]
    refine Summable.mul_right _ ?_
    have : Summable fun n : ℕ => (n : ℝ) ^ (-s.re) :=
      Real.summable_nat_rpow.2 (by linarith)
    exact (summable_nat_add_iff 1).2 this |>.congr fun n => by push_cast; ring_nf
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • Z f t = ∑' n, F n t := by
    intro t
    simp only [Z, hF, smul_eq_mul, tsum_mul_left]
  have hterm : ∀ n, ∫ t in Ioi (0:ℝ), F n t =
      (((n : ℂ) + 1) ^ s)⁻¹ * mellin f s := by
    intro n
    have := mellin_comp_mul_left f s (hpos n)
    simp only [mellin] at this
    rw [hF]; dsimp only
    rw [this, smul_eq_mul, Complex.cpow_neg]
    push_cast; rfl
  calc mellin (Z f) s = ∫ t in Ioi (0:ℝ), ∑' n, F n t := by
        simp only [mellin, hpt]
    _ = ∑' n, ∫ t in Ioi (0:ℝ), F n t := (integral_tsum_of_summable_integral_norm hFint hsum).symm
    _ = ∑' n : ℕ, (((n : ℂ) + 1) ^ s)⁻¹ * mellin f s := by simp only [hterm]
    _ = riemannZeta s * mellin f s := by
        rw [tsum_mul_right, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
        simp only [one_div]

/-- garb Gaussa `e^(−π t²)` (wartości zespolone). -/
noncomputable def gauss (t : ℝ) : ℂ := (Real.exp (-π * t ^ 2) : ℝ)

/-- profil z dodatku C: `(x⁴ − 3x²/(2π))·e^(−πx²)`. -/
noncomputable def prof (x : ℝ) : ℂ := ((x ^ 4 - 3 * x ^ 2 / (2 * π)) * Real.exp (-π * x ^ 2) : ℝ)

lemma mellin_gauss (w : ℂ) (hw : 0 < w.re) : mellin gauss w = Complex.Gammaℝ w / 2 := by
  set G : ℝ → ℂ := fun t => (Real.exp (-π * t) : ℝ) with hG
  have hGm : mellin G (w / 2) = Complex.Gammaℝ w := by
    have h := hasSum_mellin_pi_mul_sq (ι := Unit) (a := fun _ => 1) (r := fun _ => 1) (F := G)
      (s := w) hw (fun t _ => by
        convert hasSum_fintype (fun _ : Unit => (G t)) using 1
        · funext i; simp [hG]
        · simp) (by simpa using (Summable.of_finite : Summable fun _ : Unit => (1 : ℝ)))
    have := h.unique (hasSum_fintype _)
    simpa using this
  have hcomp : gauss = fun t => G (t ^ (2 : ℝ)) := by
    funext t; simp only [gauss, hG, Real.rpow_two]
  rw [hcomp, mellin_comp_rpow G w 2]
  have h2 : w / ((2 : ℝ) : ℂ) = w / 2 := by push_cast; ring
  rw [h2, hGm, abs_two, Complex.real_smul]
  push_cast; ring

lemma gauss_conv (w : ℂ) (hw : 0 < w.re) : MellinConvergent gauss w := by
  by_contra h
  have h0 : mellin gauss w = 0 := integral_undef h
  rw [mellin_gauss w hw] at h0
  exact Complex.Gammaℝ_ne_zero_of_re_pos hw (by simpa using h0)

lemma prof_eq : prof = fun t : ℝ => (t : ℂ) ^ (4 : ℂ) • gauss t -
    ((3 / (2 * π) : ℝ) : ℂ) • ((t : ℂ) ^ (2 : ℂ) • gauss t) := by
  funext t
  have h4 : (t : ℂ) ^ (4 : ℂ) = ((t ^ 4 : ℝ) : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  have h2 : (t : ℂ) ^ (2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  simp only [prof, gauss, h4, h2, smul_eq_mul]
  push_cast
  ring

lemma mellin_prof (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent prof s ∧
      mellin prof s = s * (s - 1) / (4 * (π : ℂ) ^ 2) * (Complex.Gammaℝ s / 2) := by
  have hA : MellinConvergent (fun t => (t : ℂ) ^ (4 : ℂ) • gauss t) s :=
    MellinConvergent.cpow_smul.2 (gauss_conv _ (by simp; linarith))
  have hB : MellinConvergent (fun t => (t : ℂ) ^ (2 : ℂ) • gauss t) s :=
    MellinConvergent.cpow_smul.2 (gauss_conv _ (by simp; linarith))
  have hB' := hB.const_smul (((3 / (2 * π) : ℝ) : ℂ))
  have hsub := hasMellin_sub hA hB'
  rw [← prof_eq] at hsub
  refine ⟨hsub.1, ?_⟩
  rw [hsub.2, mellin_cpow_smul, mellin_const_smul, mellin_cpow_smul,
    mellin_gauss _ (by simp; linarith), mellin_gauss _ (by simp; linarith)]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hs0 : s / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1 : s / 2 + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e4 : Complex.Gammaℝ (s + 4) =
      Complex.Gammaℝ s * ((π : ℂ)⁻¹ * (π : ℂ)⁻¹) * ((s / 2 + 1) * (s / 2)) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show -(s + 4) / 2 = -s / 2 + ((-1) + (-1)) by ring, Complex.cpow_add _ _ hπ,
      Complex.cpow_add _ _ hπ, Complex.cpow_neg_one,
      show (s + 4) / 2 = (s / 2 + 1) + 1 by ring, Complex.Gamma_add_one _ hs1,
      Complex.Gamma_add_one _ hs0]
    ring
  have e2 : Complex.Gammaℝ (s + 2) = Complex.Gammaℝ s * (π : ℂ)⁻¹ * (s / 2) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show -(s + 2) / 2 = -s / 2 + (-1) by ring, Complex.cpow_add _ _ hπ, Complex.cpow_neg_one,
      show (s + 2) / 2 = s / 2 + 1 by ring, Complex.Gamma_add_one _ hs0]
    ring
  rw [e4, e2]
  have hpi2 : (π : ℂ) ^ 2 * ((π : ℂ)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  push_cast
  field_simp
  linear_combination (-12 * s.Gammaℝ * s) * hpi2

/-- **D-C.3 (a)** (dodatek C): dla profilu `f(x) = (x⁴ − 3x²/(2π))·e^(−πx²)` i każdego `s`
o części rzeczywistej > 1 odczyt sumy skal to `s(s − 1)/2 · π^(−s/2)Γ(s/2) · ζ(s) / (4π²)`,
czyli `ξ(s)/(4π²)` z rozdz. 10 (ξ(s) = ½ s(s − 1) π^(−s/2) Γ(s/2) ζ(s)). Pole profilu
(odczyt w s = 1) wynosi 0. -/
theorem DC_3a_petla (s : ℂ) (hs : 1 < s.re) :
    mellin (Z prof) s =
      s * (s - 1) / 2 * Complex.Gammaℝ s * riemannZeta s / (4 * (π : ℂ) ^ 2) := by
  have hs0 : 0 < s.re := by linarith
  obtain ⟨hconv, hval⟩ := mellin_prof s hs0
  have hmeas : AEStronglyMeasurable prof (volume.restrict (Ioi 0)) := by
    apply Continuous.aestronglyMeasurable
    unfold prof; fun_prop
  have hint : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * ‖prof t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun (f := fun t : ℝ => ‖(t : ℂ) ^ (s - 1) • prof t‖) hconv.norm
      (fun t ht => ?_) measurableSet_Ioi
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re]
  rw [DC_2_petla prof hmeas s hs hint, hval]
  ring

/-- D-C.3: profil ma pole zero, `∫₀^∞ f = 0` (to odczyt Mellina w `s = 1`). -/
theorem DC_3_pole_petla : ∫ x in Ioi (0:ℝ), prof x = 0 := by
  have h := (mellin_prof 1 (by simp)).2
  simp only [sub_self, mul_zero, zero_div, zero_mul] at h
  simpa [mellin] using h

end Mellin

end LekcjaModulo.Petla.P7

#print axioms LekcjaModulo.Petla.P7.DB_52_petla
#print axioms LekcjaModulo.Petla.P7.DB_44_petla
#print axioms LekcjaModulo.Petla.P7.DB_38_info_petla
#print axioms LekcjaModulo.Petla.P7.DB_32_psi_petla
#print axioms LekcjaModulo.Petla.P7.DB_32_fala_petla
#print axioms LekcjaModulo.Petla.P7.DB_31b_petla
#print axioms LekcjaModulo.Petla.P7.DB_31b_warunkowo_petla
#print axioms LekcjaModulo.Petla.P7.DC_2_petla
#print axioms LekcjaModulo.Petla.P7.DC_3a_petla
#print axioms LekcjaModulo.Petla.P7.DC_3_pole_petla
