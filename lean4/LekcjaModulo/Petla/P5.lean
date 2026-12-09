/-
# Pętla Lean — partia 5, runda 1

Sprawdzacz Lean dla pozycji z `lean-przejscia/petla-pozycje.json` (partia 5: V-17.9, V-17.11,
V-17.17, V-17.21, V-17.24, V-17.25, V-17.26, V-17.27, V-17.29, V-17.31, V-18.6a, V-18.20, V-18.24,
V-R.10, E-4). Nazwy twierdzeń: ID pozycji z podkreślnikami + `_petla`.
Zasada 11: bez `Float`; kąty jako ułamki obrotu (π = pół obrotu, 2π = pełny obrót), liczby
niewymierne tylko jako dokładne wyrażenia (√21/14, 18 − 6√7, arctan(√3/5)).
Bez `sorry`, `admit`, `axiom`, `native_decide`; na końcu `#print axioms`.

MODEL M_pętla (dodatek B, rozdz. 17; T9 „eksperyment holonomii”, rekonstrukcja ⚙): fazy końcowe
`q_A, q_B` na okręgu, waga historii `ρ = W(q_B − q_A)·exp[κ cos 2(q_A − a_x) + κ cos 2(q_B − b_y)]`,
`W` = iloczyn jąder dróg (pierścień `K(Δ)K(Δ − Φ)`, theta `K(Δ)K(Δ − Φ₁)K(Δ − Φ₂)`), odczyt
`sign cos(q − ustawienie)`, ustawienia `a ∈ {0, ¼}`, `b ∈ {⅛, ⅞}` obrotu.

Runda 2: most model Θ_L ↔ sieć w obie strony (`V_17_25_most`, `V_17_25_most_odwr`), liczności
L = 2, 3 (`V_17_25_L23`, `V_17_25_jeden`), stan zapisany jako dołek sieci 17 węzłów
(`V_17_27_dolek`), krok spływania nie podnosi energii (`V_17_27_splyw`), ósemka z informacją
zero (`V_R_10_osemka`), koniunkcja `V_R_10_r2`.

Runda 3: liczności L = 4, 5, 6, 8 (`V_17_25_licznosci`: 7, 13, 13, 31; metoda: parametryzacja
parą liczników obiegów (k₁, k₂), ścisła monotoniczność Σ sin na przedziale dopuszczalnym, znak na
końcach przedziału), stabilność Lapunowa dołka dla spływania w dowolnej spójnej sieci
(`V_17_25_lapunow`) i dla stanu zapisanego w thecie 17 węzłów (`V_17_27_lapunow`).

Pozycje bez pełnego twierdzenia (runda 1): V-17.25 (liczności 1, 1, 7, 13, 13, 31 — tylko trwałość),
V-17.27 (prądy i energia tak; lemat przepływu nie), V-17.31 i V-18.24 (liczby z symulacji,
model zrekonstruowany ⚙), E-4 (Jacobi dla wszystkich N, poza Mathlib) — patrz raport sprawdzacza.
-/
import LekcjaModulo.Czesc5
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Basic.Real.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

open Real MeasureTheory Filter Topology

namespace LekcjaModulo.Petla.P5

/-! ## Model M_pętla: symetrie całek (V-17.9, V-17.17, V-17.21) -/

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

theorem V_17_9_petla (W : ℝ → ℝ) (hW : Function.Periodic W (2 * π)) (κ : ℝ) (x y : Bool) :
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

theorem V_17_17_petla (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (hKe : ∀ Δ, K (-Δ) = K Δ)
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

theorem V_17_21_petla (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (hKe : ∀ Δ, K (-Δ) = K Δ)
    (κ : ℝ) : Sbell (Wtheta K (π / 2) π) κ = 0 := by
  set W := Wtheta K (π / 2) π
  have hW : ∀ Δ, W (π - Δ) = W Δ := by
    intro Δ; simp only [W, Wtheta]
    rw [show π - Δ = -(Δ - π) by ring, hKe, show -(Δ - π) - π / 2 = -(Δ - π / 2) by ring, hKe,
      show -(Δ - π) - π = -Δ by ring, hKe]; ring
  have hE : ∀ x y, Ekor W κ x y = - epsA x * Ekor W κ x (!y) := by
    intro x y
    have hN := calka2_negpi _ (calka2_ρ_okr _ (Wt_okr K hK (π / 2) π) κ x y)
    have hD := calka2_negpi _ (ρ_okr _ (Wt_okr K hK (π / 2) π) κ x y)
    have e1 : (fun a b => ρ W κ x y (-a) (-b + π) * odczyt (-a) (ustA x) *
        odczyt (-b + π) (ustB y)) = fun a b => (- epsA x) *
        (ρ W κ x (!y) a b * odczyt a (ustA x) * odczyt b (ustB (!y))) := by
      funext a b; rw [ρ_negpi _ _ hW, hA_odc, hB_odc_pi]; ring
    have e2 : (fun a b => ρ W κ x y (-a) (-b + π)) = ρ W κ x (!y) := by
      funext a b; rw [ρ_negpi _ _ hW]
    rw [e1, calka2_smul] at hN
    rw [e2] at hD
    unfold Ekor; rw [← hN, ← hD]; ring
  rw [Sbell_rozpis, hE false false, hE true false]
  simp only [epsA, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]; ring

/-! ## Rozkład skrętów thety (V-17.24) -/

/-! ### Rozkład skrętów thety (V-17.24) -/

noncomputable def Zth (K : ℝ → ℝ) (Φ₁ Φ₂ : ℝ) : ℝ := ∫ Δ in (0:ℝ)..2 * π, Wtheta K Φ₁ Φ₂ Δ

noncomputable def infoWsp (P : Bool → Bool → ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * Real.logb 2 (P i j / ((P i true + P i false) * (P true j + P false j)))

/-- nierówność Gibbsa dla jednego wyrazu: `x − q ≤ x log(x/q)`, ściśle gdy `x ≠ q`. -/
lemma gibbs1 (x q : ℝ) (hx : 0 < x) (hq : 0 < q) : x - q ≤ x * Real.log (x / q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hx)
  have e : Real.log (x / q) = - Real.log (q / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * (q / x - 1) = q - x := by field_simp
  nlinarith

lemma gibbs1_lt (x q : ℝ) (hx : 0 < x) (hq : 0 < q) (hne : q / x ≠ 1) :
    x - q < x * Real.log (x / q) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hq hx) hne
  have e : Real.log (x / q) = - Real.log (q / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * (q / x - 1) = q - x := by field_simp
  nlinarith

lemma info_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a + 3 * b = 1) (hab : b < a) :
    0 < infoWsp (fun i j => if (i || j) then b else a) := by
  unfold infoWsp
  simp only [Fintype.sum_bool, Bool.or_true, Bool.true_or, Bool.or_false, ite_true,
    Bool.false_eq_true, ite_false]
  simp only [Real.logb]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := gibbs1_lt b ((b + b) * (b + b)) hb (by positivity) (by
    intro h; field_simp at h; nlinarith)
  have h2 := gibbs1 b ((b + b) * (b + a)) hb (by positivity)
  have h3 := gibbs1 b ((b + a) * (b + b)) hb (by positivity)
  have h4 := gibbs1 a ((b + a) * (b + a)) ha (by positivity)
  have hsum : (b - (b + b) * (b + b)) + (b - (b + b) * (b + a)) + (b - (b + a) * (b + b))
      + (a - (b + a) * (b + a)) = 0 := by
    have : a = 1 - 3 * b := by linarith
    subst this; ring
  have key : 0 < b * Real.log (b / ((b + b) * (b + b))) + b * Real.log (b / ((b + b) * (b + a)))
      + (b * Real.log (b / ((b + a) * (b + b))) + a * Real.log (a / ((b + a) * (b + a)))) := by
    linarith
  have : b * (Real.log (b / ((b + b) * (b + b))) / Real.log 2) +
      b * (Real.log (b / ((b + b) * (b + a))) / Real.log 2) +
      (b * (Real.log (b / ((b + a) * (b + b))) / Real.log 2) +
        a * (Real.log (a / ((b + a) * (b + a))) / Real.log 2)) =
      (b * Real.log (b / ((b + b) * (b + b))) + b * Real.log (b / ((b + b) * (b + a)))
      + (b * Real.log (b / ((b + a) * (b + b))) + a * Real.log (a / ((b + a) * (b + a))))) /
        Real.log 2 := by ring
  rw [this]; exact div_pos key hl2

theorem V_17_24_petla (K : ℝ → ℝ) (hK : Function.Periodic K (2 * π)) (hKe : ∀ Δ, K (-Δ) = K Δ)
    (hK0 : ∀ Δ, 0 < K Δ) (hKc : Continuous K) :
    Zth K 0 (π / 2) = Zth K (π / 2) 0 ∧ Zth K (π / 2) (π / 2) = Zth K 0 (π / 2) ∧
    Zth K 0 (π / 2) ≤ Zth K 0 0 ∧
    ((∃ Δ₀, K Δ₀ ≠ K (Δ₀ - π / 2)) →
      Zth K 0 (π / 2) < Zth K 0 0 ∧
      0 < infoWsp (fun i j => Zth K (if i then π / 2 else 0) (if j then π / 2 else 0) /
        (Zth K 0 0 + 3 * Zth K 0 (π / 2)))) := by
  have h2pi : (0:ℝ) < 2 * π := by positivity
  -- (1) i (2): trzy pary równie częste
  have e1 : Zth K 0 (π / 2) = Zth K (π / 2) 0 := by
    unfold Zth Wtheta; congr 1; funext Δ; ring
  have e2 : Zth K (π / 2) (π / 2) = Zth K 0 (π / 2) := by
    unfold Zth
    have hg : Function.Periodic (Wtheta K (π / 2) (π / 2)) (2 * π) := by
      intro Δ; unfold Wtheta
      rw [hK, show Δ + 2 * π - π / 2 = (Δ - π / 2) + 2 * π by ring, hK]
    rw [← calka_odb _ hg (π / 2)]
    congr 1; funext Δ; unfold Wtheta
    rw [show π / 2 - Δ = -(Δ - π / 2) by ring, hKe, show -(Δ - π / 2) - π / 2 = -Δ by ring, hKe]
    ring
  -- (3) AM-GM pod całką
  have hc : ∀ c : ℝ, Continuous (fun Δ => K (Δ - c)) := fun c => hKc.comp (continuous_sub_right c)
  set f := fun Δ => K Δ * K Δ * K (Δ - π / 2) with hf
  set g := fun Δ => (2 * (K Δ * K Δ * K Δ) + K (Δ - π / 2) * K (Δ - π / 2) * K (Δ - π / 2)) / 3
    with hg
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hZ1 : Zth K 0 (π / 2) = ∫ Δ in (0:ℝ)..2 * π, f Δ := by
    unfold Zth Wtheta; simp only [sub_zero, hf]
  have hZ0 : Zth K 0 0 = ∫ Δ in (0:ℝ)..2 * π, g Δ := by
    have hcube : Function.Periodic (fun Δ => K Δ * K Δ * K Δ) (2 * π) := by
      intro Δ; show K (Δ + 2 * π) * K (Δ + 2 * π) * K (Δ + 2 * π) = _; rw [hK]
    have hsh : ∫ Δ in (0:ℝ)..2 * π, K (Δ - π / 2) * K (Δ - π / 2) * K (Δ - π / 2) =
        ∫ Δ in (0:ℝ)..2 * π, K Δ * K Δ * K Δ := by
      have := calka_przes _ hcube (-(π / 2))
      simpa [sub_eq_add_neg] using this
    have hi1 : IntervalIntegrable (fun Δ => K Δ * K Δ * K Δ) volume 0 (2 * π) :=
      (by fun_prop : Continuous (fun Δ => K Δ * K Δ * K Δ)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun Δ => K (Δ - π / 2) * K (Δ - π / 2) * K (Δ - π / 2))
        volume 0 (2 * π) :=
      (by fun_prop : Continuous (fun Δ => K (Δ - π / 2) * K (Δ - π / 2) * K (Δ - π / 2))).intervalIntegrable _ _
    simp only [hg]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi1.const_mul 2) hi2,
      intervalIntegral.integral_const_mul, hsh]
    unfold Zth Wtheta; simp only [sub_zero]; ring
  have hle : ∀ Δ, f Δ ≤ g Δ := by
    intro Δ; simp only [hf, hg]
    have a0 := hK0 Δ; have b0 := hK0 (Δ - π / 2)
    nlinarith [mul_nonneg (sq_nonneg (K Δ - K (Δ - π / 2))) (by linarith : (0:ℝ) ≤ 2 * K Δ + K (Δ - π / 2))]
  have hlt_pt : ∀ Δ, K Δ ≠ K (Δ - π / 2) → f Δ < g Δ := by
    intro Δ hne; simp only [hf, hg]
    have a0 := hK0 Δ; have b0 := hK0 (Δ - π / 2)
    have : 0 < (K Δ - K (Δ - π / 2)) ^ 2 := by
      have := sub_ne_zero.mpr hne; positivity
    nlinarith [mul_pos this (by linarith : (0:ℝ) < 2 * K Δ + K (Δ - π / 2))]
  have i3 : Zth K 0 (π / 2) ≤ Zth K 0 0 := by
    rw [hZ1, hZ0]
    exact intervalIntegral.integral_mono_on h2pi.le (hfc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) (fun Δ _ => hle Δ)
  refine ⟨e1, e2, i3, ?_⟩
  rintro ⟨Δ₀, hne⟩
  -- sprowadzenie Δ₀ do [0, 2π)
  set Δ₁ := toIcoMod h2pi 0 Δ₀ with hΔ₁
  have hmem := toIcoMod_mem_Ico h2pi 0 Δ₀
  have hΔ₁e : Δ₁ = Δ₀ - toIcoDiv h2pi 0 Δ₀ • (2 * π) := by
    rw [hΔ₁, toIcoMod]
  have hKΔ : ∀ c : ℝ, K (Δ₁ - c) = K (Δ₀ - c) := by
    intro c
    rw [hΔ₁e, show Δ₀ - toIcoDiv h2pi 0 Δ₀ • (2 * π) - c = (Δ₀ - c) - toIcoDiv h2pi 0 Δ₀ • (2 * π)
      by ring]
    exact hK.sub_zsmul_eq _
  have hne1 : K Δ₁ ≠ K (Δ₁ - π / 2) := by
    have := hKΔ 0; simp only [sub_zero] at this; rw [this, hKΔ]; exact hne
  have i4 : Zth K 0 (π / 2) < Zth K 0 0 := by
    rw [hZ1, hZ0]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h2pi
      hfc.continuousOn hgc.continuousOn (fun Δ _ => hle Δ) ⟨Δ₁, ?_, hlt_pt Δ₁ hne1⟩
    simp only [zero_add] at hmem
    exact ⟨hmem.1, hmem.2.le⟩
  refine ⟨i4, ?_⟩
  -- informacja wspólna
  have hZ1pos : 0 < Zth K 0 (π / 2) := by
    rw [hZ1]
    exact intervalIntegral.intervalIntegral_pos_of_pos (hfc.intervalIntegrable _ _)
      (fun Δ => by simp only [hf]; have := hK0 Δ; have := hK0 (Δ - π / 2); positivity) h2pi
  set Z0 := Zth K 0 0
  set Z1 := Zth K 0 (π / 2)
  have hT : 0 < Z0 + 3 * Z1 := by linarith
  have hP : (fun i j => Zth K (if i then π / 2 else 0) (if j then π / 2 else 0) / (Z0 + 3 * Z1)) =
      fun i j => if (i || j) then Z1 / (Z0 + 3 * Z1) else Z0 / (Z0 + 3 * Z1) := by
    funext i j
    cases i <;> cases j <;> simp only [Bool.or_true, Bool.true_or, Bool.or_false, ite_true,
      Bool.false_eq_true, ite_false] <;> first | rfl | rw [← e1] | rw [e2]
  rw [hP]
  apply info_pos _ _ (div_pos (by linarith) hT) (div_pos hZ1pos hT)
  · field_simp
  · exact div_lt_div_of_pos_right i4 hT

/-! ## Dołek: sieć dowolna i pierścień (V-17.25, V-17.26) -/

/-! ### Dołek: kluczowe oszacowanie dla jednego połączenia -/

/-- `cos θ (1 − cos d) + sin θ (sin d − d) ≥ d² (cos θ − |d|)/4` dla `|d| ≤ 1`. -/
lemma klucz (θ d : ℝ) (hd1 : |d| ≤ 1) :
    d ^ 2 * (Real.cos θ - |d|) / 4 ≤ Real.cos θ * (1 - Real.cos d) + Real.sin θ * (Real.sin d - d)
    ∨ Real.cos θ < 0 := by
  rcases lt_or_ge (Real.cos θ) 0 with h | hc
  · exact Or.inr h
  left
  set t := |d| with ht
  have t0 : 0 ≤ t := abs_nonneg d
  have hd2 : d ^ 2 = t ^ 2 := (sq_abs d).symm
  have hcb := Real.cos_bound hd1
  have hsb := Real.sin_bound hd1
  rw [← ht] at hcb hsb
  have hA : t ^ 2 / 4 ≤ 1 - Real.cos d := by
    have h1 := (abs_le.mp hcb).2
    have : t ^ 4 ≤ t ^ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg t]
    nlinarith
  have hB : |Real.sin d - d| ≤ t ^ 3 / 4 := by
    have e : Real.sin d - d = (Real.sin d - (d - d ^ 3 / 6)) - d ^ 3 / 6 := by ring
    rw [e]
    have h3 : |d ^ 3 / 6| = t ^ 3 / 6 := by rw [abs_div, abs_pow, ← ht]; norm_num
    have h5 : t ^ 5 ≤ t ^ 3 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      have : t ^ 5 = t ^ 3 * t ^ 2 := by ring
      rw [this]; nlinarith [pow_nonneg t0 3]
    calc |(Real.sin d - (d - d ^ 3 / 6)) - d ^ 3 / 6|
        ≤ |Real.sin d - (d - d ^ 3 / 6)| + |d ^ 3 / 6| := abs_sub _ _
      _ ≤ t ^ 5 / 100 + t ^ 3 / 6 := by rw [h3]; linarith
      _ ≤ t ^ 3 / 4 := by nlinarith [pow_nonneg t0 3]
  have hC : - (t ^ 3 / 4) ≤ Real.sin θ * (Real.sin d - d) := by
    have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have : |Real.sin θ * (Real.sin d - d)| ≤ t ^ 3 / 4 := by
      rw [abs_mul]
      calc |Real.sin θ| * |Real.sin d - d| ≤ 1 * (t ^ 3 / 4) :=
            mul_le_mul hs hB (abs_nonneg _) zero_le_one
        _ = t ^ 3 / 4 := one_mul _
    linarith [(abs_le.mp this).1]
  rw [hd2]
  nlinarith [mul_le_mul_of_nonneg_left hA hc]

lemma klucz_nonneg (θ d : ℝ) (hc : 0 < Real.cos θ) (hd : |d| < min 1 (Real.cos θ)) :
    0 ≤ Real.cos θ * (1 - Real.cos d) + Real.sin θ * (Real.sin d - d) := by
  have h1 : |d| ≤ 1 := le_trans hd.le (min_le_left _ _)
  have h2 : |d| < Real.cos θ := lt_of_lt_of_le hd (min_le_right _ _)
  rcases klucz θ d h1 with h | h
  · have : 0 ≤ d ^ 2 * (Real.cos θ - |d|) / 4 := by
      have := sq_nonneg d; have : 0 ≤ Real.cos θ - |d| := by linarith
      positivity
    linarith
  · linarith

lemma klucz_pos (θ d : ℝ) (hc : 0 < Real.cos θ) (hd : |d| < min 1 (Real.cos θ)) (hd0 : d ≠ 0) :
    0 < Real.cos θ * (1 - Real.cos d) + Real.sin θ * (Real.sin d - d) := by
  have h1 : |d| ≤ 1 := le_trans hd.le (min_le_left _ _)
  have h2 : |d| < Real.cos θ := lt_of_lt_of_le hd (min_le_right _ _)
  rcases klucz θ d h1 with h | h
  · have : 0 < d ^ 2 * (Real.cos θ - |d|) / 4 := by
      have := pow_pos (abs_pos.mpr hd0) 2
      rw [sq_abs] at this
      have : 0 < Real.cos θ - |d| := by linarith
      positivity
    linarith
  · linarith

/-- różnica energii jednego połączenia przy przesunięciu `d`. -/
lemma roznica_cos (θ d : ℝ) : Real.cos θ - Real.cos (θ + d) =
    (Real.cos θ * (1 - Real.cos d) + Real.sin θ * (Real.sin d - d)) + Real.sin θ * d := by
  rw [Real.cos_add]; ring

/-! ### Sieć dowolna (V-17.25, trwałość) -/

/-- energia sieci (krawędzie jako lista par wierzchołków `Fin n`). -/
noncomputable def Fsiec {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ) : ℝ :=
  (E.map fun e => 1 - Real.cos (q e.2 - q e.1)).sum
/-- warunek równowagi (prawo Kirchhoffa dla prądów `sin`). -/
def Stacjonarny {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ) : Prop :=
  ∀ v, ((E.filter fun e => e.2 = v).map fun e => Real.sin (q e.2 - q e.1)).sum =
       ((E.filter fun e => e.1 = v).map fun e => Real.sin (q e.2 - q e.1)).sum

lemma lsum_add {α : Type*} (E : List α) (f g : α → ℝ) :
    (E.map fun e => f e + g e).sum = (E.map f).sum + (E.map g).sum := by
  induction E with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma lsum_sub {α : Type*} (E : List α) (f g : α → ℝ) :
    (E.map fun e => f e - g e).sum = (E.map f).sum - (E.map g).sum := by
  induction E with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma lsum_nonneg {α : Type*} (E : List α) (f : α → ℝ) (h : ∀ e ∈ E, 0 ≤ f e) :
    0 ≤ (E.map f).sum := by
  induction E with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); have := ih (fun e he => h e (by simp [he])); linarith

lemma lsum_pos {α : Type*} (E : List α) (f : α → ℝ) (h : ∀ e ∈ E, 0 ≤ f e) (e₀ : α)
    (he₀ : e₀ ∈ E) (hp : 0 < f e₀) : 0 < (E.map f).sum := by
  induction E with
  | nil => simp at he₀
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp he₀ with h1 | h1
    · subst h1
      have := lsum_nonneg l f (fun e he => h e (by simp [he])); linarith
    · have := ih (fun e he => h e (by simp [he])) h1
      have := h a (by simp); linarith

/-- podwójne zliczanie: suma po krawędziach = suma po wierzchołkach. -/
lemma podwojne {n : ℕ} (E : List (Fin n × Fin n)) (s : Fin n × Fin n → ℝ) (x : Fin n → ℝ)
    (pr : Fin n × Fin n → Fin n) :
    (E.map fun e => s e * x (pr e)).sum = ∑ v, x v * ((E.filter fun e => pr e = v).map s).sum := by
  induction E with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    have : ∀ v, x v * ((if decide (pr a = v) = true then a :: l.filter (fun e => pr e = v)
        else l.filter (fun e => pr e = v)).map s).sum =
        (if pr a = v then x v * s a else 0) + x v * ((l.filter (fun e => pr e = v)).map s).sum := by
      intro v; by_cases h : pr a = v <;> simp [h]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

lemma minimum_cos {n : ℕ} (E : List (Fin n × Fin n)) (c : Fin n × Fin n → ℝ)
    (hc : ∀ e ∈ E, 0 < c e) : ∃ m > 0, ∀ e ∈ E, m ≤ c e := by
  induction E with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a l ih =>
    obtain ⟨m, hm, hm'⟩ := ih (fun e he => hc e (by simp [he]))
    refine ⟨min m (c a), lt_min hm (hc a (by simp)), ?_⟩
    intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hm' e h)

theorem V_17_25_trwalosc {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ)
    (hs : Stacjonarny E q) (hc : ∀ e ∈ E, 0 < Real.cos (q e.2 - q e.1)) :
    ∃ ε > 0, ∀ x : Fin n → ℝ, (∀ v, |x v| < ε) → (∃ e ∈ E, x e.1 ≠ x e.2) →
      Fsiec E q < Fsiec E (q + x) := by
  obtain ⟨m, hm, hm'⟩ := minimum_cos E (fun e => Real.cos (q e.2 - q e.1)) hc
  refine ⟨min 1 m / 2, by positivity, ?_⟩
  intro x hx ⟨e₀, he₀, hne⟩
  set θ := fun e : Fin n × Fin n => q e.2 - q e.1
  set d := fun e : Fin n × Fin n => x e.2 - x e.1
  set T := fun e : Fin n × Fin n =>
    Real.cos (θ e) * (1 - Real.cos (d e)) + Real.sin (θ e) * (Real.sin (d e) - d e)
  have hd : ∀ e ∈ E, |d e| < min 1 (Real.cos (θ e)) := by
    intro e he
    have h1 := hx e.2; have h2 := hx e.1
    have : |d e| < min 1 m := by
      calc |d e| ≤ |x e.2| + |x e.1| := abs_sub _ _
        _ < min 1 m / 2 + min 1 m / 2 := add_lt_add h1 h2
        _ = min 1 m := by ring
    exact lt_of_lt_of_le this (min_le_min le_rfl (hm' e he))
  -- prądy znoszą się: Σ sin θ_e · d_e = 0
  have hzero : (E.map fun e => Real.sin (θ e) * d e).sum = 0 := by
    have e1 : (E.map fun e => Real.sin (θ e) * d e).sum =
        (E.map fun e => Real.sin (θ e) * x e.2).sum - (E.map fun e => Real.sin (θ e) * x e.1).sum := by
      rw [← lsum_sub]; congr 1; apply List.map_congr_left; intro e _; simp only [d]; ring
    rw [e1, podwojne E (fun e => Real.sin (θ e)) x Prod.snd,
      podwojne E (fun e => Real.sin (θ e)) x Prod.fst, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro v _
    rw [← mul_sub]; simp only [θ]; rw [hs v, sub_self, mul_zero]
  have hdiff : Fsiec E (q + x) - Fsiec E q = (E.map T).sum := by
    unfold Fsiec
    rw [← lsum_sub]
    have : (E.map fun e => (1 - Real.cos ((q + x) e.2 - (q + x) e.1)) - (1 - Real.cos (q e.2 - q e.1)))
        = E.map fun e => T e + Real.sin (θ e) * d e := by
      apply List.map_congr_left; intro e _
      simp only [Pi.add_apply, T, θ, d]
      rw [show q e.2 + x e.2 - (q e.1 + x e.1) = (q e.2 - q e.1) + (x e.2 - x e.1) by ring]
      have := roznica_cos (q e.2 - q e.1) (x e.2 - x e.1)
      linarith
    rw [this, lsum_add, hzero, add_zero]
  have hpos : 0 < (E.map T).sum := by
    apply lsum_pos E T (fun e he => klucz_nonneg _ _ (hc e he) (hd e he)) e₀ he₀
    exact klucz_pos _ _ (hc e₀ he₀) (hd e₀ he₀) (by simp only [d]; exact sub_ne_zero.mpr (Ne.symm hne))
  linarith


/-! ### Pierścień (V-17.26) -/

noncomputable def Fring (n : ℕ) [NeZero n] (q : Fin n → ℝ) : ℝ :=
  ∑ k, (1 - Real.cos (q (k + 1) - q k))
noncomputable def skrecony (n : ℕ) (w : ℤ) : Fin n → ℝ := fun k => 2 * π * w * k.val / n

/-- każde połączenie skręconego stanu ma spadek `2πw/n` modulo pełny obrót. -/
lemma skrecony_spadek (n : ℕ) [NeZero n] (hn : 2 ≤ n) (w : ℤ) (k : Fin n) :
    ∃ m : ℤ, skrecony n w (k + 1) - skrecony n w k = 2 * π * w / n + m * (2 * π) := by
  have hv : ((k + 1 : Fin n) : ℕ) = (k.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h := Nat.mod_add_div (k.val + 1) n
  have hr : (((k.val + 1) % n : ℕ) : ℝ) + (n : ℝ) * (((k.val + 1) / n : ℕ) : ℝ) = (k.val : ℝ) + 1 := by
    exact_mod_cast h
  refine ⟨-(w * (((k.val + 1) / n : ℕ) : ℤ)), ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : (((k.val + 1) % n : ℕ) : ℝ) = (k.val : ℝ) + 1 - n * (((k.val + 1) / n : ℕ) : ℝ) := by
    linarith
  simp only [skrecony, hv]
  rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, hR]
  field_simp
  ring

lemma suma_cykl (n : ℕ) [NeZero n] (x : Fin n → ℝ) : ∑ k, (x (k + 1) - x k) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

/-- kryterium: nawinięcie `w` na pierścieniu `n` połączeń: `cos(2πw/n) > 0` ⇔ `4w < n` (dla `0 < w ≤ n/2`). -/
theorem V_17_26_cwierc (n : ℕ) (w : ℤ) (hw : 0 < w) (hwn : 2 * w ≤ n) :
    0 < Real.cos (2 * π * w / n) ↔ 4 * w < n := by
  have hn : (0:ℝ) < n := by
    have : (0:ℤ) < n := by omega
    exact_mod_cast this
  have hwr : (0:ℝ) < w := by exact_mod_cast hw
  have hwn' : 2 * (w : ℝ) ≤ n := by exact_mod_cast hwn
  constructor
  · intro hpos
    by_contra hcon
    have h4 : (n : ℝ) ≤ 4 * w := by
      have : (n : ℤ) ≤ 4 * w := by omega
      exact_mod_cast this
    have h1 : π / 2 ≤ 2 * π * w / n := by
      rw [le_div_iff₀ hn]; nlinarith [pi_pos]
    have h2 : 2 * π * w / n ≤ π + π / 2 := by
      rw [div_le_iff₀ hn]; nlinarith [pi_pos]
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
    linarith
  · intro h4
    have h4' : 4 * (w : ℝ) < n := by exact_mod_cast h4
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < 2 * π * w / n := by positivity
      linarith [pi_pos]
    · rw [div_lt_iff₀ hn]; nlinarith [pi_pos]

theorem V_17_26_petla (n : ℕ) [NeZero n] (hn : 2 ≤ n) (w : ℤ) :
    (∀ j : Fin n, Real.sin (skrecony n w (j + 1) - skrecony n w j) =
      Real.sin (skrecony n w j - skrecony n w (j - 1))) ∧
    ((∃ ε > 0, ∀ x : Fin n → ℝ, (∀ k, |x k| < ε) → (∃ k, x (k + 1) ≠ x k) →
        Fring n (skrecony n w) < Fring n (skrecony n w + x)) ↔
      0 < Real.cos (2 * π * w / n)) := by
  set α := 2 * π * w / n with hα
  set q := skrecony n w
  have hsin : ∀ k : Fin n, Real.sin (q (k + 1) - q k) = Real.sin α := by
    intro k; obtain ⟨m, hm⟩ := skrecony_spadek n hn w k
    simp only [q]; rw [hm, Real.sin_add_int_mul_two_pi]
  have hcos : ∀ k : Fin n, ∀ d : ℝ, Real.cos (q (k + 1) - q k + d) = Real.cos (α + d) := by
    intro k d; obtain ⟨m, hm⟩ := skrecony_spadek n hn w k
    simp only [q]; rw [hm, show α + m * (2 * π) + d = (α + d) + m * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
  -- różnica energii przy zaburzeniu x
  have hdiff : ∀ x : Fin n → ℝ, Fring n (q + x) - Fring n q =
      ∑ k, (Real.cos α - Real.cos (α + (x (k + 1) - x k))) := by
    intro x; unfold Fring
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [Pi.add_apply]
    have h1 := hcos k (x (k + 1) - x k)
    have h0 := hcos k 0
    rw [add_zero, add_zero] at h0
    rw [show q (k + 1) + x (k + 1) - (q k + x k) = q (k + 1) - q k + (x (k + 1) - x k) by ring, h1, h0]
    ring
  have h10 : (1 : Fin n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)] at this
    simp at this
  refine ⟨?_, ?_⟩
  · intro j
    rw [hsin, show q j - q (j - 1) = q ((j - 1) + 1) - q (j - 1) by rw [sub_add_cancel], hsin]
  constructor
  · -- (⇒): wybrzuszenie jednego węzła
    rintro ⟨ε, hε, h⟩
    by_contra hcon
    push Not at hcon
    set δ := ε / 2 with hδ
    set x : Fin n → ℝ := fun k => if k = 0 then δ else 0 with hx
    have hsmall : ∀ k, |x k| < ε := by
      intro k; simp only [hx]; split_ifs
      · rw [abs_of_pos (by rw [hδ]; positivity), hδ]; linarith
      · simpa using hε
    have hne : ∃ k, x (k + 1) ≠ x k := ⟨0, by
      simp only [hx, zero_add, h10, ite_false, ite_true]; intro h; rw [hδ] at h; linarith⟩
    have hlt := h x hsmall hne
    have hm10 : (-1 : Fin n) ≠ 0 := neg_ne_zero.mpr h10
    have hpt : ∀ k : Fin n, Real.cos α - Real.cos (α + (x (k + 1) - x k)) =
        (if k = 0 then Real.cos α - Real.cos (α - δ) else 0) +
        (if k = -1 then Real.cos α - Real.cos (α + δ) else 0) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        have : (0 : Fin n) ≠ -1 := fun h => hm10 h.symm
        simp only [hx, zero_add, h10, ite_false, ite_true, this]; ring_nf
      · by_cases hk1 : k = -1
        · subst hk1
          simp only [hx, neg_add_cancel, ite_true, hm10, ite_false]; ring_nf
        · have hk1' : k + 1 ≠ 0 := fun h => hk1 (eq_neg_of_add_eq_zero_left h)
          simp only [hx, hk1', hk0, hk1, ite_false]; ring_nf
    have hsum := hdiff x
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ite_true] at hsum
    have e : Real.cos α - Real.cos (α - δ) + (Real.cos α - Real.cos (α + δ)) =
        2 * Real.cos α * (1 - Real.cos δ) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have hcd : 0 ≤ 1 - Real.cos δ := by linarith [Real.cos_le_one δ]
    have : 2 * Real.cos α * (1 - Real.cos δ) ≤ 0 := by
      have := mul_nonneg hcd (by linarith : (0:ℝ) ≤ -(2 * Real.cos α))
      nlinarith
    linarith
  · -- (⇐): oszacowanie kluczowe
    intro hpos
    refine ⟨min 1 (Real.cos α) / 2, by positivity, ?_⟩
    rintro x hx ⟨k₀, hk₀⟩
    set d := fun k => x (k + 1) - x k
    have hd : ∀ k, |d k| < min 1 (Real.cos α) := by
      intro k
      calc |d k| ≤ |x (k + 1)| + |x k| := abs_sub _ _
        _ < min 1 (Real.cos α) / 2 + min 1 (Real.cos α) / 2 := add_lt_add (hx _) (hx _)
        _ = min 1 (Real.cos α) := by ring
    have hsplit : ∑ k, (Real.cos α - Real.cos (α + d k)) =
        ∑ k, (Real.cos α * (1 - Real.cos (d k)) + Real.sin α * (Real.sin (d k) - d k)) +
        Real.sin α * ∑ k, d k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; exact roznica_cos α (d k)
    have hz : ∑ k, d k = 0 := suma_cykl n x
    have hp : 0 < ∑ k, (Real.cos α * (1 - Real.cos (d k)) + Real.sin α * (Real.sin (d k) - d k)) :=
      Finset.sum_pos' (fun k _ => klucz_nonneg α (d k) hpos (hd k))
        ⟨k₀, Finset.mem_univ _, klucz_pos α (d k₀) hpos (hd k₀) (sub_ne_zero.mpr hk₀)⟩
    have := hdiff x
    rw [show (∑ k, (Real.cos α - Real.cos (α + (x (k + 1) - x k)))) =
      ∑ k, (Real.cos α - Real.cos (α + d k)) from rfl, hsplit, hz, mul_zero, add_zero] at this
    linarith

/-! ## Stan zapisany w thecie i holonomia na kuli (V-17.27, V-17.11) -/

def stanyTheta (L : ℕ) : Set (Fin 3 → ℝ) :=
  {g | (∀ j, |g j| < π / 2) ∧ ∑ j, Real.sin (g j) = 0 ∧
    ∀ i j, ∃ k : ℤ, (L : ℝ) * (g i - g j) = 2 * π * k}

theorem V_17_27_petla :
    let a := Real.arctan (Real.sqrt 3 / 5)
    let g : Fin 3 → ℝ := ![a, a - π / 3, a]
    g ∈ stanyTheta 6 ∧
    (Real.sin (g 0), Real.sin (g 1), Real.sin (g 2)) =
      (Real.sqrt 21 / 14, -(Real.sqrt 21 / 7), Real.sqrt 21 / 14) ∧
    6 * ∑ j, (1 - Real.cos (g j)) = 18 - 6 * Real.sqrt 7 ∧ (∀ j, 0 < Real.cos (g j)) := by
  intro a g
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7p : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h21 : Real.sqrt 21 = Real.sqrt 3 * Real.sqrt 7 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hrt : Real.sqrt (1 + (Real.sqrt 3 / 5) ^ 2) = 2 * Real.sqrt 7 / 5 := by
    rw [show 1 + (Real.sqrt 3 / 5) ^ 2 = (2 * Real.sqrt 7 / 5) ^ 2 by
      rw [div_pow, div_pow, mul_pow, h3, h7]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hsa : Real.sin a = Real.sqrt 21 / 14 := by
    simp only [a]; rw [Real.sin_arctan, hrt, h21]; field_simp; nlinarith [h7]
  have hca : Real.cos a = 5 / (2 * Real.sqrt 7) := by
    simp only [a]; rw [Real.cos_arctan, hrt]; field_simp
  have hsb : Real.sin (a - π / 3) = -(Real.sqrt 21 / 7) := by
    rw [Real.sin_sub, hsa, hca, Real.cos_pi_div_three, Real.sin_pi_div_three, h21]
    field_simp; nlinarith [h7, h3]
  have hcb : Real.cos (a - π / 3) = 2 / Real.sqrt 7 := by
    rw [Real.cos_sub, hsa, hca, Real.cos_pi_div_three, Real.sin_pi_div_three, h21]
    field_simp; nlinarith [h7, h3]
  have ha0 : 0 < a := Real.arctan_pos.mpr (by positivity)
  have ha1 : a < π / 2 := Real.arctan_lt_pi_div_two _
  have g0 : g 0 = a := rfl
  have g1 : g 1 = a - π / 3 := rfl
  have g2 : g 2 = a := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · show |g 0| < π / 2; rw [g0, abs_lt]; constructor <;> linarith [pi_pos]
    · show |g 1| < π / 2; rw [g1, abs_lt]; constructor <;> linarith [pi_pos]
    · show |g 2| < π / 2; rw [g2, abs_lt]; constructor <;> linarith [pi_pos]
  · rw [Fin.sum_univ_three, g0, g1, g2, hsa, hsb]; ring
  · intro i j
    have hg : ∀ i, g i = a - π / 3 * (((![0, 1, 0] : Fin 3 → ℤ) i : ℤ) : ℝ) := by
      intro i; fin_cases i <;> simp [g]
    exact ⟨(![0, 1, 0] : Fin 3 → ℤ) j - (![0, 1, 0] : Fin 3 → ℤ) i, by
      rw [hg, hg]; push_cast; ring⟩
  · rw [g0, g1, g2, hsa, hsb]
  · rw [Fin.sum_univ_three, g0, g1, g2, hca, hcb]
    field_simp; nlinarith [h7]
  · intro j; fin_cases j
    · show 0 < Real.cos (g 0); rw [g0, hca]; positivity
    · show 0 < Real.cos (g 1); rw [g1, hcb]; positivity
    · show 0 < Real.cos (g 2); rw [g2, hca]; positivity

/-! ### Holonomia na kuli (V-17.11) -/

noncomputable def eR (φ t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * Real.cos (2 * π * t), Real.cos φ * Real.sin (2 * π * t), Real.sin φ]
noncomputable def eE (t : ℝ) : Fin 3 → ℝ := ![-Real.sin (2 * π * t), Real.cos (2 * π * t), 0]
noncomputable def eN (φ t : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin φ * Real.cos (2 * π * t), -Real.sin φ * Real.sin (2 * π * t), Real.cos φ]
noncomputable def Vtr (φ t : ℝ) : Fin 3 → ℝ :=
  Real.cos (2 * π * Real.sin φ * t) • eE t - Real.sin (2 * π * Real.sin φ * t) • eN φ t

lemma hd_cos (k t : ℝ) : HasDerivAt (fun t => Real.cos (k * t)) (-Real.sin (k * t) * k) t := by
  have := ((hasDerivAt_id t).const_mul k).cos
  simpa using this

lemma hd_sin (k t : ℝ) : HasDerivAt (fun t => Real.sin (k * t)) (Real.cos (k * t) * k) t := by
  have := ((hasDerivAt_id t).const_mul k).sin
  simpa using this

theorem V_17_11_petla (φ : ℝ) :
    (∀ t, ∑ i, Vtr φ t i * eR φ t i = 0) ∧
    (∀ t, HasDerivAt (Vtr φ) ((-2 * π * Real.cos φ * Real.cos (2 * π * Real.sin φ * t)) • eR φ t) t) ∧
    Vtr φ 0 = eE 0 ∧ eE 1 = eE 0 ∧ eN φ 1 = eN φ 0 ∧
    Vtr φ 1 = Real.cos (2 * π * Real.sin φ) • eE 0 - Real.sin (2 * π * Real.sin φ) • eN φ 0 ∧
    ((2 * π * (1 - Real.sin φ) : ℝ) : Real.Angle) = ((-(2 * π * Real.sin φ) : ℝ) : Real.Angle) := by
  have pyth := Real.sin_sq_add_cos_sq φ
  set c := 2 * π * Real.sin φ with hc
  have hE1 : eE 1 = eE 0 := by
    funext i; fin_cases i <;> simp [eE]
  have hN1 : eN φ 1 = eN φ 0 := by
    funext i; fin_cases i <;> simp [eN]
  refine ⟨?_, ?_, ?_, hE1, hN1, ?_, ?_⟩
  · intro t
    simp only [Fin.sum_univ_three, Vtr, eE, eN, eR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (Real.sin (c * t) * Real.sin φ * Real.cos φ) * Real.sin_sq_add_cos_sq (2 * π * t)
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · show HasDerivAt (fun s => Vtr φ s 0)
        ((-2 * π * Real.cos φ * Real.cos (c * t)) * (Real.cos φ * Real.cos (2 * π * t))) t
      have h := ((hd_cos c t).mul ((hd_sin (2 * π) t).neg)).sub
        ((hd_sin c t).mul ((hd_cos (2 * π) t).const_mul (-Real.sin φ)))
      convert h using 1
      · funext s; simp [Vtr, eE, eN, hc]
      · simp only [Pi.neg_apply]
        rw [hc]; linear_combination (-2 * π * Real.cos (2 * π * Real.sin φ * t) * Real.cos (2 * π * t)) * pyth
    · show HasDerivAt (fun s => Vtr φ s 1)
        ((-2 * π * Real.cos φ * Real.cos (c * t)) * (Real.cos φ * Real.sin (2 * π * t))) t
      have h := ((hd_cos c t).mul (hd_cos (2 * π) t)).sub
        ((hd_sin c t).mul ((hd_sin (2 * π) t).const_mul (-Real.sin φ)))
      convert h using 1
      · funext s; simp [Vtr, eE, eN, hc]
      · rw [hc]; linear_combination (-2 * π * Real.cos (2 * π * Real.sin φ * t) * Real.sin (2 * π * t)) * pyth
    · show HasDerivAt (fun s => Vtr φ s 2)
        ((-2 * π * Real.cos φ * Real.cos (c * t)) * Real.sin φ) t
      have h := ((hd_cos c t).mul (hasDerivAt_const t (0:ℝ))).sub
        ((hd_sin c t).mul (hasDerivAt_const t (Real.cos φ)))
      convert h using 1
      · funext s; simp [Vtr, eE, eN, hc]
      · rw [hc]; ring
  · funext i; fin_cases i <;> simp [Vtr, eE, eN]
  · funext i; fin_cases i <;> simp [Vtr, eE, eN, hc]
  · rw [show 2 * π * (1 - Real.sin φ) = -(2 * π * Real.sin φ) + 2 * π by ring, Real.Angle.coe_add,
      Real.Angle.coe_two_pi, add_zero]

/-! ## Wstrząs, rejestr, liczby (V-17.29, V-18.6a, V-18.20, V-18.24) -/

theorem V_17_29_petla {n : ℕ} (d d' : Fin n → ℝ) (w w' : ℤ)
    (h : ∑ k, d k = 2 * π * w) (h' : ∑ k, d' k = 2 * π * w') (hw : w ≠ w') :
    2 * π ≤ ∑ k, |d' k - d k| := by
  have h1 : |∑ k, (d' k - d k)| ≤ ∑ k, |d' k - d k| := Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_sub_distrib, h, h'] at h1
  have h2 : (1 : ℝ) ≤ |(w' : ℝ) - w| := by
    have : (1 : ℤ) ≤ |w' - w| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hw))
    exact_mod_cast this
  have h3 : 2 * π * w' - 2 * π * w = 2 * π * ((w' : ℝ) - w) := by ring
  rw [h3, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h1
  nlinarith [pi_pos]

theorem V_18_6a_klik (χ₀ c : ℝ) (h0 : 0 ≤ χ₀) (h1 : χ₀ < 1) (hc : 0 ≤ c) :
    c - 1 < (⌊χ₀ + c⌋ : ℝ) ∧ (⌊χ₀ + c⌋ : ℝ) < c + 1 := by
  have a := Int.floor_le (χ₀ + c)
  have b := Int.lt_floor_add_one (χ₀ + c)
  constructor <;> linarith

theorem V_18_6a_prazki (a₁ a₂ : ℂ) (φ : ℝ) :
    let e := Complex.exp ((φ : ℂ) * Complex.I)
    let ep := Complex.exp (((φ + π : ℝ) : ℂ) * Complex.I)
    Complex.normSq (a₁ + a₂ * e) =
        Complex.normSq a₁ + Complex.normSq a₂ + 2 * (a₁ * (starRingEnd ℂ) (a₂ * e)).re ∧
    Complex.normSq (a₁ - a₂ * e) / 2 = Complex.normSq (a₁ + a₂ * ep) / 2 ∧
    Complex.normSq (a₁ + a₂ * e) / 2 + Complex.normSq (a₁ - a₂ * e) / 2 =
        Complex.normSq a₁ + Complex.normSq a₂ := by
  intro e ep
  have he : Complex.normSq e = 1 := by
    simp only [e, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hep : ep = -e := by
    simp only [ep, e]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hm : Complex.normSq (a₂ * e) = Complex.normSq a₂ := by
    rw [Complex.normSq_mul, he, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.normSq_add, hm]
  · rw [hep]; ring_nf
  · rw [Complex.normSq_add, sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg, hm]
    simp only [map_neg, mul_neg, Complex.neg_re]; ring

theorem V_18_20_miara (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    volume {u : ℝ | u ∈ Set.Ioo 0 1 ∧ 1 - p < u} = ENNReal.ofReal p ∧
    (20045 : ℚ) / 200000 = 0.100225 ∧ (100161 : ℚ) / 200000 = 0.500805 ∧
    (180117 : ℚ) / 200000 = 0.900585 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have : {u : ℝ | u ∈ Set.Ioo 0 1 ∧ 1 - p < u} = Set.Ioo (1 - p) 1 := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]; constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
  rw [this, Real.volume_Ioo]; congr 1; ring

/-- grzbiet przy sile sprzężenia `k` (model minimalny, rekonstrukcja ⚙). -/
noncomputable def grzbiet (p k : ℝ) : ℝ := 1 / 2 - k * (p - 1 / 2)

theorem V_18_24_model :
    (∀ p k : ℝ, 0 ≤ grzbiet p k → grzbiet p k ≤ 1 →
      volume {u : ℝ | u ∈ Set.Ioo 0 1 ∧ grzbiet p k < u} = ENNReal.ofReal (1 / 2 + k * (p - 1 / 2))) ∧
    (1 / 2 + 0 * ((1 : ℝ) / 5 - 1 / 2) = 1 / 2) ∧ (1 / 2 + (1 / 2) * ((1 : ℝ) / 5 - 1 / 2) = 7 / 20) ∧
    (1 / 2 + 1 * ((1 : ℝ) / 5 - 1 / 2) = 1 / 5) ∧ (1 / 2 + (3 / 2) * ((1 : ℝ) / 5 - 1 / 2) = 1 / 20) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro p k h0 h1
  have : {u : ℝ | u ∈ Set.Ioo 0 1 ∧ grzbiet p k < u} = Set.Ioo (grzbiet p k) 1 := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]; constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
  rw [this, Real.volume_Ioo]; congr 1; unfold grzbiet; ring

/-! ## Drganie ustalone (V-18.6a) -/

/-! ### Drganie ustalone i rejestr (V-18.6a) -/

lemma re_exp (Y : ℂ) (θ : ℝ) :
    (Y * Complex.exp ((θ : ℂ) * Complex.I)).re = Y.re * Real.cos θ - Y.im * Real.sin θ := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem V_18_6a_petla (m γ Ω Ω₀ g : ℝ) (A : ℂ) (hγ : 0 < γ) (hΩ : 0 < Ω) :
    let X : ℂ := g * A / ((m * (Ω₀ ^ 2 - Ω ^ 2) : ℝ) + (γ * Ω : ℝ) * Complex.I)
    let x : ℝ → ℝ := fun t => (X * Complex.exp ((Ω * t : ℝ) * Complex.I)).re
    let v : ℝ → ℝ := fun t => (X * ((Ω : ℂ) * Complex.I) * Complex.exp ((Ω * t : ℝ) * Complex.I)).re
    let a : ℝ → ℝ := fun t => (X * (-(Ω : ℂ) ^ 2) * Complex.exp ((Ω * t : ℝ) * Complex.I)).re
    (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
      m * a t + γ * v t + m * Ω₀ ^ 2 * x t = g * (A * Complex.exp ((Ω * t : ℝ) * Complex.I)).re) ∧
    (∫ t in (0:ℝ)..2 * π / Ω, γ * v t ^ 2) =
      π * γ * Ω * g ^ 2 * Complex.normSq A / ((m * (Ω₀ ^ 2 - Ω ^ 2)) ^ 2 + (γ * Ω) ^ 2) := by
  intro X x v a
  set D : ℂ := ((m * (Ω₀ ^ 2 - Ω ^ 2) : ℝ) : ℂ) + ((γ * Ω : ℝ) : ℂ) * Complex.I with hD
  have hDre : D.re = m * (Ω₀ ^ 2 - Ω ^ 2) := by
    rw [hD]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  have hDim : D.im = γ * Ω := by
    rw [hD]; simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  have hD0 : D ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [hDim, Complex.zero_im] at this
    have : 0 < γ * Ω := mul_pos hγ hΩ; linarith
  have hXD : X * D = (g : ℂ) * A := by
    simp only [X]; rw [← hD]; field_simp
  have hre : X.re * (m * (Ω₀ ^ 2 - Ω ^ 2)) - X.im * (γ * Ω) = g * A.re := by
    have := congrArg Complex.re hXD
    simpa [Complex.mul_re, hDre, hDim] using this
  have him : X.re * (γ * Ω) + X.im * (m * (Ω₀ ^ 2 - Ω ^ 2)) = g * A.im := by
    have := congrArg Complex.im hXD
    simpa [Complex.mul_im, hDre, hDim] using this
  have hx : ∀ t, x t = X.re * Real.cos (Ω * t) - X.im * Real.sin (Ω * t) := fun t => re_exp X _
  have hv : ∀ t, v t = (-Ω * X.im) * Real.cos (Ω * t) - (Ω * X.re) * Real.sin (Ω * t) := by
    intro t; simp only [v]; rw [re_exp]; simp [Complex.mul_re, Complex.mul_im]; ring
  have ha : ∀ t, a t = (-Ω ^ 2 * X.re) * Real.cos (Ω * t) - (-Ω ^ 2 * X.im) * Real.sin (Ω * t) := by
    intro t; simp only [a]; rw [re_exp]; simp [Complex.mul_re, Complex.mul_im, pow_two]; ring
  have hxf : x = fun t => X.re * Real.cos (Ω * t) - X.im * Real.sin (Ω * t) := funext hx
  have hvf : v = fun t => (-Ω * X.im) * Real.cos (Ω * t) - (Ω * X.re) * Real.sin (Ω * t) := funext hv
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hxf, hv]
    convert ((hd_cos Ω t).const_mul X.re).sub ((hd_sin Ω t).const_mul X.im) using 1; ring
  · rw [hvf, ha]
    convert ((hd_cos Ω t).const_mul (-Ω * X.im)).sub ((hd_sin Ω t).const_mul (Ω * X.re)) using 1
    ring
  · rw [ha, hv, hx, re_exp]
    linear_combination (Real.cos (Ω * t)) * hre - (Real.sin (Ω * t)) * him
  · -- moc pochłaniana w jednym okresie: funkcja pierwotna
    set P := -Ω * X.im
    set Q := Ω * X.re
    set G : ℝ → ℝ := fun t => γ * ((P ^ 2 + Q ^ 2) * t / 2 +
      (P ^ 2 - Q ^ 2) / (4 * Ω) * Real.sin ((2 * Ω) * t) + P * Q / (2 * Ω) * Real.cos ((2 * Ω) * t))
    have hG : ∀ t, HasDerivAt G (γ * v t ^ 2) t := by
      intro t
      have h1 := ((((hasDerivAt_id t).const_mul (P ^ 2 + Q ^ 2)).div_const 2).add
        ((hd_sin (2 * Ω) t).const_mul ((P ^ 2 - Q ^ 2) / (4 * Ω)))).add
        ((hd_cos (2 * Ω) t).const_mul (P * Q / (2 * Ω)))
      have h2 := h1.const_mul γ
      convert h2 using 1
      · funext y; simp only [G, Pi.add_apply, id]
      rw [hv]
      have hΩ0 : Ω ≠ 0 := hΩ.ne'
      have e1 : (P ^ 2 - Q ^ 2) / (4 * Ω) * (Real.cos (2 * Ω * t) * (2 * Ω)) =
          (P ^ 2 - Q ^ 2) / 2 * Real.cos (2 * Ω * t) := by field_simp; ring
      have e2 : P * Q / (2 * Ω) * (-Real.sin (2 * Ω * t) * (2 * Ω)) =
          -(P * Q) * Real.sin (2 * Ω * t) := by field_simp
      rw [e1, e2, show 2 * Ω * t = 2 * (Ω * t) by ring, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (γ * Q ^ 2) * Real.sin_sq_add_cos_sq (Ω * t)
    have hcont : Continuous (fun t => γ * v t ^ 2) := by
      rw [hvf]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
      (hcont.intervalIntegrable _ _)]
    have hΩ0 : Ω ≠ 0 := hΩ.ne'
    simp only [G]
    have e4 : 2 * Ω * (2 * π / Ω) = (4:ℕ) * π := by field_simp; push_cast; ring
    have e5 : 2 * Ω * (2 * π / Ω) = (2:ℕ) * (2 * π) := by field_simp; push_cast; ring
    rw [show Real.sin (2 * Ω * (2 * π / Ω)) = 0 by rw [e4, Real.sin_nat_mul_pi],
      show Real.cos (2 * Ω * (2 * π / Ω)) = 1 by rw [e5, Real.cos_nat_mul_two_pi]]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    have hnX : Complex.normSq X = g ^ 2 * Complex.normSq A /
        ((m * (Ω₀ ^ 2 - Ω ^ 2)) ^ 2 + (γ * Ω) ^ 2) := by
      have hnD : Complex.normSq D = (m * (Ω₀ ^ 2 - Ω ^ 2)) ^ 2 + (γ * Ω) ^ 2 := by
        rw [Complex.normSq_apply, hDre, hDim]; ring
      simp only [X]; rw [← hD, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, hnD]
      ring
    have hPQ : P ^ 2 + Q ^ 2 = Ω ^ 2 * Complex.normSq X := by
      simp only [P, Q]; rw [Complex.normSq_apply]; ring
    rw [hPQ, hnX]
    field_simp
    ring

/-! ## Grzbiet i doliny (V-18.20) -/

/-! ### Grzbiet i doliny (V-18.20) -/

noncomputable def fKonk (c r : ℝ) : ℝ := 2 * r * (1 - r) * (r - c)

/-- czynnik całkujący: rozwiązanie `h' = a·h` nie zmienia znaku. -/
lemma czynnik (h a : ℝ → ℝ) (ha : Continuous a) (hh : ∀ s, HasDerivAt h (a s * h s) s) (s : ℝ) :
    h s = h 0 * Real.exp (∫ u in (0:ℝ)..s, a u) := by
  set A := fun s => ∫ u in (0:ℝ)..s, a u with hA
  have hAd : ∀ s, HasDerivAt A (a s) s := fun s => (ha.integral_hasStrictDerivAt 0 s).hasDerivAt
  set G := fun s => h s * Real.exp (-A s) with hG
  have hGd : ∀ s, HasDerivAt G 0 s := by
    intro s
    have := (hh s).mul ((hAd s).neg.exp)
    convert this using 1; ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hGd s).differentiableAt) (fun s => (hGd s).deriv) s 0
  simp only [G, A, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

lemma zbieznosc (c : ℝ) (hc0 : 0 < c) (r : ℝ → ℝ) (hr : ∀ s, HasDerivAt r (fKonk c (r s)) s)
    (h0 : c < r 0) (h1 : r 0 < 1) : Tendsto r atTop (𝓝 1) := by
  have hrc : Continuous r := continuous_iff_continuousAt.mpr fun s => (hr s).continuousAt
  -- znak r − c, r i 1 − r zachowany
  have hA : ∀ s, c < r s := by
    intro s
    have := czynnik (fun s => r s - c) (fun s => 2 * r s * (1 - r s)) (by fun_prop)
      (fun s => by convert (hr s).sub_const c using 1; unfold fKonk; ring) s
    have : 0 < r s - c := by rw [this]; exact mul_pos (by linarith) (Real.exp_pos _)
    linarith
  have hB : ∀ s, r s < 1 := by
    intro s
    have := czynnik (fun s => 1 - r s) (fun s => -(2 * r s * (r s - c))) (by fun_prop)
      (fun s => by
        convert (hr s).const_sub 1 using 1; unfold fKonk; ring) s
    have : 0 < 1 - r s := by rw [this]; exact mul_pos (by linarith) (Real.exp_pos _)
    linarith
  have hpos : ∀ s, 0 < fKonk c (r s) := by
    intro s; unfold fKonk
    have := hA s; have := hB s
    have : 0 < r s := by linarith
    have : 0 < 1 - r s := by linarith
    have : 0 < r s - c := by linarith
    positivity
  have hmono : Monotone r := (strictMono_of_hasDerivAt_pos hr hpos).monotone
  have hbdd : BddAbove (Set.range r) := ⟨1, by rintro _ ⟨s, rfl⟩; exact (hB s).le⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ s, r s with hL
  have hL1 : L ≤ 1 := ciSup_le fun s => (hB s).le
  have hLeq : L = 1 := by
    by_contra hne
    have hLt : L < 1 := lt_of_le_of_ne hL1 hne
    set δ := 2 * r 0 * (1 - L) * (r 0 - c) with hδ
    have hδp : 0 < δ := by
      have : 0 < r 0 := by linarith
      have : 0 < 1 - L := by linarith
      have : 0 < r 0 - c := by linarith
      positivity
    have hder : ∀ s ∈ interior (Set.Ici (0:ℝ)), δ ≤ deriv r s := by
      intro s hs
      rw [interior_Ici] at hs
      rw [(hr s).deriv]; unfold fKonk
      have hs0 : r 0 ≤ r s := hmono (le_of_lt hs)
      have hsL : r s ≤ L := le_ciSup hbdd s
      have a1 : 0 < r 0 := by linarith
      have a2 : 0 ≤ 1 - L := by linarith
      have a3 : 0 ≤ r 0 - c := by linarith
      have b1 : r 0 - c ≤ r s - c := by linarith
      have b2 : 1 - L ≤ 1 - r s := by linarith
      calc δ = 2 * r 0 * (1 - L) * (r 0 - c) := rfl
        _ ≤ 2 * r s * (1 - r s) * (r s - c) := by
          apply mul_le_mul (mul_le_mul (by linarith) b2 a2 (by linarith)) b1 a3
          exact mul_nonneg (by linarith [hA s]) (by linarith [hB s])
    have hy : 0 ≤ (1 - r 0) / δ + 1 := by
      have : 0 ≤ (1 - r 0) / δ := div_nonneg (by linarith) hδp.le
      linarith
    have hgrow := (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv hrc.continuousOn
      (fun s _ => (hr s).differentiableAt.differentiableWithinAt) hder 0 (Set.mem_Ici.mpr le_rfl)
      ((1 - r 0) / δ + 1) (Set.mem_Ici.mpr hy) hy
    have hsL : r ((1 - r 0) / δ + 1) ≤ L := le_ciSup hbdd _
    have : δ * ((1 - r 0) / δ + 1 - 0) = (1 - r 0) + δ := by field_simp; ring
    linarith
  rw [hLeq] at ht
  exact ht

theorem V_18_20_petla (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (r : ℝ → ℝ)
    (hr : ∀ s, HasDerivAt r (fKonk (1 - p) (r s)) s) (h0 : r 0 ∈ Set.Ioo 0 1) :
    (1 - p < r 0 → Tendsto r atTop (𝓝 1)) ∧ (r 0 < 1 - p → Tendsto r atTop (𝓝 0)) ∧
    (r 0 = 1 - p → ∀ s, r s = 1 - p) := by
  refine ⟨fun h => zbieznosc (1 - p) (by linarith) r hr h h0.2, fun h => ?_, fun h => ?_⟩
  · -- symetria r ↦ 1 − r zamienia doliny
    have hr' : ∀ s, HasDerivAt (fun s => 1 - r s) (fKonk p (1 - r s)) s := by
      intro s; convert (hr s).const_sub 1 using 1; unfold fKonk; ring
    have := zbieznosc p hp0 (fun s => 1 - r s) hr' (by show p < 1 - r 0; linarith) (by show 1 - r 0 < 1; linarith [h0.1])
    have h2 := this.const_sub 1
    simp only [sub_sub_cancel, sub_self] at h2
    exact h2
  · intro s
    have hrc : Continuous r := continuous_iff_continuousAt.mpr fun s => (hr s).continuousAt
    have := czynnik (fun s => r s - (1 - p)) (fun s => 2 * r s * (1 - r s)) (by fun_prop)
      (fun s => by convert (hr s).sub_const (1 - p) using 1; unfold fKonk; ring) s
    simp only [h, sub_self, zero_mul] at this
    linarith

/-! ## Fragment pętli (V-17.31, model minimalny) -/

/-- model minimalny (V-17.31): fragment pętli nic nie mówi o sumie faz. -/
theorem V_17_31_model (N n : ℕ) [NeZero N] (S : Finset (Fin n)) (i₀ : Fin n) (hi : i₀ ∉ S)
    (f : Fin n → ZMod N) (s : ZMod N) :
    (Finset.univ.filter fun d : Fin n → ZMod N => (∀ i ∈ S, d i = f i) ∧ ∑ i, d i = s).card =
      N ^ (n - S.card - 1) := by
  classical
  set T := Finset.univ.filter fun d : Fin n → ZMod N => ∀ i ∈ S, d i = f i with hT
  set C := fun s : ZMod N => (Finset.univ.filter fun d : Fin n → ZMod N =>
    (∀ i ∈ S, d i = f i) ∧ ∑ i, d i = s).card with hC
  -- wszystkie wartości sumy równie liczne
  have hrown : ∀ s s', C s = C s' := by
    intro s s'
    simp only [hC]
    apply Finset.card_nbij' (fun d => d + Pi.single i₀ (s' - s)) (fun d => d - Pi.single i₀ (s' - s))
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      refine ⟨fun i hiS => ?_, ?_⟩
      · have : i ≠ i₀ := fun h => hi (h ▸ hiS)
        simp [Pi.single_apply, this, hd.1 i hiS]
      · simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, hd.2, Finset.sum_pi_single']; simp
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      refine ⟨fun i hiS => ?_, ?_⟩
      · have : i ≠ i₀ := fun h => hi (h ▸ hiS)
        simp [Pi.single_apply, this, hd.1 i hiS]
      · simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib, hd.2, Finset.sum_pi_single']; simp
    · intro d _; simp
    · intro d _; simp
  -- suma po wartościach = liczność ze stałym fragmentem
  have hsum : ∑ s : ZMod N, C s = T.card := by
    simp only [hC, hT]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun d : Fin n → ZMod N => ∑ i, d i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.filter_filter]
  have hTc : T.card = N ^ (n - S.card) := by
    have : T = Fintype.piFinset (fun i => if i ∈ S then {f i} else Finset.univ) := by
      ext d; simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i; split_ifs with hiS
        · simp [h i hiS]
        · simp
      · intro h i hiS; have := h i; simp only [hiS, ite_true, Finset.mem_singleton] at this
        exact this
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite Finset.card]
    rw [Finset.prod_ite]
    simp only [Finset.card_singleton, Finset.prod_const_one, one_mul, Finset.card_univ,
      ZMod.card, Finset.prod_const]
    congr 1
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [Finset.filter_mem_eq_inter]
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlt : S.card < n := by
    have : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hi (h ▸ Finset.mem_univ i₀)⟩
    simpa using Finset.card_lt_card this
  have key : N * C s = N ^ (n - S.card) := by
    rw [← hTc, ← hsum, Finset.sum_congr rfl (fun s' _ => hrown s' s), Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul]
  have e : n - S.card = (n - S.card - 1) + 1 := by omega
  rw [e, pow_succ] at key
  show C s = _
  have := Nat.eq_of_mul_eq_mul_left hN (key.trans (mul_comm _ _))
  exact this

/-! ### Holonomia pierścienia nie zależy od faz w węzłach (V-17.11, ostatnie zdanie ramki) -/

/-- skręt pętli (suma przesunięć na połączeniach) nie zmienia się przy zmianie faz w węzłach. -/
theorem V_17_11_cechowanie (n : ℕ) [NeZero n] (A θ : Fin n → ℝ) :
    ∑ k, (A k + (θ (k + 1) - θ k)) = ∑ k, A k := by
  rw [Finset.sum_add_distrib, suma_cykl n θ, add_zero]

/-! ### Ramka „Policzyliśmy” części V (V-R.10): część z dowodami -/

/-- koniunkcja twierdzeń tej partii i istniejących `Czesc5` (bez liczności V-17.25 i bez liczb 📊). -/
theorem V_R_10_petla :
    (type_of% @V_17_9_petla) ∧ (type_of% @V_17_17_petla) ∧ (type_of% @V_17_21_petla) ∧
    (type_of% @V_17_24_petla) ∧ (type_of% @V_17_25_trwalosc) ∧ (type_of% @V_17_26_petla) ∧
    (type_of% @V_17_26_cwierc) ∧ (type_of% @V_17_27_petla) ∧ (type_of% @V_17_29_petla) ∧
    (type_of% @V_18_6a_petla) ∧ (type_of% @V_18_6a_klik) ∧ (type_of% @V_18_6a_prazki) ∧
    (type_of% @V_18_20_petla) ∧ (type_of% @V_18_20_miara) ∧
    (type_of% @Czesc5.V_17_12) ∧ (type_of% @Czesc5.V_17_0) ∧ (type_of% @Czesc5.V_17_1) ∧
    (type_of% @Czesc5.V_18_9b) ∧ (type_of% @Czesc5.V_18_11) ∧ (type_of% @Czesc5.V_17_2) ∧
    (type_of% @Czesc5.V_17_11) :=
  ⟨@V_17_9_petla, @V_17_17_petla, @V_17_21_petla, @V_17_24_petla, @V_17_25_trwalosc,
    @V_17_26_petla, @V_17_26_cwierc, @V_17_27_petla, @V_17_29_petla, @V_18_6a_petla,
    @V_18_6a_klik, @V_18_6a_prazki, @V_18_20_petla, @V_18_20_miara, @Czesc5.V_17_12,
    @Czesc5.V_17_0, @Czesc5.V_17_1, @Czesc5.V_18_9b, @Czesc5.V_18_11, @Czesc5.V_17_2,
    @Czesc5.V_17_11⟩

/-! ## Runda 2 (V-17.25 most i liczności L = 2, 3; V-17.27 dołek sieci; V-R.10 ósemka) -/

/-! ### Most: model Θ_L ↔ sieć -/

/-- Kirchhoff w postaci słabej: stan stacjonarny ⇔ prądy nie wykonują pracy na żadnym przesunięciu `x`. -/
lemma stacj_iff {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ) :
    Stacjonarny E q ↔ ∀ x : Fin n → ℝ,
      (E.map fun e => Real.sin (q e.2 - q e.1) * (x e.2 - x e.1)).sum = 0 := by
  have rozklad : ∀ x : Fin n → ℝ, (E.map fun e => Real.sin (q e.2 - q e.1) * (x e.2 - x e.1)).sum =
      ∑ v, x v * (((E.filter fun e => e.2 = v).map fun e => Real.sin (q e.2 - q e.1)).sum -
        ((E.filter fun e => e.1 = v).map fun e => Real.sin (q e.2 - q e.1)).sum) := by
    intro x
    have e1 : (E.map fun e => Real.sin (q e.2 - q e.1) * (x e.2 - x e.1)).sum =
        (E.map fun e => Real.sin (q e.2 - q e.1) * x e.2).sum -
        (E.map fun e => Real.sin (q e.2 - q e.1) * x e.1).sum := by
      rw [← lsum_sub]; congr 1; apply List.map_congr_left; intro e _; ring
    rw [e1, podwojne E (fun e => Real.sin (q e.2 - q e.1)) x Prod.snd,
      podwojne E (fun e => Real.sin (q e.2 - q e.1)) x Prod.fst, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  constructor
  · intro hs x; rw [rozklad]; apply Finset.sum_eq_zero; intro v _; rw [hs v, sub_self, mul_zero]
  · intro h v
    have := (rozklad (fun w => if w = v then (1:ℝ) else 0)).symm.trans
      (h (fun w => if w = v then (1:ℝ) else 0))
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    linarith

/-- liczba węzłów thety `Θ_L`: A = 0, B = 1 i po `L − 1` węzłów wewnętrznych na każdej z trzech dróg
(dla `L ≥ 1` to `3L − 1`). -/
def NT (L : ℕ) : ℕ := 3 * (L - 1) + 2

/-- `j`-ty węzeł drogi `p` (`j = 0`: A, `j ≥ L`: B, `0 < j < L`: węzeł `2 + (L−1)p + (j−1)`). -/
def wezel (L : ℕ) (p : Fin 3) (j : ℕ) : Fin (NT L) :=
  if h0 : j = 0 then ⟨0, by unfold NT; omega⟩
  else if hj : j < L then ⟨2 + (L - 1) * p.val + (j - 1), by
      have : (L - 1) * p.val ≤ (L - 1) * 2 := Nat.mul_le_mul_left _ (by have := p.isLt; omega)
      unfold NT; omega⟩
  else ⟨1, by unfold NT; omega⟩

lemma wezel_val (L : ℕ) (p : Fin 3) (j : ℕ) : (wezel L p j).val =
    if j = 0 then 0 else if j < L then 2 + (L - 1) * p.val + (j - 1) else 1 := by
  unfold wezel; split_ifs <;> rfl

/-- połączenia thety: na drodze `p` połączenie `k` (`k < L`) biegnie od węzła `k` do węzła `k + 1`. -/
def thetaE (L : ℕ) : List (Fin (NT L) × Fin (NT L)) :=
  (List.finRange 3).flatMap fun p => List.ofFn fun k : Fin L => (wezel L p k.val, wezel L p (k.val + 1))

noncomputable def gN (g : Fin 3 → ℝ) (p : ℕ) : ℝ := if h : p < 3 then g ⟨p, h⟩ else 0

/-- stan thety wyznaczony przez trójkę różnic `g`: węzeł `i`-ty drogi `p` ma fazę `(i+1)·g p`,
A ma fazę 0, B ma fazę `L·g 0`. -/
noncomputable def qTheta (L : ℕ) (g : Fin 3 → ℝ) (v : Fin (NT L)) : ℝ :=
  if v.val = 0 then 0 else if v.val = 1 then (L : ℝ) * g 0
  else (((v.val - 2) % (L - 1) + 1 : ℕ) : ℝ) * gN g ((v.val - 2) / (L - 1))

lemma lsum_flatMap {α β : Type*} (l : List α) (G : α → List β) (f : β → ℝ) :
    ((l.flatMap G).map f).sum = (l.map fun a => ((G a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma sumE (L : ℕ) (f : Fin (NT L) × Fin (NT L) → ℝ) :
    ((thetaE L).map f).sum = ∑ p : Fin 3, ∑ k ∈ Finset.range L, f (wezel L p k, wezel L p (k + 1)) := by
  unfold thetaE
  rw [lsum_flatMap, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl; intro p _
  rw [List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun k => f (wezel L p k, wezel L p (k + 1))) L

lemma memE (L : ℕ) (e : Fin (NT L) × Fin (NT L)) (he : e ∈ thetaE L) :
    ∃ p : Fin 3, ∃ k < L, e = (wezel L p k, wezel L p (k + 1)) := by
  unfold thetaE at he
  rw [List.mem_flatMap] at he
  obtain ⟨p, _, hp⟩ := he
  rw [List.mem_ofFn] at hp
  obtain ⟨k, hk⟩ := hp
  exact ⟨p, k.val, k.isLt, hk.symm⟩

lemma q_wezel (L : ℕ) (hL : 2 ≤ L) (g : Fin 3 → ℝ) (p : Fin 3) (j : ℕ) (hj : j < L) :
    qTheta L g (wezel L p j) = j * g p := by
  unfold qTheta
  rw [wezel_val]
  by_cases h0 : j = 0
  · subst h0; simp
  · have h1 : ¬ (2 + (L - 1) * p.val + (j - 1) = 0) := by omega
    have h2 : ¬ (2 + (L - 1) * p.val + (j - 1) = 1) := by omega
    simp only [h0, hj, ite_true, ite_false, h1, h2]
    have e1 : 2 + (L - 1) * p.val + (j - 1) - 2 = (L - 1) * p.val + (j - 1) := by omega
    have hL1 : 0 < L - 1 := by omega
    rw [e1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : j - 1 < L - 1),
      Nat.mul_add_div hL1, Nat.div_eq_of_lt (by omega : j - 1 < L - 1), add_zero]
    have e2 : j - 1 + 1 = j := by omega
    rw [e2]
    simp [gN, p.isLt]

lemma q_wezel_L (L : ℕ) (g : Fin 3 → ℝ) (p : Fin 3) :
    qTheta L g (wezel L p L) = L * g 0 := by
  unfold qTheta; rw [wezel_val]
  by_cases h0 : L = 0
  · subst h0; simp
  · simp [h0]

/-- na każdym połączeniu drogi `p` różnica faz to `g p` modulo pełny obrót. -/
lemma roznica_E (L : ℕ) (hL : 2 ≤ L) (g : Fin 3 → ℝ) (hg : g ∈ stanyTheta L) (p : Fin 3)
    (k : ℕ) (hk : k < L) : ∃ m : ℤ,
      qTheta L g (wezel L p (k + 1)) - qTheta L g (wezel L p k) = g p + 2 * π * m := by
  rw [q_wezel L hL g p k hk]
  by_cases hk1 : k + 1 < L
  · refine ⟨0, ?_⟩; rw [q_wezel L hL g p (k + 1) hk1]; push_cast; ring
  · have e : k + 1 = L := by omega
    rw [e, q_wezel_L]
    obtain ⟨m, hm⟩ := hg.2.2 0 p
    refine ⟨m, ?_⟩
    have : (k : ℝ) = L - 1 := by rw [← e]; push_cast; ring
    rw [this, ← hm]; ring

lemma cos_pos_abs (x : ℝ) (h : |x| < π / 2) : 0 < Real.cos x := by
  rw [abs_lt] at h; exact Real.cos_pos_of_mem_Ioo ⟨h.1, h.2⟩

/-- **Most (B), kierunek ⇐**: każda trójka `g` z listy `stanyTheta L` daje stan stacjonarny thety
z `cos > 0` na każdym połączeniu. -/
theorem V_17_25_most (L : ℕ) (hL : 2 ≤ L) (g : Fin 3 → ℝ) (hg : g ∈ stanyTheta L) :
    Stacjonarny (thetaE L) (qTheta L g) ∧
    ∀ e ∈ thetaE L, 0 < Real.cos (qTheta L g e.2 - qTheta L g e.1) := by
  constructor
  · rw [stacj_iff]; intro x
    rw [sumE]
    have hs : ∀ p : Fin 3, ∀ k ∈ Finset.range L,
        Real.sin (qTheta L g (wezel L p (k + 1)) - qTheta L g (wezel L p k)) *
          (x (wezel L p (k + 1)) - x (wezel L p k)) =
        Real.sin (g p) * (x (wezel L p (k + 1)) - x (wezel L p k)) := by
      intro p k hk
      obtain ⟨m, hm⟩ := roznica_E L hL g hg p k (Finset.mem_range.mp hk)
      rw [hm, show g p + 2 * π * (m : ℝ) = g p + (m : ℝ) * (2 * π) by ring,
        Real.sin_add_int_mul_two_pi]
    rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (hs p))]
    have hA : ∀ p, wezel L p 0 = ⟨0, by unfold NT; omega⟩ := fun p => Fin.ext (by rw [wezel_val]; simp)
    have hB : ∀ p, wezel L p L = ⟨1, by unfold NT; omega⟩ := fun p => Fin.ext (by
      rw [wezel_val]; simp; omega)
    have ht : ∀ p : Fin 3, ∑ k ∈ Finset.range L,
        Real.sin (g p) * (x (wezel L p (k + 1)) - x (wezel L p k)) =
        Real.sin (g p) * (x ⟨1, by unfold NT; omega⟩ - x ⟨0, by unfold NT; omega⟩) := by
      intro p
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => x (wezel L p j)), hA, hB]
    rw [Finset.sum_congr rfl (fun p _ => ht p), ← Finset.sum_mul, hg.2.1, zero_mul]
  · intro e he
    obtain ⟨p, k, hk, rfl⟩ := memE L e he
    obtain ⟨m, hm⟩ := roznica_E L hL g hg p k hk
    simp only; rw [hm, show 2 * π * (m : ℝ) = (m : ℝ) * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
    exact cos_pos_abs _ (hg.1 p)

lemma wezel_eq_wew (L : ℕ) (p p0 : Fin 3) (j j0 : ℕ) (hj : j ≤ L) (h1 : 1 ≤ j0) (h2 : j0 < L) :
    wezel L p j = wezel L p0 j0 ↔ p = p0 ∧ j = j0 := by
  rw [Fin.ext_iff, wezel_val, wezel_val]
  fin_cases p <;> fin_cases p0 <;> simp <;> split_ifs <;> omega

/-- węzeł B. -/
def wB (L : ℕ) : Fin (NT L) := ⟨1, by unfold NT; omega⟩

lemma wezel_eq_B (L : ℕ) (hL : 2 ≤ L) (p : Fin 3) (j : ℕ) (hj : j ≤ L) :
    wezel L p j = wB L ↔ j = L := by
  rw [Fin.ext_iff, wezel_val, show (wB L).val = 1 from rfl]
  by_cases h0 : j = 0
  · rw [if_pos h0]; omega
  · rw [if_neg h0]
    by_cases h1 : j < L
    · rw [if_pos h1]; omega
    · rw [if_neg h1]; omega

lemma memE' (L : ℕ) (p : Fin 3) (k : ℕ) (hk : k < L) :
    (wezel L p k, wezel L p (k + 1)) ∈ thetaE L := by
  unfold thetaE
  rw [List.mem_flatMap]
  exact ⟨p, List.mem_finRange p, List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩⟩

lemma sin_cos_rowne (a b : ℝ) (hs : Real.sin a = Real.sin b) (ha : 0 < Real.cos a)
    (hb : 0 < Real.cos b) : ∃ m : ℤ, a = b + 2 * π * m := by
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp hs.symm
  · exact ⟨k, by rw [hk]; ring⟩
  · exfalso
    have : Real.cos a = - Real.cos b := by
      rw [hk, show (2 * (k : ℝ) + 1) * π - b = (π - b) + (k : ℝ) * (2 * π) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
    linarith

lemma abs_lt_of_cos_pos (x : ℝ) (h1 : -π < x) (h2 : x ≤ π) (hc : 0 < Real.cos x) : |x| < π / 2 := by
  rw [abs_lt]
  constructor
  · by_contra h; push Not at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -x) (by linarith) (by linarith)
    rw [Real.cos_neg] at this; linarith
  · by_contra h; push Not at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    linarith

/-- **Most (B), kierunek ⇒**: każdy stan stacjonarny thety z `cos > 0` na każdym połączeniu ma
na drodze `p` na każdym połączeniu tę samą różnicę faz `g p` (modulo pełny obrót), a trójka `g`
należy do `stanyTheta L`: `|g p| < ¼` obrotu, prądy dróg sumują się do zera, obiegi pętli domykają się
całkowitą liczbą obrotów. -/
theorem V_17_25_most_odwr (L : ℕ) (hL : 2 ≤ L) (q : Fin (NT L) → ℝ)
    (hs : Stacjonarny (thetaE L) q) (hc : ∀ e ∈ thetaE L, 0 < Real.cos (q e.2 - q e.1)) :
    ∃ g ∈ stanyTheta L, ∀ p : Fin 3, ∀ k < L, ∃ m : ℤ,
      q (wezel L p (k + 1)) - q (wezel L p k) = g p + 2 * π * m := by
  set d : Fin 3 → ℕ → ℝ := fun p k => q (wezel L p (k + 1)) - q (wezel L p k) with hd
  have hW : ∀ x : Fin (NT L) → ℝ, ∑ p : Fin 3, ∑ k ∈ Finset.range L,
      Real.sin (d p k) * (x (wezel L p (k + 1)) - x (wezel L p k)) = 0 := by
    intro x; have := (stacj_iff _ _).mp hs x; rw [sumE] at this; exact this
  have hcd : ∀ p k, k < L → 0 < Real.cos (d p k) := fun p k hk => by
    simpa only [hd] using hc _ (memE' L p k hk)
  -- (1) prąd w węźle wewnętrznym: wpływa tyle, ile wypływa
  have krok : ∀ p0 : Fin 3, ∀ j0, 1 ≤ j0 → j0 < L →
      Real.sin (d p0 (j0 - 1)) = Real.sin (d p0 j0) := by
    intro p0 j0 h1 h2
    have := hW (fun v => if v = wezel L p0 j0 then 1 else 0)
    have hx : ∀ p : Fin 3, ∀ k ∈ Finset.range L,
        Real.sin (d p k) * ((if wezel L p (k + 1) = wezel L p0 j0 then (1:ℝ) else 0) -
          (if wezel L p k = wezel L p0 j0 then (1:ℝ) else 0)) =
        if p = p0 then ((if k = j0 - 1 then Real.sin (d p k) else 0) -
          (if k = j0 then Real.sin (d p k) else 0)) else 0 := by
      intro p k hk
      have hk' := Finset.mem_range.mp hk
      rw [if_congr (wezel_eq_wew L p p0 (k + 1) j0 (by omega) h1 h2) rfl rfl,
        if_congr (wezel_eq_wew L p p0 k j0 (by omega) h1 h2) rfl rfl]
      by_cases hp : p = p0
      · simp only [hp, true_and, ite_true]
        have e : (k + 1 = j0) ↔ (k = j0 - 1) := by omega
        rw [if_congr e rfl rfl]; split_ifs <;> ring
      · simp [hp]
    rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (hx p))] at this
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_sub_distrib, Finset.mem_range] at this
    rw [if_pos (by omega), if_pos h2] at this
    linarith
  have stala : ∀ p : Fin 3, ∀ k, k < L → Real.sin (d p k) = Real.sin (d p 0) := by
    intro p k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), ← krok p (k + 1) (by omega) hk]
      rfl
  -- (2) reprezentant różnicy w przedziale (−½, ½] obrotu
  set g : Fin 3 → ℝ := fun p => toIocMod Real.two_pi_pos (-π) (d p 0) with hg
  have hgd : ∀ p, ∃ n : ℤ, d p 0 = g p + 2 * π * n := by
    intro p
    refine ⟨toIocDiv Real.two_pi_pos (-π) (d p 0), ?_⟩
    have := self_sub_toIocMod Real.two_pi_pos (-π) (d p 0)
    rw [zsmul_eq_mul] at this
    simp only [hg]; linarith
  have hcg : ∀ p, 0 < Real.cos (g p) := by
    intro p; obtain ⟨n, hn⟩ := hgd p
    have := hcd p 0 (by omega)
    rwa [hn, show g p + 2 * π * (n : ℝ) = g p + (n : ℝ) * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi] at this
  have habs : ∀ p, |g p| < π / 2 := by
    intro p
    have hm := toIocMod_mem_Ioc Real.two_pi_pos (-π) (d p 0)
    exact abs_lt_of_cos_pos _ hm.1 (by linarith [hm.2]) (hcg p)
  have hrep : ∀ p : Fin 3, ∀ k, ∃ m : ℤ, k < L → d p k = g p + 2 * π * m := by
    intro p k
    by_cases hk : k < L
    · obtain ⟨m1, hm1⟩ := sin_cos_rowne (d p k) (d p 0) (stala p k hk) (hcd p k hk)
        (hcd p 0 (by omega))
      obtain ⟨n, hn⟩ := hgd p
      exact ⟨m1 + n, fun _ => by rw [hm1, hn]; push_cast; ring⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose m hm using hrep
  have hsin : ∀ p : Fin 3, ∀ k, k < L → Real.sin (d p k) = Real.sin (g p) := by
    intro p k hk
    rw [hm p k hk, show g p + 2 * π * (m p k : ℝ) = g p + (m p k : ℝ) * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi]
  refine ⟨g, ⟨habs, ?_, ?_⟩, fun p k hk => ⟨m p k, hm p k hk⟩⟩
  · -- (3) węzeł B: prądy trzech dróg sumują się do zera
    have := hW (fun v => if v = wB L then 1 else 0)
    have hx : ∀ p : Fin 3, ∀ k ∈ Finset.range L,
        Real.sin (d p k) * ((if wezel L p (k + 1) = wB L then (1:ℝ) else 0) -
          (if wezel L p k = wB L then (1:ℝ) else 0)) =
        if k = L - 1 then Real.sin (g p) else 0 := by
      intro p k hk
      have hk' := Finset.mem_range.mp hk
      rw [if_congr (wezel_eq_B L hL p (k + 1) (by omega)) rfl rfl,
        if_congr (wezel_eq_B L hL p k (by omega)) rfl rfl, if_neg (by omega : k ≠ L),
        hsin p k hk']
      have e : (k + 1 = L) ↔ (k = L - 1) := by omega
      rw [if_congr e rfl rfl]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (hx p))] at this
    simp only [Finset.sum_ite_eq', Finset.mem_range] at this
    rw [Finset.sum_congr rfl (fun p _ => if_pos (by omega : L - 1 < L))] at this
    exact this
  · -- (4) obiegi pętli domykają się całkowitą liczbą obrotów
    have hsum : ∀ p : Fin 3, ∑ k ∈ Finset.range L, d p k = q ⟨1, by unfold NT; omega⟩ - q ⟨0, by unfold NT; omega⟩ := by
      intro p
      rw [Finset.sum_range_sub (fun j => q (wezel L p j))]
      have hA : wezel L p 0 = ⟨0, by unfold NT; omega⟩ := Fin.ext (by rw [wezel_val]; simp)
      have hB : wezel L p L = ⟨1, by unfold NT; omega⟩ := Fin.ext (by rw [wezel_val]; simp; omega)
      rw [hA, hB]
    have hsum2 : ∀ p : Fin 3, ∑ k ∈ Finset.range L, d p k =
        L * g p + 2 * π * ((∑ k ∈ Finset.range L, m p k : ℤ) : ℝ) := by
      intro p
      rw [Finset.sum_congr rfl (fun k hk => hm p k (Finset.mem_range.mp hk)),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast; ring
    intro i j
    refine ⟨(∑ k ∈ Finset.range L, m j k) - (∑ k ∈ Finset.range L, m i k), ?_⟩
    have hi := (hsum2 i).symm.trans (hsum i)
    have hj := (hsum2 j).symm.trans (hsum j)
    push_cast at hi hj ⊢
    linarith

/-! ### Liczności dla L = 2, 3 (V-17.25 (C), wariant autora) -/

lemma zero_stanyTheta (L : ℕ) : (0 : Fin 3 → ℝ) ∈ stanyTheta L :=
  ⟨fun j => by simp [pi_pos], by simp, fun i j => ⟨0, by simp⟩⟩

/-- licznik obiegów różnicy dwóch dróg: `2|k| < L`. -/
lemma licznik_ogr (L : ℕ) (hL : 1 ≤ L) (g : Fin 3 → ℝ) (hg : g ∈ stanyTheta L) (i j : Fin 3) :
    ∃ k : ℤ, (L : ℝ) * (g i - g j) = 2 * π * k ∧ -(L : ℤ) < 2 * k ∧ 2 * k < L := by
  obtain ⟨k, hk⟩ := hg.2.2 i j
  have hi := abs_lt.mp (hg.1 i); have hj := abs_lt.mp (hg.1 j)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨k, hk, ?_, ?_⟩
  · have : -(L : ℝ) < 2 * k := by
      by_contra h; push Not at h
      have h1 : 2 * π * (k : ℝ) ≤ -(L : ℝ) * π := by nlinarith [pi_pos]
      have h2 : -(L : ℝ) * π < (L : ℝ) * (g i - g j) := by nlinarith
      linarith
    exact_mod_cast this
  · have : (2 * k : ℝ) < L := by
      by_contra h; push Not at h
      have h1 : (L : ℝ) * π ≤ 2 * π * k := by nlinarith [pi_pos]
      have h2 : (L : ℝ) * (g i - g j) < (L : ℝ) * π := by nlinarith
      linarith
    exact_mod_cast this

lemma rowne_zero (L : ℕ) (g : Fin 3 → ℝ) (hg : g ∈ stanyTheta L) (h1 : g 1 = g 0)
    (h2 : g 2 = g 0) : g = 0 := by
  have hs := hg.2.1
  rw [Fin.sum_univ_three, h1, h2] at hs
  have hb := abs_lt.mp (hg.1 0)
  have h0 : g 0 = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos])
    (by linarith [pi_pos])).mp (by linarith)
  funext j; fin_cases j
  · exact h0
  · show g 1 = 0; rw [h1, h0]
  · show g 2 = 0; rw [h2, h0]

lemma cos_dwie_trzecie : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
lemma sin_dwie_trzecie : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- dwie drogi z różnicą `b`, jedna z różnicą o ⅓ obrotu większą: prądy się nie znoszą. -/
lemma theta3_A (b c : ℝ) (hc : c = b + 2 * π / 3) (hb : -(π / 2) < b) (hc2 : c < π / 2) :
    2 * Real.sin b + Real.sin c ≠ 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : Real.sin (b + π / 6) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])
  have e : 2 * Real.sin b + Real.sin c = Real.sqrt 3 * Real.sin (b + π / 6) := by
    rw [hc, Real.sin_add, Real.sin_add, cos_dwie_trzecie, sin_dwie_trzecie, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    linear_combination (-(Real.sin b) / 2) * h3
  rw [e]; exact (mul_neg_of_pos_of_neg h3p hneg).ne

lemma theta3_B (b c : ℝ) (hc : c = b + 2 * π / 3) (hb : |b| < π / 2) :
    Real.sin b + 2 * Real.sin c ≠ 0 := by
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : 0 < Real.cos b := by rw [abs_lt] at hb; exact Real.cos_pos_of_mem_Ioo ⟨hb.1, hb.2⟩
  have e : Real.sin b + 2 * Real.sin c = Real.sqrt 3 * Real.cos b := by
    rw [hc, Real.sin_add, cos_dwie_trzecie, sin_dwie_trzecie]; ring
  rw [e]; exact (mul_pos h3p hcos).ne'

lemma theta3_C (b c : ℝ) (hc : c = b - 2 * π / 3) (hb : b < π / 2) (hc2 : -(π / 2) < c) :
    2 * Real.sin b + Real.sin c ≠ 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < Real.sin (b - π / 6) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have e : 2 * Real.sin b + Real.sin c = Real.sqrt 3 * Real.sin (b - π / 6) := by
    rw [hc, Real.sin_sub, Real.sin_sub, cos_dwie_trzecie, sin_dwie_trzecie, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    linear_combination (-(Real.sin b) / 2) * h3
  rw [e]; exact (mul_pos h3p hpos).ne'

lemma theta3_D (b c : ℝ) (hc : c = b - 2 * π / 3) (hb : |b| < π / 2) :
    Real.sin b + 2 * Real.sin c ≠ 0 := by
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : 0 < Real.cos b := by rw [abs_lt] at hb; exact Real.cos_pos_of_mem_Ioo ⟨hb.1, hb.2⟩
  have e : Real.sin b + 2 * Real.sin c = -(Real.sqrt 3 * Real.cos b) := by
    rw [hc, Real.sin_sub, cos_dwie_trzecie, sin_dwie_trzecie]; ring
  rw [e]; exact neg_ne_zero.mpr (mul_pos h3p hcos).ne'

/-- **V-17.25 (C), L = 2, 3**: przy dwóch i przy trzech połączeniach na drogę jedynym stanem
z różnicami poniżej ćwierć obrotu jest stan bez skrętu. -/
theorem V_17_25_L23 : stanyTheta 2 = {0} ∧ stanyTheta 3 = {0} := by
  constructor
  · ext g; simp only [Set.mem_singleton_iff]
    constructor
    · intro hg
      obtain ⟨k1, e1, a1, b1⟩ := licznik_ogr 2 (by norm_num) g hg 1 0
      obtain ⟨k2, e2, a2, b2⟩ := licznik_ogr 2 (by norm_num) g hg 2 0
      have hk1 : k1 = 0 := by push_cast at a1 b1; omega
      have hk2 : k2 = 0 := by push_cast at a2 b2; omega
      subst hk1 hk2
      push_cast at e1 e2
      exact rowne_zero 2 g hg (by linarith) (by linarith)
    · rintro rfl; exact zero_stanyTheta 2
  · ext g; simp only [Set.mem_singleton_iff]
    constructor
    · intro hg
      obtain ⟨k1, e1, a1, b1⟩ := licznik_ogr 3 (by norm_num) g hg 1 0
      obtain ⟨k2, e2, a2, b2⟩ := licznik_ogr 3 (by norm_num) g hg 2 0
      obtain ⟨k3, e3, a3, b3⟩ := licznik_ogr 3 (by norm_num) g hg 2 1
      push_cast at a1 b1 a2 b2 a3 b3 e1 e2 e3
      have hk3 : k3 = k2 - k1 := by
        have : (k3 : ℝ) = k2 - k1 := by
          have := pi_pos
          have h : 2 * π * ((k3 : ℝ) - (k2 - k1)) = 0 := by linarith
          rcases mul_eq_zero.mp h with h | h
          · linarith
          · linarith
        exact_mod_cast this
      have hs := hg.2.1
      rw [Fin.sum_univ_three] at hs
      have hb := hg.1 0; have h1 := abs_lt.mp (hg.1 1); have h2 := abs_lt.mp (hg.1 2)
      have hb' := abs_lt.mp hb
      have hk1 : k1 = -1 ∨ k1 = 0 ∨ k1 = 1 := by omega
      have hk2 : k2 = -1 ∨ k2 = 0 ∨ k2 = 1 := by omega
      rcases hk1 with rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl <;> push_cast at e1 e2
      · have e : g 2 = g 1 := by linarith
        rw [e] at hs
        exact (theta3_D (g 0) (g 1) (by linarith) hb (by linarith)).elim
      · have e : g 2 = g 0 := by linarith
        rw [e] at hs
        exact (theta3_C (g 0) (g 1) (by linarith) (by linarith) (by linarith) (by linarith)).elim
      · omega
      · have e : g 1 = g 0 := by linarith
        rw [e] at hs
        exact (theta3_C (g 0) (g 2) (by linarith) (by linarith) (by linarith) (by linarith)).elim
      · exact rowne_zero 3 g hg (by linarith) (by linarith)
      · have e : g 1 = g 0 := by linarith
        rw [e] at hs
        exact (theta3_A (g 0) (g 2) (by linarith) (by linarith) (by linarith) (by linarith)).elim
      · omega
      · have e : g 2 = g 0 := by linarith
        rw [e] at hs
        exact (theta3_A (g 0) (g 1) (by linarith) (by linarith) (by linarith) (by linarith)).elim
      · have e : g 2 = g 1 := by linarith
        rw [e] at hs
        exact (theta3_B (g 0) (g 1) (by linarith) hb (by linarith)).elim
    · rintro rfl; exact zero_stanyTheta 3

/-! ### Ósemka: wspólna informacja skrętów wynosi zero (V-R.10, kreska 2) -/

lemma info_iloczyn (u v : Bool → ℝ) (h : (u true + u false) * (v true + v false) = 1) :
    infoWsp (fun i j => u i * v j) = 0 := by
  have key : ∀ x : ℝ, x * Real.logb 2 (x / x) = 0 := by
    intro x; by_cases hx : x = 0
    · simp [hx]
    · rw [div_self hx, Real.logb_one, mul_zero]
  unfold infoWsp
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  rw [show (u i * v true + u i * v false) * (u true * v j + u false * v j) = u i * v j by
    linear_combination (u i * v j) * h]
  exact key _

/-- energia stanu thety: `L` połączeń na drodze, każde z kosztem `1 − cos (g p)`. -/
lemma Fsiec_theta (L : ℕ) (hL : 2 ≤ L) (g : Fin 3 → ℝ) (hg : g ∈ stanyTheta L) :
    Fsiec (thetaE L) (qTheta L g) = L * ∑ p, (1 - Real.cos (g p)) := by
  unfold Fsiec; rw [sumE, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  have : ∀ k ∈ Finset.range L,
      1 - Real.cos (qTheta L g (wezel L p (k + 1)) - qTheta L g (wezel L p k)) = 1 - Real.cos (g p) := by
    intro k hk
    obtain ⟨m, hm⟩ := roznica_E L hL g hg p k (Finset.mem_range.mp hk)
    rw [hm, show g p + 2 * π * (m : ℝ) = g p + (m : ℝ) * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **V-17.25 (wariant autora, L = 2, 3)**: przy dwóch i trzech połączeniach na drogę każdy stan
stacjonarny thety z `cos > 0` na połączeniach jest stanem bez skrętu: na każdym połączeniu różnica
faz to całkowita liczba pełnych obrotów (czyli stan to wspólny obrót, modulo pełne obroty). -/
theorem V_17_25_jeden (L : ℕ) (hL : L = 2 ∨ L = 3) (q : Fin (NT L) → ℝ)
    (hs : Stacjonarny (thetaE L) q) (hc : ∀ e ∈ thetaE L, 0 < Real.cos (q e.2 - q e.1)) :
    ∀ e ∈ thetaE L, ∃ m : ℤ, q e.2 - q e.1 = 2 * π * m := by
  have hL2 : 2 ≤ L := by omega
  obtain ⟨g, hg, hd⟩ := V_17_25_most_odwr L hL2 q hs hc
  have hg0 : g = 0 := by
    rcases hL with rfl | rfl
    · have := V_17_25_L23.1 ▸ hg; exact this
    · have := V_17_25_L23.2 ▸ hg; exact this
  intro e he
  obtain ⟨p, k, hk, rfl⟩ := memE L e he
  obtain ⟨m, hm⟩ := hd p k hk
  exact ⟨m, by rw [hm, hg0]; simp⟩

/-- **V-17.27 (B)**: stan zapisany w thecie z sześcioma połączeniami na drogę (17 węzłów,
18 połączeń) jako stan sieci: jest stacjonarny, ma `cos > 0` na każdym połączeniu, energię
`18 − 6√7`, drogi różnią się nawinięciem o jeden pełny obrót (`6·(g₀ − g₁) = 2π`: druga droga
ma od A do B o pełny obrót mniej), i jest dołkiem (ścisłe minimum modulo wspólny obrót). -/
theorem V_17_27_dolek :
    let a := Real.arctan (Real.sqrt 3 / 5)
    let g : Fin 3 → ℝ := ![a, a - π / 3, a]
    NT 6 = 17 ∧ (thetaE 6).length = 18 ∧
    Stacjonarny (thetaE 6) (qTheta 6 g) ∧
    (∀ e ∈ thetaE 6, 0 < Real.cos (qTheta 6 g e.2 - qTheta 6 g e.1)) ∧
    Fsiec (thetaE 6) (qTheta 6 g) = 18 - 6 * Real.sqrt 7 ∧
    6 * (g 0 - g 1) = 2 * π ∧
    ∃ ε > 0, ∀ x : Fin (NT 6) → ℝ, (∀ v, |x v| < ε) → (∃ e ∈ thetaE 6, x e.1 ≠ x e.2) →
      Fsiec (thetaE 6) (qTheta 6 g) < Fsiec (thetaE 6) (qTheta 6 g + x) := by
  intro a g
  obtain ⟨hg, _, hE, _⟩ := V_17_27_petla
  have hm := V_17_25_most 6 (by norm_num) g hg
  refine ⟨rfl, ?_, hm.1, hm.2, ?_, ?_, V_17_25_trwalosc _ _ hm.1 hm.2⟩
  · simp [thetaE]
  · rw [Fsiec_theta 6 (by norm_num) g hg]; push_cast; exact hE
  · show 6 * (a - (a - π / 3)) = 2 * π; ring

/-- **V-R.10, kreska 2 (ósemka)**: dwie pętle ze wspólnym węzłem `v`; pętla 1 ma skręt `i`,
pętla 2 skręt `j`, a wagi pętli 2 nie zmieniają się przy wspólnym obrocie (jak w `Czesc5.V_17_10a`).
Wtedy rozkład skrętów jest iloczynem, więc wspólna informacja skrętów wynosi dokładnie zero. -/
theorem V_R_10_osemka {G : Type*} [AddCommGroup G] [Fintype G] {k1 k2 : ℕ}
    (w1 : Bool → G → (Fin k1 → G) → ℝ) (w2 : Bool → G → (Fin k2 → G) → ℝ)
    (hw2 : ∀ j c v ω, w2 j (v + c) (fun i => ω i + c) = w2 j v ω)
    (hT : (∑ i, ∑ j, ∑ v, ∑ ω1, ∑ ω2, w1 i v ω1 * w2 j v ω2) ≠ 0) :
    infoWsp (fun i j => (∑ v, ∑ ω1, ∑ ω2, w1 i v ω1 * w2 j v ω2) /
      (∑ i, ∑ j, ∑ v, ∑ ω1, ∑ ω2, w1 i v ω1 * w2 j v ω2)) = 0 := by
  set Z2 : Bool → ℝ := fun j => ∑ ω, w2 j 0 ω with hZ2
  set A : Bool → ℝ := fun i => ∑ v, ∑ ω1, w1 i v ω1 with hA
  have hZ : ∀ j v, ∑ ω, w2 j v ω = Z2 j := fun j v => Czesc5.V_17_10a (w2 j) (hw2 j) v 0
  have hfac : ∀ i j, (∑ v, ∑ ω1, ∑ ω2, w1 i v ω1 * w2 j v ω2) = A i * Z2 j := by
    intro i j
    simp only [hA, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro ω1 _
    rw [← Finset.mul_sum, hZ]
  simp only [hfac] at hT ⊢
  rw [show (fun i j => A i * Z2 j / ∑ i, ∑ j, A i * Z2 j) =
    (fun i j => (A i / ∑ i, ∑ j, A i * Z2 j) * Z2 j) by funext i j; ring]
  apply info_iloczyn
  simp only [Fintype.sum_bool] at hT ⊢
  rw [← add_div, div_mul_eq_mul_div, div_eq_one_iff_eq hT]
  ring

/-! ### Spływanie nie podnosi energii (V-17.27 (C), krok dyskretny) -/

lemma lsum_le {α : Type*} (E : List α) (f g : α → ℝ) (h : ∀ e ∈ E, f e ≤ g e) :
    (E.map f).sum ≤ (E.map g).sum := by
  induction E with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); have := ih (fun e he => h e (by simp [he])); linarith

lemma sin_przyrost (θ t : ℝ) : Real.sin (θ + t) - Real.sin θ ≤ |t| := by
  rw [Real.sin_sub_sin]
  have h1 := Real.abs_sin_le_abs (x := (θ + t - θ) / 2)
  have h2 := Real.abs_cos_le_one ((θ + t + θ) / 2)
  have e : (θ + t - θ) / 2 = t / 2 := by ring
  rw [e, abs_div, abs_two] at h1
  have := abs_mul (Real.sin (t / 2)) (Real.cos ((θ + t + θ) / 2))
  have h3 : |Real.sin (t / 2) * Real.cos ((θ + t + θ) / 2)| ≤ |t| / 2 := by
    rw [this]; nlinarith [abs_nonneg (Real.sin (t / 2)), abs_nonneg (Real.cos ((θ + t + θ) / 2))]
  rw [e]
  have := le_abs_self (Real.sin (t / 2) * Real.cos ((θ + t + θ) / 2))
  linarith

/-- Taylor z resztą: `cos θ − cos(θ + δ) ≤ sin θ · δ + δ²/2` dla wszystkich `θ, δ`. -/
lemma cos_taylor_dod (θ t : ℝ) (ht : 0 ≤ t) :
    Real.cos θ - Real.cos (θ + t) ≤ Real.sin θ * t + t ^ 2 / 2 := by
  set φ : ℝ → ℝ := fun s => s ^ 2 / 2 - Real.cos θ + Real.cos (θ + s) + Real.sin θ * s with hφ
  have hd : ∀ s, HasDerivAt φ (s - Real.sin (θ + s) + Real.sin θ) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const 2
      convert this using 1; push_cast; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (θ + s)) (-Real.sin (θ + s)) s := by
      simpa using ((hasDerivAt_id' s).const_add θ).cos
    have h3 : HasDerivAt (fun s : ℝ => Real.sin θ * s) (Real.sin θ) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.sin θ)
    have := ((h1.sub_const (Real.cos θ)).add h2).add h3
    convert this using 1
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hd s).deriv]
      have := sin_przyrost θ s
      rw [abs_of_pos hs] at this; linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hφ, Real.cos_add] at this
  simp only [Real.cos_add]
  norm_num at this
  linarith

lemma cos_taylor (θ δ : ℝ) : Real.cos θ - Real.cos (θ + δ) ≤ Real.sin θ * δ + δ ^ 2 / 2 := by
  rcases le_or_gt 0 δ with h | h
  · exact cos_taylor_dod θ δ h
  · have := cos_taylor_dod (-θ) (-δ) (by linarith)
    rw [Real.cos_neg, Real.sin_neg, show -θ + -δ = -(θ + δ) by ring, Real.cos_neg] at this
    nlinarith

/-- gradient energii sieci w węźle `v`: prąd wpływający minus wypływający. -/
noncomputable def grad {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ) : Fin n → ℝ := fun v =>
  ((E.filter fun e => e.2 = v).map fun e => Real.sin (q e.2 - q e.1)).sum -
  ((E.filter fun e => e.1 = v).map fun e => Real.sin (q e.2 - q e.1)).sum

lemma dlugosc_sum {α : Type*} (l : List α) : (l.map fun _ => (1 : ℝ)).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- **V-17.27 (C), lemat przepływu**: krok spływania `q ↦ q − η·grad` przy `Δ·η ≤ 1`
(`Δ` = największa liczba końców połączeń w jednym węźle) nie podnosi energii. -/
theorem V_17_27_splyw {n : ℕ} (E : List (Fin n × Fin n)) (Δ : ℕ)
    (hΔ : ∀ v, (E.filter fun e => e.2 = v).length + (E.filter fun e => e.1 = v).length ≤ Δ)
    (η : ℝ) (h0 : 0 ≤ η) (h1 : Δ * η ≤ 1) (q : Fin n → ℝ) :
    Fsiec E (q - η • grad E q) ≤ Fsiec E q := by
  set G := grad E q
  set x : Fin n → ℝ := fun v => -(η * G v) with hx
  have hq : q - η • G = q + x := by funext v; simp [hx]; ring
  rw [hq]
  -- (1) różnica energii ≤ praca prądów + połowa sumy kwadratów
  have hdiff : Fsiec E (q + x) - Fsiec E q ≤
      (E.map fun e => Real.sin (q e.2 - q e.1) * (x e.2 - x e.1)).sum +
      (E.map fun e => (x e.2 - x e.1) ^ 2 / 2).sum := by
    unfold Fsiec; rw [← lsum_sub, ← lsum_add]
    apply lsum_le; intro e _
    simp only [Pi.add_apply]
    rw [show q e.2 + x e.2 - (q e.1 + x e.1) = (q e.2 - q e.1) + (x e.2 - x e.1) by ring]
    have := cos_taylor (q e.2 - q e.1) (x e.2 - x e.1); linarith
  -- (2) praca prądów = Σ x_v · G_v = −η Σ G_v²
  have hpraca : (E.map fun e => Real.sin (q e.2 - q e.1) * (x e.2 - x e.1)).sum =
      -η * ∑ v, G v ^ 2 := by
    have e1 : (E.map fun e => Real.sin (q e.2 - q e.1) * (x e.2 - x e.1)).sum =
        (E.map fun e => Real.sin (q e.2 - q e.1) * x e.2).sum -
        (E.map fun e => Real.sin (q e.2 - q e.1) * x e.1).sum := by
      rw [← lsum_sub]; congr 1; apply List.map_congr_left; intro e _; ring
    rw [e1, podwojne E (fun e => Real.sin (q e.2 - q e.1)) x Prod.snd,
      podwojne E (fun e => Real.sin (q e.2 - q e.1)) x Prod.fst, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    simp only [hx, G, grad]; ring
  -- (3) Σ (x₂ − x₁)² ≤ 2 Σ_v deg(v) x_v² ≤ 2Δ Σ x_v²
  have hkw : (E.map fun e => (x e.2 - x e.1) ^ 2 / 2).sum ≤ Δ * ∑ v, x v ^ 2 := by
    have hle : (E.map fun e => (x e.2 - x e.1) ^ 2 / 2).sum ≤
        (E.map fun e => 1 * (x e.2 ^ 2)).sum + (E.map fun e => 1 * (x e.1 ^ 2)).sum := by
      rw [← lsum_add]; apply lsum_le; intro e _; nlinarith [sq_nonneg (x e.2 + x e.1)]
    rw [podwojne E (fun _ => 1) (fun v => x v ^ 2) Prod.snd,
      podwojne E (fun _ => 1) (fun v => x v ^ 2) Prod.fst, ← Finset.sum_add_distrib] at hle
    refine le_trans hle ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    rw [dlugosc_sum, dlugosc_sum, ← mul_add]
    have : ((E.filter fun e => e.2 = v).length : ℝ) + (E.filter fun e => e.1 = v).length ≤ Δ := by
      exact_mod_cast hΔ v
    nlinarith [sq_nonneg (x v)]
  have hxG : ∑ v, x v ^ 2 = η ^ 2 * ∑ v, G v ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; simp only [hx]; ring
  have hG : 0 ≤ ∑ v, G v ^ 2 := Finset.sum_nonneg (fun v _ => sq_nonneg _)
  rw [hpraca] at hdiff; rw [hxG] at hkw
  have : (Δ : ℝ) * (η ^ 2 * ∑ v, G v ^ 2) ≤ η * ∑ v, G v ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg h0 hG)
    nlinarith
  linarith

/-! ### Ramka „Policzyliśmy” części V (V-R.10), runda 2 -/

/-- koniunkcja rundy 2: runda 1 (`V_R_10_petla`) + most model ↔ sieć, liczności L = 2, 3,
stan zapisany jako dołek sieci 17 węzłów, ósemka z informacją zero. -/
theorem V_R_10_r2 :
    (type_of% @V_R_10_petla) ∧ (type_of% @V_17_25_most) ∧ (type_of% @V_17_25_most_odwr) ∧
    (type_of% @V_17_25_L23) ∧ (type_of% @V_17_25_jeden) ∧ (type_of% @V_17_27_dolek) ∧
    (type_of% @V_R_10_osemka) ∧ (type_of% @V_17_27_splyw) ∧ (type_of% @Czesc5.V_17_10a) ∧ (type_of% @Czesc5.V_17_10b) :=
  ⟨@V_R_10_petla, @V_17_25_most, @V_17_25_most_odwr, @V_17_25_L23, @V_17_25_jeden,
    @V_17_27_dolek, @V_R_10_osemka, @V_17_27_splyw, @Czesc5.V_17_10a, @Czesc5.V_17_10b⟩

/-! ## Runda 3 (V-17.25 (D) liczności L = 4, 5, 6, 8; stabilność Lapunowa) -/

namespace Licz


noncomputable def cs (L : ℕ) (n : ℤ) : ℝ := Real.cos (2 * π * n / L)
def mxZ (k1 k2 : ℤ) : ℤ := max 0 (max k1 k2)
def mnZ (k1 k2 : ℤ) : ℤ := min 0 (min k1 k2)
def Kz (k1 k2 : ℤ) : Fin 3 → ℤ := ![0, k1, k2]
noncomputable def gk (L : ℕ) (k1 k2 : ℤ) (a : ℝ) : Fin 3 → ℝ := fun j => a - 2 * π * Kz k1 k2 j / L
noncomputable def lo (L : ℕ) (k1 k2 : ℤ) : ℝ := 2 * π * mxZ k1 k2 / L - π / 2
noncomputable def hi (L : ℕ) (k1 k2 : ℤ) : ℝ := 2 * π * mnZ k1 k2 / L + π / 2
noncomputable def fk (L : ℕ) (k1 k2 : ℤ) (a : ℝ) : ℝ := ∑ j, Real.sin (gk L k1 k2 a j)
def Box (L : ℕ) (k1 k2 : ℤ) : Prop := 2 * (mxZ k1 k2 - mnZ k1 k2) < L
def realFeas (L : ℕ) (k1 k2 : ℤ) : Prop :=
  0 < ∑ j, cs L (mxZ k1 k2 - Kz k1 k2 j) ∧ 0 < ∑ j, cs L (Kz k1 k2 j - mnZ k1 k2)

lemma Kz_le (k1 k2 : ℤ) (j : Fin 3) : Kz k1 k2 j ≤ mxZ k1 k2 ∧ mnZ k1 k2 ≤ Kz k1 k2 j := by
  fin_cases j <;> simp [Kz, mxZ, mnZ]

lemma Kz_mx (k1 k2 : ℤ) : ∃ j, Kz k1 k2 j = mxZ k1 k2 := by
  unfold mxZ; rcases max_choice 0 (max k1 k2) with h | h <;> rw [h]
  · exact ⟨0, rfl⟩
  · rcases max_choice k1 k2 with h' | h' <;> rw [h']
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma Kz_mn (k1 k2 : ℤ) : ∃ j, Kz k1 k2 j = mnZ k1 k2 := by
  unfold mnZ; rcases min_choice 0 (min k1 k2) with h | h <;> rw [h]
  · exact ⟨0, rfl⟩
  · rcases min_choice k1 k2 with h' | h' <;> rw [h']
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma adm (L : ℕ) (hL : 0 < L) (k1 k2 : ℤ) (a : ℝ) :
    (∀ j, |gk L k1 k2 a j| < π / 2) ↔ lo L k1 k2 < a ∧ a < hi L k1 k2 := by
  have hs : (0:ℝ) < 2 * π / L := by positivity
  have hc : ∀ n : ℤ, 2 * π * (n:ℝ) / L = (2 * π / L) * n := fun n => by ring
  simp only [gk, lo, hi, hc]
  constructor
  · intro h
    obtain ⟨j1, hj1⟩ := Kz_mx k1 k2
    obtain ⟨j2, hj2⟩ := Kz_mn k1 k2
    have h1 := abs_lt.mp (h j1); have h2 := abs_lt.mp (h j2)
    rw [hj1] at h1; rw [hj2] at h2
    constructor <;> linarith [h1.1, h2.2]
  · rintro ⟨h1, h2⟩ j
    obtain ⟨hx, hn⟩ := Kz_le k1 k2 j
    have hx' : (2 * π / L) * (Kz k1 k2 j : ℝ) ≤ (2 * π / L) * (mxZ k1 k2 : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hs.le
    have hn' : (2 * π / L) * (mnZ k1 k2 : ℝ) ≤ (2 * π / L) * (Kz k1 k2 j : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hs.le
    rw [abs_lt]; constructor <;> linarith

lemma box_iff (L : ℕ) (hL : 0 < L) (k1 k2 : ℤ) : Box L k1 k2 ↔ lo L k1 k2 < hi L k1 k2 := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have e : hi L k1 k2 - lo L k1 k2 =
      (π / L) * ((L:ℝ) - 2 * ((mxZ k1 k2 - mnZ k1 k2 : ℤ) : ℝ)) := by
    unfold lo hi; push_cast; field_simp; ring
  rw [← sub_pos, e, mul_pos_iff_of_pos_left (by positivity), sub_pos, Box]
  constructor <;> intro h <;> exact_mod_cast h

lemma f_lo (L : ℕ) (k1 k2 : ℤ) :
    fk L k1 k2 (lo L k1 k2) = -∑ j, cs L (mxZ k1 k2 - Kz k1 k2 j) := by
  simp only [fk, gk, lo, cs, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [show 2 * π * (mxZ k1 k2 : ℝ) / L - π / 2 - 2 * π * (Kz k1 k2 j : ℝ) / L =
      2 * π * ((mxZ k1 k2 - Kz k1 k2 j : ℤ) : ℝ) / L - π / 2 by push_cast; ring,
    Real.sin_sub_pi_div_two]

lemma f_hi (L : ℕ) (k1 k2 : ℤ) :
    fk L k1 k2 (hi L k1 k2) = ∑ j, cs L (Kz k1 k2 j - mnZ k1 k2) := by
  simp only [fk, gk, hi, cs]
  apply Finset.sum_congr rfl; intro j _
  rw [show 2 * π * (mnZ k1 k2 : ℝ) / L + π / 2 - 2 * π * (Kz k1 k2 j : ℝ) / L =
      -(2 * π * ((Kz k1 k2 j - mnZ k1 k2 : ℤ) : ℝ) / L) + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_neg]

lemma f_deriv (L : ℕ) (k1 k2 : ℤ) (a : ℝ) :
    HasDerivAt (fk L k1 k2) (∑ j, Real.cos (gk L k1 k2 a j)) a := by
  have h : ∀ j : Fin 3, HasDerivAt (fun a => Real.sin (gk L k1 k2 a j))
      (Real.cos (gk L k1 k2 a j)) a := by
    intro j; simp only [gk]
    simpa using ((hasDerivAt_id a).sub_const (2 * π * (Kz k1 k2 j : ℝ) / L)).sin
  exact HasDerivAt.sum (u := Finset.univ) (fun j _ => h j)

lemma f_mono (L : ℕ) (hL : 0 < L) (k1 k2 : ℤ) :
    StrictMonoOn (fk L k1 k2) (Set.Icc (lo L k1 k2) (hi L k1 k2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x _ => (f_deriv L k1 k2 x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(f_deriv L k1 k2 x).deriv]
    have ha := (adm L hL k1 k2 x).mpr hx
    exact Finset.sum_pos (fun j _ => cos_pos_abs _ (ha j)) Finset.univ_nonempty

lemma root_iff (L : ℕ) (hL : 0 < L) (k1 k2 : ℤ) (hlh : lo L k1 k2 < hi L k1 k2) :
    (∃ a, lo L k1 k2 < a ∧ a < hi L k1 k2 ∧ fk L k1 k2 a = 0) ↔ realFeas L k1 k2 := by
  have hm := f_mono L hL k1 k2
  have e1 := f_lo L k1 k2
  have e2 := f_hi L k1 k2
  unfold realFeas
  constructor
  · rintro ⟨a, h1, h2, h0⟩
    have i1 := hm ⟨le_rfl, hlh.le⟩ ⟨h1.le, h2.le⟩ h1
    have i2 := hm ⟨h1.le, h2.le⟩ ⟨hlh.le, le_rfl⟩ h2
    constructor <;> linarith
  · rintro ⟨p1, p2⟩
    have hcont : ContinuousOn (fk L k1 k2) (Set.Icc (lo L k1 k2) (hi L k1 k2)) :=
      fun x _ => (f_deriv L k1 k2 x).continuousAt.continuousWithinAt
    obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := intermediate_value_Icc hlh.le hcont
      (show (0:ℝ) ∈ Set.Icc (fk L k1 k2 (lo L k1 k2)) (fk L k1 k2 (hi L k1 k2)) from
        ⟨by linarith, by linarith⟩)
    refine ⟨a, lt_of_le_of_ne ha1 ?_, lt_of_le_of_ne ha2 ?_, ha⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

lemma gk_mem (L : ℕ) (hL : 0 < L) (k1 k2 : ℤ) (a : ℝ) (h1 : lo L k1 k2 < a) (h2 : a < hi L k1 k2)
    (h0 : fk L k1 k2 a = 0) : gk L k1 k2 a ∈ stanyTheta L := by
  have hL' : (L:ℝ) ≠ 0 := by positivity
  refine ⟨(adm L hL k1 k2 a).mpr ⟨h1, h2⟩, h0, fun i j => ⟨Kz k1 k2 j - Kz k1 k2 i, ?_⟩⟩
  simp only [gk]; push_cast; field_simp; ring

lemma stany_repr (L : ℕ) (hL : 0 < L) (g : Fin 3 → ℝ) (hg : g ∈ stanyTheta L) :
    ∃ k1 k2 : ℤ, g = gk L k1 k2 (g 0) := by
  obtain ⟨k1, hk1⟩ := hg.2.2 0 1
  obtain ⟨k2, hk2⟩ := hg.2.2 0 2
  have hL' : (L:ℝ) ≠ 0 := by positivity
  have e1 : g 1 = g 0 - 2 * π * k1 / L := by field_simp; linarith
  have e2 : g 2 = g 0 - 2 * π * k2 / L := by field_simp; linarith
  refine ⟨k1, k2, ?_⟩
  funext j; fin_cases j
  · simp [gk, Kz]
  · simp [gk, Kz, e1]
  · simp [gk, Kz, e2]

theorem ncard_ogolne (L : ℕ) (hL : 0 < L) (S : Finset (ℤ × ℤ))
    (hS : ∀ k1 k2, Box L k1 k2 → (realFeas L k1 k2 ↔ (k1, k2) ∈ S))
    (hSB : ∀ p ∈ S, Box L p.1 p.2) : (stanyTheta L).ncard = S.card := by
  classical
  let G : ℤ × ℤ → (Fin 3 → ℝ) := fun p =>
    if h : ∃ a, lo L p.1 p.2 < a ∧ a < hi L p.1 p.2 ∧ fk L p.1 p.2 a = 0
    then gk L p.1 p.2 h.choose else 0
  have hG : ∀ p ∈ S, ∃ a, lo L p.1 p.2 < a ∧ a < hi L p.1 p.2 ∧ fk L p.1 p.2 a = 0 ∧
      G p = gk L p.1 p.2 a := by
    intro p hp
    have hb := hSB p hp
    have h : ∃ a, lo L p.1 p.2 < a ∧ a < hi L p.1 p.2 ∧ fk L p.1 p.2 a = 0 :=
      (root_iff L hL p.1 p.2 ((box_iff L hL _ _).mp hb)).mpr ((hS p.1 p.2 hb).mpr hp)
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2, by simp only [G, dif_pos h]⟩
  have himg : stanyTheta L = G '' (S : Set (ℤ × ℤ)) := by
    ext g; constructor
    · intro hg
      obtain ⟨k1, k2, he⟩ := stany_repr L hL g hg
      have ha : lo L k1 k2 < g 0 ∧ g 0 < hi L k1 k2 := (adm L hL k1 k2 (g 0)).mp (he ▸ hg.1)
      have h0 : fk L k1 k2 (g 0) = 0 := by
        have := hg.2.1; rw [he] at this; exact this
      have hlh : lo L k1 k2 < hi L k1 k2 := ha.1.trans ha.2
      have hp : (k1, k2) ∈ S :=
        (hS k1 k2 ((box_iff L hL _ _).mpr hlh)).mp ((root_iff L hL k1 k2 hlh).mp ⟨g 0, ha.1, ha.2, h0⟩)
      refine ⟨(k1, k2), hp, ?_⟩
      obtain ⟨a, h1, h2, h3, h4⟩ := hG (k1, k2) hp
      have : a = g 0 := (f_mono L hL k1 k2).injOn ⟨h1.le, h2.le⟩ ⟨ha.1.le, ha.2.le⟩ (h3.trans h0.symm)
      rw [h4, this, ← he]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, h1, h2, h0, he⟩ := hG p hp
      rw [he]; exact gk_mem L hL _ _ a h1 h2 h0
  have hinj : Set.InjOn G S := by
    intro p hp p' hp' he
    obtain ⟨a, -, -, -, ha⟩ := hG p hp
    obtain ⟨a', -, -, -, ha'⟩ := hG p' hp'
    rw [ha, ha'] at he
    have e0 := congrFun he 0; have e1 := congrFun he 1; have e2 := congrFun he 2
    simp only [gk, Kz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, mul_zero, zero_div, sub_zero] at e0 e1 e2
    have hL' : (L:ℝ) ≠ 0 := by positivity
    have hpi := pi_pos
    rw [e0] at e1 e2
    have k1e : (p.1 : ℝ) = p'.1 := by
      have : 2 * π * (p.1 : ℝ) / L = 2 * π * p'.1 / L := by linarith
      field_simp at this; nlinarith
    have k2e : (p.2 : ℝ) = p'.2 := by
      have : 2 * π * (p.2 : ℝ) / L = 2 * π * p'.2 / L := by linarith
      field_simp at this; nlinarith
    exact Prod.ext (by exact_mod_cast k1e) (by exact_mod_cast k2e)
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset]


def boxZ : Finset (ℤ × ℤ) := Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
def feasB (L : ℕ) (p : ℤ × ℤ) : Bool :=
  decide (2 * (mxZ p.1 p.2 - mnZ p.1 p.2) < L) &&
  (decide (3 * (mxZ p.1 p.2 - mnZ p.1 p.2) < L) ||
    (decide (mnZ p.1 p.2 < p.1 + p.2 - mxZ p.1 p.2 - mnZ p.1 p.2) &&
     decide (p.1 + p.2 - mxZ p.1 p.2 - mnZ p.1 p.2 < mxZ p.1 p.2)))
def SL (L : ℕ) : Finset (ℤ × ℤ) := boxZ.filter (fun p => feasB L p = true)


lemma cs_zero (L : ℕ) : cs L 0 = 1 := by simp [cs]
lemma cs8_1 : cs 8 1 = Real.sqrt 2 / 2 := by
  rw [cs, show 2 * π * ((1:ℤ):ℝ) / ((8:ℕ):ℝ) = π / 4 by push_cast; ring, Real.cos_pi_div_four]
lemma cs8_2 : cs 8 2 = 0 := by
  rw [cs, show 2 * π * ((2:ℤ):ℝ) / ((8:ℕ):ℝ) = π / 2 by push_cast; ring, Real.cos_pi_div_two]
lemma cs8_3 : cs 8 3 = -(Real.sqrt 2 / 2) := by
  rw [cs, show 2 * π * ((3:ℤ):ℝ) / ((8:ℕ):ℝ) = π - π / 4 by push_cast; ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

lemma cs4_1 : cs 4 1 = 0 := by
  rw [cs, show 2 * π * ((1:ℤ):ℝ) / ((4:ℕ):ℝ) = π / 2 by push_cast; ring, Real.cos_pi_div_two]
lemma cs6_1 : cs 6 1 = 1 / 2 := by
  rw [cs, show 2 * π * ((1:ℤ):ℝ) / ((6:ℕ):ℝ) = π / 3 by push_cast; ring, Real.cos_pi_div_three]
lemma cs6_2 : cs 6 2 = -(1 / 2) := by
  rw [cs, show 2 * π * ((2:ℤ):ℝ) / ((6:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
lemma cs5_1 : cs 5 1 = (Real.sqrt 5 - 1) / 4 := by
  rw [cs, show 2 * π * ((1:ℤ):ℝ) / ((5:ℕ):ℝ) = 2 * (π / 5) by push_cast; ring, Real.cos_two_mul,
    Real.cos_pi_div_five]
  have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8) * this
lemma cs5_2 : cs 5 2 = -((1 + Real.sqrt 5) / 4) := by
  rw [cs, show 2 * π * ((2:ℤ):ℝ) / ((5:ℕ):ℝ) = π - π / 5 by push_cast; ring, Real.cos_pi_sub,
    Real.cos_pi_div_five]

lemma sqrt2_bd : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt5_bd : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma box_bd (L : ℕ) (hL : L ≤ 8) (k1 k2 : ℤ) (hb : Box L k1 k2) :
    -3 ≤ k1 ∧ k1 ≤ 3 ∧ -3 ≤ k2 ∧ k2 ≤ 3 := by
  have h0 := Kz_le k1 k2 0; have h1 := Kz_le k1 k2 1; have h2 := Kz_le k1 k2 2
  simp only [Kz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  unfold Box at hb
  have : (L : ℤ) ≤ 8 := by exact_mod_cast hL
  omega

lemma mem_SL (L : ℕ) (k1 k2 : ℤ) (hb : -3 ≤ k1 ∧ k1 ≤ 3 ∧ -3 ≤ k2 ∧ k2 ≤ 3) :
    (k1, k2) ∈ SL L ↔ feasB L (k1, k2) = true := by
  simp only [SL, boxZ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨⟨hb.1, hb.2.1⟩, hb.2.2.1, hb.2.2.2⟩, h⟩

lemma SL_box (L : ℕ) (p : ℤ × ℤ) (hp : p ∈ SL L) : Box L p.1 p.2 := by
  simp only [SL, Finset.mem_filter, feasB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.2.1

theorem stany8 : (stanyTheta 8).ncard = 31 := by
  have hS : ∀ k1 k2, Box 8 k1 k2 → (realFeas 8 k1 k2 ↔ (k1, k2) ∈ SL 8) := by
    intro k1 k2 hb
    have bd := box_bd 8 (by norm_num) k1 k2 hb
    rw [mem_SL 8 k1 k2 bd]
    obtain ⟨s1, s2⟩ := sqrt2_bd
    obtain ⟨a1, b1, a2, b2⟩ := bd
    interval_cases k1 <;> interval_cases k2 <;>
      first
        | exact absurd hb (by unfold Box mxZ mnZ; decide)
        | (simp only [realFeas, Fin.sum_univ_three, Kz, mxZ, mnZ, feasB]
           (norm_num [cs_zero, cs8_1, cs8_2, cs8_3]) <;>
             (first | linarith | (intro h; linarith) | (constructor <;> linarith)))
  rw [ncard_ogolne 8 (by norm_num) (SL 8) hS (SL_box 8), show (SL 8).card = 31 by decide]

theorem stany4 : (stanyTheta 4).ncard = 7 := by
  have hS : ∀ k1 k2, Box 4 k1 k2 → (realFeas 4 k1 k2 ↔ (k1, k2) ∈ SL 4) := by
    intro k1 k2 hb
    have bd := box_bd 4 (by norm_num) k1 k2 hb
    rw [mem_SL 4 k1 k2 bd]
    obtain ⟨s1, s2⟩ := sqrt2_bd
    obtain ⟨a1, b1, a2, b2⟩ := bd
    interval_cases k1 <;> interval_cases k2 <;>
      first
        | exact absurd hb (by unfold Box mxZ mnZ; decide)
        | (simp only [realFeas, Fin.sum_univ_three, Kz, mxZ, mnZ, feasB]
           (norm_num [cs_zero, cs4_1]) <;>
             (first | linarith | (intro h; linarith) | (constructor <;> linarith)))
  rw [ncard_ogolne 4 (by norm_num) (SL 4) hS (SL_box 4), show (SL 4).card = 7 by decide]

theorem stany5 : (stanyTheta 5).ncard = 13 := by
  have hS : ∀ k1 k2, Box 5 k1 k2 → (realFeas 5 k1 k2 ↔ (k1, k2) ∈ SL 5) := by
    intro k1 k2 hb
    have bd := box_bd 5 (by norm_num) k1 k2 hb
    rw [mem_SL 5 k1 k2 bd]
    obtain ⟨s1, s2⟩ := sqrt5_bd
    obtain ⟨a1, b1, a2, b2⟩ := bd
    interval_cases k1 <;> interval_cases k2 <;>
      first
        | exact absurd hb (by unfold Box mxZ mnZ; decide)
        | (simp only [realFeas, Fin.sum_univ_three, Kz, mxZ, mnZ, feasB]
           (norm_num [cs_zero, cs5_1, cs5_2]) <;>
             (first | linarith | (intro h; linarith) | (constructor <;> linarith)))
  rw [ncard_ogolne 5 (by norm_num) (SL 5) hS (SL_box 5), show (SL 5).card = 13 by decide]

theorem stany6 : (stanyTheta 6).ncard = 13 := by
  have hS : ∀ k1 k2, Box 6 k1 k2 → (realFeas 6 k1 k2 ↔ (k1, k2) ∈ SL 6) := by
    intro k1 k2 hb
    have bd := box_bd 6 (by norm_num) k1 k2 hb
    rw [mem_SL 6 k1 k2 bd]
    obtain ⟨s1, s2⟩ := sqrt2_bd
    obtain ⟨a1, b1, a2, b2⟩ := bd
    interval_cases k1 <;> interval_cases k2 <;>
      first
        | exact absurd hb (by unfold Box mxZ mnZ; decide)
        | (simp only [realFeas, Fin.sum_univ_three, Kz, mxZ, mnZ, feasB]
           (norm_num [cs_zero, cs6_1, cs6_2]) <;>
             (first | linarith | (intro h; linarith) | (constructor <;> linarith)))
  rw [ncard_ogolne 6 (by norm_num) (SL 6) hS (SL_box 6), show (SL 6).card = 13 by decide]

end Licz

open Licz in
/-- **V-17.25 (D)**: liczba stanów thety z różnicami faz poniżej ćwierć obrotu: 7, 13, 13, 31
przy 4, 5, 6, 8 połączeniach na drogę. -/
theorem V_17_25_licznosci : Set.ncard (stanyTheta 4) = 7 ∧ Set.ncard (stanyTheta 5) = 13 ∧
    Set.ncard (stanyTheta 6) = 13 ∧ Set.ncard (stanyTheta 8) = 31 :=
  ⟨Licz.stany4, Licz.stany5, Licz.stany6, Licz.stany8⟩


/-! ### Spływanie: stabilność Lapunowa dołka (V-17.25, V-17.27 (D)) -/

/-- jeden krok spływania `q ↦ q − η·grad`. -/
noncomputable def krok {n : ℕ} (E : List (Fin n × Fin n)) (η : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  q - η • grad E q

lemma grad_shift {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ) (c : ℝ) :
    grad E (q + fun _ => c) = grad E q := by
  funext v; simp [grad]

lemma Fsiec_shift {n : ℕ} (E : List (Fin n × Fin n)) (q : Fin n → ℝ) (c : ℝ) :
    Fsiec E (q + fun _ => c) = Fsiec E q := by
  simp [Fsiec]

lemma krok_shift {n : ℕ} (E : List (Fin n × Fin n)) (η : ℝ) (q : Fin n → ℝ) (c : ℝ) :
    krok E η (q + fun _ => c) = krok E η q + fun _ => c := by
  unfold krok; rw [grad_shift]; funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring

lemma krok_stac {n : ℕ} (E : List (Fin n × Fin n)) (η : ℝ) (q : Fin n → ℝ) (hs : Stacjonarny E q) :
    krok E η q = q := by
  have : grad E q = 0 := by funext v; simp [grad, hs v]
  simp [krok, this]

lemma lsum_cont {n : ℕ} {α : Type*} (l : List α) (f : α → (Fin n → ℝ) → ℝ)
    (h : ∀ a, Continuous (f a)) : Continuous fun q => (l.map fun a => f a q).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact (h a).add ih

lemma sin_kr_cont {n : ℕ} (e : Fin n × Fin n) :
    Continuous fun q : Fin n → ℝ => Real.sin (q e.2 - q e.1) :=
  Real.continuous_sin.comp ((continuous_apply e.2).sub (continuous_apply e.1))

lemma grad_cont {n : ℕ} (E : List (Fin n × Fin n)) : Continuous (grad E) := by
  unfold grad
  apply continuous_pi; intro v
  exact (lsum_cont (E.filter fun e => e.2 = v) (fun e q => Real.sin (q e.2 - q e.1)) sin_kr_cont).sub
    (lsum_cont (E.filter fun e => e.1 = v) (fun e q => Real.sin (q e.2 - q e.1)) sin_kr_cont)

lemma Fsiec_cont {n : ℕ} (E : List (Fin n × Fin n)) : Continuous (Fsiec E) :=
  lsum_cont E (fun e q => 1 - Real.cos (q e.2 - q e.1)) (fun e =>
    continuous_const.sub (Real.continuous_cos.comp ((continuous_apply e.2).sub (continuous_apply e.1))))

/-- **V-17.25 (sieć sama z dołka nie wyjdzie)**: w dowolnej spójnej sieci stan równowagi z różnicami
faz poniżej ćwierć obrotu na połączeniach jest stabilny w sensie Lapunowa dla spływania małymi
krokami (`Δ·η ≤ 1`): start dostatecznie blisko dołka (modulo wspólny obrót) zostaje blisko na zawsze,
po dowolnej liczbie kroków. -/
theorem V_17_25_lapunow {n : ℕ} (E : List (Fin n × Fin n)) (q₀ : Fin n → ℝ)
    (hs : Stacjonarny E q₀) (hc : ∀ e ∈ E, 0 < Real.cos (q₀ e.2 - q₀ e.1))
    (hsp : ∀ x : Fin n → ℝ, (∀ e ∈ E, x e.1 = x e.2) → ∀ v w, x v = x w)
    (Δ : ℕ) (hΔ : ∀ v, (E.filter fun e => e.2 = v).length + (E.filter fun e => e.1 = v).length ≤ Δ)
    (η : ℝ) (h0 : 0 ≤ η) (h1 : Δ * η ≤ 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : Fin n → ℝ, (∃ c : ℝ, ∀ v, |q v - q₀ v - c| < δ) →
      ∀ t : ℕ, ∃ c' : ℝ, ∀ v, |(krok E η)^[t] q v - q₀ v - c'| < ε := by
  intro ε hε
  rcases isEmpty_or_nonempty (Fin n) with hE | ⟨⟨v₀⟩⟩
  · exact ⟨1, one_pos, fun q _ t => ⟨0, fun v => (IsEmpty.false v).elim⟩⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin n → ℝ) → (Fin n → ℝ),
      N = fun q v => q v - q₀ v - (q v₀ - q₀ v₀) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : (Fin n → ℝ) → (Fin n → ℝ), R = fun y => N (krok E η (q₀ + y)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (Fin n → ℝ) → ℝ, V = fun y => Fsiec E (q₀ + y) - Fsiec E q₀ := ⟨_, rfl⟩
  have hdec : ∀ q, q = (q₀ + N q) + fun _ => q v₀ - q₀ v₀ := by
    intro q; funext v; simp only [hN, Pi.add_apply]; ring
  have hNsh : ∀ q c, N (q + fun _ => c) = N q := by
    intro q c; rw [hN]; funext v; simp only [Pi.add_apply]; ring
  have hNv₀ : ∀ q, N q v₀ = 0 := by intro q; rw [hN]; simp
  have hNT : ∀ q, N (krok E η q) = R (N q) := by
    intro q
    rw [hR]
    conv_lhs => rw [hdec q]
    rw [krok_shift, hNsh]
  have hNiter : ∀ t q, N ((krok E η)^[t] q) = R^[t] (N q) := by
    intro t; induction t with
    | zero => intro q; rfl
    | succ t ih =>
      intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hNT, ih]
  have hFN : ∀ z, Fsiec E (q₀ + N z) = Fsiec E z := by
    intro z; conv_rhs => rw [hdec z]
    rw [Fsiec_shift]
  -- ciągłość
  have hTc : Continuous (krok E η) := by
    unfold krok; exact continuous_id.sub ((grad_cont E).const_smul η)
  have hNc : Continuous N := by
    rw [hN]
    exact continuous_pi fun v => ((continuous_apply v).sub continuous_const).sub
      ((continuous_apply v₀).sub continuous_const)
  have hRc : Continuous R := by
    rw [hR]; exact hNc.comp (hTc.comp (continuous_const.add continuous_id))
  have hR0 : R 0 = 0 := by
    rw [hR]; simp only [add_zero]; rw [krok_stac E η q₀ hs, hN]; funext v; simp
  have hVc : Continuous V := by
    rw [hV]; exact ((Fsiec_cont E).comp (continuous_const.add continuous_id)).sub continuous_const
  have hV0 : V 0 = 0 := by rw [hV]; simp
  have hVR : ∀ y, V (R y) ≤ V y := by
    intro y
    have := V_17_27_splyw E Δ hΔ η h0 h1 (q₀ + y)
    rw [hV, hR]; simp only
    rw [hFN]; unfold krok; linarith
  -- ścisłe minimum (dołek, V_17_25_trwalosc) + spójność
  obtain ⟨ε0, hε0, hmin⟩ := V_17_25_trwalosc E q₀ hs hc
  have hpos : ∀ y : Fin n → ℝ, y v₀ = 0 → y ≠ 0 → ‖y‖ < ε0 → 0 < V y := by
    intro y hy0 hy hy'
    have hx : ∀ v, |y v| < ε0 := fun v => by
      have := norm_le_pi_norm y v; rw [Real.norm_eq_abs] at this; linarith
    have hne : ∃ e ∈ E, y e.1 ≠ y e.2 := by
      by_contra hne; push_neg at hne
      apply hy; funext v; rw [hsp y hne v v₀, hy0]; rfl
    have := hmin y hx hne; rw [hV]; simp only; linarith
  -- promienie
  set r := min ε ε0 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε ε0; linarith
  obtain ⟨r1, hr1, hRr⟩ : ∃ r1 > 0, ∀ y, ‖y‖ < r1 → ‖R y‖ < r := by
    obtain ⟨r1, hr1, h⟩ := Metric.continuous_iff.mp hRc 0 r hr0
    refine ⟨r1, hr1, fun y hy => ?_⟩
    have := h y (by rwa [dist_zero_right])
    rwa [hR0, dist_zero_right] at this
  set r' := min r1 r with hr'
  have hr'0 : 0 < r' := lt_min hr1 hr0
  -- pierścień K jest zwarty, V > 0 na nim
  set K : Set (Fin n → ℝ) := {y | y v₀ = 0} ∩ {y | r' ≤ ‖y‖} ∩ {y | ‖y‖ ≤ r} with hK
  have hKc : IsCompact K := by
    apply (isCompact_closedBall (0 : Fin n → ℝ) r).of_isClosed_subset
    · exact ((isClosed_eq (continuous_apply v₀) continuous_const).inter
        (isClosed_le continuous_const continuous_norm)).inter
        (isClosed_le continuous_norm continuous_const)
    · intro y hy; rw [Metric.mem_closedBall, dist_zero_right]; exact hy.2
  obtain ⟨m, hm0, hmK⟩ : ∃ m > 0, ∀ y ∈ K, m ≤ V y := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    · obtain ⟨y0, hy0, hmy⟩ := hKc.exists_isMinOn hne hVc.continuousOn
      refine ⟨V y0, hpos y0 hy0.1.1 ?_ ?_, fun y hy => hmy hy⟩
      · intro h; have := hy0.1.2; rw [Set.mem_setOf_eq, h, norm_zero] at this; linarith
      · have := hy0.2; rw [Set.mem_setOf_eq] at this
        have : r < ε0 := by have := min_le_right ε ε0; linarith
        linarith
  obtain ⟨δ1, hδ1, hVδ⟩ : ∃ δ1 > 0, ∀ y, ‖y‖ < δ1 → V y < m := by
    obtain ⟨δ1, hδ1, h⟩ := Metric.continuous_iff.mp hVc 0 m hm0
    refine ⟨δ1, hδ1, fun y hy => ?_⟩
    have := h y (by rwa [dist_zero_right])
    rw [hV0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  refine ⟨min δ1 r' / 2, by positivity, ?_⟩
  rintro q ⟨c, hcq⟩ t
  have hy0 : ‖N q‖ < min δ1 r' := by
    rw [pi_norm_lt_iff (lt_min hδ1 hr'0)]; intro v
    rw [Real.norm_eq_abs, hN]; simp only
    have h1 := hcq v; have h2 := hcq v₀
    calc |q v - q₀ v - (q v₀ - q₀ v₀)| = |(q v - q₀ v - c) - (q v₀ - q₀ v₀ - c)| := by ring_nf
      _ ≤ |q v - q₀ v - c| + |q v₀ - q₀ v₀ - c| := abs_sub _ _
      _ < min δ1 r' / 2 + min δ1 r' / 2 := add_lt_add h1 h2
      _ = min δ1 r' := by ring
  have inv : ∀ t, ‖R^[t] (N q)‖ < r' ∧ V (R^[t] (N q)) < m := by
    intro t; induction t with
    | zero => exact ⟨lt_of_lt_of_le hy0 (min_le_right _ _), hVδ _ (lt_of_lt_of_le hy0 (min_le_left _ _))⟩
    | succ t ih =>
      obtain ⟨h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      have a0 : R (R^[t] (N q)) v₀ = 0 := by rw [hR]; exact hNv₀ _
      have a2 : ‖R (R^[t] (N q))‖ < r := hRr _ (lt_of_lt_of_le h2 (min_le_left _ _))
      have a3 : V (R (R^[t] (N q))) < m := lt_of_le_of_lt (hVR _) h3
      refine ⟨?_, a3⟩
      by_contra hcon; push_neg at hcon
      have := hmK _ ⟨⟨a0, hcon⟩, a2.le⟩; linarith
  refine ⟨(krok E η)^[t] q v₀ - q₀ v₀, fun v => ?_⟩
  have hv : |N ((krok E η)^[t] q) v| < ε := by
    rw [hNiter]
    calc |R^[t] (N q) v| = ‖R^[t] (N q) v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖R^[t] (N q)‖ := norm_le_pi_norm _ v
      _ < r' := (inv t).1
      _ ≤ r := min_le_right _ _
      _ < ε := hrε
  rw [hN] at hv; exact hv

/-- theta jest spójna: funkcja stała na każdym połączeniu jest stała. -/
lemma theta6_spojna (x : Fin (NT 6) → ℝ) (hx : ∀ e ∈ thetaE 6, x e.1 = x e.2) (v w : Fin (NT 6)) :
    x v = x w := by
  have hA : ∀ p : Fin 3, ∀ j, j ≤ 6 → x (wezel 6 p j) = x (wezel 6 p 0) := by
    intro p j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← ih (by omega)]; exact (hx _ (memE' 6 p j (by omega))).symm
  have hA0 : ∀ p : Fin 3, wezel 6 p 0 = wezel 6 0 0 := fun p => Fin.ext (by rw [wezel_val, wezel_val]; simp)
  have hall : ∀ u : Fin (NT 6), ∃ p : Fin 3, ∃ j, j ≤ 6 ∧ wezel 6 p j = u := by
    intro u
    have hu := u.isLt; simp only [NT] at hu
    by_cases h0 : u.val = 0
    · exact ⟨0, 0, by omega, Fin.ext (by rw [wezel_val]; simp [h0])⟩
    by_cases h1 : u.val = 1
    · exact ⟨0, 6, le_rfl, Fin.ext (by rw [wezel_val]; simp [h1])⟩
    obtain ⟨m, hm⟩ : ∃ m, m = u.val - 2 := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = m / 5 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = m % 5 := ⟨_, rfl⟩
    have hmr : m = 5 * p + r := by rw [hp, hr]; exact (Nat.div_add_mod m 5).symm
    have hr5 : r < 5 := by rw [hr]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨P, hP⟩ : ∃ P : Fin 3, P.val = p := ⟨⟨p, by omega⟩, rfl⟩
    refine ⟨P, r + 1, by omega, Fin.ext ?_⟩
    rw [wezel_val]; split_ifs <;> first | omega | contradiction
  have key : ∀ u, x u = x (wezel 6 0 0) := by
    intro u; obtain ⟨p, j, hj, rfl⟩ := hall u; rw [hA p j hj, hA0]
  rw [key v, key w]

lemma theta6_stopien : ∀ v : Fin (NT 6),
    ((thetaE 6).filter fun e => e.2 = v).length + ((thetaE 6).filter fun e => e.1 = v).length ≤ 3 := by
  decide

/-- **V-17.27 (D)**: zapisany stan thety z sześcioma połączeniami na drogę (17 węzłów) jest stabilny
w sensie Lapunowa dla spływania krokami `η ≤ ⅓` (największy stopień węzła to 3): sieć sama z dołka
nie wyjdzie. -/
theorem V_17_27_lapunow :
    let a := Real.arctan (Real.sqrt 3 / 5)
    let g : Fin 3 → ℝ := ![a, a - π / 3, a]
    ∀ η : ℝ, 0 ≤ η → 3 * η ≤ 1 →
    ∀ ε > 0, ∃ δ > 0, ∀ q : Fin (NT 6) → ℝ, (∃ c : ℝ, ∀ v, |q v - qTheta 6 g v - c| < δ) →
      ∀ t : ℕ, ∃ c' : ℝ, ∀ v, |(krok (thetaE 6) η)^[t] q v - qTheta 6 g v - c'| < ε := by
  intro a g η h0 h1
  obtain ⟨hg, -, -, -⟩ := V_17_27_petla
  have hm := V_17_25_most 6 (by norm_num) g hg
  exact V_17_25_lapunow (thetaE 6) (qTheta 6 g) hm.1 hm.2 theta6_spojna 3 theta6_stopien η h0
    (by push_cast; linarith)


/-- **V-17.25 (całość, runda 3)**: dołek w dowolnej sieci, stabilność Lapunowa w spójnej sieci,
most theta ↔ sieć w obie strony, jeden stan przy L = 2, 3, liczności 7, 13, 13, 31 przy L = 4, 5, 6, 8. -/
theorem V_17_25_petla :
    (type_of% @V_17_25_trwalosc) ∧ (type_of% @V_17_25_lapunow) ∧ (type_of% @V_17_25_most) ∧
    (type_of% @V_17_25_most_odwr) ∧ (type_of% @V_17_25_L23) ∧ (type_of% @V_17_25_jeden) ∧
    (type_of% @V_17_25_licznosci) :=
  ⟨@V_17_25_trwalosc, @V_17_25_lapunow, @V_17_25_most, @V_17_25_most_odwr, @V_17_25_L23,
    @V_17_25_jeden, @V_17_25_licznosci⟩

/-- **V-17.27 (całość, runda 3)**: prądy i energia stanu, dołek sieci 17 węzłów, krok spływania
nie podnosi energii, stabilność Lapunowa zapisanego stanu. -/
theorem V_17_27_petla_pelne :
    (type_of% @V_17_27_petla) ∧ (type_of% @V_17_27_dolek) ∧ (type_of% @V_17_27_splyw) ∧
    (type_of% @V_17_27_lapunow) :=
  ⟨@V_17_27_petla, @V_17_27_dolek, @V_17_27_splyw, @V_17_27_lapunow⟩

end LekcjaModulo.Petla.P5

#print axioms LekcjaModulo.Petla.P5.V_17_9_petla
#print axioms LekcjaModulo.Petla.P5.V_17_11_petla
#print axioms LekcjaModulo.Petla.P5.V_17_11_cechowanie
#print axioms LekcjaModulo.Petla.P5.V_17_17_petla
#print axioms LekcjaModulo.Petla.P5.V_17_21_petla
#print axioms LekcjaModulo.Petla.P5.V_17_24_petla
#print axioms LekcjaModulo.Petla.P5.V_17_25_trwalosc
#print axioms LekcjaModulo.Petla.P5.V_17_26_petla
#print axioms LekcjaModulo.Petla.P5.V_17_26_cwierc
#print axioms LekcjaModulo.Petla.P5.V_17_27_petla
#print axioms LekcjaModulo.Petla.P5.V_17_29_petla
#print axioms LekcjaModulo.Petla.P5.V_17_31_model
#print axioms LekcjaModulo.Petla.P5.V_18_6a_petla
#print axioms LekcjaModulo.Petla.P5.V_18_6a_klik
#print axioms LekcjaModulo.Petla.P5.V_18_6a_prazki
#print axioms LekcjaModulo.Petla.P5.V_18_20_petla
#print axioms LekcjaModulo.Petla.P5.V_18_20_miara
#print axioms LekcjaModulo.Petla.P5.V_18_24_model
#print axioms LekcjaModulo.Petla.P5.V_R_10_petla
#print axioms LekcjaModulo.Petla.P5.V_17_25_most
#print axioms LekcjaModulo.Petla.P5.V_17_25_most_odwr
#print axioms LekcjaModulo.Petla.P5.V_17_25_L23
#print axioms LekcjaModulo.Petla.P5.V_17_25_jeden
#print axioms LekcjaModulo.Petla.P5.V_17_27_dolek
#print axioms LekcjaModulo.Petla.P5.V_R_10_osemka
#print axioms LekcjaModulo.Petla.P5.V_17_27_splyw
#print axioms LekcjaModulo.Petla.P5.V_R_10_r2
#print axioms LekcjaModulo.Petla.P5.V_17_25_licznosci
#print axioms LekcjaModulo.Petla.P5.V_17_25_lapunow
#print axioms LekcjaModulo.Petla.P5.V_17_27_lapunow
#print axioms LekcjaModulo.Petla.P5.V_17_25_petla
#print axioms LekcjaModulo.Petla.P5.V_17_27_petla_pelne
