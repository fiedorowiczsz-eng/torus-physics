import LekcjaModulo.FrobeniusDzetaKrzywej
import LekcjaModulo.FrobeniusKlasyfikacja
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Analityczna dzeta krzywej y² = x³ − x

Szereg pochodzi z rzeczywistych liczników, a wzór wymierny jest jego
przedłużeniem. Dysk zbieżności użyty w dowodzie to ‖u‖ < 1/p.
W twierdzeniach o zerach wykluczamy bieguny: Lean definiuje dzielenie przez
zero jako zero, co nie jest wartością funkcji meromorficznej w biegunie.
Wyniki dotyczą dzety tej krzywej, nie klasycznej funkcji riemannZeta.
-/

namespace LekcjaModulo.FrobeniusAnalityka

open Complex FrobeniusRozszerzenia FrobeniusDzetaKrzywej FrobeniusSlad

variable (p : ℕ) [hp : Fact p.Prime]

/-- Każdy pierwiastek wielomianu śladu ma moduł √p. -/
theorem root_norm (hodd : p ≠ 2) {α : ℂ}
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    ‖α‖ = Real.sqrt p := by
  have ho := hp.out.mod_two_eq_one_iff_ne_two.mpr hodd
  have hc : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hc with h1 | h3
  · obtain ⟨a, b, ha, hab⟩ := RHObwarzanek.ap_eq_two_mul_of_one_mod_four h1
    rcases FrobeniusKlasyfikacja.gaussian_roots_exhaustive a b
      (RHObwarzanek.ap p) p ha hab hroot with rfl | rfl
    · exact (RHObwarzanek.frobenius_roots a b (RHObwarzanek.ap p) p ha hab).2.2.2.2
    · have h := RHObwarzanek.frobenius_roots a (-b) (RHObwarzanek.ap p) p ha
        (by simpa using hab)
      simpa [sub_eq_add_neg] using h.2.2.2.2
  · have hs : α ^ 2 = -(p : ℂ) := by
      rw [RHObwarzanek.ap_eq_zero_of_three_mod_four p h3] at hroot
      simpa using (eq_neg_of_add_eq_zero_left (by simpa using hroot))
    have hn : ‖α‖ ^ 2 = (p : ℝ) := by simpa using congrArg norm hs
    calc
      ‖α‖ = Real.sqrt (‖α‖ ^ 2) := (Real.sqrt_sq (norm_nonneg α)).symm
      _ = Real.sqrt p := by rw [hn]

/-- Wykładnik dzety, z niezależnym licznikiem punktów; składnik n=0 jest zerowy. -/
noncomputable def countLogTerm (u : ℂ) (n : ℕ) : ℂ :=
  (extensionPointCount p n : ℂ) * u ^ n / (n : ℂ)

/-- Definicja analityczna używana wyłącznie w udowodnionym obszarze zbieżności. -/
noncomputable def analyticZeta (u : ℂ) : ℂ :=
  Complex.exp (∑' n : ℕ, countLogTerm p u n)

/-- Funkcja wymierna; jako funkcję meromorficzną odczytujemy ją poza mianownikiem 0. -/
noncomputable def rationalZeta (u : ℂ) : ℂ :=
  (1 - (RHObwarzanek.ap p : ℂ) * u + p * u ^ 2) / ((1 - u) * (1 - p * u))

/-- Dziedzina regularna wymiernego przedłużenia. -/
def Regular (u : ℂ) : Prop := (1 - u) * (1 - (p : ℂ) * u) ≠ 0

lemma factor_ne_zero {z : ℂ} (h : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro hz
  have : z = 1 := (sub_eq_zero.mp hz).symm
  simp [this] at h

lemma disk_bounds {u : ℂ} (hu : ‖u‖ < (p : ℝ)⁻¹) {α : ℂ}
    (hα : ‖α‖ = Real.sqrt p) :
    ‖u‖ < 1 ∧ ‖(p : ℂ) * u‖ < 1 ∧ ‖α * u‖ < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hpU : (p : ℝ) * ‖u‖ < 1 := by
    have H := (lt_div_iff₀ hp0).mp (show ‖u‖ < 1 / (p : ℝ) by simpa using hu)
    simpa [mul_comm] using H
  have hnorm : ‖u‖ ≤ (p : ℝ) * ‖u‖ := by nlinarith [norm_nonneg u]
  have hs : Real.sqrt (p : ℝ) ≤ p := Real.sqrt_le_self_iff.mpr (Or.inr hp1)
  refine ⟨lt_of_le_of_lt hnorm hpU, ?_, ?_⟩
  · simpa [norm_mul] using hpU
  · rw [norm_mul, hα]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (norm_nonneg u)) hpU

/-- Szereg rzeczywistych zliczeń jest zbieżny; suma jest jawną kombinacją logarytmów. -/
theorem countLog_hasSum (hodd : p ≠ 2) {u α : ℂ}
    (hu : ‖u‖ < (p : ℝ)⁻¹)
    (hroot : α ^ 2 - RHObwarzanek.ap p * α + p = 0) :
    HasSum (countLogTerm p u)
      (-Complex.log (1 - (p : ℂ) * u) - Complex.log (1 - u) +
        Complex.log (1 - α * u) +
        Complex.log (1 - ((RHObwarzanek.ap p : ℂ) - α) * u)) := by
  obtain ⟨hs, hm, hb⟩ := companion_root (RHObwarzanek.ap p) p α hroot
  obtain ⟨hu1, hpu, hau⟩ := disk_bounds p hu (root_norm p hodd hroot)
  have hbu := (disk_bounds p hu (root_norm p hodd hb)).2.2
  have H := ((Complex.hasSum_taylorSeries_neg_log hpu).add
    (Complex.hasSum_taylorSeries_neg_log hu1)).sub
    (Complex.hasSum_taylorSeries_neg_log hau)
  have H' := H.sub (Complex.hasSum_taylorSeries_neg_log hbu)
  convert H' using 1
  · ext n
    by_cases hn : n = 0
    · subst n; simp [countLogTerm]
    · unfold countLogTerm
      rw [point_counts_eq_roots p hodd α hroot n (Nat.pos_of_ne_zero hn)]
      simp only [mul_pow]
      ring
  · ring

/-- Wykładnicza definicja z rzeczywistych zliczeń jest równa ułamkowi na dysku. -/
theorem analyticZeta_eq_rational (hodd : p ≠ 2) {u : ℂ}
    (hu : ‖u‖ < (p : ℝ)⁻¹) : analyticZeta p u = rationalZeta p u := by
  obtain ⟨α, hroot⟩ := frobenius_root_exists p
  obtain ⟨hs, hm, hb⟩ := companion_root (RHObwarzanek.ap p) p α hroot
  obtain ⟨hu1, hpu, hau⟩ := disk_bounds p hu (root_norm p hodd hroot)
  have hbu := (disk_bounds p hu (root_norm p hodd hb)).2.2
  rw [analyticZeta, (countLog_hasSum p hodd hu hroot).tsum_eq]
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  rw [Complex.exp_log (factor_ne_zero hpu), Complex.exp_log (factor_ne_zero hu1),
    Complex.exp_log (factor_ne_zero hau), Complex.exp_log (factor_ne_zero hbu)]
  unfold rationalZeta
  have hfactor : (1 - α * u) * (1 - ((RHObwarzanek.ap p : ℂ) - α) * u) =
      1 - (RHObwarzanek.ap p : ℂ) * u + p * u ^ 2 := by
    linear_combination u ^ 2 * hm
  rw [← hfactor]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Bezwzględna zbieżność szeregu w wykładniku. -/
theorem countLog_summable_norm (hodd : p ≠ 2) {u : ℂ}
    (hu : ‖u‖ < (p : ℝ)⁻¹) : Summable (fun n => ‖countLogTerm p u n‖) := by
  obtain ⟨α, hroot⟩ := frobenius_root_exists p
  exact summable_norm_iff.mpr (countLog_hasSum p hodd hu hroot).summable

/-- Szereg analityczny używa dokładnie współczynników formalnego logarytmu dzety. -/
theorem countLogTerm_eq_formal_coeff (u : ℂ) (n : ℕ) :
    countLogTerm p u n =
      PowerSeries.coeff n (FrobeniusDzeta.countLog
        (fun k => (extensionPointCount p k : ℂ))) * u ^ n := by
  simp only [countLogTerm, FrobeniusDzeta.countLog, PowerSeries.coeff_mk]
  ring

theorem regular_on_disk {u : ℂ} (hu : ‖u‖ < (p : ℝ)⁻¹) : Regular p u := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hpu : ‖(p : ℂ) * u‖ < 1 := by
    have H := (lt_div_iff₀ hp0).mp (show ‖u‖ < 1 / (p : ℝ) by simpa using hu)
    simpa [norm_mul, mul_comm] using H
  have hu1 : ‖u‖ < 1 := by
    have H : (p : ℝ) * ‖u‖ < 1 := by simpa [norm_mul] using hpu
    nlinarith [norm_nonneg u]
  exact mul_ne_zero (factor_ne_zero hu1) (factor_ne_zero hpu)

/-- Wzór wymierny jest analityczny w każdym punkcie poza mianownikiem 0. -/
theorem rationalZeta_analyticAt {u : ℂ} (hu : Regular p u) :
    AnalyticAt ℂ (rationalZeta p) u := by
  have hn : AnalyticAt ℂ (fun v : ℂ =>
      1 - (RHObwarzanek.ap p : ℂ) * v + p * v ^ 2) u := by fun_prop
  have hd : AnalyticAt ℂ (fun v : ℂ => (1 - v) * (1 - (p : ℂ) * v)) u := by fun_prop
  exact hn.div hd hu

/-- Wzór wymierny daje meromorficzne przedłużenie na całą płaszczyznę. -/
theorem rationalZeta_meromorphicAt (u : ℂ) : MeromorphicAt (rationalZeta p) u := by
  unfold rationalZeta
  fun_prop

/-- Analityczność definicji przez zliczenia wynika z lokalnie udowodnionej równości. -/
theorem analyticZeta_analyticAt (hodd : p ≠ 2) {u : ℂ}
    (hu : ‖u‖ < (p : ℝ)⁻¹) : AnalyticAt ℂ (analyticZeta p) u := by
  apply (rationalZeta_analyticAt p (regular_on_disk p hu)).congr
  have H : ∀ᶠ v : ℂ in nhds u, ‖v‖ < (p : ℝ)⁻¹ :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hu
  filter_upwards [H] with v hv
  exact (analyticZeta_eq_rational p hodd hv).symm

/-- Zero licznika jest odwrotnością pierwiastka wielomianu śladu. -/
theorem numerator_zero_inverse_root {u : ℂ}
    (hz : 1 - (RHObwarzanek.ap p : ℂ) * u + p * u ^ 2 = 0) :
    u ≠ 0 ∧ (u⁻¹) ^ 2 - (RHObwarzanek.ap p : ℂ) * u⁻¹ + p = 0 := by
  have hu : u ≠ 0 := by intro h; simp [h] at hz
  refine ⟨hu, ?_⟩
  field_simp
  linear_combination hz

/-- Zera przedłużenia w zmiennej u leżą na okręgu promienia 1/√p.
Hipoteza Regular usuwa sztuczne wartości zero, jakie dzielenie przez zero ma w Lean. -/
theorem rationalZeta_zero_norm (hodd : p ≠ 2) {u : ℂ}
    (hreg : Regular p u) (hz : rationalZeta p u = 0) :
    ‖u‖ = (Real.sqrt p)⁻¹ := by
  have hnum := (div_eq_zero_iff).mp hz
  have hn : 1 - (RHObwarzanek.ap p : ℂ) * u + p * u ^ 2 = 0 :=
    hnum.resolve_right hreg
  have hroot := (numerator_zero_inverse_root p hn).2
  have hnorm := root_norm p hodd hroot
  rw [norm_inv] at hnorm
  simpa using congrArg (fun x : ℝ => x⁻¹) hnorm

/-- Jednoznaczne podstawienie p^(-s) = exp(-s log p), z rzeczywistym log p. -/
noncomputable def sParameter (s : ℂ) : ℂ := Complex.exp (-s * (Real.log p : ℂ))

noncomputable def zetaS (s : ℂ) : ℂ := rationalZeta p (sParameter p s)

theorem sParameter_norm (s : ℂ) :
    ‖sParameter p s‖ = Real.exp (-s.re * Real.log p) := by
  simp only [sParameter, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Półpłaszczyzna Re(s)>1 przechodzi w udowodniony dysk zbieżności. -/
theorem sParameter_in_disk {s : ℂ} (hs : 1 < s.re) :
    ‖sParameter p s‖ < (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hl : 0 < Real.log p := Real.log_pos hp1
  rw [sParameter_norm]
  calc
    Real.exp (-s.re * Real.log p) < Real.exp (-Real.log p) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    _ = (p : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith : (0 : ℝ) < p)]

/-- W Re(s)>1 przedłużenie pochodzi z wykładnika rzeczywistych zliczeń. -/
theorem zetaS_eq_count_exp (hodd : p ≠ 2) {s : ℂ} (hs : 1 < s.re) :
    zetaS p s = Complex.exp (∑' n : ℕ, countLogTerm p (sParameter p s) n) := by
  exact (analyticZeta_eq_rational p hodd (sParameter_in_disk p hs)).symm

/-- Hipoteza Riemanna dla tej konkretnej dzety nad ciałem skończonym.
Jest to implikacja o zerach; nie mówi, że każdy punkt prostej jest zerem. -/
theorem zetaS_zero_re (hodd : p ≠ 2) {s : ℂ}
    (hreg : Regular p (sParameter p s)) (hz : zetaS p s = 0) :
    s.re = 1 / 2 := by
  have H := rationalZeta_zero_norm p hodd hreg hz
  rw [sParameter_norm] at H
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hl := Real.log_pos hp1
  have Hlog := congrArg Real.log H
  rw [Real.log_exp, Real.log_inv, Real.log_sqrt (by positivity)] at Hlog
  nlinarith

#print axioms countLog_hasSum
#print axioms analyticZeta_eq_rational
#print axioms rationalZeta_meromorphicAt
#print axioms rationalZeta_zero_norm
#print axioms zetaS_eq_count_exp
#print axioms zetaS_zero_re

end LekcjaModulo.FrobeniusAnalityka
