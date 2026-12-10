import LekcjaModulo.SilnikFizyczny
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radialny promień zerowy w statycznej metryce wykładniczej

Przyjmujemy G = c = 1 i konwencję projektu rs = 2M. W karcie izotropowej r > 0
całka energii A t' = E i warunek zerowy wyznaczają promień na każdym odcinku.
Konstruujemy współrzędną czasową na całej półprostej parametru przed brzegiem,
wyprowadzamy oba współrzędnościowe równania geodezyjnej i obliczamy drugą
pochodną promienia powierzchniowego. Twierdzenia o brzegu dotyczą tej karty.
-/

namespace TorusPhysics.QuantumGravity

open Set Filter
open scoped Topology
noncomputable section

/-- Współczynnik przy -dt² jest kwadratem tempa zegara z modułu projektu. -/
def radialA (M r : ℝ) : ℝ := (LekcjaModulo.SilnikFizyczny.tempoZegara (M / r)) ^ 2

theorem radialA_eq_exp (M r : ℝ) : radialA M r = Real.exp (-2 * M / r) := by
  unfold radialA LekcjaModulo.SilnikFizyczny.tempoZegara
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem radialA_pos (M r : ℝ) : 0 < radialA M r := by
  rw [radialA_eq_exp]
  exact Real.exp_pos _

/-- Współczynnik przy dr² we współrzędnych izotropowych. -/
def radialB (M r : ℝ) : ℝ := 1 / radialA M r

theorem radialB_eq_exp (M r : ℝ) : radialB M r = Real.exp (2 * M / r) := by
  rw [radialB, radialA_eq_exp, show -2 * M / r = -(2 * M / r) by ring, Real.exp_neg,
    one_div, inv_inv]

/-- Obie prędkości są pochodnymi względem parametru. Warunek t' > 0 ustala
orientację przyszłą, a r' ≤ 0 wybiera gałąź przychodzącą. -/
def IngoingRadialNullAt (M E : ℝ) (t r : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < r s ∧ DifferentiableAt ℝ t s ∧ DifferentiableAt ℝ r s ∧
  0 < deriv t s ∧ deriv r s ≤ 0 ∧ radialA M (r s) * deriv t s = E ∧
  -(radialA M (r s)) * (deriv t s)^2 + radialB M (r s) * (deriv r s)^2 = 0

variable {M E : ℝ} {t r : ℝ → ℝ} {s : ℝ}

private theorem IngoingRadialNullAt.energy (h : IngoingRadialNullAt M E t r s) :
    radialA M (r s) * deriv t s = E := h.2.2.2.2.2.1

theorem IngoingRadialNullAt.energy_pos (h : IngoingRadialNullAt M E t r s) : 0 < E := by
  rw [← h.energy]
  exact mul_pos (radialA_pos _ _) h.2.2.2.1

theorem IngoingRadialNullAt.radial_velocity (h : IngoingRadialNullAt M E t r s) :
    HasDerivAt r (-E) s := by
  have hE := h.energy_pos
  obtain ⟨_, _, hdr, _, hin, energy_eq, hn⟩ := h
  unfold radialB at hn
  field_simp [(radialA_pos M (r s)).ne'] at hn
  have heq : (deriv r s) ^ 2 = E ^ 2 := by
    rw [← energy_eq, mul_pow]
    nlinarith only [hn]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with he | he
  · exact False.elim ((not_lt_of_ge hin) (he ▸ hE))
  · exact hdr.hasDerivAt.congr_deriv he

/-- Twierdzenie o wartości średniej wymaga w końcach odcinka jedynie ciągłości. -/
theorem radial_solution_on_segment {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn r (Icc a b))
    (h : ∀ s ∈ Ioo a b, IngoingRadialNullAt M E t r s) :
    r b = r a - E * (b - a) := by
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope r (fun _ => -E) hab hc
    (fun s hs => (h s hs).radial_velocity)
  have := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs
  linarith

/-- Początkowa wartość parametru afinicznego wynosi zero. -/
def radialLine (r₀ E s : ℝ) : ℝ := r₀ - E * s

theorem radialLine_hasDerivAt (r₀ E s : ℝ) : HasDerivAt (radialLine r₀ E) (-E) s := by
  apply ((hasDerivAt_const s r₀).sub ((hasDerivAt_id s).const_mul E)).congr_deriv
  ring

theorem radialLine_pos_iff {r₀ E s : ℝ} (hE : 0 < E) :
    0 < radialLine r₀ E s ↔ s < r₀ / E := by
  rw [lt_div_iff₀ hE]
  simp [radialLine, sub_pos, mul_comm]

/-- Wzór afiniczny zeruje się dla skończonego parametru. Promień zbiega tam
do zera przez dodatnie wartości, od strony wnętrza karty izotropowej. -/
theorem radialLine_boundary {r₀ E : ℝ} (hr : 0 < r₀) (hE : 0 < E) :
    0 < r₀ / E ∧ radialLine r₀ E (r₀ / E) = 0 ∧
    Tendsto (radialLine r₀ E) (𝓝[<] (r₀ / E)) (𝓝[>] 0) := by
  have hz : radialLine r₀ E (r₀ / E) = 0 := by
    unfold radialLine
    field_simp [hE.ne']
    ring
  refine ⟨div_pos hr hE, hz, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← hz]
    exact (radialLine_hasDerivAt r₀ E _).continuousAt.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (radialLine_pos_iff hE).mpr hx

/-- Całka z E/A wyznacza współrzędną czasową. Przed parametrem brzegowym
cały odcinek całkowania mieści się w karcie. -/
theorem exists_radialLine_time {r₀ E : ℝ} (M : ℝ) (hr : 0 < r₀) (hE : 0 < E) :
    ∃ t : ℝ → ℝ, t 0 = 0 ∧
      ∀ s < r₀ / E, IngoingRadialNullAt M E t (radialLine r₀ E) s := by
  let f := fun u : ℝ => E * Real.exp (2 * M / radialLine r₀ E u)
  have hc : ∀ u < r₀ / E, ContinuousAt f u := by
    intro u hu
    have hn := ((radialLine_pos_iff hE).mpr hu).ne'
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (radialLine_hasDerivAt r₀ E u).continuousAt hn))
  have hm : Measurable f := by
    dsimp [f, radialLine]
    fun_prop
  refine ⟨fun s => ∫ u in (0 : ℝ)..s, f u, by simp, ?_⟩
  intro s hs
  have hi : ContinuousOn f (uIcc 0 s) := by
    intro u hu
    exact (hc u (lt_of_le_of_lt hu.2 (max_lt (div_pos hr hE) hs))).continuousWithinAt
  have ht := intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hm.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter (hc s hs)
  have hf : f s = E / radialA M (radialLine r₀ E s) := by
    change E * Real.exp _ = E / _
    rw [← radialB_eq_exp]
    simp [radialB, div_eq_mul_inv]
  have hA := radialA_pos M (radialLine r₀ E s)
  have hv := radialLine_hasDerivAt r₀ E s
  refine ⟨(radialLine_pos_iff hE).mpr hs, ht.differentiableAt, hv.differentiableAt,
    ?_, ?_, ?_, ?_⟩
  · rw [ht.deriv, hf]
    exact div_pos hE hA
  · rw [hv.deriv]
    linarith
  · rw [ht.deriv, hf]
    field_simp
  · rw [ht.deriv, hf, hv.deriv, radialB]
    field_simp
    ring

/-- Każdy odcinek rozwiązania o dodatnim promieniu końcowym ma przyrost
parametru ściśle mniejszy od r(a)/E. -/
theorem radial_segment_duration_lt {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn r (Icc a b)) (hrb : 0 < r b)
    (h : ∀ s ∈ Ioo a b, IngoingRadialNullAt M E t r s) : b - a < r a / E := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  rw [lt_div_iff₀ (h c ⟨hac, hcb⟩).energy_pos]
  linarith [radial_solution_on_segment hab hc h]

private theorem potential_hasDerivAt {x : ℝ} (M : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => M / y) (-M / x ^ 2) x := by
  simpa using (hasDerivAt_const x M).fun_div (hasDerivAt_id x) hx

/-- Dwa nietrywialne równania afinicznej geodezyjnej radialnej w tych
współrzędnych. Różniczkowanie całek pierwszych w otoczeniu parametru daje
istnienie obu drugich pochodnych. -/
theorem radial_geodesic_equations (h : ∀ᶠ u in 𝓝 s, IngoingRadialNullAt M E t r u) :
    HasDerivAt (deriv t) (-(2 * M) / (r s) ^ 2 * deriv t s * deriv r s) s ∧
    HasDerivAt (deriv r) (M / (r s) ^ 2 *
      ((deriv r s) ^ 2 - (radialA M (r s) * deriv t s) ^ 2)) s := by
  have hs := h.self_of_nhds
  have ht : deriv t =ᶠ[𝓝 s] fun u => E * Real.exp (2 * M / r u) := by
    filter_upwards [h] with u hu
    calc
      deriv t u = E / radialA M (r u) :=
        (eq_div_iff (radialA_pos _ _).ne').mpr (by rw [mul_comm, hu.energy])
      _ = E * Real.exp (2 * M / r u) := by
        rw [← radialB_eq_exp]
        simp [radialB, div_eq_mul_inv]
  constructor
  · have hp := (potential_hasDerivAt (2 * M) hs.1.ne').comp s hs.2.2.1.hasDerivAt
    apply ((hp.exp.const_mul E).congr_of_eventuallyEq ht).congr_deriv
    rw [ht.self_of_nhds]
    simp only [Function.comp_apply]
    ring
  · have hv : deriv r =ᶠ[𝓝 s] fun _ => -E := h.mono fun _ hu => hu.radial_velocity.deriv
    rw [hs.energy, hs.radial_velocity.deriv, neg_sq, sub_self, mul_zero]
    exact (hasDerivAt_const s (-E)).congr_of_eventuallyEq hv

/-- Promień powierzchniowy R określa pole sfery 4πR² w metryce izotropowej. -/
def arealRadius (M r : ℝ) : ℝ := r * Real.exp (M / r)

theorem arealRadius_sq (M r : ℝ) : (arealRadius M r) ^ 2 = r ^ 2 * radialB M r := by
  rw [arealRadius, mul_pow, radialB_eq_exp, show 2 * M / r = M / r + M / r by ring,
    Real.exp_add, sq (Real.exp _)]

private def arealSlope (M r : ℝ) : ℝ := Real.exp (M / r) * (1 - M / r)

private theorem arealRadius_hasDerivAt {M x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (arealRadius M) (arealSlope M x) x := by
  apply ((hasDerivAt_id x).mul (potential_hasDerivAt M hx).exp).congr_deriv
  unfold arealSlope
  simp only [id_eq]
  field_simp
  ring

private theorem arealSlope_hasDerivAt {M x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (arealSlope M) (Real.exp (M / x) * M ^ 2 / x ^ 3) x := by
  have hp := potential_hasDerivAt M hx
  apply (hp.exp.mul ((hasDerivAt_const x 1).sub hp)).congr_deriv
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Obie pochodne liczymy względem parametru s. Przy drugiej pochodnej
korzystamy z lokalnej stałości prędkości radialnej. -/
def normalizedArealAcceleration (M : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (deriv (fun u => arealRadius M (r u))) s / arealRadius M (r s)

theorem normalizedArealAcceleration_eq {M E : ℝ} {r : ℝ → ℝ} {s : ℝ}
    (hr : 0 < r s) (hv : ∀ᶠ u in 𝓝 s, HasDerivAt r (-E) u) :
    normalizedArealAcceleration M r s = M ^ 2 * E ^ 2 / (r s) ^ 4 := by
  have hs := hv.self_of_nhds
  have hpos := hs.continuousAt.eventually (Ioi_mem_nhds hr)
  have hd : deriv (fun u => arealRadius M (r u)) =ᶠ[𝓝 s] fun u => arealSlope M (r u) * (-E) := by
    filter_upwards [hv, hpos] with u hu hru
    exact ((arealRadius_hasDerivAt (ne_of_gt hru)).comp u hu).deriv
  unfold normalizedArealAcceleration
  have hsecond := (((arealSlope_hasDerivAt (M := M) hr.ne').comp s hs).mul_const (-E)).deriv
  simp only [Function.comp_apply] at hsecond
  rw [hd.deriv_eq, hsecond]
  unfold arealRadius
  field_simp [hr.ne', Real.exp_ne_zero]

theorem ingoing_normalizedArealAcceleration
    (h : ∀ᶠ u in 𝓝 s, IngoingRadialNullAt M E t r u) :
    normalizedArealAcceleration M r s = M ^ 2 * E ^ 2 / (r s) ^ 4 :=
  normalizedArealAcceleration_eq h.self_of_nhds.1 (h.mono fun _ hu => hu.radial_velocity)

/-- Iloraz R''/R dąży do plus nieskończoności, gdy parametr afiniczny
zbliża się od dołu do skończonej wartości brzegowej. -/
theorem radialLine_acceleration_tendsto_atTop {r₀ M E : ℝ}
    (hr : 0 < r₀) (hM : M ≠ 0) (hE : 0 < E) :
    Tendsto (normalizedArealAcceleration M (radialLine r₀ E)) (𝓝[<] (r₀ / E)) atTop := by
  have hray := (radialLine_boundary hr hE).2.2
  have hpow := (tendsto_pow_atTop (α := ℝ) (n := 4) (by decide)).comp hray.inv_tendsto_nhdsGT_zero
  have hcoef : 0 < M ^ 2 * E ^ 2 := mul_pos (sq_pos_of_ne_zero hM) (sq_pos_of_pos hE)
  apply (hpow.const_mul_atTop hcoef).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [normalizedArealAcceleration_eq ((radialLine_pos_iff hE).mpr hu)
    (Eventually.of_forall (radialLine_hasDerivAt r₀ E))]
  simp [div_eq_mul_inv]

#print axioms IngoingRadialNullAt.radial_velocity
#print axioms radial_solution_on_segment
#print axioms radialLine_boundary
#print axioms exists_radialLine_time
#print axioms radial_segment_duration_lt
#print axioms radial_geodesic_equations
#print axioms ingoing_normalizedArealAcceleration
#print axioms radialLine_acceleration_tendsto_atTop

end
end TorusPhysics.QuantumGravity
