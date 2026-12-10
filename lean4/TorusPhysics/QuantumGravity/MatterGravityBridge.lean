import TorusPhysics.QuantumGravity.ClockPhase
import TorusPhysics.QuantumGravity.TwoMassPhase
import TorusPhysics.QuantumGravity.RadialBoundary
import TorusPhysics.QuantumGravity.SkyQubit

/-!
The same exponential lapse supplies (i) the conditional rest-action phases of
an ideal path interferometer and (ii) the radial classical metric. The
conditional phase gate is a modelling assumption; no equation here quantizes
the metric. A proved interval gives a sufficient and non-vacuous test for
entanglement without evaluating a transcendental gate at floating precision.
-/
namespace TorusPhysics.QuantumGravity

open Set Filter
open scoped Topology
open LekcjaModulo.GrafPokrycWynikan

/-- Two-path Born probability from E36's spinor coordinates, for arbitrary
    amplitudes, measured along the plus direction (normalization by intensity
    is subsequent). No choice of gravitational dynamics is used in this lemma. -/
theorem born_plus_in_sky_coordinates (a b : ℂ) :
    let u := czterowektorFaz a b
    u.1 + u.2.1 = Complex.normSq (a + b) := by
  have h := (SkyQubit.minkowski_i_born 1 1 a b).2
  simp [czterowektorFaz] at h ⊢
  linarith

/-- Applying the clock shifts to four coherent branches defines the gate under
    test. The potential values do not by themselves imply such coherent control. -/
noncomputable def clockGate (s : ℝ) (Φ : BranchValues) : BranchValues :=
  fun i j => clockShift s (Φ i j)

def budget (s : ℝ) (Φ : BranchValues) : ℝ :=
  |s| * ((Φ 0 0)^2 + (Φ 0 1)^2 + (Φ 1 0)^2 + (Φ 1 1)^2)

theorem exact_contrast_within_budget (s : ℝ) (Φ : BranchValues)
    (hΦ : ∀ i j, |Φ i j| ≤ 1) :
    |relativePhase (clockGate s Φ) - s*relativePhase Φ| ≤ budget s Φ := by
  have e := clock_contrast_error s _ _ _ _ (hΦ 0 0) (hΦ 0 1) (hΦ 1 0) (hΦ 1 1)
  unfold relativePhase clockGate budget
  convert e using 1 <;> unfold mixedContrast <;> ring

/-- A certified window strictly between zero and one full turn. It excludes
    every separable four-path phase pattern even after adding local phases. -/
theorem clock_entangles_in_window (s : ℝ) (Φ : BranchValues)
    (hΦ : ∀ i j, |Φ i j| ≤ 1)
    (hlo : budget s Φ < s*relativePhase Φ)
    (hhi : s*relativePhase Φ + budget s Φ < 2*Real.pi)
    (leftPhase rightPhase : Arm → ℝ) :
    ¬ IsProductAmplitude (phaseState
        (fun i j => clockGate s Φ i j + leftPhase i + rightPhase j)) := by
  rw [local_phases_preserve_separability]
  intro hprod
  have bounds := abs_le.mp (exact_contrast_within_budget s Φ hΦ)
  have hlo' : 0 < relativePhase (clockGate s Φ) := by linarith [bounds.1]
  have hhi' : relativePhase (clockGate s Φ) < 2*Real.pi := by linarith [bounds.2]
  have he := (phaseState_isProduct_iff _).1 hprod
  have hcos := congrArg Complex.re he
  rw [Complex.exp_ofReal_mul_I_re] at hcos
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hhi').1 hcos
  exact hlo'.ne' hz

/-- Distances (4,3;3,2) in one common unit, source depth coefficient 1/100.
    Their collinear realization is (0,1) and (4,3). s=1200 yields a Newtonian
    contrast of 1 radian and a rigorous error budget of 77/1200 radian. -/
noncomputable def collinearDepth : BranchValues := !![1/400, 1/300; 1/300, 1/200]

theorem collinear_clock_witness (l r : Arm → ℝ) :
    1200 * relativePhase collinearDepth = 1 ∧ budget 1200 collinearDepth = 77/1200 ∧
    ¬ IsProductAmplitude (phaseState
        (fun i j => clockGate 1200 collinearDepth i j + l i + r j)) := by
  have h₁ : 1200 * relativePhase collinearDepth = 1 := by norm_num [relativePhase,collinearDepth]
  have h₂ : budget 1200 collinearDepth = 77/1200 := by norm_num [budget,collinearDepth]
  refine ⟨h₁,h₂,clock_entangles_in_window _ _ ?_ ?_ ?_ _ _⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [collinearDepth]
  · rw [h₁,h₂]; norm_num
  · rw [h₁,h₂]; linarith [Real.pi_gt_three]

/-- At each positive radius a *static* probe is held for the same coordinate
    duration. Sampling those radii along the incoming null ray gives a finite
    limiting fringe, while R''/R for that very ray diverges. The photon is not
    the massive probe, and no evolution is postulated at the endpoint. -/
theorem finite_fringe_unbounded_radial_response {r₀ M E : ℝ}
    (hr : 0 < r₀) (hM : 0 < M) (hE : 0 < E) (s δ : ℝ) :
    Tendsto (fun u => brightPort (δ + clockShift s (M / radialLine r₀ E u)))
      (𝓝[<] (r₀ / E)) (𝓝 ((1 + Real.cos (δ + s))/2)) ∧
    Tendsto (normalizedArealAcceleration M (radialLine r₀ E)) (𝓝[<] (r₀ / E)) atTop := by
  refine ⟨?_, radialLine_acceleration_tendsto_atTop hr hM.ne' hE⟩
  have depth : Tendsto (fun u => M / radialLine r₀ E u) (𝓝[<] (r₀ / E)) atTop := by
    simpa [div_eq_mul_inv] using
      ((radialLine_boundary hr hE).2.2.inv_tendsto_nhdsGT_zero.const_mul_atTop hM)
  have lapse := Real.tendsto_exp_neg_atTop_nhds_zero.comp depth
  have shift : Tendsto (fun u => clockShift s (M / radialLine r₀ E u))
      (𝓝[<] (r₀/E)) (𝓝 s) := by
    simpa [clockShift, LekcjaModulo.SilnikFizyczny.tempoZegara, Function.comp_def] using
      (lapse.const_sub 1).const_mul s
  simp only [brightPort_fringe]
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp (shift.const_add δ)
  exact (hcos.const_add 1).div_const 2

#print axioms born_plus_in_sky_coordinates
#print axioms clock_entangles_in_window
#print axioms collinear_clock_witness
#print axioms finite_fringe_unbounded_radial_response

end TorusPhysics.QuantumGravity
