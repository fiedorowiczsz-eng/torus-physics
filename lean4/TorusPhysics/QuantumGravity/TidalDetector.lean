import TorusPhysics.QuantumGravity.TensorMode

/-!
Two ideal, equal weak pulses couple a two-level detector linearly to a single
tidal mode. The calibrated detector phases at the second pulse are +i for
excitation and -i for de-excitation. For two interaction times 0 and τ, the
squared first-order transition amplitude samples W(t,u)=⟨R(t)R(u)⟩.
We compute the coefficient of the squared pulse strength; finite-coupling
corrections, other fields and apparatus noise are outside this model.
-/
namespace TorusPhysics.QuantumGravity.TidalDetector

open TensorMode
noncomputable section

/-- Two diagonal and two interference terms in the Born transition weight.
    Both detector phase settings used below have unit modulus. -/
def pulseWeight (W : ℝ → ℝ → ℂ) (τ : ℝ) (phase : ℂ) : ℝ :=
  (W 0 0 + W τ τ + phase * W 0 τ + (starRingEnd ℂ) phase * W τ 0).re

/-- For either detector phase the correlation formula reproduces the squared
    norm of a sum of two transition amplitudes to the same final state. -/
theorem pulseWeight_eq_born (a : ℝ → ℂ) (τ : ℝ) (excitation : Bool) :
    let z := if excitation then Complex.I else -Complex.I
    pulseWeight (fun t u => (starRingEnd ℂ) (a t) * a u) τ z =
      Complex.normSq (a 0 + z * a τ) := by
  cases excitation <;> simp [pulseWeight, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

theorem equal_time_weight (s ω t : ℝ) :
    orderedVacuum s ω t t = (tidalScale s ω : ℂ)^2 := by
  simp [ordered_tidal_two_point]

/-- Every symmetric correlation gives the same weights in the two settings.
    In particular this covers every real external stochastic field with finite
    second moments, since the samples commute trajectory by trajectory. -/
theorem symmetric_equal_weights (W : ℝ → ℝ → ℂ) (τ : ℝ) (h : W 0 τ = W τ 0) :
    pulseWeight W τ Complex.I = pulseWeight W τ (-Complex.I) := by
  simp [pulseWeight, h, Complex.add_re]

/-- The calibrated classical process reproduces the quantum weight at each
    individual pulse. Coherent addition of the two pulse amplitudes separates
    it from the quantum vacuum in the resonant quarter-cycle protocol. -/
theorem two_pulse_transition_weights (s ω : ℝ) (hω : 0 < ω) :
    let τ := Real.pi / (2 * ω)
    let κ := tidalScale s ω
    let C : ℝ → ℝ → ℂ := fun t u => (classicalTidalCovariance s ω t u : ℂ)
    pulseWeight (orderedVacuum s ω) τ Complex.I = 0 ∧
    pulseWeight (orderedVacuum s ω) τ (-Complex.I) = 4*κ^2 ∧
    pulseWeight C τ Complex.I = 2*κ^2 ∧
    pulseWeight C τ (-Complex.I) = 2*κ^2 := by
  dsimp only
  let τ := Real.pi / (2 * ω)
  obtain ⟨hl, hr, hc⟩ := quarter_period_contrast s ω hω
  have covdiag (t : ℝ) : (classicalTidalCovariance s ω t t : ℂ) = (tidalScale s ω : ℂ)^2 := by
    rw [← symmetrized_eq_classical, equal_time_weight]
    ring
  have sym : classicalTidalCovariance s ω 0 τ = classicalTidalCovariance s ω τ 0 := by
    unfold classicalTidalCovariance
    simp_rw [mul_comm (classicalTrajectory _ _ 0 _)]
  unfold pulseWeight
  simp only [equal_time_weight, covdiag, hl, hr, sym, hc, τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

end
end TorusPhysics.QuantumGravity.TidalDetector
