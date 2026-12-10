import LekcjaModulo.SilnikFizyczny
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Static clock and ideal matter-wave interferometry. The phase law is the
rest-action postulate on a prescribed classical background. No field or
mediator is quantized here. The parameter s = m*c^2*T/ℏ is dimensionless.
-/
namespace TorusPhysics.QuantumGravity

open LekcjaModulo.SilnikFizyczny

/-- Gravitational phase relative to propagation for the same coordinate
    duration at Φ=0. Φ is the positive potential depth in the book. -/
noncomputable def clockShift (s Φ : ℝ) : ℝ := s * (1 - tempoZegara Φ)

/-- One arm has phase zero by convention. A balanced beam splitter adds the
    two path amplitudes; the two factors 1/√2 give the net divisor 2. -/
noncomputable def brightPort (θ : ℝ) : ℝ :=
  Complex.normSq ((1 + (⟨Real.cos θ, Real.sin θ⟩ : ℂ)) / 2)

theorem brightPort_fringe (θ : ℝ) : brightPort θ = (1 + Real.cos θ)/2 := by
  simp [brightPort, Complex.normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem clockShift_quadratic_error (s Φ : ℝ) (hΦ : |Φ| ≤ 1) :
    |clockShift s Φ - s*Φ| ≤ |s| * Φ^2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -Φ) (by simpa using hΦ)
  have he : |Real.exp (-Φ) - 1 + Φ| ≤ Φ^2 := by simpa using h
  rw [show clockShift s Φ - s*Φ = -(s*(Real.exp (-Φ)-1+Φ)) by
    unfold clockShift tempoZegara; ring, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg s)

/-- Same gravitational clock gives a directly testable Born probability.
    The local-oscillator phase offset δ is arbitrary (including quadrature).
    The bound holds without assuming that s or the fringe phase is small. -/
theorem clock_to_detection (s Φ Ψ δ : ℝ) (hΦ : |Φ| ≤ 1) (hΨ : |Ψ| ≤ 1) :
    let exactPhase := δ + clockShift s Φ - clockShift s Ψ
    let linearPhase := δ + s*(Φ-Ψ)
    brightPort exactPhase = (1 + Real.cos exactPhase)/2 ∧
    |brightPort exactPhase - brightPort linearPhase| ≤ |s| * (Φ^2+Ψ^2)/2 := by
  dsimp only
  refine ⟨brightPort_fringe _, ?_⟩
  have hφ := abs_le.mp (clockShift_quadratic_error s Φ hΦ)
  have hψ := abs_le.mp (clockShift_quadratic_error s Ψ hΨ)
  have hphase : |(δ + clockShift s Φ - clockShift s Ψ) - (δ+s*(Φ-Ψ))| ≤
      |s| * (Φ^2+Ψ^2) := by
    apply abs_le.mpr
    constructor <;> linarith [hφ.1, hφ.2, hψ.1, hψ.2]
  rw [brightPort_fringe, brightPort_fringe, show
      (1+Real.cos (δ+clockShift s Φ-clockShift s Ψ))/2 -
      (1+Real.cos (δ+s*(Φ-Ψ)))/2 =
      (Real.cos (δ+clockShift s Φ-clockShift s Ψ)-Real.cos (δ+s*(Φ-Ψ)))/2 by ring,
      abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right ((Real.abs_cos_sub_cos_le _ _).trans hphase) (by norm_num)

/-- Discrete mixed difference of phases on the four ordered paths 00,01,10,11. -/
def mixedContrast (a b c d : ℝ) : ℝ := a - b - c + d

/-- Uniform error propagation from the clock to the nonlocal phase contrast. -/
theorem clock_contrast_error (s a b c d : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |mixedContrast (clockShift s a) (clockShift s b) (clockShift s c) (clockShift s d)
      - s*mixedContrast a b c d| ≤ |s| * (a^2+b^2+c^2+d^2) := by
  have e₀ := abs_le.mp (clockShift_quadratic_error s a ha)
  have e₁ := abs_le.mp (clockShift_quadratic_error s b hb)
  have e₂ := abs_le.mp (clockShift_quadratic_error s c hc)
  have e₃ := abs_le.mp (clockShift_quadratic_error s d hd)
  unfold mixedContrast
  apply abs_le.mpr
  constructor <;> linarith [e₀.1,e₀.2,e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]

/-- At rest in a prescribed Newtonian source potential the dimensions cancel.
    This is the leading phase for a single probe, without double-counting pairs. -/
theorem newton_phase_units (G mProbe mSource T c ℏ r : ℝ)
    (hc : 0 < c) (hℏ : 0 < ℏ) (hr : 0 < r) :
    (mProbe*c^2*T/ℏ)*(G*mSource/(c^2*r)) = G*mProbe*mSource*T/(ℏ*r) := by
  field_simp

#print axioms clock_to_detection
#print axioms clock_contrast_error
#print axioms newton_phase_units

end TorusPhysics.QuantumGravity
