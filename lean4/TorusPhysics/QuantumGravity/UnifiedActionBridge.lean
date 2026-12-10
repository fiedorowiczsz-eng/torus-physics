import TorusPhysics.QuantumGravity.TidalDetector
import TorusPhysics.QuantumGravity.SupportedMasses

/-!
# Unified quadratic Torus action linking detector scale κ and Newton's G

A single quadratic Torus stiffness K > 0 multiplies the Fierz-Pauli / weak-field
Torus strain Lagrangian density (standard Einstein-Hilbert calibration K = c⁴/(64πG)).
1. On a static spherical clock depth Φ_depth = Φ / c² > 0 (`h₀₀ = h₁₁ = h₂₂ = h₃₃ = 2 Φ_depth`),
   the quadratic static density evaluates to -8 K |∇Φ_depth|² + c² ρ Φ_depth, fixing
   Newton's coupling uniquely as G(K, c) = c⁴ / (64π K).
2. On a transverse-traceless box mode `plusTensor q` over mode volume V > 0 and frequency ω > 0,
   the same quadratic stiffness K yields modal mass μ_TT = 4 K V / c² = c² V / (16π G).
   Minimizing the oscillator ground-state energy fixes the zero-point strain amplitude
   s² = 8π G ħ / (c² V ω) and hence κ² = 2π G ħ ω³ / (c² V).
   Both the resonant two-pulse detector weights (0 vs 4κ² against 2κ²) and the two-mass BMV
   entanglement phase contrast (`supported_masses_entangle`) are thereby locked to the same G
   with zero free relative coupling constants.
-/
namespace TorusPhysics.QuantumGravity.UnifiedActionBridge

open TorusPhysics.QuantumGravity
open TorusPhysics.QuantumGravity.TensorMode
open TorusPhysics.QuantumGravity.TidalDetector
open scoped NNReal

noncomputable section

/-- Weak-field Fierz-Pauli isotropic static potential coefficient: for
`h₀₀ = h₁₁ = h₂₂ = h₃₃ = 2Φ` (`u = 2Φ`), the alternating gradient combination
`-4|∇u|² + 2|∇u|² - 4|∇u|² + 4|∇u|² = -2|∇u|²` equals `-8|∇Φ|²`. -/
def staticGradientWeight (K : PositiveReal) (gradPhiSq : ℝ) : ℝ :=
  (K : ℝ) * (-4 * (4 * gradPhiSq) + 2 * (4 * gradPhiSq) - 4 * (4 * gradPhiSq) +
    4 * (4 * gradPhiSq))

theorem staticGradientWeight_eq (K : PositiveReal) (gradPhiSq : ℝ) :
    staticGradientWeight K gradPhiSq = -8 * (K : ℝ) * gradPhiSq := by
  unfold staticGradientWeight
  ring

/-- Weak-field static Lagrangian density `L_stat = -8 K |∇Φ|² + c² ρ Φ` in terms of
dimensionless clock depth `Φ = GM/(c²r)`. -/
def staticClockLagrangian (K c : PositiveReal) (gradPhiSq rho phi : ℝ) : ℝ :=
  staticGradientWeight K gradPhiSq + (c : ℝ) ^ 2 * rho * phi

/-- Euler-Lagrange Poisson balance `-16 K ∇²Φ = c² ρ` matched against Poisson's clock law
`∇²Φ = -(4π G / c²) ρ` requires `64π K G = c⁴`. -/
def emergentNewtonG (K c : PositiveReal) : PositiveReal :=
  ⟨(c : ℝ) ^ 4 / (64 * Real.pi * (K : ℝ)), by
    exact div_pos (pow_pos c.property 4)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) K.property)⟩

theorem emergentNewtonG_balance (K c : PositiveReal) :
    64 * Real.pi * (K : ℝ) * (emergentNewtonG K c : ℝ) = (c : ℝ) ^ 4 := by
  have hk : (K : ℝ) ≠ 0 := K.property.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold emergentNewtonG
  field_simp

theorem newtonG_unique_from_torusStiffness (K c : PositiveReal) :
    ∃! G : ℝ, 64 * Real.pi * (K : ℝ) * G = (c : ℝ) ^ 4 := by
  refine ⟨(emergentNewtonG K c : ℝ), emergentNewtonG_balance K c, fun G hG => ?_⟩
  have hk : (K : ℝ) ≠ 0 := K.property.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hbal := emergentNewtonG_balance K c
  have hdiff : 64 * Real.pi * (K : ℝ) * (G - (emergentNewtonG K c : ℝ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff with hcoef | hzero
  · exfalso
    exact absurd hcoef (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hk)
  · linarith

/-- Quadratic Torus TT Lagrangian integrated over mode volume `V`, using the spatial
Frobenius norm of `TensorMode.plusTensor`. -/
def ttQuadraticLagrangian (K c V : PositiveReal) (qDot q ω : ℝ) : ℝ :=
  ((K : ℝ) * (V : ℝ) / (c : ℝ) ^ 2) *
    ((∑ i : Fin 3, ∑ j : Fin 3, (plusTensor qDot i j) ^ 2) -
      ω ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, (plusTensor q i j) ^ 2))

/-- Effective harmonic-oscillator modal mass of the single plus-polarized TT box mode. -/
def ttModalMass (K c V : PositiveReal) : ℝ :=
  4 * (K : ℝ) * (V : ℝ) / (c : ℝ) ^ 2

theorem ttModalMass_pos (K c V : PositiveReal) : 0 < ttModalMass K c V := by
  unfold ttModalMass
  exact div_pos (mul_pos (mul_pos (by norm_num) K.property) V.property) (pow_pos c.property 2)

theorem ttQuadraticLagrangian_eq_oscillator (K c V : PositiveReal) (qDot q ω : ℝ) :
    ttQuadraticLagrangian K c V qDot q ω =
      (1 / 2 : ℝ) * ttModalMass K c V * (qDot ^ 2 - ω ^ 2 * q ^ 2) := by
  have hd := (wave2_plus_polarization qDot).2.2
  have hq := (wave2_plus_polarization q).2.2
  unfold ttQuadraticLagrangian ttModalMass
  rw [hd, hq]
  ring

theorem ttModalMass_eq_from_emergentG (K c V : PositiveReal) :
    ttModalMass K c V = (c : ℝ) ^ 2 * (V : ℝ) / (16 * Real.pi * (emergentNewtonG K c : ℝ)) := by
  have hc : (c : ℝ) ≠ 0 := c.property.ne'
  have hk : (K : ℝ) ≠ 0 := K.property.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold ttModalMass emergentNewtonG
  dsimp only
  field_simp
  ring

/-- Expectation value of `P²/(2μ) + (1/2)μ ω² Q²` in the vacuum `|0⟩` for
`Q = s(a + a†)` and `P = i(ħ/(2s))(a† - a)`. -/
def vacuumModeEnergy (μ ω ℏ s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * μ * ω ^ 2 * s ^ 2 + (1 / (2 * μ)) * (ℏ / (2 * s)) ^ 2

theorem vacuumModeEnergy_diff_sq (μ ω ℏ s : ℝ) (hμ : μ ≠ 0) (hs : s ≠ 0) :
    vacuumModeEnergy μ ω ℏ s - (1 / 2 : ℝ) * ℏ * ω =
      (2 * μ * ω * s ^ 2 - ℏ) ^ 2 / (8 * μ * s ^ 2) := by
  unfold vacuumModeEnergy
  field_simp
  ring

/-- Ground-state minimization uniquely fixes the zero-point strain scale `s > 0`
compatible with `[strain s ω 0, momentum s ℏ] = i ħ`. -/
theorem zeroPointStrain_minimizes_vacuumEnergy (μ ω ℏ : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hℏ : 0 < ℏ) :
    (∀ s : ℝ, 0 < s → (1 / 2 : ℝ) * ℏ * ω ≤ vacuumModeEnergy μ ω ℏ s) ∧
    (∃! s : ℝ, 0 < s ∧ vacuumModeEnergy μ ω ℏ s = (1 / 2 : ℝ) * ℏ * ω) := by
  have hlow : ∀ s : ℝ, 0 < s → (1 / 2 : ℝ) * ℏ * ω ≤ vacuumModeEnergy μ ω ℏ s := by
    intro s hs
    have hdiff := vacuumModeEnergy_diff_sq μ ω ℏ s hμ.ne' hs.ne'
    have hnn : 0 ≤ (2 * μ * ω * s ^ 2 - ℏ) ^ 2 / (8 * μ * s ^ 2) := by positivity
    linarith
  refine ⟨hlow, ?_⟩
  let s0 := Real.sqrt (ℏ / (2 * μ * ω))
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (div_pos hℏ (mul_pos (mul_pos (by norm_num) hμ) hω))
  have hs0_sq : s0 ^ 2 = ℏ / (2 * μ * ω) :=
    Real.sq_sqrt (div_pos hℏ (mul_pos (mul_pos (by norm_num) hμ) hω)).le
  have hs0_eq : vacuumModeEnergy μ ω ℏ s0 = (1 / 2 : ℝ) * ℏ * ω := by
    have hdiff := vacuumModeEnergy_diff_sq μ ω ℏ s0 hμ.ne' hs0_pos.ne'
    rw [hs0_sq] at hdiff
    have hz : 2 * μ * ω * (ℏ / (2 * μ * ω)) - ℏ = 0 := by
      have hmω : 2 * μ * ω ≠ 0 := by positivity
      field_simp
      ring
    rw [hz, zero_pow (by norm_num), zero_div] at hdiff
    linarith
  refine ⟨s0, ⟨hs0_pos, hs0_eq⟩, ?_⟩
  rintro s ⟨hs_pos, hseq⟩
  have hdiff := vacuumModeEnergy_diff_sq μ ω ℏ s hμ.ne' hs_pos.ne'
  rw [hseq, sub_self] at hdiff
  have hden : 8 * μ * s ^ 2 ≠ 0 := by positivity
  have hnum : (2 * μ * ω * s ^ 2 - ℏ) ^ 2 = 0 := by
    exact (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
  have hssq : s ^ 2 = ℏ / (2 * μ * ω) := by
    have hlin : 2 * μ * ω * s ^ 2 - ℏ = 0 := sq_eq_zero_iff.mp hnum
    have hmω : 2 * μ * ω ≠ 0 := by positivity
    field_simp
    linarith
  rw [← hs0_sq] at hssq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hssq with h | h
  · exact h
  · exfalso; linarith

/-- Canonical zero-point TT strain amplitude fixed by the single Torus stiffness `K`. -/
def zeroPointStrain (K c ℏ V ω : PositiveReal) : ℝ :=
  Real.sqrt ((ℏ : ℝ) / (2 * ttModalMass K c V * (ω : ℝ)))

theorem zeroPointStrain_pos (K c ℏ V ω : PositiveReal) :
    0 < zeroPointStrain K c ℏ V ω := by
  unfold zeroPointStrain
  exact Real.sqrt_pos.mpr
    (div_pos ℏ.property (mul_pos (mul_pos (by norm_num) (ttModalMass_pos K c V)) ω.property))

theorem zeroPointStrain_sq (K c ℏ V ω : PositiveReal) :
    (zeroPointStrain K c ℏ V ω) ^ 2 = (ℏ : ℝ) / (2 * ttModalMass K c V * (ω : ℝ)) := by
  unfold zeroPointStrain
  exact Real.sq_sqrt
    (div_pos ℏ.property (mul_pos (mul_pos (by norm_num) (ttModalMass_pos K c V)) ω.property)).le

theorem zeroPointStrain_sq_eq_from_emergentG (K c ℏ V ω : PositiveReal) :
    (zeroPointStrain K c ℏ V ω) ^ 2 =
      8 * Real.pi * (emergentNewtonG K c : ℝ) * (ℏ : ℝ) /
        ((c : ℝ) ^ 2 * (V : ℝ) * (ω : ℝ)) := by
  have hc : (c : ℝ) ≠ 0 := c.property.ne'
  have hv : (V : ℝ) ≠ 0 := V.property.ne'
  have hω : (ω : ℝ) ≠ 0 := ω.property.ne'
  have hG : (emergentNewtonG K c : ℝ) ≠ 0 := (emergentNewtonG K c).property.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [zeroPointStrain_sq, ttModalMass_eq_from_emergentG]
  field_simp
  ring

theorem unified_tidalScale_sq (K c ℏ V ω : PositiveReal) :
    (tidalScale (zeroPointStrain K c ℏ V ω) (ω : ℝ)) ^ 2 =
      2 * Real.pi * (emergentNewtonG K c : ℝ) * (ℏ : ℝ) * (ω : ℝ) ^ 3 /
        ((c : ℝ) ^ 2 * (V : ℝ)) := by
  have hc : (c : ℝ) ≠ 0 := c.property.ne'
  have hv : (V : ℝ) ≠ 0 := V.property.ne'
  have hω : (ω : ℝ) ≠ 0 := ω.property.ne'
  unfold tidalScale
  rw [div_pow, mul_pow, zeroPointStrain_sq_eq_from_emergentG]
  field_simp
  ring

/-- Master missing-link theorem: from ONE quadratic Torus stiffness `K > 0`, the emergent
Newton constant `G = c⁴/(64πK)` simultaneously fixes:
(1) exact TT canonical commutation and harmonic ground-state energy `ħω/2`,
(2) parameter-free resonant two-pulse detector weights `0` and `8πGħω³/(c²V)` (quantum)
    vs `4πGħω³/(c²V)` (classical), and
(3) exact agreement with the two-mass Newtonian phase contrast and certified BMV entanglement
    for any gauge/local phases in the weak-field budget window. -/
theorem torus_action_unifies_detector_and_bmv
    (K c ℏ V ω m₁ m₂ : PositiveReal) (T : ℝ≥0) (r : Distances) :
    let G := emergentNewtonG K c
    let s := zeroPointStrain K c ℏ V ω
    let τ := Real.pi / (2 * (ω : ℝ))
    let C : ℝ → ℝ → ℂ := fun t u => (classicalTidalCovariance s (ω : ℝ) t u : ℂ)
    let phaseScale := restPhaseScale m₁ c ℏ T
    let Phi := sourceDepth G m₂ c r
    let newton := relativePhase (dynamicalPhases (T : ℝ) ℏ (newtonEnergy ((G : ℝ) * m₁ * m₂) r))
    vacuumModeEnergy (ttModalMass K c V) (ω : ℝ) (ℏ : ℝ) s = (1 / 2 : ℝ) * (ℏ : ℝ) * (ω : ℝ) ∧
    (∀ v : State, strain s (ω : ℝ) 0 (momentum s (ℏ : ℝ) v) -
      momentum s (ℏ : ℝ) (strain s (ω : ℝ) 0 v) = (Complex.I * ((ℏ : ℝ) : ℂ)) • v) ∧
    pulseWeight (orderedVacuum s (ω : ℝ)) τ Complex.I = 0 ∧
    pulseWeight (orderedVacuum s (ω : ℝ)) τ (-Complex.I) =
      8 * Real.pi * (G : ℝ) * (ℏ : ℝ) * (ω : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (V : ℝ)) ∧
    pulseWeight C τ Complex.I =
      4 * Real.pi * (G : ℝ) * (ℏ : ℝ) * (ω : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (V : ℝ)) ∧
    pulseWeight C τ (-Complex.I) =
      4 * Real.pi * (G : ℝ) * (ℏ : ℝ) * (ω : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (V : ℝ)) ∧
    phaseScale * relativePhase Phi = newton ∧
    ((∀ i j, |Phi i j| ≤ 1) → budget phaseScale Phi < newton →
      newton + budget phaseScale Phi < 2 * Real.pi →
      ∀ l q : Arm → ℝ,
        let θ : BranchValues := fun i j => clockGate phaseScale Phi i j + l i + q j
        (∑ i, ∑ j, ‖phaseState θ i j‖ ^ 2 = 1) ∧
        |relativePhase θ - newton| ≤ budget phaseScale Phi ∧
        ¬IsProductAmplitude (phaseState θ)) := by
  dsimp only
  let G := emergentNewtonG K c
  let s := zeroPointStrain K c ℏ V ω
  have hs_pos : 0 < s := zeroPointStrain_pos K c ℏ V ω
  have hμ_pos : 0 < ttModalMass K c V := ttModalMass_pos K c V
  have hvac_diff := vacuumModeEnergy_diff_sq (ttModalMass K c V) (ω : ℝ) (ℏ : ℝ) s
    hμ_pos.ne' hs_pos.ne'
  have hvac : vacuumModeEnergy (ttModalMass K c V) (ω : ℝ) (ℏ : ℝ) s =
      (1 / 2 : ℝ) * (ℏ : ℝ) * (ω : ℝ) := by
    have hz : 2 * ttModalMass K c V * (ω : ℝ) * s ^ 2 - (ℏ : ℝ) = 0 := by
      have hsq : s ^ 2 = (ℏ : ℝ) / (2 * ttModalMass K c V * (ω : ℝ)) := zeroPointStrain_sq K c ℏ V ω
      have hm_ne : ttModalMass K c V ≠ 0 := hμ_pos.ne'
      have hω_ne : (ω : ℝ) ≠ 0 := ω.property.ne'
      rw [hsq]
      field_simp [hm_ne, hω_ne]
      ring
    rw [hz, zero_pow (by norm_num), zero_div] at hvac_diff
    linarith
  obtain ⟨hw0, hw1, hc0, hc1⟩ := two_pulse_transition_weights s (ω : ℝ) ω.property
  have hκ := unified_tidalScale_sq K c ℏ V ω
  have hbmv := weak_clock_contrast_eq_newton G m₁ m₂ c ℏ T r
  have hent := supported_masses_entangle G m₁ m₂ c ℏ T r
  refine ⟨hvac, fun v => canonical_commutator s (ω : ℝ) (ℏ : ℝ) hs_pos.ne' v,
    hw0, ?_, ?_, ?_, hbmv, hent⟩
  · rw [hw1, hκ]; ring
  · rw [hc0, hκ]; ring
  · rw [hc1, hκ]; ring

/-- Falsifiable parameter lock: if an alternative theory alters the matter coupling `G_alt`
independently of the Torus stiffness `K`, the ratio between the vacuum two-pulse de-excitation
weight and `G_alt` shifts away from `8πħω³/(c²V)` unless `G_alt = emergentNewtonG K c`. -/
theorem decoupled_matter_coupling_breaks_detector_newton_ratio
    (K c ℏ V ω G_alt : PositiveReal) :
    let s := zeroPointStrain K c ℏ V ω
    let τ := Real.pi / (2 * (ω : ℝ))
    pulseWeight (orderedVacuum s (ω : ℝ)) τ (-Complex.I) / (G_alt : ℝ) =
      8 * Real.pi * (ℏ : ℝ) * (ω : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (V : ℝ)) ↔
    G_alt = emergentNewtonG K c := by
  dsimp only
  obtain ⟨_, hw1, _, _⟩ := two_pulse_transition_weights (zeroPointStrain K c ℏ V ω) (ω : ℝ) ω.property
  rw [hw1, unified_tidalScale_sq K c ℏ V ω]
  have hG : (emergentNewtonG K c : ℝ) ≠ 0 := (emergentNewtonG K c).property.ne'
  have hGa : (G_alt : ℝ) ≠ 0 := G_alt.property.ne'
  have hc : (c : ℝ) ≠ 0 := c.property.ne'
  have hv : (V : ℝ) ≠ 0 := V.property.ne'
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ.property.ne'
  have hω : (ω : ℝ) ≠ 0 := ω.property.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro heq
    have hfac : 0 < 8 * Real.pi * (ℏ : ℝ) * (ω : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (V : ℝ)) :=
      div_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ℏ.property) (pow_pos ω.property 3))
        (mul_pos (pow_pos c.property 2) V.property)
    have hrew : 4 * (2 * Real.pi * (emergentNewtonG K c : ℝ) * (ℏ : ℝ) * (ω : ℝ) ^ 3 /
        ((c : ℝ) ^ 2 * (V : ℝ))) / (G_alt : ℝ) =
        ((emergentNewtonG K c : ℝ) / (G_alt : ℝ)) *
          (8 * Real.pi * (ℏ : ℝ) * (ω : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (V : ℝ))) := by ring
    rw [hrew] at heq
    have hratio : (emergentNewtonG K c : ℝ) / (G_alt : ℝ) = 1 :=
      mul_right_cancel₀ hfac.ne' (by simpa [one_mul] using heq)
    exact Subtype.ext ((div_eq_one_iff_eq hGa).mp hratio).symm
  · intro h
    subst h
    field_simp [hG, hc, hv]
    ring

#print axioms torus_action_unifies_detector_and_bmv
#print axioms decoupled_matter_coupling_breaks_detector_newton_ratio

end
end TorusPhysics.QuantumGravity.UnifiedActionBridge
