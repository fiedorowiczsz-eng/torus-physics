import TorusPhysics.QuantumGravity.MatterGravityBridge

/-!
Physical parameters of a supported probe and a source in a coherent,
four-branch diagonal model. The same positive distances enter the exact
clock law and the Newtonian Hamiltonian. This does not model backreaction.
-/
namespace TorusPhysics.QuantumGravity

open scoped NNReal
noncomputable section

def restPhaseScale (m c ℏ : PositiveReal) (T : ℝ≥0) : ℝ :=
  (m : ℝ) * (c : ℝ)^2 * (T : ℝ) / (ℏ : ℝ)

def sourceDepth (G m c : PositiveReal) (r : Distances) : BranchValues :=
  fun i j => (G : ℝ) * (m : ℝ) / ((c : ℝ)^2 * (r i j : ℝ))

theorem weak_clock_contrast_eq_newton
    (G m₁ m₂ c ℏ : PositiveReal) (T : ℝ≥0) (r : Distances) :
    restPhaseScale m₁ c ℏ T * relativePhase (sourceDepth G m₂ c r) =
    relativePhase (dynamicalPhases (T : ℝ) ℏ (newtonEnergy ((G : ℝ)*m₁*m₂) r)) := by
  have branch (i j : Arm) :
      dynamicalPhases (T : ℝ) ℏ (newtonEnergy ((G : ℝ)*m₁*m₂) r) i j =
      restPhaseScale m₁ c ℏ T * sourceDepth G m₂ c r i j := by
    exact (newton_branch_phase _ _ _ _ _ rfl _ _).trans
      (newton_phase_units G m₁ m₂ T c ℏ (r i j) c.property ℏ.property (r i j).property).symm
  unfold relativePhase
  simp only [branch]
  ring

/-- An acceptance criterion in terms of the *Newtonian Hamiltonian*. Where its
    phase contrast clears the error margins, the state produced by the exact
    conditional exponential clock law remains normalized and entangled under
    every change of local phase. -/
theorem supported_masses_entangle (G m₁ m₂ c ℏ : PositiveReal) (T : ℝ≥0) (r : Distances) :
    let s := restPhaseScale m₁ c ℏ T
    let Φ := sourceDepth G m₂ c r
    let newton := relativePhase (dynamicalPhases (T : ℝ) ℏ (newtonEnergy ((G : ℝ)*m₁*m₂) r))
    (∀ i j, |Φ i j| ≤ 1) → budget s Φ < newton → newton + budget s Φ < 2*Real.pi →
    ∀ l q : Arm → ℝ,
      let θ : BranchValues := fun i j => clockGate s Φ i j + l i + q j
      (∑ i, ∑ j, ‖phaseState θ i j‖^2 = 1) ∧
      |relativePhase θ - newton| ≤ budget s Φ ∧ ¬IsProductAmplitude (phaseState θ) := by
  dsimp only
  rw [← weak_clock_contrast_eq_newton G m₁ m₂ c ℏ T r]
  intro hw hlo hhi l q
  refine ⟨phaseState_normalized _, ?_, clock_entangles_in_window _ _ hw hlo hhi _ _⟩
  rw [relativePhase_add_local]
  exact exact_contrast_within_budget _ _ hw

#print axioms weak_clock_contrast_eq_newton
#print axioms supported_masses_entangle

end
end TorusPhysics.QuantumGravity
