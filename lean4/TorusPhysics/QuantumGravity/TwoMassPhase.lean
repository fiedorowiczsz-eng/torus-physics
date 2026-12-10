import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Dwie masy w idealnym interferometrze BMV

Wiersz i kolumna oznaczają ramiona pierwszej i drugiej masy. W bazie dróg
zakładamy ortogonalne ramiona, stałe odległości podczas oddziaływania i spójną
ewolucję diagonalną. Początkowy stan |+⟩ ⊗ |+⟩ ma cztery amplitudy 1/2.
Postulat energii Newtona jest jawną hipotezą twierdzenia o fazie grawitacyjnej.
Model opisuje stan dwóch mas. Własności mediatora wymagają dalszych założeń.
-/

namespace TorusPhysics.QuantumGravity

noncomputable section

abbrev Arm := Fin 2
abbrev Amplitudes := Matrix Arm Arm ℂ
abbrev BranchValues := Matrix Arm Arm ℝ

/-- Faktoryzacja amplitud czystego stanu w bazie dróg. Dla dowolnej macierzy
    jest to własność algebraiczna, obejmująca również macierz zerową. -/
def IsProductAmplitude (A : Amplitudes) : Prop :=
  ∃ u v : Arm → ℂ, ∀ i j, A i j = u i * v j

/-- Dla każdego układu czterech amplitud zespolonych wyznacznik wykrywa
    dokładnie przeszkodę w rozkładzie na iloczyn. -/
theorem isProductAmplitude_iff_det_zero (A : Amplitudes) :
    IsProductAmplitude A ↔ A.det = 0 := by
  rw [Matrix.det_fin_two, sub_eq_zero]
  constructor
  · rintro ⟨u, v, h⟩
    simp only [h]
    ring
  · intro h
    by_cases h00 : A 0 0 = 0
    · have hcross : A 0 1 * A 1 0 = 0 := by simpa [h00] using h.symm
      rcases mul_eq_zero.mp hcross with h01 | h10
      · refine ⟨![0, 1], A 1, ?_⟩
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
      · refine ⟨fun i => A i 1, ![0, 1], ?_⟩
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h00, h10]
    · refine ⟨fun i => A i 0, ![1, A 0 1 / A 0 0], ?_⟩
      intro i j
      fin_cases i <;> fin_cases j
      · exact (mul_one _).symm
      · change A 0 1 = A 0 0 * (A 0 1 / A 0 0)
        field_simp
      · exact (mul_one _).symm
      · change A 1 1 = A 1 0 * (A 0 1 / A 0 0)
        field_simp
        linear_combination h

/-- Ewolucja diagonalna mnoży każdą amplitudę przez exp(iφᵢⱼ). -/
def diagonalEvolution (φ : BranchValues) (A : Amplitudes) : Amplitudes :=
  fun i j => Complex.exp ((φ i j : ℂ) * Complex.I) * A i j

def phaseState (φ : BranchValues) : Amplitudes :=
  diagonalEvolution φ (fun _ _ => 1 / 2)

theorem phaseState_apply (φ : BranchValues) (i j : Arm) :
    phaseState φ i j = Complex.exp ((φ i j : ℂ) * Complex.I) / 2 := by
  simp [phaseState, diagonalEvolution, div_eq_mul_inv]

/-- Suma czterech prawdopodobieństw Borna wynosi jeden. -/
theorem phaseState_normalized (φ : BranchValues) :
    ∑ i, ∑ j, ‖phaseState φ i j‖ ^ 2 = 1 := by
  simp [phaseState_apply, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Kombinacja faz pozostająca po usunięciu faz lokalnych. -/
def relativePhase (φ : BranchValues) : ℝ :=
  (φ 0 0 + φ 1 1) - (φ 0 1 + φ 1 0)

private theorem exp_relativePhase (φ : BranchValues) :
    Complex.exp ((relativePhase φ : ℂ) * Complex.I) =
      (Complex.exp ((φ 0 0 : ℂ) * Complex.I) * Complex.exp ((φ 1 1 : ℂ) * Complex.I)) /
      (Complex.exp ((φ 0 1 : ℂ) * Complex.I) * Complex.exp ((φ 1 0 : ℂ) * Complex.I)) := by
  simp only [relativePhase, Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul,
    Complex.exp_sub, Complex.exp_add]

/-- Dokładne kryterium separowalności dla rzeczywistych faz na czterech drogach. -/
theorem phaseState_isProduct_iff (φ : BranchValues) :
    IsProductAmplitude (phaseState φ) ↔
      Complex.exp ((relativePhase φ : ℂ) * Complex.I) = 1 := by
  rw [isProductAmplitude_iff_det_zero, Matrix.det_fin_two, sub_eq_zero,
    exp_relativePhase, div_eq_iff (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)),
    one_mul]
  simp only [phaseState_apply]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    linear_combination h / 4

theorem relativePhase_add_local (φ : BranchValues) (a b : Arm → ℝ) :
    relativePhase (fun i j => φ i j + a i + b j) = relativePhase φ := by
  unfold relativePhase
  ring

theorem local_phases_preserve_separability (φ : BranchValues) (a b : Arm → ℝ) :
    IsProductAmplitude (phaseState (fun i j => φ i j + a i + b j)) ↔
      IsProductAmplitude (phaseState φ) := by
  apply (phaseState_isProduct_iff (fun i j => φ i j + a i + b j)).trans
  rw [relativePhase_add_local φ a b]
  exact (phaseState_isProduct_iff φ).symm

/-- The four positive distances and positive ℏ are typed explicitly. Quantities
    G,m₁,m₂,T enter through κ=G*m₁*m₂ and the duration. -/
abbrev PositiveReal := {x : ℝ // 0 < x}
abbrev Distances := Arm → Arm → PositiveReal

def newtonEnergy (κ : ℝ) (r : Distances) : BranchValues :=
  fun i j => -κ / (r i j : ℝ)

def dynamicalPhases (T : ℝ) (ℏ : PositiveReal) (energy : BranchValues) : BranchValues :=
  fun i j => -(energy i j * T) / (ℏ : ℝ)

/-- The Newtonian potential energy is a physical input to the following result. -/
theorem newton_branch_phase (κ T : ℝ) (ℏ : PositiveReal) (r : Distances)
    (energy : BranchValues) (hH : energy = newtonEnergy κ r) (i j : Arm) :
    dynamicalPhases T ℏ energy i j = κ * T / ((ℏ : ℝ) * (r i j : ℝ)) := by
  subst energy
  simp only [dynamicalPhases, newtonEnergy, div_eq_mul_inv, mul_inv_rev]
  ring

theorem newton_separability_iff (κ T : ℝ) (ℏ : PositiveReal) (r : Distances)
    (energy : BranchValues) (hH : energy = newtonEnergy κ r) :
    IsProductAmplitude (phaseState (dynamicalPhases T ℏ energy)) ↔
      Complex.exp (((κ*T/(ℏ : ℝ) *
        (1 / (r 0 0 : ℝ) + 1 / (r 1 1 : ℝ) -
        (1 / (r 0 1 : ℝ) + 1 / (r 1 0 : ℝ))) : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [phaseState_isProduct_iff]
  have contrast : relativePhase (dynamicalPhases T ℏ energy) =
      κ*T/(ℏ : ℝ) * (1/(r 0 0 : ℝ) + 1/(r 1 1 : ℝ) -
        (1/(r 0 1 : ℝ) + 1/(r 1 0 : ℝ))) := by
    simp only [relativePhase, newton_branch_phase κ T ℏ r energy hH, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [contrast]

/-- Jedna faza π daje stan (|00⟩ + |01⟩ + |10⟩ − |11⟩)/2. -/
theorem controlled_pi_entangled :
    ¬ IsProductAmplitude (phaseState !![0, 0; 0, Real.pi]) := by
  rw [phaseState_isProduct_iff]
  norm_num [relativePhase, Complex.exp_pi_mul_I]

/-- Przykład w jednostkach G = m₁ = m₂ = ℏ = 1. Położenia ramion
    na prostej to (0,1) dla pierwszej masy i (3,2) dla drugiej. -/
def collinearDistances : Distances :=
  !![⟨3, by norm_num⟩, ⟨2, by norm_num⟩; ⟨2, by norm_num⟩, ⟨1, by norm_num⟩]

theorem collinear_newton_entangled :
    ¬ IsProductAmplitude (phaseState (dynamicalPhases (3 * Real.pi) ⟨1, by norm_num⟩
      (newtonEnergy 1 collinearDistances))) := by
  rw [newton_separability_iff 1 _ _ collinearDistances _ rfl]
  change ¬ Complex.exp ((↑((1 * (3 * Real.pi) / 1 : ℝ) *
      (1 / 3 + 1 / 1 - (1 / 2 + 1 / 2))) : ℂ) * Complex.I) = 1
  rw [show (1 * (3 * Real.pi) / 1 : ℝ) * (1 / 3 + 1 / 1 - (1 / 2 + 1 / 2)) =
      Real.pi by ring, Complex.exp_pi_mul_I]
  norm_num

end
end TorusPhysics.QuantumGravity
