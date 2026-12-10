import TorusPhysics.Branch3_EmergentPhysics.HurwitzSU3GWAndDerrickSkyrme
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# One linear TT polarization in the Fock vacuum

Wave 2 supplies the real TT polarization theorem for propagation along the third axis.
We pick its plus polarization at a fixed spatial point. The dynamical inputs are those
of standard linearized gravity: free harmonic evolution, oscillator quantization in the
Fock representation, a real zero-point strain scale s, and the linear local-frame
curvature formula R_{0x0x} = -∂²_t h₊/2 (c = 1, fixed curvature sign convention).
The derivation of these inputs from a Torus action is open. The model computes their
consequences on the common invariant domain of all finite number-state superpositions.
For applications ω > 0 and s > 0. No choice of mode volume or prediction of s is made.
-/

namespace TorusPhysics.QuantumGravity.TensorMode

noncomputable section

/-- The same spatial pattern is used for a real strain and for its quantized amplitude. -/
def plusTensor {V : Type*} [Zero V] [Neg V] (q : V) (i j : Fin 3) : V :=
  if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then -q else 0

theorem plus_TT {V : Type*} [AddCommGroup V] (q : V) :
    (∀ i j, plusTensor q i j = plusTensor q j i) ∧
    (∀ i, plusTensor q i 2 = 0) ∧
    plusTensor q 0 0 + plusTensor q 1 1 + plusTensor q 2 2 = 0 := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · simp [plusTensor, and_comm]
  · simp [plusTensor]
  · simp [plusTensor]

/-- Wave 2's polarization characterization specializes to h× = 0 and norm² = 2q². -/
theorem wave2_plus_polarization (q : ℝ) :
    plusTensor q 0 0 = q ∧ plusTensor q 0 1 = 0 ∧
    (∑ i, ∑ j, (plusTensor q i j)^2) = 2*q^2 := by
  obtain ⟨hs, hp, ht⟩ := plus_TT q
  have hw := LekcjaModulo.FizykaStaleZjawiska.fale_grawitacyjne_3d_dokladnie_dwie_polaryzacje_tt
    (plusTensor q) hs hp ht
  simpa [plusTensor] using hw.2.2.2

abbrev State := ℕ →₀ ℂ
abbrev Op := State →ₗ[ℂ] State

def ket (n : ℕ) : State := Finsupp.single n 1
def weight (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℝ)

def create : Op := Finsupp.linearCombination ℂ fun n => weight (n+1) • ket (n+1)
def annihilate : Op := Finsupp.linearCombination ℂ fun
  | 0 => 0
  | n+1 => weight (n+1) • ket n

@[simp] theorem create_ket (n : ℕ) : create (ket n) = weight (n+1) • ket (n+1) := by
  simp [ket, create]

@[simp] theorem annihilate_vacuum : annihilate (ket 0) = 0 := by
  simp [ket, annihilate]

@[simp] theorem annihilate_ket_succ (n : ℕ) : annihilate (ket (n+1)) = weight (n+1) • ket n := by
  simp [ket, annihilate]

private theorem weight_square (n : ℕ) : weight n * weight n = (n : ℂ) := by
  unfold weight
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

private theorem eq_on_kets {A B : Op} (h : ∀ n, A (ket n) = B (ket n)) : A = B := by
  apply Finsupp.lhom_ext
  intro n c
  have e : Finsupp.single n c = c • ket n := by simp [ket, Finsupp.smul_single]
  rw [e, map_smul, map_smul, h]

/-- Exact commutator on the invariant algebraic domain, with no upper occupation cutoff. -/
theorem ladder_commutator :
    annihilate.comp create - create.comp annihilate = (LinearMap.id : Op) := by
  apply eq_on_kets
  intro n
  cases n with
  | zero => simp [weight, ket, create, annihilate]
  | succ n =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, create_ket, map_smul,
      annihilate_ket_succ, smul_smul, weight_square, LinearMap.id_apply]
    rw [← sub_smul]
    simp

/-- Basis matrix elements satisfy the adjoint relation for the orthonormal number basis. -/
theorem ladder_adjoint_entries (m n : ℕ) :
    (create (ket n)) m = star ((annihilate (ket m)) n) := by
  cases m with
  | zero =>
    rw [create_ket, annihilate_vacuum]
    simp [ket]
  | succ m =>
    rw [create_ket, annihilate_ket_succ]
    by_cases h : n = m
    · subst m
      simp [ket, weight]
    · simp [ket, h, Ne.symm h]

def modePhase (ω t : ℝ) : ℂ := Complex.exp ((ω : ℂ) * Complex.I * t)

/-- Standard free oscillator at a fixed point: h₊(t) = s(e^{-iωt}a + e^{iωt}a†). -/
def strain (s ω t : ℝ) : Op :=
  (s : ℂ) • (modePhase (-ω) t • annihilate + modePhase ω t • create)

/-- Momentum conjugate to the strain coordinate at t = 0. -/
def momentum (s ℏ : ℝ) : Op := (Complex.I * (ℏ : ℂ) / (2 * s)) • (create - annihilate)

theorem canonical_commutator (s ω ℏ : ℝ) (hs : s ≠ 0) (v : State) :
    strain s ω 0 (momentum s ℏ v) - momentum s ℏ (strain s ω 0 v) =
      (Complex.I * (ℏ : ℂ)) • v := by
  have h := LinearMap.congr_fun ladder_commutator v
  change annihilate (create v) - create (annihilate v) = v at h
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hc : (s : ℂ) * (Complex.I * (ℏ : ℂ) / (2 * s)) = Complex.I * ℏ / 2 := by
    field_simp
  calc
    _ = (2 * ((s : ℂ) * (Complex.I * (ℏ : ℂ) / (2 * s)))) •
        (annihilate (create v) - create (annihilate v)) := by
      simp only [strain, momentum, modePhase, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        map_smul, map_sub, map_add]
      module
    _ = _ := by rw [h, hc]; congr 1; ring

/-- The quantized metric perturbation has exactly the spatial plus pattern. -/
def metricTT (s ω t : ℝ) : Fin 3 → Fin 3 → Op := plusTensor (strain s ω t)

theorem metricTT_conditions (s ω t : ℝ) :
    (∀ i j, metricTT s ω t i j = metricTT s ω t j i) ∧
    (∀ i, metricTT s ω t i 2 = 0) ∧
    metricTT s ω t 0 0 + metricTT s ω t 1 1 + metricTT s ω t 2 2 = 0 :=
  plus_TT (strain s ω t)

/-- On a harmonic solution the local linear curvature response is (ω²/2) times strain. -/
def tidal (s ω t : ℝ) : Op := (((ω : ℂ)^2 / 2) : ℂ) • metricTT s ω t 0 0

private def harmonicPair (ω : ℝ) (A B : ℂ) (t : ℝ) : ℂ :=
  A * modePhase (-ω) t + B * modePhase ω t

private theorem phase_derivative (ω t : ℝ) :
    HasDerivAt (modePhase ω) (modePhase ω t * ((ω : ℂ) * Complex.I)) t := by
  have ht := (hasDerivAt_id (t : ℂ)).const_mul ((ω : ℂ) * Complex.I)
  unfold modePhase
  simpa using! ht.cexp.comp_ofReal

private theorem harmonicPair_derivative (ω : ℝ) (A B : ℂ) (t : ℝ) :
    HasDerivAt (harmonicPair ω A B)
      (harmonicPair ω (A * ((-ω : ℝ) : ℂ) * Complex.I) (B * ω * Complex.I) t) t := by
  have h := ((phase_derivative (-ω) t).const_mul A).add ((phase_derivative ω t).const_mul B)
  convert h using 1
  · rfl
  · unfold harmonicPair
    ring

private theorem harmonicPair_acceleration (ω : ℝ) (A B : ℂ) (t : ℝ) :
    deriv (deriv (harmonicPair ω A B)) t = -(ω : ℂ)^2 * harmonicPair ω A B t := by
  have d (a b : ℂ) : deriv (harmonicPair ω a b) =
      harmonicPair ω (a * ((-ω : ℝ) : ℂ) * Complex.I) (b * ω * Complex.I) :=
    funext fun u => (harmonicPair_derivative ω a b u).deriv
  rw [d, d]
  unfold harmonicPair
  push_cast
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

/-- Every matrix element against a number bra and an arbitrary finite ket obeys the
standard linear tidal law. The oscillator acceleration is differentiated in real time. -/
theorem tidal_is_minus_half_acceleration (s ω t : ℝ) (v : State) (n : ℕ) :
    (tidal s ω t v) n =
      -deriv (deriv (fun u : ℝ => (metricTT s ω u 0 0 v) n)) t / 2 := by
  have h : (fun u : ℝ => (metricTT s ω u 0 0 v) n) =
      harmonicPair ω ((s : ℂ) * (annihilate v) n) ((s : ℂ) * (create v) n) := by
    funext u
    simp [metricTT, plusTensor, strain, harmonicPair]
    ring
  rw [h, harmonicPair_acceleration]
  have entry := congrFun h t
  change (((ω : ℂ)^2 / 2) * (metricTT s ω t 0 0 v) n) = _
  rw [entry]
  ring

/-- Vacuum expectation in the orthonormal number basis. Operator at u acts first. -/
def orderedVacuum (s ω t u : ℝ) : ℂ := (tidal s ω t (tidal s ω u (ket 0))) 0

/-- Vacuum-to-one tidal amplitude scale κ = s ω²/2. -/
def tidalScale (s ω : ℝ) : ℝ := s * ω^2 / 2

private theorem conj_modePhase (ω t : ℝ) :
    (starRingEnd ℂ) (modePhase ω t) = modePhase (-ω) t := by
  unfold modePhase
  rw [← Complex.exp_conj]
  simp

/-- Hermitian matrix of the measured tidal component on the number-state core. -/
theorem tidal_hermitian_entries (s ω t : ℝ) (m n : ℕ) :
    (tidal s ω t (ket n)) m = star ((tidal s ω t (ket m)) n) := by
  have entry (v : State) (k : ℕ) : (tidal s ω t v) k =
      (tidalScale s ω : ℂ) * (modePhase (-ω) t * (annihilate v) k +
        modePhase ω t * (create v) k) := by
    simp [tidal, metricTT, plusTensor, strain, tidalScale]
    ring
  change _ = (starRingEnd ℂ) _
  rw [entry, entry]
  simp only [map_mul, map_add, Complex.conj_ofReal, conj_modePhase, neg_neg]
  have hadj := ladder_adjoint_entries m n
  have hrev := congrArg star (ladder_adjoint_entries n m)
  simp only [star_star] at hrev
  change (create (ket n)) m = (starRingEnd ℂ) ((annihilate (ket m)) n) at hadj
  change (starRingEnd ℂ) ((create (ket m)) n) = (annihilate (ket n)) m at hrev
  rw [← hadj, hrev, add_comm]

theorem tidal_vacuum_to_one (s ω t : ℝ) :
    tidal s ω t (ket 0) = ((tidalScale s ω : ℂ) * modePhase ω t) • ket 1 := by
  simp [tidal, metricTT, plusTensor, strain, weight, smul_smul, tidalScale]
  congr 1
  ring

theorem vacuum_bra_tidal_one (s ω t : ℝ) :
    (tidal s ω t (ket 1)) 0 = (tidalScale s ω : ℂ) * modePhase (-ω) t := by
  simp only [tidal, metricTT, plusTensor, ite_true, and_self, LinearMap.smul_apply,
    strain, LinearMap.add_apply, annihilate_ket_succ, create_ket]
  norm_num [weight, ket, tidalScale, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  ring

/-- Unsymmetrized tidal vacuum two-point function κ² exp[-iω(t-u)]. -/
theorem ordered_tidal_two_point (s ω t u : ℝ) :
    orderedVacuum s ω t u =
      ((tidalScale s ω : ℂ)^2) * Complex.exp (((ω * (u-t) : ℝ) : ℂ) * Complex.I) := by
  unfold orderedVacuum
  rw [tidal_vacuum_to_one, map_smul, Finsupp.smul_apply, smul_eq_mul, vacuum_bra_tidal_one]
  unfold modePhase
  push_cast
  calc
    _ = (tidalScale s ω : ℂ)^2 *
        (Complex.exp ((ω : ℂ) * Complex.I * u) * Complex.exp (-ω * Complex.I * t)) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

/-- Four equiprobable classical trajectories with independent signs of the cosine
and sine quadratures. Each is a real free oscillator with the same frequency. -/
def classicalTrajectory (s ω t : ℝ) : Fin 4 → ℝ :=
  let c := tidalScale s ω * Real.cos (ω*t)
  let d := tidalScale s ω * Real.sin (ω*t)
  ![c+d, c-d, -(c+d), -(c-d)]

theorem classical_zero_mean (s ω t : ℝ) : (∑ k, classicalTrajectory s ω t k)/4 = 0 := by
  simp [classicalTrajectory, Fin.sum_univ_four]
  ring

def classicalTidalCovariance (s ω t u : ℝ) : ℝ :=
  (∑ k, classicalTrajectory s ω t k * classicalTrajectory s ω u k)/4

theorem classical_covariance_formula (s ω t u : ℝ) :
    classicalTidalCovariance s ω t u = (tidalScale s ω)^2 *
      (Real.cos (ω*t) * Real.cos (ω*u) + Real.sin (ω*t) * Real.sin (ω*u)) := by
  simp [classicalTidalCovariance, classicalTrajectory, Fin.sum_univ_four]
  ring

theorem symmetrized_eq_classical (s ω t u : ℝ) :
    (orderedVacuum s ω t u + orderedVacuum s ω u t)/2 = (classicalTidalCovariance s ω t u : ℂ) := by
  rw [ordered_tidal_two_point, ordered_tidal_two_point, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, show ω * (u-t) = -(ω * (t-u)) by ring,
    Real.cos_neg, Real.sin_neg, mul_sub, Real.cos_sub]
  rw [classical_covariance_formula]
  push_cast
  ring

/-- At a quarter period the two orderings are opposite imaginary amplitudes and the
classical covariance vanishes. Sensitive ordered measurements would need a detector model. -/
theorem quarter_period_contrast (s ω : ℝ) (hω : 0 < ω) :
    let τ := Real.pi / (2 * ω)
    orderedVacuum s ω τ 0 = -(tidalScale s ω : ℂ)^2 * Complex.I ∧
    orderedVacuum s ω 0 τ = (tidalScale s ω : ℂ)^2 * Complex.I ∧
    classicalTidalCovariance s ω τ 0 = 0 := by
  dsimp only
  have hτ : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp
  have hn : ω * (0 - Real.pi / (2 * ω)) = -Real.pi / 2 := by
    rw [zero_sub, mul_neg, hτ, neg_div]
  rw [ordered_tidal_two_point, ordered_tidal_two_point, hn, sub_zero, hτ]
  simp [classical_covariance_formula, hτ]

/-- An explicitly nonzero difference, under the physical nonzero normalization. -/
theorem ordering_detectable (s ω : ℝ) (hs : 0 < s) (hω : 0 < ω) :
    orderedVacuum s ω (Real.pi / (2 * ω)) 0 ≠ orderedVacuum s ω 0 (Real.pi / (2 * ω)) := by
  obtain ⟨hl, hr, _⟩ := quarter_period_contrast s ω hω
  rw [hl, hr]
  intro eq
  have h := congrArg Complex.im eq
  have hp : 0 < tidalScale s ω := by unfold tidalScale; positivity
  simp [← Complex.ofReal_pow] at h
  nlinarith [sq_pos_of_pos hp]

#print axioms plus_TT
#print axioms wave2_plus_polarization
#print axioms create_ket
#print axioms annihilate_vacuum
#print axioms annihilate_ket_succ
#print axioms ladder_commutator
#print axioms ladder_adjoint_entries
#print axioms canonical_commutator
#print axioms metricTT_conditions
#print axioms tidal_is_minus_half_acceleration
#print axioms tidal_hermitian_entries
#print axioms tidal_vacuum_to_one
#print axioms vacuum_bra_tidal_one
#print axioms ordered_tidal_two_point
#print axioms classical_zero_mean
#print axioms classical_covariance_formula
#print axioms symmetrized_eq_classical
#print axioms quarter_period_contrast
#print axioms ordering_detectable

end
end TorusPhysics.QuantumGravity.TensorMode
