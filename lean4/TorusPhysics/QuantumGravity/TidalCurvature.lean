import TorusPhysics.QuantumGravity.RadialBoundary

/-!
# Radial null tidal curvature in a static spherical chart

Indices 0,1,2,3 stand for t,r,θ,φ. The signature is (-+++). Our convention is
Rᵃ_bcd = ∂c Γᵃ_db - ∂d Γᵃ_cb + Σj (Γᵃ_cj Γʲ_db - Γᵃ_dj Γʲ_cb).
Lower the first index with the metric, so R(e,k,e,k) = R_abcd eᵃ kᵇ eᶜ kᵈ.
All computations are in coordinates, away from the polar axis where the chart
is regular. Fields are stored as functions of r and θ by stationarity and axial
symmetry. The physical limit is taken inside the chart along the affine ray.
-/

namespace TorusPhysics.QuantumGravity.TidalCurvature

open Filter Set
open scoped Topology
noncomputable section

abbrev Index := Fin 4
abbrev Field := ℝ → ℝ → ℝ
abbrev Vector := Index → ℝ

/-- Coordinate partials of a field independent of t and φ. -/
def coordD (i : Index) (f : Field) (r θ : ℝ) : ℝ :=
  if i = 1 then deriv (fun u => f u θ) r
  else if i = 2 then deriv (fun u => f r u) θ else 0

def diagonal (A R : ℝ → ℝ) (i : Index) (r θ : ℝ) : ℝ :=
  if i = 0 then -A r else if i = 1 then (A r)⁻¹
  else if i = 2 then R r ^ 2 else R r ^ 2 * Real.sin θ ^ 2

def metric (A R : ℝ → ℝ) (i j : Index) : Field :=
  if i = j then diagonal A R i else fun _ _ => 0

def inverseMetric (A R : ℝ → ℝ) (i j : Index) (r θ : ℝ) : ℝ :=
  if i = j then (diagonal A R i r θ)⁻¹ else 0

/-- The diagonal reciprocal is the matrix inverse on the regular chart. -/
theorem inverse_times_metric {A R : ℝ → ℝ} {r θ : ℝ}
    (ha : A r ≠ 0) (hn : R r ≠ 0) (hs : Real.sin θ ≠ 0) (i j : Index) :
    ∑ k, inverseMetric A R i k r θ * metric A R k j r θ = if i = j then 1 else 0 := by
  classical
  have hd : diagonal A R i r θ ≠ 0 := by
    fin_cases i <;> simp [diagonal, ha, hn, hs]
  by_cases hij : i = j
  · subst j
    simp [inverseMetric, ite_mul, metric, hd]
  · simp [inverseMetric, ite_mul, metric, hij]

def christoffel (A R : ℝ → ℝ) (a b c : Index) (r θ : ℝ) : ℝ :=
  (∑ j : Index, inverseMetric A R a j r θ *
    (coordD b (metric A R j c) r θ + coordD c (metric A R j b) r θ -
     coordD j (metric A R b c) r θ)) / 2

def riemann (A R : ℝ → ℝ) (a b c d : Index) (r θ : ℝ) : ℝ :=
  let Γ := christoffel A R
  coordD c (Γ a d b) r θ - coordD d (Γ a c b) r θ +
  ∑ j : Index, (Γ a c j r θ * Γ j d b r θ - Γ a d j r θ * Γ j c b r θ)

private theorem sum_four (f : Index → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem christoffel_diagonal (A R : ℝ → ℝ) (a b c : Index) (r θ : ℝ) :
    christoffel A R a b c r θ =
    (diagonal A R a r θ)⁻¹ *
    (coordD b (metric A R a c) r θ + coordD c (metric A R a b) r θ -
     coordD a (metric A R b c) r θ) / 2 := by
  classical
  simp [christoffel, inverseMetric, ite_mul]

/-- The factor left by the angular Christoffel sum, before differentiating R². -/
private def angularFactor (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  (R r ^ 2)⁻¹ * deriv (fun u => R u ^ 2) r / 2

private theorem angularFactor_eq {R : ℝ → ℝ} {r : ℝ}
    (hR : DifferentiableAt ℝ R r) (hn : R r ≠ 0) :
    angularFactor R r = deriv R r / R r := by
  unfold angularFactor
  rw [deriv_fun_pow hR 2]
  field_simp
  ring

/- Sparsity follows from the metric derivative formula, including terms with φ. -/
private theorem gamma_theta_theta (A R : ℝ → ℝ) (j : Index) (r θ : ℝ) :
    christoffel A R 2 2 j r θ = if j = 1 then angularFactor R r else 0 := by
  fin_cases j <;> norm_num [christoffel_diagonal, coordD, metric, diagonal, angularFactor]

private theorem gamma_theta_t (A R : ℝ → ℝ) (j : Index) (r θ : ℝ) :
    christoffel A R 2 0 j r θ = 0 := by
  fin_cases j <;> norm_num [christoffel_diagonal, coordD, metric, diagonal]

private theorem gamma_theta_r (A R : ℝ → ℝ) (j : Index) (r θ : ℝ) :
    christoffel A R 2 1 j r θ = if j = 2 then angularFactor R r else 0 := by
  fin_cases j <;> norm_num [christoffel_diagonal, coordD, metric, diagonal, angularFactor]

theorem gamma_theta_theta_r {A R : ℝ → ℝ} {r : ℝ} (θ : ℝ)
    (hR : DifferentiableAt ℝ R r) (hn : R r ≠ 0) :
    christoffel A R 2 2 1 r θ = deriv R r / R r := by
  simp [gamma_theta_theta, angularFactor_eq hR hn]

theorem gamma_r_tt {A R : ℝ → ℝ} {r : ℝ} (θ : ℝ) :
    christoffel A R 1 0 0 r θ = A r * deriv A r / 2 := by
  norm_num [christoffel_diagonal, coordD, metric, diagonal]

theorem gamma_r_rr {A R : ℝ → ℝ} {r : ℝ} (θ : ℝ)
    (hA : DifferentiableAt ℝ A r) (hn : A r ≠ 0) :
    christoffel A R 1 1 1 r θ = -deriv A r / (2 * A r) := by
  norm_num [christoffel_diagonal, coordD, metric, diagonal, deriv_fun_inv'' hA hn]
  field_simp

private theorem gamma_r_mixed (A R : ℝ → ℝ) (r θ : ℝ) :
    christoffel A R 1 0 1 r θ = 0 ∧ christoffel A R 1 1 0 r θ = 0 := by
  constructor <;> norm_num [christoffel_diagonal, coordD, metric, diagonal]

/-- The four Riemann entries surviving the angular and radial vector supports. -/
private theorem screen_components_raw (A R : ℝ → ℝ) (r θ : ℝ) :
    riemann A R 2 0 2 0 r θ = angularFactor R r * christoffel A R 1 0 0 r θ ∧
    riemann A R 2 0 2 1 r θ = 0 ∧ riemann A R 2 1 2 0 r θ = 0 ∧
    riemann A R 2 1 2 1 r θ =
      -deriv (angularFactor R) r + angularFactor R r * christoffel A R 1 1 1 r θ -
        angularFactor R r ^ 2 := by
  obtain ⟨htr, hrt⟩ := gamma_r_mixed A R r θ
  constructor
  · norm_num [riemann, coordD, sum_four, gamma_theta_t, gamma_theta_r, gamma_theta_theta]
  constructor
  · norm_num [riemann, coordD, sum_four, gamma_theta_t, gamma_theta_r, gamma_theta_theta, hrt]
  constructor
  · norm_num [riemann, coordD, sum_four, gamma_theta_t, gamma_theta_r, gamma_theta_theta, htr]
  · norm_num [riemann, coordD, sum_four, gamma_theta_t, gamma_theta_r, gamma_theta_theta]
    ring

/-- The angular tidal block in terms of q = (dR/dr)/R. -/
theorem screen_components {A R : ℝ → ℝ} {r : ℝ} (θ : ℝ) (hn : R r ≠ 0)
    (hR : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ R u) :
    let q := fun u => deriv R u / R u
    riemann A R 2 0 2 0 r θ = q r * christoffel A R 1 0 0 r θ ∧
    riemann A R 2 0 2 1 r θ = 0 ∧ riemann A R 2 1 2 0 r θ = 0 ∧
    riemann A R 2 1 2 1 r θ =
      -deriv q r + q r * christoffel A R 1 1 1 r θ - q r ^ 2 := by
  have hq : angularFactor R =ᶠ[𝓝 r] fun u => deriv R u / R u := by
    filter_upwards [hR, hR.self_of_nhds.continuousAt.eventually_ne hn] with u hu hnu
    exact angularFactor_eq hu hnu
  simpa only [hq.deriv_eq, hq.self_of_nhds] using screen_components_raw A R r θ

def ingoing (A : ℝ → ℝ) (E r : ℝ) (i : Index) : ℝ :=
  if i = 0 then E / A r else if i = 1 then -E else 0

def screen (R : ℝ → ℝ) (r : ℝ) (i : Index) : ℝ :=
  if i = 2 then (R r)⁻¹ else 0

def metricPair (A R : ℝ → ℝ) (r θ : ℝ) (v w : Vector) : ℝ :=
  ∑ i, diagonal A R i r θ * v i * w i

theorem frame_products {A R : ℝ → ℝ} {r : ℝ} (θ E : ℝ) (ha : A r ≠ 0) (hn : R r ≠ 0) :
    metricPair A R r θ (ingoing A E r) (ingoing A E r) = 0 ∧
    metricPair A R r θ (screen R r) (ingoing A E r) = 0 ∧
    metricPair A R r θ (screen R r) (screen R r) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [metricPair, sum_four, ingoing, screen, diagonal] <;> field_simp
  ring

/-- Coordinate formula for ∇ₖv for fields whose components depend only on r. -/
def alongRadial (A R : ℝ → ℝ) (v : ℝ → Vector) (r θ : ℝ) (k : Vector) (a : Index) : ℝ :=
  k 1 * deriv (fun u => v u a) r +
  ∑ b, k b * ∑ c, christoffel A R a b c r θ * v r c

theorem screen_parallel {A R : ℝ → ℝ} {r : ℝ} (θ E : ℝ)
    (hR : DifferentiableAt ℝ R r) (hn : R r ≠ 0) (a : Index) :
    alongRadial A R (screen R) r θ (ingoing A E r) a = 0 := by
  fin_cases a <;>
    norm_num [alongRadial, screen, ingoing, sum_four, christoffel_diagonal, coordD,
      metric, diagonal, deriv_fun_inv'' hR hn, deriv_fun_pow hR 2]
  field_simp
  ring

/-- Four-slot contraction. The diagonal metric lowers the first Riemann index. -/
def curvature (A R : ℝ → ℝ) (r θ : ℝ) (v w x y : Vector) : ℝ :=
  ∑ a, (diagonal A R a r θ * v a) *
    ∑ b, w b * ∑ c, x c * ∑ d, y d * riemann A R a b c d r θ

def tidal (A R : ℝ → ℝ) (E r θ : ℝ) : ℝ :=
  curvature A R r θ (screen R r) (ingoing A E r) (screen R r) (ingoing A E r)

/-- Cancellation of the lapse derivative on a radial null tangent. Primes here
are coordinate-radius derivatives. Only the indicated local regularity is used. -/
theorem tidal_eq {A R : ℝ → ℝ} {r : ℝ} (θ E : ℝ)
    (hA : DifferentiableAt ℝ A r) (ha : A r ≠ 0) (hn : R r ≠ 0)
    (hR : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ R u) (hRR : DifferentiableAt ℝ (deriv R) r) :
    tidal A R E r θ = -(E ^ 2) * deriv (deriv R) r / R r := by
  have hr := hR.self_of_nhds
  obtain ⟨htt, htr, hrt, hrr⟩ := screen_components (A := A) θ hn hR
  simp [tidal, curvature, sum_four, ingoing, screen, diagonal, htt, htr, hrt, hrr]
  rw [gamma_r_tt θ, gamma_r_rr θ hA ha,
    (hRR.hasDerivAt.fun_div hr.hasDerivAt hn).deriv]
  field_simp
  ring

private theorem areal_smooth {x : ℝ} (M : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (arealRadius M) x := by
  unfold arealRadius
  fun_prop (disch := assumption)

private theorem lapse_differentiable {r : ℝ} (M : ℝ) (hr : r ≠ 0) :
    DifferentiableAt ℝ (radialA M) r := by
  simp_rw [show radialA M = fun u => Real.exp (-2 * M / u) from funext (radialA_eq_exp M)]
  fun_prop (disch := assumption)

/-- Evaluate the actual Riemann contraction with the metric functions from
RadialBoundary. Specializing its acceleration theorem to the identity radius
with slope +1 extracts (d²R/dr²)/R without duplicating that differentiation. -/
theorem exponential_tidal {r : ℝ} (M E θ : ℝ) (hr : 0 < r) :
    tidal (radialA M) (arealRadius M) E r θ = -(M ^ 2 * E ^ 2 / r ^ 4) := by
  have smooth := areal_smooth M hr.ne'
  have hn : arealRadius M r ≠ 0 := mul_ne_zero hr.ne' (Real.exp_ne_zero _)
  have he : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ (arealRadius M) u :=
    (eventually_ne_nhds hr.ne').mono fun u hu => (areal_smooth M hu).differentiableAt (by decide)
  rw [tidal_eq θ E (lapse_differentiable M hr.ne') (radialA_pos _ _).ne' hn he
    ((smooth.derivWithin (m := 1) (by decide)).differentiableAt_one)]
  have hid : ∀ᶠ u in 𝓝 r, HasDerivAt id (-(-1 : ℝ)) u :=
    Eventually.of_forall fun u => by simpa using (hasDerivAt_id u : HasDerivAt id (1 : ℝ) u)
  have h : deriv (deriv (arealRadius M)) r / arealRadius M r = M ^ 2 / r ^ 4 := by
    simpa [normalizedArealAcceleration] using
      (normalizedArealAcceleration_eq (M := M) (r := id) (E := -1) (s := r) hr hid)
  calc
    _ = -(E ^ 2) * (deriv (deriv (arealRadius M)) r / arealRadius M r) := by ring
    _ = _ := by rw [h]; ring

/-- At every point of an ingoing ray from RadialBoundary, its actual coordinate
velocity gives the same contraction. -/
theorem ingoing_ray_tidal {M E : ℝ} {t r : ℝ → ℝ} {s : ℝ} (θ : ℝ)
    (h : IngoingRadialNullAt M E t r s) :
    let k : Vector := fun i => if i = 0 then deriv t s else if i = 1 then deriv r s else 0
    let e := screen (arealRadius M) (r s)
    curvature (radialA M) (arealRadius M) (r s) θ e k e k = -(M ^ 2 * E ^ 2 / r s ^ 4) := by
  have ht : deriv t s = E / radialA M (r s) :=
    (eq_div_iff (radialA_pos _ _).ne').mpr (by rw [mul_comm]; exact h.2.2.2.2.2.1)
  dsimp only
  rw [ht, h.radial_velocity.deriv]
  exact exponential_tidal M E θ h.1

theorem tidal_tendsto_atBot {r₀ M E : ℝ} (θ : ℝ)
    (hr : 0 < r₀) (hM : M ≠ 0) (hE : 0 < E) :
    Tendsto (fun s => tidal (radialA M) (arealRadius M) E (radialLine r₀ E s) θ)
      (𝓝[<] (r₀ / E)) atBot := by
  apply (tendsto_neg_atTop_atBot.comp (radialLine_acceleration_tendsto_atTop hr hM hE)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp := (radialLine_pos_iff hE).mpr hs
  simp [Function.comp_apply, exponential_tidal M E θ hp,
    normalizedArealAcceleration_eq hp (Eventually.of_forall (radialLine_hasDerivAt r₀ E))]

#print axioms inverse_times_metric
#print axioms gamma_theta_theta_r
#print axioms gamma_r_tt
#print axioms gamma_r_rr
#print axioms frame_products
#print axioms screen_parallel
#print axioms screen_components
#print axioms tidal_eq
#print axioms exponential_tidal
#print axioms ingoing_ray_tidal
#print axioms tidal_tendsto_atBot

end
end TorusPhysics.QuantumGravity.TidalCurvature
