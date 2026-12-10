import TorusPhysics.QuantumGravity.TidalCurvature
import LekcjaModulo.SilnikFizyczny

/-!
# Core regularization of the r → 0⁺ tidal singularity (ℓ > 0)

In `RadialBoundary.lean` and `TidalCurvature.lean`, the static exterior exponential metric
`radialA M r = exp(-2M/r)`, `arealRadius M r = r exp(M/r)` exhibits a genuine tidal
curvature divergence `tidal → -∞` along ingoing radial null geodesics in finite affine
parameter `r₀ / E`.

This module regularizes the radial coordinate `r ↦ √(r² + ℓ²)` at positive core scale `ℓ > 0`
(linked in the 3D field sector to the Skyrme equilibrium size `skyrmeCoreScale E2 E4 = √(E4/E2)`):
1. `coreA M ℓ r` and `coreR M ℓ r` stay strictly positive and smooth on all `r ∈ ℝ`.
2. Ingoing radial null rays `radialLine r₀ E` become globally affine-complete on `(-∞, +∞)`,
   passing smoothly through the neck at `r = 0`.
3. Evaluating the EXACT 4-index Riemann contraction `TidalCurvature.tidal (coreA M ℓ) (coreR M ℓ)`
   yields the closed-form law across all `r ∈ ℝ`, finite center curvature `E²(M - ℓ)/ℓ³` at `r = 0`,
   and a uniform global bound `E²(M² + |M|ℓ + ℓ²)/ℓ⁴`.
4. Physical regression tests: for every fixed `r > 0`, as `ℓ → 0⁺` the regularized curvature
   converges back to the exact singular limit `-(M² E² / r⁴)`, while for `0 < ℓ ≤ 2M` the
   photon sphere critical impact parameter `2eM` is preserved identically.
-/
namespace TorusPhysics.QuantumGravity.CoreRegularization

open Filter Set
open TorusPhysics.QuantumGravity
open TorusPhysics.QuantumGravity.TidalCurvature
open scoped Topology

noncomputable section

/-- Characteristic 3D Skyrme equilibrium core radius `√(E₄/E₂)` from `SilnikFizyczny`. -/
def skyrmeCoreScale (E2 E4 : ℝ) : ℝ :=
  Real.sqrt (E4 / E2)

theorem skyrmeCoreScale_equilibrium {E2 E4 : ℝ} (hE2 : 0 < E2) (hE4 : 0 < E4) :
    0 < skyrmeCoreScale E2 E4 ∧
    (∀ lam : ℝ, 0 < lam →
      LekcjaModulo.SilnikFizyczny.E_skyrme E2 E4 (skyrmeCoreScale E2 E4) ≤
        LekcjaModulo.SilnikFizyczny.E_skyrme E2 E4 lam) ∧
    deriv (LekcjaModulo.SilnikFizyczny.E_skyrme E2 E4) (skyrmeCoreScale E2 E4) = 0 := by
  have hpos : 0 < skyrmeCoreScale E2 E4 := Real.sqrt_pos.mpr (div_pos hE4 hE2)
  have hstab := (LekcjaModulo.SilnikFizyczny.derrick_zakaz_3d_i_stabilizacja_skyrme E2 0 E4
    hE2 le_rfl hE4).2
  have heq : LekcjaModulo.SilnikFizyczny.E_skyrme E2 E4 (skyrmeCoreScale E2 E4) =
      2 * Real.sqrt (E2 * E4) := (hstab _ hpos).2.mpr rfl
  refine ⟨hpos, fun lam hlam => ?_, ?_⟩
  · rw [heq]
    exact (hstab lam hlam).1
  · have hlin : HasDerivAt (fun x : ℝ => x * E2) (1 * E2) (skyrmeCoreScale E2 E4) :=
      (hasDerivAt_id _).mul_const E2
    have hinv : HasDerivAt (fun x : ℝ => E4 / x) (-E4 / (skyrmeCoreScale E2 E4) ^ 2)
        (skyrmeCoreScale E2 E4) := by
      simpa using (hasDerivAt_const (skyrmeCoreScale E2 E4) E4).fun_div
        (hasDerivAt_id _) hpos.ne'
    have hsum : HasDerivAt (LekcjaModulo.SilnikFizyczny.E_skyrme E2 E4)
        (1 * E2 + -E4 / (skyrmeCoreScale E2 E4) ^ 2) (skyrmeCoreScale E2 E4) := by
      unfold LekcjaModulo.SilnikFizyczny.E_skyrme
      exact hlin.add hinv
    rw [hsum.deriv]
    have hsq : (skyrmeCoreScale E2 E4) ^ 2 = E4 / E2 :=
      Real.sq_sqrt (div_pos hE4 hE2).le
    rw [hsq]
    field_simp [hE2.ne']
    ring

/-- Regularized radial distance `s_ℓ(r) = √(r² + ℓ²)` defined on all of `ℝ`. -/
def coreRadius (ℓ r : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + ℓ ^ 2)

/-- Core-regularized lapse factor `A_ℓ(M, r) = exp(-2M / √(r² + ℓ²))`. -/
def coreA (M ℓ r : ℝ) : ℝ :=
  Real.exp (-2 * M / coreRadius ℓ r)

/-- Core-regularized areal radius `R_ℓ(M, r) = √(r² + ℓ²) exp(M / √(r² + ℓ²))`. -/
def coreR (M ℓ r : ℝ) : ℝ :=
  coreRadius ℓ r * Real.exp (M / coreRadius ℓ r)

/-- Effective photon impact parameter `b_ℓ(r) = R_ℓ(M, r) / √(A_ℓ(M, r))`. -/
def coreImpact (M ℓ r : ℝ) : ℝ :=
  coreR M ℓ r / Real.sqrt (coreA M ℓ r)

/-- Global affine time integral along an ingoing radial null line `radialLine r₀ E`. -/
def coreNullTime (M r₀ E ℓ s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, E / coreA M ℓ (radialLine r₀ E u)

theorem coreRadius_sq (ℓ r : ℝ) : (coreRadius ℓ r) ^ 2 = r ^ 2 + ℓ ^ 2 := by
  unfold coreRadius
  exact Real.sq_sqrt (by positivity)

theorem coreRadius_ge_core {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) : ℓ ≤ coreRadius ℓ r := by
  have hle : ℓ ^ 2 ≤ r ^ 2 + ℓ ^ 2 := le_add_of_nonneg_left (sq_nonneg r)
  simpa [coreRadius, Real.sqrt_sq hℓ.le] using Real.sqrt_le_sqrt hle

theorem coreRadius_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) : 0 < coreRadius ℓ r :=
  lt_of_lt_of_le hℓ (coreRadius_ge_core hℓ r)

theorem coreA_pos (M ℓ r : ℝ) : 0 < coreA M ℓ r :=
  Real.exp_pos _

theorem coreR_pos {ℓ : ℝ} (M : ℝ) (hℓ : 0 < ℓ) (r : ℝ) : 0 < coreR M ℓ r :=
  mul_pos (coreRadius_pos hℓ r) (Real.exp_pos _)

theorem coreImpact_eq {ℓ : ℝ} (M : ℝ) (hℓ : 0 < ℓ) (r : ℝ) :
    coreImpact M ℓ r = coreRadius ℓ r * Real.exp (2 * M / coreRadius ℓ r) := by
  have hsq_exp : Real.exp (-2 * M / coreRadius ℓ r) = (Real.exp (-M / coreRadius ℓ r)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  unfold coreImpact coreR coreA
  rw [hsq_exp, Real.sqrt_sq (Real.exp_pos _).le, div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
    ← Real.exp_add]
  congr 2
  exact coreRadius_pos hℓ r |>.ne' |> fun _ => by ring

/-- Global radial null geodesic completeness: at every affine parameter `s ∈ ℝ`
(including `s = r₀ / E` where `r = 0` and beyond), both metric coefficients remain
strictly positive and smooth, and `(t, radialLine r₀ E)` obeys energy conservation
and the exact null condition `ds² = 0`. -/
theorem core_null_geodesic_complete {ℓ E : ℝ} (M r₀ : ℝ) (hℓ : 0 < ℓ) (hE : 0 < E) :
    coreNullTime M r₀ E ℓ 0 = 0 ∧
    radialLine r₀ E (r₀ / E) = 0 ∧
    (∀ s : ℝ,
      0 < coreA M ℓ (radialLine r₀ E s) ∧
      0 < deriv (coreNullTime M r₀ E ℓ) s ∧
      HasDerivAt (radialLine r₀ E) (-E) s ∧
      coreA M ℓ (radialLine r₀ E s) * deriv (coreNullTime M r₀ E ℓ) s = E ∧
      -(coreA M ℓ (radialLine r₀ E s)) * (deriv (coreNullTime M r₀ E ℓ) s) ^ 2 +
        (coreA M ℓ (radialLine r₀ E s))⁻¹ * (deriv (radialLine r₀ E) s) ^ 2 = 0) := by
  have hz : radialLine r₀ E (r₀ / E) = 0 := by
    unfold radialLine
    field_simp [hE.ne']
    ring
  let f : ℝ → ℝ := fun u => E / coreA M ℓ (radialLine r₀ E u)
  have hcont_radius : Continuous (fun u : ℝ => coreRadius ℓ (radialLine r₀ E u)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2 |>.add continuous_const).sqrt
  have hne_radius : ∀ u : ℝ, coreRadius ℓ (radialLine r₀ E u) ≠ 0 :=
    fun u => (coreRadius_pos hℓ (radialLine r₀ E u)).ne'
  have hcont_A : Continuous (fun u : ℝ => coreA M ℓ (radialLine r₀ E u)) := by
    unfold coreA
    exact Real.continuous_exp.comp (continuous_const.div hcont_radius hne_radius)
  have hne_A : ∀ u : ℝ, coreA M ℓ (radialLine r₀ E u) ≠ 0 :=
    fun u => (coreA_pos M ℓ (radialLine r₀ E u)).ne'
  have hcont_f : Continuous f := continuous_const.div hcont_A hne_A
  refine ⟨by simp [coreNullTime], hz, fun s => ?_⟩
  have ht : HasDerivAt (coreNullTime M r₀ E ℓ) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right
      hcont_f.continuousOn.intervalIntegrable
      hcont_f.measurable.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter
      hcont_f.continuousAt
  have hv := radialLine_hasDerivAt r₀ E s
  have hApos := coreA_pos M ℓ (radialLine r₀ E s)
  refine ⟨hApos, ?_, hv, ?_, ?_⟩
  · rw [ht.deriv]
    exact div_pos hE hApos
  · rw [ht.deriv]
    dsimp only [f]
    field_simp [hApos.ne']
  · rw [ht.deriv, hv.deriv]
    dsimp only [f]
    field_simp [hApos.ne']
    ring

private theorem coreRadius_hasDerivAt {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    HasDerivAt (coreRadius ℓ) (r / coreRadius ℓ r) r := by
  have hinner : HasDerivAt (fun u : ℝ => u ^ 2 + ℓ ^ 2) (2 * r) r :=
    ((hasDerivAt_pow 2 r).add_const (ℓ ^ 2)).congr_deriv (by ring)
  have hne : r ^ 2 + ℓ ^ 2 ≠ 0 := by positivity
  have hs : HasDerivAt (coreRadius ℓ) (2 * r / (2 * coreRadius ℓ r)) r := hinner.sqrt hne
  exact hs.congr_deriv (by have hr_ne := (coreRadius_pos hℓ r).ne'; ring)

private theorem coreA_hasDerivAt {ℓ : ℝ} (M : ℝ) (hℓ : 0 < ℓ) (r : ℝ) :
    HasDerivAt (coreA M ℓ)
      (2 * M * r / ((r ^ 2 + ℓ ^ 2) * coreRadius ℓ r) * coreA M ℓ r) r := by
  have hs := coreRadius_hasDerivAt hℓ r
  have hne : coreRadius ℓ r ≠ 0 := (coreRadius_pos hℓ r).ne'
  have hpow := (hasDerivAt_const r (-2 * M)).fun_div hs hne
  have hexp : HasDerivAt (coreA M ℓ) _ r := hpow.exp
  refine hexp.congr_deriv ?_
  unfold coreA
  have hsq : (coreRadius ℓ r) ^ 2 = r ^ 2 + ℓ ^ 2 := coreRadius_sq ℓ r
  field_simp [hne, Real.exp_ne_zero _]
  rw [← hsq]
  ring

private theorem coreR_hasDerivAt {ℓ : ℝ} (M : ℝ) (hℓ : 0 < ℓ) (r : ℝ) :
    HasDerivAt (coreR M ℓ)
      (r * (coreRadius ℓ r - M) / (r ^ 2 + ℓ ^ 2) * Real.exp (M / coreRadius ℓ r)) r := by
  have hs := coreRadius_hasDerivAt hℓ r
  have hne : coreRadius ℓ r ≠ 0 := (coreRadius_pos hℓ r).ne'
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (M / coreRadius ℓ u))
      (Real.exp (M / coreRadius ℓ r) * ((0 * coreRadius ℓ r - M * (r / coreRadius ℓ r)) /
        (coreRadius ℓ r) ^ 2)) r :=
    ((hasDerivAt_const r M).fun_div hs hne).exp
  have hprod : HasDerivAt (coreR M ℓ) _ r := hs.mul hexp
  refine hprod.congr_deriv ?_
  have hsq : (coreRadius ℓ r) ^ 2 = r ^ 2 + ℓ ^ 2 := coreRadius_sq ℓ r
  field_simp [hne]
  rw [← hsq]
  ring

private theorem coreR_second_hasDerivAt {ℓ : ℝ} (M : ℝ) (hℓ : 0 < ℓ) (r : ℝ) :
    HasDerivAt (deriv (coreR M ℓ))
      ((M ^ 2 * r ^ 2 + ℓ ^ 2 * (r ^ 2 + ℓ ^ 2) - M * ℓ ^ 2 * coreRadius ℓ r) /
        (r ^ 2 + ℓ ^ 2) ^ 3 * coreR M ℓ r) r := by
  have hderiv_eq : deriv (coreR M ℓ) =
      fun u => u * (coreRadius ℓ u - M) / (u ^ 2 + ℓ ^ 2) * Real.exp (M / coreRadius ℓ u) :=
    funext fun u => (coreR_hasDerivAt M hℓ u).deriv
  rw [hderiv_eq]
  have hs := coreRadius_hasDerivAt hℓ r
  have hne : coreRadius ℓ r ≠ 0 := (coreRadius_pos hℓ r).ne'
  have hu2 : r ^ 2 + ℓ ^ 2 ≠ 0 := by positivity
  have hnum1 : HasDerivAt (fun u : ℝ => u * (coreRadius ℓ u - M))
      (1 * (coreRadius ℓ r - M) + r * (r / coreRadius ℓ r - 0)) r :=
    (hasDerivAt_id r).mul (hs.sub (hasDerivAt_const r M))
  have hden1 : HasDerivAt (fun u : ℝ => u ^ 2 + ℓ ^ 2) (2 * r) r :=
    ((hasDerivAt_pow 2 r).add_const (ℓ ^ 2)).congr_deriv (by ring)
  have hq : HasDerivAt (fun u : ℝ => u * (coreRadius ℓ u - M) / (u ^ 2 + ℓ ^ 2)) _ r :=
    hnum1.fun_div hden1 hu2
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (M / coreRadius ℓ u))
      (Real.exp (M / coreRadius ℓ r) * ((0 * coreRadius ℓ r - M * (r / coreRadius ℓ r)) /
        (coreRadius ℓ r) ^ 2)) r :=
    ((hasDerivAt_const r M).fun_div hs hne).exp
  have htot := hq.mul hexp
  refine htot.congr_deriv ?_
  unfold coreR
  have hsq : (coreRadius ℓ r) ^ 2 = r ^ 2 + ℓ ^ 2 := coreRadius_sq ℓ r
  have hexp_ne : Real.exp (M / coreRadius ℓ r) ≠ 0 := Real.exp_ne_zero _
  field_simp [hne, hu2, hexp_ne]
  have hℓ2 : ℓ ^ 2 = (coreRadius ℓ r) ^ 2 - r ^ 2 := by linarith [hsq]
  rw [← hsq, hℓ2]
  ring

/-- Exact evaluation of the 4-index Riemann tidal contraction `TidalCurvature.tidal` on the
core-regularized exponential Torus metric across the entire real line `r ∈ ℝ`. -/
theorem core_exponential_tidal {ℓ : ℝ} (M E θ r : ℝ) (hℓ : 0 < ℓ) :
    TidalCurvature.tidal (coreA M ℓ) (coreR M ℓ) E r θ =
      -(E ^ 2) * (M ^ 2 * r ^ 2 + ℓ ^ 2 * (r ^ 2 + ℓ ^ 2) - M * ℓ ^ 2 * coreRadius ℓ r) /
        (r ^ 2 + ℓ ^ 2) ^ 3 := by
  have hA := (coreA_hasDerivAt M hℓ r).differentiableAt
  have hA_ne : coreA M ℓ r ≠ 0 := (coreA_pos M ℓ r).ne'
  have hR_ne : coreR M ℓ r ≠ 0 := (coreR_pos M hℓ r).ne'
  have hR_ev : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ (coreR M ℓ) u :=
    Eventually.of_forall fun u => (coreR_hasDerivAt M hℓ u).differentiableAt
  have hRR : DifferentiableAt ℝ (deriv (coreR M ℓ)) r :=
    (coreR_second_hasDerivAt M hℓ r).differentiableAt
  rw [TidalCurvature.tidal_eq θ E hA hA_ne hR_ne hR_ev hRR,
    (coreR_second_hasDerivAt M hℓ r).deriv]
  field_simp [hR_ne]

/-- Finite center tidal curvature at the regularized neck `r = 0`. -/
theorem core_tidal_at_zero {ℓ : ℝ} (M E θ : ℝ) (hℓ : 0 < ℓ) :
    TidalCurvature.tidal (coreA M ℓ) (coreR M ℓ) E 0 θ = E ^ 2 * (M - ℓ) / ℓ ^ 3 := by
  rw [core_exponential_tidal M E θ 0 hℓ]
  have hs0 : coreRadius ℓ 0 = ℓ := by
    unfold coreRadius
    simpa [zero_pow, zero_add] using Real.sqrt_sq hℓ.le
  rw [hs0]
  field_simp [hℓ.ne']
  ring

/-- Uniform global tidal curvature bound on all of `ℝ` (`-∞ < r < +∞`), removing the
`r → 0⁺` `-∞` singularity proved in `TidalCurvature.tidal_tendsto_atBot`. -/
theorem core_tidal_globally_bounded {ℓ : ℝ} (M E θ r : ℝ) (hℓ : 0 < ℓ) :
    |TidalCurvature.tidal (coreA M ℓ) (coreR M ℓ) E r θ| ≤
      E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) / ℓ ^ 4 := by
  rw [core_exponential_tidal M E θ r hℓ]
  let u := r ^ 2 + ℓ ^ 2
  have hu_ge : ℓ ^ 2 ≤ u := by
    dsimp only [u]
    linarith [sq_nonneg r]
  have hu_pos : 0 < u := lt_of_lt_of_le (pow_pos hℓ 2) hu_ge
  have hs_pos : 0 < coreRadius ℓ r := coreRadius_pos hℓ r
  have hs_ge : ℓ ≤ coreRadius ℓ r := coreRadius_ge_core hℓ r
  have hs_sq : (coreRadius ℓ r) ^ 2 = u := coreRadius_sq ℓ r
  have hs_le : ℓ * coreRadius ℓ r ≤ u := by
    calc
      ℓ * coreRadius ℓ r ≤ coreRadius ℓ r * coreRadius ℓ r := by gcongr
      _ = (coreRadius ℓ r) ^ 2 := by ring
      _ = u := hs_sq
  have hr2_le : r ^ 2 ≤ u := by
    dsimp only [u]
    linarith [sq_nonneg ℓ]
  have hpoly_bound :
      |M ^ 2 * r ^ 2 + ℓ ^ 2 * u - M * ℓ ^ 2 * coreRadius ℓ r| ≤
        (M ^ 2 + |M| * ℓ + ℓ ^ 2) * u := by
    have htri : |M ^ 2 * r ^ 2 + ℓ ^ 2 * u - M * ℓ ^ 2 * coreRadius ℓ r| ≤
        |M ^ 2 * r ^ 2| + |ℓ ^ 2 * u| + |M * ℓ ^ 2 * coreRadius ℓ r| := by
      calc
        |M ^ 2 * r ^ 2 + ℓ ^ 2 * u - M * ℓ ^ 2 * coreRadius ℓ r|
          ≤ |M ^ 2 * r ^ 2 + ℓ ^ 2 * u| + |M * ℓ ^ 2 * coreRadius ℓ r| := abs_sub _ _
        _ ≤ (|M ^ 2 * r ^ 2| + |ℓ ^ 2 * u|) + |M * ℓ ^ 2 * coreRadius ℓ r| := by
          gcongr; exact abs_add_le _ _
    have ht1 : |M ^ 2 * r ^ 2| ≤ M ^ 2 * u := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr2_le (sq_nonneg M)
    have ht2 : |ℓ ^ 2 * u| = ℓ ^ 2 * u := abs_of_nonneg (by positivity)
    have ht3 : |M * ℓ ^ 2 * coreRadius ℓ r| ≤ |M| * ℓ * u := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ℓ), abs_of_nonneg hs_pos.le]
      calc
        |M| * ℓ ^ 2 * coreRadius ℓ r = |M| * ℓ * (ℓ * coreRadius ℓ r) := by ring
        _ ≤ |M| * ℓ * u := mul_le_mul_of_nonneg_left hs_le (by positivity)
    linarith [htri, ht1, ht2, ht3]
  have hnum_bound :
      |-(E ^ 2) * (M ^ 2 * r ^ 2 + ℓ ^ 2 * u - M * ℓ ^ 2 * coreRadius ℓ r)| ≤
        E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) * u := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg E)]
    calc
      E ^ 2 * |M ^ 2 * r ^ 2 + ℓ ^ 2 * u - M * ℓ ^ 2 * coreRadius ℓ r|
        ≤ E ^ 2 * ((M ^ 2 + |M| * ℓ + ℓ ^ 2) * u) :=
          mul_le_mul_of_nonneg_left hpoly_bound (sq_nonneg E)
      _ = E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) * u := by ring
  rw [abs_div, abs_of_pos (pow_pos hu_pos 3)]
  have h1 : |-(E ^ 2) * (M ^ 2 * r ^ 2 + ℓ ^ 2 * u - M * ℓ ^ 2 * coreRadius ℓ r)| / u ^ 3 ≤
      (E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) * u) / u ^ 3 :=
    div_le_div_of_nonneg_right hnum_bound (pow_pos hu_pos 3).le
  have h2 : (E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) * u) / u ^ 3 =
      E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) / u ^ 2 := by
    field_simp [hu_pos.ne']
  have hu2_ge : ℓ ^ 4 ≤ u ^ 2 := by
    calc
      ℓ ^ 4 = (ℓ ^ 2) ^ 2 := by ring
      _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
  have h3 : E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) / u ^ 2 ≤
      E ^ 2 * (M ^ 2 + |M| * ℓ + ℓ ^ 2) / ℓ ^ 4 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hℓ 4) hu2_ge
  linarith [h1, h2, h3]

/-- Physical regression test: for every fixed exterior radius `r > 0`, taking the core size
`ℓ → 0⁺` recovers the exact unregularized Riemann tidal curvature `-(M² E² / r⁴)` from
`TidalCurvature.exponential_tidal`. -/
theorem core_tidal_tendsto_singular {r : ℝ} (M E θ : ℝ) (hr : 0 < r) :
    Tendsto (fun ℓ => TidalCurvature.tidal (coreA M ℓ) (coreR M ℓ) E r θ)
      (𝓝[>] 0) (𝓝 (TidalCurvature.tidal (radialA M) (arealRadius M) E r θ)) := by
  rw [TidalCurvature.exponential_tidal M E θ hr]
  let g : ℝ → ℝ := fun ℓ =>
    -(E ^ 2) * (M ^ 2 * r ^ 2 + ℓ ^ 2 * (r ^ 2 + ℓ ^ 2) - M * ℓ ^ 2 * coreRadius ℓ r) /
      (r ^ 2 + ℓ ^ 2) ^ 3
  have hcont : ContinuousAt g 0 := by
    have hrad : ContinuousAt (fun ℓ : ℝ => coreRadius ℓ r) 0 := by
      unfold coreRadius
      exact ((continuous_const.add (continuous_id.pow 2)).sqrt).continuousAt
    have hden : (r ^ 2 + (0 : ℝ) ^ 2) ^ 3 ≠ 0 := by
      positivity
    dsimp only [g]
    fun_prop (disch := exact hden)
  have hval : g 0 = -(M ^ 2 * E ^ 2 / r ^ 4) := by
    dsimp only [g]
    have hrne : r ≠ 0 := hr.ne'
    field_simp [hrne]
    ring
  have htend : Tendsto g (𝓝[>] 0) (𝓝 (-(M ^ 2 * E ^ 2 / r ^ 4))) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply htend.congr'
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  exact (core_exponential_tidal M E θ r hℓ).symm

/-- Whenever `0 < ℓ ≤ 2M`, the regularized photon sphere sits at `r_ph = √(4M² - ℓ²)`
where `coreRadius = 2M`, preserving the exact critical impact parameter `b_crit = 2eM`
across all `r ∈ ℝ`. -/
theorem core_critical_impact_eq_2eM {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ 2 * M) :
    (∀ r : ℝ, 2 * Real.exp 1 * M ≤ coreImpact M ℓ r) ∧
    coreImpact M ℓ (Real.sqrt (4 * M ^ 2 - ℓ ^ 2)) = 2 * Real.exp 1 * M := by
  refine ⟨fun r => ?_, ?_⟩
  · rw [coreImpact_eq M hℓ r]
    let s := coreRadius ℓ r
    have hs_pos : 0 < s := coreRadius_pos hℓ r
    have hexp : 2 * M / s ≤ Real.exp (2 * M / s - 1) := by
      linarith [Real.add_one_le_exp (2 * M / s - 1)]
    have hsplit : Real.exp (2 * M / s) = Real.exp 1 * Real.exp (2 * M / s - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      2 * Real.exp 1 * M = Real.exp 1 * (s * (2 * M / s)) := by
        field_simp [hs_pos.ne']
      _ ≤ Real.exp 1 * (s * Real.exp (2 * M / s - 1)) := by
        have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hs_pos.le) he1
      _ = s * (Real.exp 1 * Real.exp (2 * M / s - 1)) := by ring
      _ = s * Real.exp (2 * M / s) := by rw [← hsplit]
  · have hnn : 0 ≤ 4 * M ^ 2 - ℓ ^ 2 := by nlinarith
    have hs_ph : coreRadius ℓ (Real.sqrt (4 * M ^ 2 - ℓ ^ 2)) = 2 * M := by
      unfold coreRadius
      rw [Real.sq_sqrt hnn, show 4 * M ^ 2 - ℓ ^ 2 + ℓ ^ 2 = (2 * M) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [coreImpact_eq M hℓ _, hs_ph, show 2 * M / (2 * M) = 1 by field_simp [hM.ne']]
    ring

#print axioms skyrmeCoreScale_equilibrium
#print axioms core_null_geodesic_complete
#print axioms core_exponential_tidal
#print axioms core_tidal_at_zero
#print axioms core_tidal_globally_bounded
#print axioms core_tidal_tendsto_singular
#print axioms core_critical_impact_eq_2eM

end
end TorusPhysics.QuantumGravity.CoreRegularization
