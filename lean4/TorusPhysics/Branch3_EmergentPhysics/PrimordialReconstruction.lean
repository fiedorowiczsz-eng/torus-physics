import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TorusPhysics.Branch3_EmergentPhysics.PrimordialOscillatorSelfSimulation

/-!
Independent checks on the hypotheses of Paper 0, E138, E140 and E141.
TorusPhysics 88cea458, Lean 4.37.0-rc1. All statements use the project's maps.
-/
set_option autoImplicit false
namespace TorusPhysics.PCU.SeedAudit
open TorusPhysics.Spec TorusPhysics.PrimordialOscillatorSelfSimulation
open TorusPhysics.FourSpaceDiversityAndReferenceClock

noncomputable def N (u : ℂ × ℂ) : ℝ := ‖u.1‖^2 + ‖u.2‖^2
noncomputable def interval (u v : ℂ × ℂ) : ℝ :=
  minkowskiIntervalSq (coupledFourVec u v)

/-- The weaker scalar formulation in Paper 0 at 88cea458 admits L = i Id. Its determinant is -1. -/
theorem paper_counterexample :
    let L := linearStep Complex.I 0 0 Complex.I
    (∀ u, N (L u) = N u) ∧
    (∀ u v, interval (L u) (L v) = interval u v) ∧
    (∀ u v, canonicalWedge (L u) (L v) = -canonicalWedge u v) ∧
    ¬ ((0 : ℂ) = -star (0 : ℂ) ∧ Complex.I = star Complex.I ∧
        ‖Complex.I‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1) := by
  let L := linearStep Complex.I 0 0 Complex.I
  have hw (u v : ℂ × ℂ) : canonicalWedge (L u) (L v) = -canonicalWedge u v := by
    calc
      _ = Complex.I ^ 2 * canonicalWedge u v := by
        simp only [L, canonicalWedge, linearStep]
        ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  refine ⟨?_, ?_, hw, ?_⟩
  · intro u
    simp [N, linearStep]
  · intro u v
    unfold interval
    rw [(lightcone_and_interior_proper_time_from_wedge _ _).2.1,
        (lightcone_and_interior_proper_time_from_wedge u v).2.1, hw, norm_neg]
  · rintro ⟨_, h, _⟩
    have := congrArg Complex.im h
    norm_num [Complex.star_def] at this

/-- With exact wedge, exchange symmetry selects the quadrature family.
The swap is a fixed choice of basis. The angle remains free. -/
theorem exchange_selects_quadrature (a b c d : ℂ) :
    ((∀ u, N (linearStep a b c d u) = N u) ∧
     (∀ u v, canonicalWedge (linearStep a b c d u) (linearStep a b c d v)
               = canonicalWedge u v) ∧
     (∀ u, linearStep a b c d u.swap = (linearStep a b c d u).swap)) ↔
    ∃ r s : ℝ, a = (r : ℂ) ∧ d = (r : ℂ) ∧ b = Complex.I * (s : ℂ) ∧
      c = Complex.I * (s : ℂ) ∧ r^2 + s^2 = 1 := by
  constructor
  · rintro ⟨hn, hw, hs⟩
    obtain ⟨hc, hd, he⟩ := (primordial_su2_code_reconstruction_iff a b c d).mp ⟨hn,hw⟩
    have h := hs (1,0)
    simp [linearStep] at h
    obtain ⟨hcb, hda⟩ := h
    have ha : a = (a.re : ℂ) := by
      have hh := congrArg Complex.im (hda.symm.trans hd)
      simp at hh
      apply Complex.ext <;> simp
      linarith
    have hb : b = Complex.I * (b.im : ℂ) := by
      have hh := congrArg Complex.re (hcb.symm.trans hc)
      simp at hh
      apply Complex.ext <;> simp
      linarith
    refine ⟨a.re,b.im,ha,hda.trans ha,hb,hcb.trans hb,?_⟩
    rw [ha,hb] at he
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using he
  · rintro ⟨r,s,rfl,rfl,rfl,rfl,h⟩
    have hp := (primordial_su2_code_reconstruction_iff (r : ℂ) (Complex.I * (s : ℂ))
                 (Complex.I * (s : ℂ)) (r : ℂ)).mpr (by
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, h])
    refine ⟨hp.1, hp.2, ?_⟩
    intro u
    simp [linearStep, add_comm]

/-- Pair a single state with its successor. This uses a comparison of two
instants. Keeping the earlier state available is a separate physical requirement. -/
theorem successor_wedge (ω : ℝ) (u : ℂ × ℂ) :
    canonicalWedge u (quadratureStep ω u) =
      Complex.I * (Real.sin ω : ℂ) * (u.1^2 - u.2^2) := by
  simp only [canonicalWedge,quadratureStep]
  ring

theorem successor_interval (ω : ℝ) (u : ℂ × ℂ) :
    interval u (quadratureStep ω u) =
      4 * (Real.sin ω)^2 * ‖u.1^2 - u.2^2‖^2 := by
  unfold interval
  rw [(lightcone_and_interior_proper_time_from_wedge _ _).2.1, successor_wedge]
  simp only [Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow, sq_abs, mul_assoc]

/-- Every step fixes the first Bloch coordinate, even with a varying angle. -/
theorem fixed_axis (ω : ℝ) (u : ℂ × ℂ) :
    (hopfBloch (quadratureStep ω u)).1 = (hopfBloch u).1 := by
  simp only [hopfBloch, quadratureStep, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination 2 * (u.1.re * u.2.re + u.1.im * u.2.im) * Real.sin_sq_add_cos_sq ω

theorem orbit_in_plane (angles : List ℝ) (u : ℂ × ℂ) :
    (hopfBloch (angles.foldl (fun z ω => quadratureStep ω z) u)).1 = (hopfBloch u).1 := by
  induction angles generalizing u with
  | nil => rfl
  | cons ω ws ih =>
    rw [List.foldl_cons, ih, fixed_axis]

/-- Any two states moved by the same quadrature step have constant
dark-port probability. In particular this covers a phase reference. -/
theorem common_clock_constant (ω : ℝ) (u v : ℂ × ℂ) :
    odplywDarkPortProb (quadratureStep ω u) (quadratureStep ω v) =
      odplywDarkPortProb u v := by
  have hd : quadratureStep ω (u.1-v.1, u.2-v.2) =
      ((quadratureStep ω u).1 - (quadratureStep ω v).1,
       (quadratureStep ω u).2 - (quadratureStep ω v).2) := by
    apply Prod.ext <;> simp only [quadratureStep] <;> ring
  have h := (primordial_quadrature_code_conservation_and_reversibility.2.1 ω
    (u.1-v.1,u.2-v.2) (0,0)).1
  rw [hd] at h
  exact congrArg (fun x : ℝ => x / 4) h

/-- A relative phase observable of the two eigenmodes of a single state. -/
noncomputable def clock (u : ℂ × ℂ) : ℂ :=
  (u.1 + u.2) * star (u.1 - u.2)

theorem clock_common_phase (u : ℂ × ℂ) (δ : ℝ) :
    clock (phaseRotate δ u) = clock u := by
  let c := Complex.exp ((δ : ℂ) * Complex.I)
  have hc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [c, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  change (c*u.1 + c*u.2) * star (c*u.1 - c*u.2) = _
  rw [← mul_add, ← mul_sub, star_mul]
  calc
    _ = c * star c * clock u := by unfold clock; ring
    _ = _ := by rw [hc,one_mul]

noncomputable def rot (ω : ℝ) : ℂ := (Real.cos ω : ℂ) + Complex.I * (Real.sin ω : ℂ)

theorem clock_advance (ω : ℝ) (u : ℂ × ℂ) :
    clock (quadratureStep ω u) = (rot ω)^2 * clock u := by
  simp only [clock, quadratureStep, rot, star_sub, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem clock_chord_interval (ω : ℝ) (u : ℂ × ℂ) :
    interval u (quadratureStep ω u) =
      ‖clock (quadratureStep ω u) - clock u‖^2 := by
  have hr : ‖rot ω‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [rot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.sin_sq_add_cos_sq ω]
  have hunit : (Real.cos ω : ℂ)^2 + (Real.sin ω : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ω
  have hd : (rot ω)^2 - 1 = 2 * Complex.I * (Real.sin ω : ℂ) * rot ω := by
    unfold rot
    linear_combination hunit - (Real.sin ω : ℂ)^2 * Complex.I_sq
  have hclock : ‖clock u‖ = ‖u.1^2-u.2^2‖ := by
    rw [clock, Complex.norm_mul, norm_star, sq_sub_sq, Complex.norm_mul]
  rw [successor_interval, clock_advance, ← sub_one_mul, hd, Complex.norm_mul, hclock,
    Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, mul_pow, hr, mul_pow, sq_abs, Complex.norm_two]
  ring

/-- All conclusions about quadratureStep also apply to the rational Cayley code. -/
theorem cayley_angle (a : ℝ) :
    cayleyQuadratureCode a = quadratureStep (2 * Real.arctan a) := by
  have hs : Real.sin (2 * Real.arctan a) = (2 * a) / (1 + a ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ← mul_div_assoc 2 a,
        div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity), mul_one]
  have hc : Real.cos (2 * Real.arctan a) = (1 - a ^ 2) / (1 + a ^ 2) := by
    rw [Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan, div_pow, div_pow, one_pow,
        Real.sq_sqrt (by positivity), ← sub_div]
  funext u
  apply Prod.ext <;> simp only [cayleyQuadratureCode, quadratureStep, hs, hc, Complex.ofReal_div] <;> ring

/-- Requiring exact wedge preservation on every input pair forces linearity
already. No continuity, differentiability, invertibility or linearity is assumed. -/
theorem wedge_forces_linear (F : ℂ × ℂ → ℂ × ℂ)
    (h : ∀ u v, canonicalWedge (F u) (F v) = canonicalWedge u v) :
    F = linearStep (F (1,0)).1 (F (1,0)).2 (F (0,1)).1 (F (0,1)).2 := by
  let p := F (1,0)
  let q := F (0,1)
  have he : p.1*q.2 - p.2*q.1 = 1 := by
    simpa [p,q,canonicalWedge] using h (1,0) (0,1)
  funext u
  have hx : (F u).1*q.2 - (F u).2*q.1 = u.1 := by
    simpa [q,canonicalWedge] using h u (0,1)
  have hy : p.1*(F u).2 - p.2*(F u).1 = u.2 := by
    simpa [p,canonicalWedge] using h (1,0) u
  apply Prod.ext
  · change (F u).1 = p.1*u.1 + q.1*u.2
    linear_combination p.1 * hx + q.1 * hy - (F u).1 * he
  · change (F u).2 = p.2*u.1 + q.2*u.2
    linear_combination p.2 * hx + q.2 * hy - (F u).2 * he

theorem reconstruction_without_linearity (F : ℂ × ℂ → ℂ × ℂ)
    (hn : ∀ u, N (F u) = N u)
    (hw : ∀ u v, canonicalWedge (F u) (F v) = canonicalWedge u v)
    (hs : ∀ u, F u.swap = (F u).swap) :
    ∃ r s : ℝ, r^2+s^2 = 1 ∧ F = linearStep (r : ℂ)
      (Complex.I * (s : ℂ)) (Complex.I * (s : ℂ)) (r : ℂ) := by
  have hl := wedge_forces_linear F hw
  have h := (exchange_selects_quadrature (F (1,0)).1 (F (1,0)).2
    (F (0,1)).1 (F (0,1)).2).mp (by rw [← hl]; exact ⟨hn, hw, hs⟩)
  obtain ⟨r,s,ha,hd,hb,hc,he⟩ := h
  refine ⟨r,s,he, hl.trans ?_⟩
  rw [ha,hb,hc,hd]

end TorusPhysics.PCU.SeedAudit
