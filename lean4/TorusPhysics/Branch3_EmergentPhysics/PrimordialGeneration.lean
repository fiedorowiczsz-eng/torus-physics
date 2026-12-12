import TorusPhysics.Branch3_EmergentPhysics.PrimordialReconstruction

/-!
PCU II. A fixed antiunitary alternative, signed returns and orbital rank.
This is a mathematical extension of the seed, not a physical identification.
-/
set_option autoImplicit false
namespace TorusPhysics.PCU.Generation
open TorusPhysics.Spec TorusPhysics.PrimordialOscillatorSelfSimulation
open TorusPhysics.FourSpaceDiversityAndReferenceClock TorusPhysics.PCU.SeedAudit

abbrev Spin := ℂ × ℂ
abbrev Point := ℝ × ℝ × ℝ
noncomputable def X (u : Spin) := (hopfBloch u).1

/-- Reflection of just the first Bloch coordinate. -/
def J (u : Spin) : Spin := (Complex.I * star u.1, -Complex.I * star u.2)
noncomputable def F (w : ℝ) (u : Spin) : Spin := quadratureStep w (J u)

theorem J_twice (u : Spin) : J (J u) = u := by
  apply Prod.ext <;> simp only [J, star_mul, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_conj]
  · linear_combination -u.1 * Complex.I_sq
  · linear_combination -u.2 * Complex.I_sq

theorem J_commutes (w : ℝ) (u : Spin) :
    J (quadratureStep w u) = quadratureStep w (J u) := by
  apply Prod.ext <;> simp only [J,quadratureStep,star_add,star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I] <;> ring

theorem F_inverse (w : ℝ) (u : Spin) : F (-w) (F w u) = u := by
  unfold F
  rw [J_commutes, J_twice]
  exact (primordial_quadrature_code_conservation_and_reversibility.2.1 w u u).2.2

theorem F_twice (w : ℝ) (u : Spin) :
    F w (F w u) = quadratureStep (w+w) u := by
  unfold F
  rw [J_commutes, J_twice]
  exact primordial_quadrature_code_conservation_and_reversibility.2.2 w w u

theorem F_swap (w : ℝ) (u : Spin) : F w u.swap = -(F w u).swap := by
  apply Prod.ext <;> simp [F, quadratureStep, J]

theorem F_norm (w : ℝ) (u : Spin) : N (F w u) = N u := by
  unfold N F
  rw [(primordial_quadrature_code_conservation_and_reversibility.2.1 w (J u) (J u)).1]
  simp [J]

theorem F_wedge (w : ℝ) (u v : Spin) :
    canonicalWedge (F w u) (F w v) = star (canonicalWedge u v) := by
  unfold F
  rw [(primordial_quadrature_code_conservation_and_reversibility.2.1 w (J u) (J v)).2.1]
  simp only [J,canonicalWedge,star_sub,star_mul]
  linear_combination (star u.2 * star v.1 - star u.1 * star v.2) * Complex.I_sq

theorem F_interval (w : ℝ) (u v : Spin) :
    interval (F w u) (F w v) = interval u v := by
  unfold interval
  rw [(lightcone_and_interior_proper_time_from_wedge _ _).2.1,
      (lightcone_and_interior_proper_time_from_wedge u v).2.1, F_wedge, norm_star]

theorem F_axis (w : ℝ) (u : Spin) : X (F w u) = -X u := by
  unfold X F
  rw [fixed_axis]
  simp only [hopfBloch,J, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

theorem J_clock (u : Spin) : clock (J u) = clock u := by
  simp only [clock,J,star_sub,star_mul,star_neg,Complex.star_def,Complex.conj_I,
    Complex.conj_conj]
  linear_combination -(u.1+u.2) * (starRingEnd ℂ u.1-starRingEnd ℂ u.2) * Complex.I_sq

theorem F_clock (w : ℝ) (u : Spin) :
    clock (F w u) = (rot w)^2 * clock u := by
  rw [F, clock_advance, J_clock]

theorem orbit_readout (w : ℝ) (u : Spin) (n : ℕ) :
    X ((F w)^[n] u) = (-1:ℝ)^n * X u ∧
    clock ((F w)^[n] u) = (rot w ^ 2)^n * clock u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', F_axis, F_clock, ih.1, ih.2, pow_succ, pow_succ]
    constructor <;> ring

/-- A q-step return of the dial leaves exactly a sign on X for odd q. -/
theorem signed_returns (w : ℝ) (u : Spin) (q : ℕ)
    (hq : Odd q) (hr : (rot w ^ 2)^q = 1) (k : ℕ) :
    X ((F w)^[q*k] u) = (-1:ℝ)^k * X u ∧
    clock ((F w)^[q*k] u) = clock u := by
  rw [(orbit_readout w u (q*k)).1, (orbit_readout w u (q*k)).2, pow_mul, pow_mul,
      hq.neg_one_pow, hr, one_pow, one_mul]
  exact ⟨rfl,rfl⟩

/-- Universal obstruction for an exact counter at an observed recurrence. -/
theorem no_counter_at_return {A : Type} (path : ℕ → A) (p : ℕ)
    (hp : 0 < p) (h : path p = path 0) : ¬ ∃ read : A → ℕ, ∀ n, read (path n) = n := by
  rintro ⟨read, hr⟩
  have he := hr p
  rw [h,hr] at he
  omega

/-- No continuous or discontinuous decoder of the full turn number from (X,C)
exists at a dial recurrence. The observation here is sampled after whole turns. -/
theorem no_full_counter (w : ℝ) (u : Spin) (q : ℕ) (hr : (rot w ^ 2)^q = 1) :
    ¬ ∃ read : ℝ × ℂ → ℕ, ∀ k : ℕ,
      read (X ((F w)^[q*k] u), clock ((F w)^[q*k] u)) = k := by
  apply no_counter_at_return (fun k => (X ((F w)^[q*k] u), clock ((F w)^[q*k] u))) 2 (by decide)
  rw [(orbit_readout w u (q*2)).1, (orbit_readout w u (q*2)).2, pow_mul, pow_mul, hr]
  rw [← pow_mul, mul_comm q 2, pow_mul]
  norm_num

/-- A full spinor recurrence, not merely a recurrence of two readings. -/
theorem full_return (w : ℝ) (q : ℕ) (hq : (q:ℝ)*w = Real.pi) (u : Spin) :
    (F w)^[2*q] u = u := by
  have h2 : (F w)^[2] = quadratureStep (w+w) := funext (F_twice w)
  rw [Function.iterate_mul, h2]
  have hi := (nested_self_simulation_and_qubit_resource_bound.2 [q] (w+w)).1 u
  simp only [List.prod_cons, List.prod_nil, mul_one] at hi
  rw [hi, show (q:ℝ)*(w+w) = 2*Real.pi by linarith]
  simp [quadratureStep]

theorem no_counter_even_on_spinors (w : ℝ) (q : ℕ) (hq : (q:ℝ)*w = Real.pi)
    (u : Spin) : ¬ ∃ read : Spin → ℕ, ∀ k : ℕ, read ((F w)^[q*k] u) = k := by
  apply no_counter_at_return (fun k => (F w)^[q*k] u) 2 (by decide)
  rw [Nat.mul_comm q 2, full_return w q hq u, Nat.mul_zero]
  rfl

theorem clock_coordinates (u : Spin) :
    hopfBloch u = (X u, (clock u).im, (clock u).re) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;>
      simp only [clock,hopfBloch,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply] <;> ring

/-- This identity also holds off the unit sphere, with a radial correction. -/
theorem metric_identity (u v : Spin) :
    interval u v + (N u - N v)^2 =
       (X u - X v)^2 + ‖clock u - clock v‖^2 := by
  rw [interval, (lightcone_and_interior_proper_time_from_wedge u v).2.1]
  simp only [N,X,hopfBloch,clock,canonicalWedge,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring

theorem F_successor_interval (w : ℝ) (u : Spin) :
    interval u (F w u) = 4*(X u)^2 + ‖clock (F w u) - clock u‖^2 := by
  have h := metric_identity u (F w u)
  rw [F_norm,F_axis, norm_sub_rev (clock u) (clock (F w u))] at h
  linarith

def volume (a b c d : Point) : ℝ :=
  (b.1-a.1)*((c.2.1-a.2.1)*(d.2.2-a.2.2)-(c.2.2-a.2.2)*(d.2.1-a.2.1)) -
  (b.2.1-a.2.1)*((c.1-a.1)*(d.2.2-a.2.2)-(c.2.2-a.2.2)*(d.1-a.1)) +
  (b.2.2-a.2.2)*((c.1-a.1)*(d.2.1-a.2.1)-(c.2.1-a.2.1)*(d.1-a.1))

def four (g : Point → Point) (p : Point) := volume p (g p) (g (g p)) (g (g (g p)))
def move (c s : ℝ) (p : Point) : Point :=
  (-p.1, c*p.2.1+s*p.2.2, c*p.2.2-s*p.2.1)

theorem signed_volume (c s : ℝ) (p : Point) (h : c^2+s^2 = 1) :
    four (move c s) p = 8*s^3*p.1*(p.2.1^2+p.2.2^2) := by
  calc
    _ = 2*s*p.1*(p.2.1^2+p.2.2^2)*((c^2+s^2+1)^2-4*c^2) := by
      simp only [four,volume,move]
      ring
    _ = _ := by
      rw [h]
      linear_combination -8*s*p.1*(p.2.1^2+p.2.2^2) * h

theorem F_move (w : ℝ) (u : Spin) :
    hopfBloch (F w u) = move (Real.cos (2*w)) (Real.sin (2*w)) (hopfBloch u) := by
  rw [clock_coordinates (F w u), clock_coordinates u, F_axis, F_clock]
  simp only [move, rot, pow_two, Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Real.cos_two_mul',Real.sin_two_mul]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> ring

noncomputable def test (g : Spin → Spin) (u : Spin) : ℝ :=
  volume (hopfBloch u) (hopfBloch (g u)) (hopfBloch (g (g u))) (hopfBloch (g (g (g u))))

theorem original_zero (w : ℝ) (u : Spin) : test (quadratureStep w) u = 0 := by
  simp only [test,volume,fixed_axis]
  ring

theorem rank_formula (w : ℝ) (u : Spin) :
    test (F w) u = 8*(Real.sin (2*w))^3*X u*((clock u).im^2+(clock u).re^2) := by
  have hs : Real.cos (2*w)^2 + Real.sin (2*w)^2 = 1 := Real.cos_sq_add_sin_sq _
  have h := signed_volume _ _ (hopfBloch u) hs
  unfold four at h
  simp only [test,F_move]
  rw [h,clock_coordinates u]

theorem radius (u : Spin) : X u ^ 2 + ‖clock u‖^2 = N u ^ 2 := by
  have he := metric_identity u (0,0)
  rw [interval, (lightcone_and_interior_proper_time_from_wedge _ _).2.1] at he
  have hx : X (0,0) = 0 := by simp [X,hopfBloch]
  have hc : clock (0,0) = 0 := by simp [clock]
  have hn : N (0,0) = 0 := by simp [N]
  rw [hx,hc,hn] at he
  simpa [canonicalWedge] using he.symm

/-- All-pairs interval and norm conservation plus the same prescribed dial
advance leave precisely the two displayed possibilities on observable rays. -/
theorem two_branches (g : Spin → Spin) (w : ℝ)
    (hn : ∀ u, N (g u) = N u)
    (ht : ∀ u v, interval (g u) (g v) = interval u v)
    (hc : ∀ u, clock (g u) = rot w ^ 2 * clock u) :
    (∀ u, hopfBloch (g u) = hopfBloch (quadratureStep w u)) ∨
    (∀ u, hopfBloch (g u) = hopfBloch (F w u)) := by
  have hr : ‖rot w‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [rot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.sin_sq_add_cos_sq w]
  have hsq (u : Spin) : X (g u)^2 = X u^2 := by
    have h := radius (g u)
    rw [hn, hc, Complex.norm_mul, norm_pow, hr, one_mul] at h
    linarith [radius u]
  have hp (u v : Spin) : X (g u) * X (g v) = X u * X v := by
    have h := metric_identity (g u) (g v)
    rw [ht,hn,hn,hc,hc,← mul_sub,Complex.norm_mul,norm_pow,hr,one_mul] at h
    linarith [metric_identity u v, hsq u, hsq v]
  have he : X (1,1) = 2 := by norm_num [X,hopfBloch]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq (1,1)) with hh | hh
  · left
    intro u
    have h := hp u (1,1)
    rw [hh,he] at h
    have hx : X (g u) = X u := by linarith
    have hq : X (quadratureStep w u) = X u := fixed_axis w u
    rw [clock_coordinates, clock_coordinates (quadratureStep w u),hx,hq,hc,clock_advance]
  · right
    intro u
    have h := hp u (1,1)
    rw [hh,he] at h
    have hx : X (g u) = -X u := by linarith
    rw [clock_coordinates, clock_coordinates (F w u),hx,F_axis,hc,F_clock]

/-- At each completed odd-length turn the observable sign encodes the low bit.
The higher bits below are an expressly added register. -/
theorem decode_turn (w : ℝ) (u : Spin) (q : ℕ) (hq : Odd q)
    (hr : (rot w ^ 2)^q = 1) (hx : 0 < X u) (k : ℕ) :
    2*(k/2) + (if X ((F w)^[q*k] u) < 0 then 1 else 0) = k := by
  rw [(signed_returns w u q hq hr k).1]
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow,one_mul,ite_eq_right (not_lt.mpr hx.le)]
    obtain ⟨m, hm⟩ := h
    omega
  · rw [h.neg_one_pow,neg_one_mul,ite_eq_left (neg_lt_zero.mpr hx)]
    obtain ⟨m, hm⟩ := h
    omega

/-- On K sampled turns the even returns alone require ceil(K/2) auxiliary states. -/
theorem memory_bound {A : Type} [Fintype A] (w : ℝ) (q K : ℕ)
    (hq : (q:ℝ)*w = Real.pi) (u : Spin) (record : ℕ → A) (read : Spin → A → ℕ)
    (ok : ∀ k : ℕ, k < K → read ((F w)^[q*k] u) (record k) = k) :
    (K+1)/2 ≤ Fintype.card A := by
  let f : Fin ((K+1)/2) → A := fun i => record (2*i.val)
  have he (i : Fin ((K+1)/2)) : read u (f i) = 2*i.val := by
    have hi := ok (2*i.val) (by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm q 2,Function.iterate_mul,
        Function.iterate_fixed (full_return w q hq u)] at hi
    exact hi
  have hinj : Function.Injective f := by
    intro i j h
    have e := he i
    rw [h,he j] at e
    ext
    omega
  simpa using Fintype.card_le_of_injective f hinj

/-- The nonzero volume condition is exact for all states, without normalization. -/
theorem rank_criterion (w : ℝ) (u : Spin) :
    test (F w) u ≠ 0 ↔ Real.sin (2*w) ≠ 0 ∧ X u ≠ 0 ∧ clock u ≠ 0 := by
  have he : (clock u).im^2+(clock u).re^2 = ‖clock u‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [rank_formula,he]
  simp [and_assoc]

/-- Sharp volume bound on the unit sphere, in squared form. -/
theorem volume_bound (w : ℝ) (u : Spin) (hn : N u = 1) :
    27 * test (F w) u ^ 2 ≤ 256 := by
  have he : (clock u).im^2+(clock u).re^2 = 1-X u^2 := by
    have h := radius u
    rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have hx : X u ^ 2 ≤ 1 := by nlinarith [radius u, sq_nonneg ‖clock u‖]
  have ha : Real.sin (2*w) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2*w), sq_nonneg (Real.cos (2*w))]
  have hb : (Real.sin (2*w)^2)^3 ≤ 1 := pow_le_one₀ (sq_nonneg _) ha
  have hl := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1728 * X u^2 * (1-X u^2)^2 by positivity)
  have hz := mul_nonneg (sq_nonneg (3*X u^2-1)) (show 0 ≤ 4-3*X u^2 by linarith)
  rw [rank_formula,he]
  linarith

theorem dial_return (w : ℝ) (q : ℕ) (hq : (q:ℝ)*w = Real.pi) :
    (rot w ^ 2)^q = 1 := by
  have hh (n : ℕ) : clock ((quadratureStep w)^[n] (1,0)) = (rot w ^ 2)^n := by
    induction n with
    | zero => simp [clock]
    | succ n ih =>
      rw [Function.iterate_succ_apply', clock_advance, ih, pow_succ (rot w ^ 2) n, mul_comm]
  have hi := (nested_self_simulation_and_qubit_resource_bound.2 [q] w).1 (1,0)
  simp only [List.prod_cons,List.prod_nil,mul_one] at hi
  rw [← hh, hi, hq]
  simp [clock, quadratureStep]

/-- At odd q the lower bound is attained by counting pairs of turns.
A register is explicitly included. The statement covers K=0 as well. -/
theorem sharp_storage (w : ℝ) (q K : ℕ) (hq : (q:ℝ)*w = Real.pi) (ho : Odd q)
    (u : Spin) (hx : 0 < X u) :
    ∃ read : Spin → Fin ((K+1)/2) → ℕ, ∀ k : Fin K,
      ∃ slot : Fin ((K+1)/2), slot.val = k.val / 2 ∧
        read ((F w)^[q*k.val] u) slot = k.val := by
  refine ⟨fun v j => 2*j.val + (if X v < 0 then 1 else 0), ?_⟩
  intro k
  exact ⟨⟨k.val/2, by omega⟩, rfl, decode_turn w u q ho (dial_return w q hq) hx k.val⟩

/-- State at the return section. The first coordinate is the observed parity.
The second is a supplied reversible register over the integers. -/
def carry (p : Bool × ℤ) := (!p.1, p.2 + if p.1 then (1:ℤ) else 0)
def borrow (p : Bool × ℤ) := (!p.1, p.2 - if p.1 then (0:ℤ) else 1)
def value (p : Bool × ℤ) : ℤ := 2*p.2 + if p.1 then 1 else 0

theorem reversible_carry (p : Bool × ℤ) :
    borrow (carry p) = p ∧ carry (borrow p) = p ∧ value (carry p) = value p + 1 := by
  rcases p with ⟨b,n⟩
  cases b <;> simp [borrow, carry, value]
  omega

/-- Connecting the physical sign sample to the supplied register at each return. -/
noncomputable def sample (w : ℝ) (q : ℕ) (u : Spin) (k : ℕ) : Bool × ℤ :=
  (decide (X ((F w)^[q*k] u) < 0), ((k/2 : ℕ) : ℤ))

theorem sample_eq (w : ℝ) (q : ℕ) (hq : (q:ℝ)*w = Real.pi) (ho : Odd q)
    (u : Spin) (hx : 0 < X u) (k : ℕ) : value (sample w q u k) = k := by
  unfold sample value
  simp only [decide_eq_true_eq]
  exact_mod_cast decode_turn w u q ho (dial_return w q hq) hx k

theorem value_injective : Function.Injective value := by
  rintro ⟨b,i⟩ ⟨c,j⟩
  cases b <;> cases c <;> simp [value] <;> omega

theorem samples_iterate (w : ℝ) (q : ℕ) (hq : (q:ℝ)*w = Real.pi) (ho : Odd q)
    (u : Spin) (hx : 0 < X u) (k : ℕ) :
    sample w q u k = carry^[k] (false,0) := by
  induction k with
  | zero =>
    apply value_injective
    rw [sample_eq w q hq ho u hx]
    simp [value]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    apply value_injective
    rw [(reversible_carry _).2.2,sample_eq w q hq ho u hx,sample_eq w q hq ho u hx]
    omega

/-- Quarter-turn dial. These four readouts have equal mutual squared distances. -/
def d2 (a b : Point) := (a.1-b.1)^2+(a.2.1-b.2.1)^2+(a.2.2-b.2.2)^2

theorem tetrahedron (u : Spin) (hn : N u = 1) (hx : 3*(X u)^2 = 1) :
    let a := hopfBloch u
    let b := hopfBloch (F (Real.pi/4) u)
    let c := hopfBloch (F (Real.pi/4) (F (Real.pi/4) u))
    let d := hopfBloch (F (Real.pi/4) (F (Real.pi/4) (F (Real.pi/4) u)))
    d2 a b = 8/3 ∧ d2 a c = 8/3 ∧ d2 a d = 8/3 ∧ d2 b c = 8/3 ∧
      d2 b d = 8/3 ∧ d2 c d = 8/3 := by
  have h := radius u
  rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp only [F_move, show 2*(Real.pi/4) = Real.pi/2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two,clock_coordinates u,move,d2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem volume_attained (u : Spin) (hn : N u = 1) (hx : 3*(X u)^2 = 1) :
    27 * test (F (Real.pi/4)) u ^ 2 = 256 := by
  have he : (clock u).im^2+(clock u).re^2 = 2/3 := by
    have h := radius u
    rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  rw [rank_formula,he,show 2*(Real.pi/4) = Real.pi/2 by ring,Real.sin_pi_div_two]
  nlinarith

theorem three_steps (u : Spin) (hn : N u = 1) (hx : 3*(X u)^2 = 1) :
    test (F (Real.pi/3)) u ^ 2 = 4 ∧
    X ((F (Real.pi/3))^[3] u) = -X u ∧
    clock ((F (Real.pi/3))^[3] u) = clock u ∧
    (F (Real.pi/3))^[6] u = u := by
  have he : (clock u).im^2+(clock u).re^2 = 2/3 := by
    have h := radius u
    rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have hq : ((3:ℕ):ℝ)*(Real.pi/3) = Real.pi := by push_cast; ring
  obtain ⟨hs,hc⟩ := orbit_readout (Real.pi/3) u 3
  rw [dial_return _ _ hq,one_mul] at hc
  refine ⟨?_, by norm_num at hs; exact hs, hc, full_return _ 3 hq u⟩
  rw [rank_formula,he,Real.sin_two_mul,Real.sin_pi_div_three,Real.cos_pi_div_three]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  linear_combination 4/27 * (Real.sqrt 3 ^ 6) * hx +
    4/27 * (Real.sqrt 3 ^ 4 + 3*Real.sqrt 3 ^ 2 + 9) * h

/-- Explicit non-vacuity of the geometric and clock examples. -/
theorem witness : ∃ u : Spin, N u = 1 ∧ 3*(X u)^2 = 1 ∧ 0 < X u := by
  let t := Real.arcsin (Real.sqrt (1/3)) / 2
  let u : Spin := ((Real.cos t : ℂ),(Real.sin t : ℂ))
  have hs : Real.sin (2*t) = Real.sqrt (1/3) := by
    rw [show 2*t = Real.arcsin (Real.sqrt (1/3)) by unfold t; ring]
    exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg (1/3)]) (by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)])
  have he : X u = Real.sin (2*t) := by
    simp only [X,u,hopfBloch,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,Real.sin_two_mul]
    ring
  refine ⟨u,?_,?_,?_⟩
  · simp only [u,N,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Real.cos_sq_add_sin_sq _
  · rw [he,hs,Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [he,hs]
    positivity

/-- A single autonomous rule on the spinor and one explicit high digit.
The update reads only the incoming state. -/
noncomputable def pulse (u : Spin) : ℤ :=
  if X u < 0 ∧ 0 < (clock u).re then 1 else 0
noncomputable def tick (p : Spin × ℤ) : Spin × ℤ :=
  (F (Real.pi/3) p.1, p.2 + pulse p.1)
noncomputable def untick (p : Spin × ℤ) : Spin × ℤ :=
  let v := F (-(Real.pi/3)) p.1
  (v, p.2 - pulse v)

theorem tick_inverse (p : Spin × ℤ) :
    untick (tick p) = p ∧ tick (untick p) = p := by
  have inv (u : Spin) : F (Real.pi/3) (F (-(Real.pi/3)) u) = u := by
    simpa using F_inverse (-(Real.pi/3)) u
  simp [tick,untick, F_inverse,inv]

/-- At the positive real dial section, two following samples both have Z < 0. -/
theorem section_signs (u : Spin) (hy : (clock u).im = 0) (hz : 0 < (clock u).re) :
    (clock (F (Real.pi/3) u)).re < 0 ∧
    (clock (F (Real.pi/3) (F (Real.pi/3) u))).re < 0 := by
  have hc : Real.cos (2*(Real.pi/3)) = -1/2 := by
    rw [Real.cos_two_mul,Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2*(Real.pi/3))^2 = 3/4 := by
    nlinarith [Real.sin_sq_add_cos_sq (2*(Real.pi/3))]
  have z (v : Spin) : (clock v).re = (hopfBloch v).2.2 := by rw [clock_coordinates]
  rw [z (F _ u), z (F _ (F _ u)), F_move, F_move, F_move, clock_coordinates u]
  simp only [move,hy,hc]
  constructor
  · linarith
  · nlinarith [congrArg (fun r : ℝ => r*(clock u).re) hs]

theorem tick_three (u : Spin) (hy : (clock u).im = 0) (hz : 0 < (clock u).re) (j : ℤ) :
    tick^[3] (u,j) = ((F (Real.pi/3))^[3] u,j + if X u < 0 then (1:ℤ) else 0) := by
  obtain ⟨h1,h2⟩ := section_signs u hy hz
  have h (v : Spin) (hv : (clock v).re < 0) : pulse v = 0 := by
    simp [pulse,not_lt.mpr hv.le]
  simp [tick,h _ h1,h _ h2]
  simp [pulse,hz]

/-- At every third tick the register agrees with the number of pairs of turns.
The transition function tick itself takes no step number or external phase. -/
theorem autonomous_counter (u : Spin) (hx : 0 < X u)
    (hy : (clock u).im = 0) (hz : 0 < (clock u).re) (k : ℕ) :
    tick^[3*k] (u,0) = ((F (Real.pi/3))^[3*k] u, ((k/2:ℕ):ℤ)) := by
  have hq : ((3:ℕ):ℝ)*(Real.pi/3) = Real.pi := by push_cast; ring
  have ho : Odd 3 := ⟨1,rfl⟩
  have hr := dial_return _ _ hq
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc := (signed_returns _ u _ ho hr k).2
    have hh : sample (Real.pi/3) 3 u (k+1) = carry (sample (Real.pi/3) 3 u k) := by
      rw [samples_iterate _ _ hq ho _ hx (k+1), samples_iterate _ _ hq ho _ hx k,
          Function.iterate_succ_apply']
    have hv := congrArg Prod.snd hh.symm
    simp only [carry,sample,decide_eq_true_eq] at hv
    rw [show 3*(k+1)=3+3*k by omega,Function.iterate_add_apply,ih,
        tick_three _ (by rw [hc,hy]) (by rw [hc]; exact hz), Function.iterate_add_apply]
    apply Prod.ext
    · rfl
    · exact hv

end TorusPhysics.PCU.Generation
