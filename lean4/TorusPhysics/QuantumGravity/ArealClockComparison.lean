import TorusPhysics.QuantumGravity.RadialBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Compare static clocks normalized at infinity at the *same areal radius*
and the same mass M. In Schwarzschild the squared rate is 1−2M/R; here the
sphere has area 4π(r exp(M/r))². The comparison can be used on the outer
branch r>M. It contains no assumption about a quantum mediator. -/

namespace TorusPhysics.QuantumGravity

theorem equal_area_clock_gap (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    let u := M/r
    let lapse := LekcjaModulo.SilnikFizyczny.tempoZegara u
    (1 - 2*M/arealRadius M r) - lapse^2 = 2*lapse*(Real.sinh u-u) ∧
    lapse < Real.sqrt (1 - 2*M/arealRadius M r) := by
  dsimp only
  unfold LekcjaModulo.SilnikFizyczny.tempoZegara
  let u := M/r
  have pos : 0 < u := div_pos hM hr
  have reciprocal : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have compact : 2*M/arealRadius M r = 2*u*Real.exp (-u) := by
    unfold arealRadius u
    rw [Real.exp_neg]
    ring
  change (1-2*M/arealRadius M r)-(Real.exp (-u))^2 = _ ∧ Real.exp (-u) < _
  rw [compact]
  have gap : (1-2*u*Real.exp (-u))-(Real.exp (-u))^2 =
      2*Real.exp (-u)*(Real.sinh u-u) := by
    rw [Real.sinh_eq]
    nlinarith only [reciprocal]
  refine ⟨gap, Real.lt_sqrt_of_sq_lt ?_⟩
  have h := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (Real.exp_pos (-u)))
    (sub_pos.mpr (Real.self_lt_sinh_iff.mpr pos))
  linarith

#print axioms equal_area_clock_gap
end TorusPhysics.QuantumGravity
