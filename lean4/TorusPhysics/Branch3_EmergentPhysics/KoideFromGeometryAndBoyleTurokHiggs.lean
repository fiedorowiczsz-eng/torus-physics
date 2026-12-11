/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import TorusPhysics.CompactionCore
import TorusPhysics.Branch3_EmergentPhysics.WeinbergKoideAndQuantumInfo
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors
import TorusPhysics.Branch3_EmergentPhysics.KramersDiracHiggsAndTopology
import LekcjaModulo.SilnikFizyczny
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
# Branch III — First-Principles Koide Z₃ Equipartition, θ₀ = 2/9, 6π⁵ & Boyle–Turok Zero Higgs

Zero-Trust modular Lean 4 unit (`0 sorryAx`, `0` custom structures/inductives, Safeguard A clean):
1. **`E147` (`Class III`) — First-Principles Derivation of `√2` & `Q = 2/3` from `ℤ₃` & `χ = 1/8`:**
   - Orthogonal `ℤ₃` decomposition into common return mode and transverse winding mode
     `a + b cos(θ₀ + 2πk/3)` (norms `3 a²` and `(3/2) b²`).
   - Proves without assuming Brannen's formula that mode equipartition on the self-dual Clifford
     equator (`χ = 1/8`, `45°`) forces `b = √2 a` and hits the exact Cauchy–Schwarz midpoint `2/3`.
2. **`E148` (`Class III`) — Holonomy Step `θ₀ = 2/3² = 2/9` & Hopf `S³×S⁵` Volume `6π⁵`:**
   - Certifies `m_μ/m_e ∈ (206.76, 206.78)` and `m_τ/m_e ∈ (3477.4, 3477.6)` directly via
     `Real.sin_bound` double-angle chains, plus `3 Vol(S³) Vol(S⁵) = 6π⁵ ∈ (1836.11, 1836.12)`.
3. **`E149` (`Class I`) — Boyle–Turok Weyl Anomaly Zero-Higgs Theorem (`n₀ = 0`) & Mechanism:**
   - Proves `iff` that vacuum energy & conformal Weyl `(c, a)` cancellation forces `n₀ = 0`,
     `n_{1/2} = 4 n₁`, `n₀' = 3 n₁`, ruling out elementary Higgs doublets (`n₀ = 4`), locking
     `(0, 12, 36, 48)` from `N_c = 3` (`3/8`) and `N_gen = 3`, while supplying the composite
     `SU(2)` spinor-wedge `Ω(u, v)` & `S³` unitary-gauge condensate without `n₀`.
-/

set_option autoImplicit false

namespace TorusPhysics.KoideFromGeometryAndBoyleTurokHiggs

open Complex Real Finset
open LekcjaModulo.FizykaStaleZjawiska
open LekcjaModulo.FizykaNoweMosty

/-! ## 1. Orthogonal `ℤ₃` Clock Equipartition & Clifford Equator `χ = 1/8` (`E147`) -/

/-- Squared Euclidean norm on the three-generation amplitude space `Fin 3 → ℝ`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

/-- Common-return `ℤ₃` DC mode `(1/3)(u₀ + u₁ + u₂)(1, 1, 1)`. -/
noncomputable def z3CommonProj (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun _ => (u 0 + u 1 + u 2) / 3

/-- Zero-sum transverse `ℤ₃` winding fluctuation `u − z3CommonProj u`. -/
noncomputable def z3WindingProj (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => u k - (u 0 + u 1 + u 2) / 3

/-- Koide mass-square quotient `(∑ u_k²) / (∑ u_k)²`. -/
noncomputable def koideQuotient3 (u : Fin 3 → ℝ) : ℝ :=
  normSq3 u / (u 0 + u 1 + u 2) ^ 2

/-- Vacuum-energy coefficient in the Boyle–Turok anomaly system. -/
def boyleTurokVac (n₀ n_half n₁ n₀_dim0 : ℝ) : ℝ :=
  n₀ - 2 * n_half + 2 * n₁ + 2 * n₀_dim0

/-- Weyl `c` conformal anomaly coefficient (up to `1 / (120 (4π)²)`). -/
def boyleTurokWeylC (n₀ n_half n₁ n₀_dim0 : ℝ) : ℝ :=
  n₀ + 3 * n_half + 12 * n₁ - 8 * n₀_dim0

/-- Weyl Euler `a` anomaly coefficient (up to `1 / (360 (4π)²)`). -/
noncomputable def boyleTurokWeylA (n₀ n_half n₁ n₀_dim0 : ℝ) : ℝ :=
  n₀ + (11 / 2 : ℝ) * n_half + 62 * n₁ - 28 * n₀_dim0

private lemma z3_cos_sum_zero (θ₀ : ℝ) :
    Real.cos θ₀ + Real.cos (θ₀ + 2 * Real.pi / 3) +
      Real.cos (θ₀ + 4 * Real.pi / 3) = 0 := by
  have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h2s : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have h4s : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [Real.cos_add, Real.cos_add, h2, h2s, h4, h4s]
  ring

private lemma z3_cos_sq_sum (θ₀ : ℝ) :
    Real.cos θ₀ ^ 2 + Real.cos (θ₀ + 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ₀ + 4 * Real.pi / 3) ^ 2 = 3 / 2 := by
  have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h2s : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have h4s : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
  rw [Real.cos_add, Real.cos_add, h2, h2s, h4, h4s]
  calc
    Real.cos θ₀ ^ 2 +
        (Real.cos θ₀ * -(1 / 2) - Real.sin θ₀ * (Real.sqrt 3 / 2)) ^ 2 +
        (Real.cos θ₀ * -(1 / 2) - Real.sin θ₀ * -(Real.sqrt 3 / 2)) ^ 2
        = (3 / 2 : ℝ) * Real.cos θ₀ ^ 2 + (1 / 2 : ℝ) * Real.sqrt 3 ^ 2 * Real.sin θ₀ ^ 2 := by
          ring
    _ = (3 / 2 : ℝ) * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hs3]; ring
    _ = 3 / 2 := by rw [hsc]; ring

/-- **First-Principles Operator & Equator Derivation of Koide `√2` and `Q = 2/3` (`E147`):**
1. Orthogonal `ℤ₃` Fourier splitting gives `‖u‖² = ‖u_common‖² + ‖u_wind‖²` with zero-sum winding.
2. Enforces the sharp Cauchy–Schwarz window `1/3 ≤ Q < 1` with arithmetic midpoint `2/3`.
3. Self-dual Clifford equator `χ = 1/8` (`sin² = cos² = 1/2`) equates common and winding mode norms
   `iff` `Q = 2/3`.
4. Without assuming Brannen's formula, any `ℤ₃` harmonic spectrum `a + b cos(θ₀ + 2πk/3)` with
   `0 < a`, `0 ≤ b` satisfies mode equipartition `iff` `b = √2 a`, reproducing `uKoideZegar` and
   `Q = 2/3`. -/
theorem koide_from_z3_equipartition_and_cauchy_schwarz_midpoint :
    (∀ u : Fin 3 → ℝ,
      (∀ k : Fin 3, u k = z3CommonProj u k + z3WindingProj u k) ∧
      z3WindingProj u 0 + z3WindingProj u 1 + z3WindingProj u 2 = 0 ∧
      normSq3 u = normSq3 (z3CommonProj u) + normSq3 (z3WindingProj u)) ∧
    ((∀ u : Fin 3 → ℝ, u 0 + u 1 + u 2 ≠ 0 →
        1 / 3 ≤ koideQuotient3 u ∧
        (koideQuotient3 u = 1 / 3 ↔ u 0 = u 1 ∧ u 1 = u 2)) ∧
      (∀ u : Fin 3 → ℝ, 0 < u 0 → 0 < u 1 → 0 < u 2 → koideQuotient3 u < 1) ∧
      ((1 / 3 : ℝ) + 1) / 2 = 2 / 3) ∧
    ((Real.sin (2 * Real.pi * (1 / 8)) ^ 2 = 1 / 2 ∧
        Real.cos (2 * Real.pi * (1 / 8)) ^ 2 = 1 / 2) ∧
      (∀ u : Fin 3 → ℝ, u 0 + u 1 + u 2 ≠ 0 →
        (normSq3 (z3CommonProj u) = normSq3 (z3WindingProj u) ↔ koideQuotient3 u = 2 / 3))) ∧
    (∀ a b θ₀ : ℝ, 0 < a → 0 ≤ b →
      let w : Fin 3 → ℝ := fun k => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3)
      normSq3 (z3CommonProj w) = 3 * a ^ 2 ∧
      normSq3 (z3WindingProj w) = (3 / 2 : ℝ) * b ^ 2 ∧
      (normSq3 (z3CommonProj w) = normSq3 (z3WindingProj w) ↔ b = Real.sqrt 2 * a) ∧
      (b = Real.sqrt 2 * a →
        (∀ k : Fin 3, w k = uKoideZegar 3 a θ₀ k) ∧ koideQuotient3 w = 2 / 3)) := by
  refine ⟨?_, ⟨?_, ?_, by norm_num⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u
    refine ⟨fun _ => by dsimp [z3CommonProj, z3WindingProj]; ring, ?_, ?_⟩
    · dsimp [z3WindingProj]; ring
    · unfold normSq3 z3CommonProj z3WindingProj; ring
  · intro u hsum
    have hS2 : 0 < (u 0 + u 1 + u 2) ^ 2 := sq_pos_of_ne_zero hsum
    have hid : 3 * normSq3 u - (u 0 + u 1 + u 2) ^ 2 =
        (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2 := by
      unfold normSq3; ring
    have hnn : 0 ≤ (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2 := by positivity
    unfold koideQuotient3
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hS2]; linarith
    · rw [div_eq_iff hS2.ne']
      constructor
      · intro heq
        have hsum0 : (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2 = 0 := by linarith
        have h01 : (u 0 - u 1) ^ 2 = 0 := by
          nlinarith [sq_nonneg (u 1 - u 2), sq_nonneg (u 2 - u 0)]
        have h12 : (u 1 - u 2) ^ 2 = 0 := by
          nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 2 - u 0)]
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h01), sub_eq_zero.mp (sq_eq_zero_iff.mp h12)⟩
      · rintro ⟨h01, h12⟩; unfold normSq3; rw [h01, h12]; ring
  · intro u h0 h1 h2
    have hS2 : 0 < (u 0 + u 1 + u 2) ^ 2 := by positivity
    have hcross : 0 < 2 * (u 0 * u 1 + u 1 * u 2 + u 2 * u 0) := by positivity
    unfold koideQuotient3 normSq3
    rw [div_lt_one hS2]
    linarith
  · exact LekcjaModulo.SilnikFizyczny.zasada0_tabela_holonomii.2.2.1
  · have harg : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 := by ring
    rw [hsq, Real.sq_sqrt (by norm_num)]; norm_num
  · intro u hsum
    have hS2 : 0 < (u 0 + u 1 + u 2) ^ 2 := sq_pos_of_ne_zero hsum
    have hc : normSq3 (z3CommonProj u) = (u 0 + u 1 + u 2) ^ 2 / 3 := by
      unfold normSq3 z3CommonProj; ring
    have hw : normSq3 (z3WindingProj u) = normSq3 u - (u 0 + u 1 + u 2) ^ 2 / 3 := by
      unfold normSq3 z3WindingProj; ring
    unfold koideQuotient3
    rw [hc, hw, div_eq_iff hS2.ne']
    constructor <;> intro h <;> linarith
  · intro a b θ₀ ha hb
    dsimp only
    have hcos_sum := z3_cos_sum_zero θ₀
    have hcos_sq := z3_cos_sq_sum θ₀
    have hw_sum :
        (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3)) 0 +
        (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3)) 1 +
        (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3)) 2 = 3 * a := by
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero,
        Fin.val_one, Nat.cast_one, mul_one, Fin.val_two, Nat.cast_ofNat]
      have harg2 : θ₀ + 2 * Real.pi * 2 / 3 = θ₀ + 4 * Real.pi / 3 := by ring
      rw [harg2]
      linear_combination b * hcos_sum
    have hcomm : normSq3 (z3CommonProj
        (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3))) = 3 * a ^ 2 := by
      unfold normSq3 z3CommonProj
      rw [hw_sum]; ring
    have hwind : normSq3 (z3WindingProj
        (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3))) =
        (3 / 2 : ℝ) * b ^ 2 := by
      unfold normSq3 z3WindingProj
      rw [hw_sum]
      have hdiv : 3 * a / 3 = a := by ring
      rw [hdiv]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero,
        Fin.val_one, Nat.cast_one, mul_one, Fin.val_two, Nat.cast_ofNat]
      have harg2 : θ₀ + 2 * Real.pi * 2 / 3 = θ₀ + 4 * Real.pi / 3 := by ring
      rw [harg2]
      calc
        (a + b * Real.cos θ₀ - a) ^ 2 +
            (a + b * Real.cos (θ₀ + 2 * Real.pi / 3) - a) ^ 2 +
            (a + b * Real.cos (θ₀ + 4 * Real.pi / 3) - a) ^ 2
            = b ^ 2 * (Real.cos θ₀ ^ 2 + Real.cos (θ₀ + 2 * Real.pi / 3) ^ 2 +
                Real.cos (θ₀ + 4 * Real.pi / 3) ^ 2) := by ring
        _ = b ^ 2 * (3 / 2) := by rw [hcos_sq]
        _ = (3 / 2 : ℝ) * b ^ 2 := by ring
    refine ⟨hcomm, hwind, ?_, ?_⟩
    · rw [hcomm, hwind]
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_nn : 0 ≤ Real.sqrt 2 * a := mul_nonneg (Real.sqrt_nonneg 2) ha.le
      constructor
      · intro heq
        have hsq : b ^ 2 = (Real.sqrt 2 * a) ^ 2 := by rw [mul_pow, hs2_sq]; linarith
        exact (sq_eq_sq₀ hb hs2_nn).mp hsq
      · intro hbeq
        rw [hbeq, mul_pow, hs2_sq]; ring
    · intro hbeq
      refine ⟨fun k => ?_, ?_⟩
      · unfold uKoideZegar
        rw [hbeq]; simp only [Nat.cast_ofNat]; ring
      · have htot : normSq3 (fun k : Fin 3 =>
            a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3)) = 6 * a ^ 2 := by
          have hadd :
              normSq3 (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3)) =
                normSq3 (z3CommonProj
                  (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3))) +
                normSq3 (z3WindingProj
                  (fun k : Fin 3 => a + b * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 3))) := by
            unfold normSq3 z3CommonProj z3WindingProj; ring
          rw [hadd, hcomm, hwind, hbeq, mul_pow, Real.sq_sqrt (by norm_num)]
          ring
        unfold koideQuotient3
        rw [htot, hw_sum]
        field_simp [ha.ne']
        norm_num

/-! ## 2. Certified `θ₀ = 2/9` Lepton Ladder & Hopf `S³×S⁵` Volume `6π⁵` (`E148`) -/

private lemma sin_one_div_36_bounds :
    (6943551 / 250000000 : ℝ) < Real.sin (1 / 36 : ℝ) ∧
    Real.sin (1 / 36 : ℝ) < 27774207 / 1000000000 := by
  have hb := abs_sub_le_iff.mp (Real.sin_bound (x := (1 / 36 : ℝ)) (by norm_num))
  have ha : |(1 / 36 : ℝ)| = 1 / 36 := abs_of_pos (by norm_num)
  rw [ha] at hb
  constructor <;> linarith

private lemma sin_one_div_18_bounds :
    (55526971 / 1000000000 : ℝ) < Real.sin (1 / 18 : ℝ) ∧
    Real.sin (1 / 18 : ℝ) < 6940873 / 125000000 := by
  have hb := abs_sub_le_iff.mp (Real.sin_bound (x := (1 / 18 : ℝ)) (by norm_num))
  have ha : |(1 / 18 : ℝ)| = 1 / 18 := abs_of_pos (by norm_num)
  rw [ha] at hb
  constructor <;> linarith

private lemma trig_two_ninths_bounds :
    (48770503 / 50000000 : ℝ) < Real.cos (2 / 9 : ℝ) ∧
    Real.cos (2 / 9 : ℝ) < 24385253 / 25000000 ∧
    (4407953 / 20000000 : ℝ) < Real.sin (2 / 9 : ℝ) ∧
    Real.sin (2 / 9 : ℝ) < 22039781 / 100000000 := by
  have h36 := sin_one_div_36_bounds
  have h18 := sin_one_div_18_bounds
  have hc18_eq : Real.cos (1 / 18 : ℝ) = 1 - 2 * Real.sin (1 / 36 : ℝ) ^ 2 := by
    rw [show (1 / 18 : ℝ) = 2 * (1 / 36 : ℝ) by norm_num, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (1 / 36 : ℝ)]
  have hc18_lo : (199691437 / 200000000 : ℝ) < Real.cos (1 / 18 : ℝ) := by
    rw [hc18_eq]
    have hsq := pow_lt_pow_left₀ h36.2 (by linarith [h36.1]) (by norm_num : 2 ≠ 0)
    linarith
  have hc18_hi : Real.cos (1 / 18 : ℝ) < 998457189 / 1000000000 := by
    rw [hc18_eq]
    have hsq := pow_lt_pow_left₀ h36.1 (by norm_num) (by norm_num : 2 ≠ 0)
    linarith
  have hs9_eq : Real.sin (1 / 9 : ℝ) = 2 * Real.sin (1 / 18 : ℝ) * Real.cos (1 / 18 : ℝ) := by
    rw [show (1 / 9 : ℝ) = 2 * (1 / 18 : ℝ) by norm_num, Real.sin_two_mul]
  have hs9_lo : (11088259 / 100000000 : ℝ) < Real.sin (1 / 9 : ℝ) := by
    rw [hs9_eq]
    have hm : 2 * (55526971 / 1000000000 : ℝ) * (199691437 / 200000000 : ℝ) <
        2 * Real.sin (1 / 18 : ℝ) * Real.cos (1 / 18 : ℝ) := by
      gcongr <;> linarith [h18.1, hc18_lo]
    linarith
  have hs9_hi : Real.sin (1 / 9 : ℝ) < 2217653 / 20000000 := by
    rw [hs9_eq]
    have hm : 2 * Real.sin (1 / 18 : ℝ) * Real.cos (1 / 18 : ℝ) <
        2 * (6940873 / 125000000 : ℝ) * (998457189 / 1000000000 : ℝ) := by
      gcongr <;> linarith [h18.1, h18.2, hc18_lo, hc18_hi]
    linarith
  have hc9_eq : Real.cos (1 / 9 : ℝ) = 1 - 2 * Real.sin (1 / 18 : ℝ) ^ 2 := by
    rw [show (1 / 9 : ℝ) = 2 * (1 / 18 : ℝ) by norm_num, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (1 / 18 : ℝ)]
  have hc9_lo : (99383349 / 100000000 : ℝ) < Real.cos (1 / 9 : ℝ) := by
    rw [hc9_eq]
    have hsq := pow_lt_pow_left₀ h18.2 (by linarith [h18.1]) (by norm_num : 2 ≠ 0)
    linarith
  have hc9_hi : Real.cos (1 / 9 : ℝ) < 99383353 / 100000000 := by
    rw [hc9_eq]
    have hsq := pow_lt_pow_left₀ h18.1 (by norm_num) (by norm_num : 2 ≠ 0)
    linarith
  have hc29_eq : Real.cos (2 / 9 : ℝ) = 1 - 2 * Real.sin (1 / 9 : ℝ) ^ 2 := by
    rw [show (2 / 9 : ℝ) = 2 * (1 / 9 : ℝ) by norm_num, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (1 / 9 : ℝ)]
  have hs29_eq : Real.sin (2 / 9 : ℝ) = 2 * Real.sin (1 / 9 : ℝ) * Real.cos (1 / 9 : ℝ) := by
    rw [show (2 / 9 : ℝ) = 2 * (1 / 9 : ℝ) by norm_num, Real.sin_two_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc29_eq]
    have hsq := pow_lt_pow_left₀ hs9_hi (by linarith [hs9_lo]) (by norm_num : 2 ≠ 0)
    linarith
  · rw [hc29_eq]
    have hsq := pow_lt_pow_left₀ hs9_lo (by norm_num) (by norm_num : 2 ≠ 0)
    linarith
  · rw [hs29_eq]
    have hm : 2 * (11088259 / 100000000 : ℝ) * (99383349 / 100000000 : ℝ) <
        2 * Real.sin (1 / 9 : ℝ) * Real.cos (1 / 9 : ℝ) := by
      gcongr
    linarith
  · rw [hs29_eq]
    have hm : 2 * Real.sin (1 / 9 : ℝ) * Real.cos (1 / 9 : ℝ) <
        2 * (2217653 / 20000000 : ℝ) * (99383353 / 100000000 : ℝ) := by
      gcongr <;> linarith [hs9_lo, hs9_hi, hc9_lo, hc9_hi]
    linarith

/-- **Holonomy Step `θ₀ = 2/3² = 2/9` Lepton Mass Ladder & `N_c = 3` Hopf Volume `6π⁵` (`E148`):**
1. At `θ₀ = 2/9`, Koide clock ratios satisfy `206.76 < m_μ/m_e < 206.78` and
   `3477.4 < m_τ/m_e < 3477.6` for every scale `a > 0`.
2. Three-color Hopf fiber product `3 · Vol(S³) · Vol(S⁵) = 6π⁵ ∈ (1836.11, 1836.12)`. -/
theorem koide_holonomy_two_ninths_and_hopf_6pi5_brackets :
    (2 : ℝ) / (3 : ℝ) ^ 2 = 2 / 9 ∧
    (∀ a : ℝ, 0 < a →
      (20676 / 100 : ℝ) <
        (uKoideZegar 3 a (2 / 9) 2) ^ 2 / (uKoideZegar 3 a (2 / 9) 1) ^ 2 ∧
      (uKoideZegar 3 a (2 / 9) 2) ^ 2 / (uKoideZegar 3 a (2 / 9) 1) ^ 2 < 20678 / 100 ∧
      (34774 / 10 : ℝ) <
        (uKoideZegar 3 a (2 / 9) 0) ^ 2 / (uKoideZegar 3 a (2 / 9) 1) ^ 2 ∧
      (uKoideZegar 3 a (2 / 9) 0) ^ 2 / (uKoideZegar 3 a (2 / 9) 1) ^ 2 < 34776 / 10) ∧
    ((3 : ℝ) * (2 * Real.pi ^ 2) * (Real.pi ^ 3) = 6 * Real.pi ^ 5 ∧
      (183611 / 100 : ℝ) < 6 * Real.pi ^ 5 ∧ 6 * Real.pi ^ 5 < 183612 / 100) := by
  have ht := trig_two_ninths_bounds
  have hs2_lo : (14142135 / 10 ^ 7 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2_hi : Real.sqrt 2 < 14142136 / 10 ^ 7 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs3_lo : (17320508 / 10 ^ 7 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hs3_hi : Real.sqrt 3 < 17320509 / 10 ^ 7 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs2p : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hs4p : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  let c : ℝ := Real.cos (2 / 9 : ℝ)
  let s : ℝ := Real.sin (2 / 9 : ℝ)
  let b0 : ℝ := 1 + Real.sqrt 2 * c
  let b1 : ℝ := 1 - Real.sqrt 2 * (c / 2 + Real.sqrt 3 * s / 2)
  let b2 : ℝ := 1 + Real.sqrt 2 * (-c / 2 + Real.sqrt 3 * s / 2)
  have hb0_lo : (23794379 / 10 ^ 7 : ℝ) < b0 := by
    have hm : (14142135 / 10 ^ 7 : ℝ) * (48770503 / 50000000 : ℝ) < Real.sqrt 2 * c := by
      gcongr; exact ht.1
    dsimp only [b0]; linarith
  have hb0_hi : b0 < 1487149 / 625000 := by
    have hm : Real.sqrt 2 * c < (14142136 / 10 ^ 7 : ℝ) * (24385253 / 25000000 : ℝ) := by
      gcongr; linarith [ht.1]; exact ht.2.1
    dsimp only [b0]; linarith
  have h3s_lo : (17320508 / 10 ^ 7 : ℝ) * (4407953 / 20000000 : ℝ) < Real.sqrt 3 * s := by
    gcongr; exact ht.2.2.1
  have h3s_hi : Real.sqrt 3 * s < (17320509 / 10 ^ 7 : ℝ) * (22039781 / 100000000 : ℝ) := by
    gcongr; linarith [ht.2.2.1]; exact ht.2.2.2
  have hb1_lo : (50437 / 1250000 : ℝ) < b1 := by
    have hm : Real.sqrt 2 * (c / 2 + Real.sqrt 3 * s / 2) <
        (14142136 / 10 ^ 7 : ℝ) *
          ((24385253 / 25000000 : ℝ) / 2 +
            ((17320509 / 10 ^ 7 : ℝ) * (22039781 / 100000000 : ℝ)) / 2) := by
      gcongr; linarith [ht.1, h3s_lo]; exact ht.2.1
    dsimp only [b1]; linarith
  have hb1_hi : b1 < 201751 / 5000000 := by
    have hm : (14142135 / 10 ^ 7 : ℝ) *
          ((48770503 / 50000000 : ℝ) / 2 +
            ((17320508 / 10 ^ 7 : ℝ) * (4407953 / 20000000 : ℝ)) / 2) <
        Real.sqrt 2 * (c / 2 + Real.sqrt 3 * s / 2) := by
      gcongr; exact ht.1
    dsimp only [b1]; linarith
  have hb2_lo : (1450529 / 2500000 : ℝ) < b2 := by
    have hb2_rw : b2 = 1 - Real.sqrt 2 * (c / 2 - Real.sqrt 3 * s / 2) := by dsimp [b2]; ring
    have hp_hi :
        c / 2 - Real.sqrt 3 * s / 2 <
        (24385253 / 25000000 : ℝ) / 2 -
          ((17320508 / 10 ^ 7 : ℝ) * (4407953 / 20000000 : ℝ)) / 2 := by
      linarith [ht.2.1, h3s_lo]
    have hp_pos : 0 < c / 2 - Real.sqrt 3 * s / 2 := by
      linarith [ht.1, h3s_hi]
    have hm : Real.sqrt 2 * (c / 2 - Real.sqrt 3 * s / 2) <
        (14142136 / 10 ^ 7 : ℝ) *
          ((24385253 / 25000000 : ℝ) / 2 -
            ((17320508 / 10 ^ 7 : ℝ) * (4407953 / 20000000 : ℝ)) / 2) := by
      gcongr <;> linarith [hp_pos, hp_hi, hs2_lo, hs2_hi]
    linarith [hb2_rw, hm]
  have hb2_hi : b2 < 2901061 / 5000000 := by
    have hb2_rw : b2 = 1 - Real.sqrt 2 * (c / 2 - Real.sqrt 3 * s / 2) := by dsimp [b2]; ring
    have hp_lo :
        (48770503 / 50000000 : ℝ) / 2 -
          ((17320509 / 10 ^ 7 : ℝ) * (22039781 / 100000000 : ℝ)) / 2 <
        c / 2 - Real.sqrt 3 * s / 2 := by
      linarith [ht.1, h3s_hi]
    have hm : (14142135 / 10 ^ 7 : ℝ) *
          ((48770503 / 50000000 : ℝ) / 2 -
            ((17320509 / 10 ^ 7 : ℝ) * (22039781 / 100000000 : ℝ)) / 2) <
        Real.sqrt 2 * (c / 2 - Real.sqrt 3 * s / 2) := by
      gcongr
    linarith [hb2_rw, hm]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a ha
    have ha_sq : 0 < a ^ 2 := sq_pos_of_pos ha
    have hu0 : uKoideZegar 3 a (2 / 9) 0 = a * b0 := by
      unfold uKoideZegar; simp [b0, c]
    have hu1 : uKoideZegar 3 a (2 / 9) 1 = a * b1 := by
      unfold uKoideZegar
      simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
      rw [Real.cos_add, hc2, hs2p]
      dsimp only [b1, c, s]; ring
    have hu2 : uKoideZegar 3 a (2 / 9) 2 = a * b2 := by
      unfold uKoideZegar
      simp only [Fin.val_two, Nat.cast_ofNat]
      rw [show (2 / 9 : ℝ) + 2 * Real.pi * 2 / 3 = 2 / 9 + 4 * Real.pi / 3 by ring,
        Real.cos_add, hc4, hs4p]
      dsimp only [b2, c, s]; ring
    rw [hu0, hu1, hu2, mul_pow, mul_pow, mul_pow, mul_div_mul_left _ _ ha_sq.ne',
      mul_div_mul_left _ _ ha_sq.ne']
    have hb1_pos : 0 < b1 := by linarith
    have hb1_sq_pos : 0 < b1 ^ 2 := sq_pos_of_pos hb1_pos
    have hb0_sq : (23794379 / 10 ^ 7 : ℝ) ^ 2 < b0 ^ 2 ∧ b0 ^ 2 < (1487149 / 625000 : ℝ) ^ 2 :=
      ⟨by gcongr, by gcongr⟩
    have hb1_sq : (50437 / 1250000 : ℝ) ^ 2 < b1 ^ 2 ∧ b1 ^ 2 < (201751 / 5000000 : ℝ) ^ 2 :=
      ⟨by gcongr, by gcongr⟩
    have hb2_sq : (1450529 / 2500000 : ℝ) ^ 2 < b2 ^ 2 ∧ b2 ^ 2 < (2901061 / 5000000 : ℝ) ^ 2 :=
      ⟨by gcongr, by gcongr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hb1_sq_pos]
      have hm : (20676 / 100 : ℝ) * b1 ^ 2 < (20676 / 100 : ℝ) * (201751 / 5000000) ^ 2 := by
        gcongr
      linarith [hb2_sq.1]
    · rw [div_lt_iff₀ hb1_sq_pos]
      have hm : (20678 / 100 : ℝ) * (50437 / 1250000) ^ 2 < (20678 / 100 : ℝ) * b1 ^ 2 := by
        gcongr
      linarith [hb2_sq.2]
    · rw [lt_div_iff₀ hb1_sq_pos]
      have hm : (34774 / 10 : ℝ) * b1 ^ 2 < (34774 / 10 : ℝ) * (201751 / 5000000) ^ 2 := by
        gcongr
      linarith [hb0_sq.1]
    · rw [div_lt_iff₀ hb1_sq_pos]
      have hm : (34776 / 10 : ℝ) * (50437 / 1250000) ^ 2 < (34776 / 10 : ℝ) * b1 ^ 2 := by
        gcongr
      linarith [hb0_sq.2]
  · refine ⟨by ring, ?_, ?_⟩
    · have hpi_lo : (31415926535 / 10 ^ 10 : ℝ) < Real.pi := by
        have hp := Real.pi_gt_d20; norm_num at hp ⊢; linarith
      have hpow : (31415926535 / 10 ^ 10 : ℝ) ^ 5 < Real.pi ^ 5 :=
        pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
      linarith
    · have hpi_hi : Real.pi < 31415926536 / 10 ^ 10 := by
        have hp := Real.pi_lt_d20; norm_num at hp ⊢; linarith
      have hpow : Real.pi ^ 5 < (31415926536 / 10 ^ 10 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ hpi_hi (Real.pi_pos.le) (by norm_num)
      linarith

/-! ## 3. Boyle–Turok Zero-Higgs `n₀ = 0` Theorem & Composite `SU(2)` Wedge Mechanism (`E149`) -/

/-- **Boyle–Turok Weyl Anomaly Zero-Higgs Theorem (`n₀ = 0`) & Composite `Ω(u,v)` Bridge (`E149`):**
1. Vacuum energy & both Weyl conformal anomalies (`c, a`) vanish simultaneously `iff` `n₀ = 0`,
   `n_{1/2} = 4 n₁`, and `n₀' = 3 n₁`.
2. Any elementary dimension-1 scalar Higgs doublet (`n₀ = 4`) is inconsistent with cancellation.
3. With Torus Physics `sin²θ_W = 3/8` (`N_c = 3 ⇒ n₁ = 12`) and `N_gen = 3` (`n_{1/2} = 48`),
   this uniquely forces `(n₀, n₁, n₀', n_{1/2}) = (0, 12, 36, 48)`.
4. Rather than adding fundamental Higgs scalars (`n₀ = 0`), the primordial `SU(2)` spinor pair
   forms a gauge-invariant charge-2 scalar wedge condensate `canonicalWedge u v` and absorbs all
   3 Goldstone modes on `S³` into unitary gauge `(0, v)`. -/
theorem boyle_turok_weyl_anomaly_zero_higgs_and_torus_mechanism :
    (∀ n₀ n_half n₁ n₀_dim0 : ℝ,
      (boyleTurokVac n₀ n_half n₁ n₀_dim0 = 0 ∧
       boyleTurokWeylC n₀ n_half n₁ n₀_dim0 = 0 ∧
       boyleTurokWeylA n₀ n_half n₁ n₀_dim0 = 0) ↔
      (n₀ = 0 ∧ n_half = 4 * n₁ ∧ n₀_dim0 = 3 * n₁)) ∧
    (∀ n_half n₁ n₀_dim0 : ℝ,
      ¬ (boyleTurokVac 4 n_half n₁ n₀_dim0 = 0 ∧
         boyleTurokWeylC 4 n_half n₁ n₀_dim0 = 0 ∧
         boyleTurokWeylA 4 n_half n₁ n₀_dim0 = 0)) ∧
    (∀ Nc N_gen n₀ n_half n₁ n₀_dim0 : ℝ,
      Nc / (2 * (Nc + 1)) = 3 / 8 →
      N_gen = 3 →
      n₁ = (Nc ^ 2 - 1) + (2 ^ 2 - 1) + 1 →
      n_half = 16 * N_gen →
      boyleTurokVac n₀ n_half n₁ n₀_dim0 = 0 →
      boyleTurokWeylC n₀ n_half n₁ n₀_dim0 = 0 →
      boyleTurokWeylA n₀ n_half n₁ n₀_dim0 = 0 →
      Nc = 3 ∧ n₀ = 0 ∧ n₁ = 12 ∧ n₀_dim0 = 36 ∧ n_half = 48) ∧
    ((∀ (a b : ℂ) (u v : ℂ × ℂ) (α : ℝ),
        ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 →
        TorusPhysics.Spec.canonicalWedge (akcjaSU2 a b u) (akcjaSU2 a b v) =
          TorusPhysics.Spec.canonicalWedge u v ∧
        TorusPhysics.Spec.canonicalWedge
            (Complex.exp (Complex.I * α) * u.1, Complex.exp (Complex.I * α) * u.2)
            (Complex.exp (Complex.I * α) * v.1, Complex.exp (Complex.I * α) * v.2) =
          Complex.exp (Complex.I * (2 * α)) * TorusPhysics.Spec.canonicalWedge u v) ∧
      (∀ (z₁ z₂ : ℂ) (v_vev : ℝ), 0 < v_vev → ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = v_vev ^ 2 →
        ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ akcjaSU2 a b (z₁, z₂) = (0, (v_vev : ℂ)))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro n₀ n_half n₁ n₀_dim0
    unfold boyleTurokVac boyleTurokWeylC boyleTurokWeylA
    constructor
    · rintro ⟨hv, hc, ha⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨hn0, hh, hd⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro n_half n₁ n₀_dim0 ⟨hv, hc, ha⟩
    unfold boyleTurokVac at hv
    unfold boyleTurokWeylC at hc
    unfold boyleTurokWeylA at ha
    linarith
  · intro Nc N_gen n₀ n_half n₁ n₀_dim0 hsin hNgen hn1 hnhalf hvac hc ha
    have hden : 2 * (Nc + 1) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hsin; norm_num at hsin
    have hNc1 : Nc + 1 ≠ 0 := fun h => hden (by linarith)
    have hNc : Nc = 3 := by
      field_simp [hNc1] at hsin; linarith
    have hn1_val : n₁ = 12 := by rw [hNc] at hn1; linarith
    have hnh_val : n_half = 48 := by rw [hNgen] at hnhalf; linarith
    unfold boyleTurokVac at hvac
    unfold boyleTurokWeylC at hc
    unfold boyleTurokWeylA at ha
    refine ⟨hNc, ?_, hn1_val, ?_, hnh_val⟩ <;> linarith
  · intro a b u v α hdet
    refine ⟨?_, ?_⟩
    · simpa [TorusPhysics.Spec.canonicalWedge, detSpinor] using
        (zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma a b hdet u v 1 0 zero_lt_one).1
    · have h2 : Complex.exp (Complex.I * α) * Complex.exp (Complex.I * α) =
          Complex.exp (Complex.I * (2 * α)) := by
        rw [← Complex.exp_add]; congr 1; ring
      dsimp only [TorusPhysics.Spec.canonicalWedge]
      linear_combination (u.1 * v.2 - u.2 * v.1) * h2
  · intro z₁ z₂ v_vev hv hnorm
    have hres := mechanizm_higgsa_dublet_su2_cechowanie_unitarne z₁ z₂ v_vev hv hnorm
    exact ⟨z₂ / (v_vev : ℂ), star z₁ / (v_vev : ℂ), hres.1, hres.2⟩

end TorusPhysics.KoideFromGeometryAndBoyleTurokHiggs
