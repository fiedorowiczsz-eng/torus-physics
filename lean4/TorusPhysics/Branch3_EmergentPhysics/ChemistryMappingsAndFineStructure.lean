/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import TorusPhysics.Branch3_EmergentPhysics.FourSpaceDiversityAndReferenceClock
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors
import LekcjaModulo.AtomyMendelejew
import LekcjaModulo.SilnikFizyczny
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Branch III — Pillar II Chemistry Mappings & Geometric Fine-Structure Constant `α`

Zero-Trust modular Lean 4 unit (`0 sorryAx`, `0` custom structures/inductives, Safeguard A clean)
formalizing the five Pillar II (Matter, Chemistry & Electroweak Geometry) discoveries from the
primordial coupled oscillator `(z₁, z₂) ∈ ℂ²`:

1. **`E142` (`Class I`) — Bidirectional Fock `ℝ³ ↔ S³ \ {S}` & Hopf / Kustaanheimo–Stiefel:**
   - Two-sided inverse `rzutFockaOdwrotny` to `AtomyMendelejew.rzutFockaS3`.
   - Eliminates `p₀` as a free parameter via Pauli's `SO(4)` Casimir energy `p₀ = m k / (ħ n)`.
   - Proves the Hopf radius `r = |z₁|² + |z₂|²` and Kustaanheimo–Stiefel 4-square quaternion
     identity transforming 3D `1/r` Coulomb motion into a linear 4D harmonic oscillator.
2. **`E143` (`Class I`) — Carbon `sp³` Hadamard `O(4)` Hybridization & `E137` Unification:**
   - Normalized `4 × 4` Hadamard matrix `sp3Hadamard ∈ O(4)` turns shell `n = 2` (`1 + 3 = 4`)
     into four equal tetrahedral bonds (`1/4 s`, `3/4 p`, sum `0`, pairwise cosine `-1/3`),
     matching `FourSpaceDiversityAndReferenceClock.tetrahedronBitCost` (`(3a/π) arccos(-1/3)`).
3. **`E144` (`Class III`) — First-Principles Madelung `(n + l, n)` & Universal Noble Gases:**
   - Derives `AtomyMendelejew.leKluczMadelunga` as an exact `iff` order from `S³` conformal
     degeneracy split by a finite core defect `ε > 0`, and proves the closed-form period
     capacities & cumulative noble-gas numbers (`2, 10, 18, 36, 54, 86, 118, 168, …`).
4. **`E145` (`Class I`) — Modular Clock `ℤ/Nℤ` → Hückel `4m + 2` Aromaticity vs `4m` Rings:**
   - Diagonalizes the cyclic Hückel tight-binding ring `ℤ/Nℤ` via discrete clock waves
     `α + 2β cos(2πk/N)` and separates closed-shell benzene (`N = 6`, `6α + 8β`, gap `2|β|`)
     from open-shell cyclobutadiene (`N = 4`, `4α + 4β`, `0` delocalization gain & `0` gap).
5. **`E146` (`Class III`) — Forced `j(1/5)` AGM `y*`, `invAlphaGeom` & `α = Z₀/(2 R_K)`:**
   - Proves convergence bounds for Gauss AGM (`agmReal`), certifies both the exact elliptic ratio
     `y* = K(4/5)/K(1/5) ∈ (1.3600, 1.3601)` and `invAlphaGeom (1/5) ∈ (137.049, 137.051)`, and
     proves the exact physical impedance law `α = Z₀ / (2 R_K)` with Bohr & Rydberg scaling.
-/

set_option autoImplicit false

namespace TorusPhysics.ChemistryMappingsAndFineStructure

open Complex Real Finset Matrix
open LekcjaModulo

/-! ## 1. Bidirectional Fock `ℝ³ ↔ S³ \ {S}` & Hopf / Kustaanheimo–Stiefel (`E142`) -/

/-- Inverse stereographic projection `S³ \ {S} → ℝ³` for `AtomyMendelejew.rzutFockaS3`. -/
noncomputable def rzutFockaOdwrotny (u : ℝ × ℝ × ℝ × ℝ) (p0 : ℝ) : ℝ × ℝ × ℝ :=
  let den := 1 + u.2.2.2
  (p0 * u.1 / den, p0 * u.2.1 / den, p0 * u.2.2.1 / den)

/-- Hopf radial distance `r = |z₁|² + |z₂|²` mapped from `(z₁, z₂) ∈ ℂ²`. -/
def hopfRadius (z₁ z₂ : ℂ) : ℝ :=
  Complex.normSq z₁ + Complex.normSq z₂

/-- Kustaanheimo–Stiefel 3D Cartesian coordinate map `(z₁, z₂) ∈ ℂ² → ℝ³`. -/
def hopfPos3 (z₁ z₂ : ℂ) : Fin 3 → ℝ
  | 0 => 2 * (z₁ * star z₂).re
  | 1 => 2 * (z₁ * star z₂).im
  | 2 => Complex.normSq z₁ - Complex.normSq z₂

/-- Kustaanheimo–Stiefel 3D lifted velocity `(z, w) ∈ ℂ² × ℂ² → ℝ³` (`2 ⟨w, σ z⟩`). -/
def ksVel3 (z₁ z₂ w₁ w₂ : ℂ) : Fin 3 → ℝ
  | 0 => 2 * (w₁ * star z₂ + z₁ * star w₂).re
  | 1 => 2 * (w₁ * star z₂ + z₁ * star w₂).im
  | 2 => 2 * ((w₁ * star z₁).re - (w₂ * star z₂).re)

/-- Kustaanheimo–Stiefel `U(1)` fiber bilinear gauge obstruction `2 Im(w₁ z̄₁ + w₂ z̄₂)`. -/
def ksFiberGauge (z₁ z₂ w₁ w₂ : ℂ) : ℝ :=
  2 * ((w₁ * star z₁).im + (w₂ * star z₂).im)

private lemma hopf_norm_sq_eq (z₁ z₂ : ℂ) :
    (hopfPos3 z₁ z₂ 0) ^ 2 + (hopfPos3 z₁ z₂ 1) ^ 2 + (hopfPos3 z₁ z₂ 2) ^ 2 =
      (hopfRadius z₁ z₂) ^ 2 := by
  dsimp only [hopfPos3, hopfRadius]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma ks_four_square_identity (z₁ z₂ w₁ w₂ : ℂ) :
    (ksVel3 z₁ z₂ w₁ w₂ 0) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 1) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 2) ^ 2 +
      (ksFiberGauge z₁ z₂ w₁ w₂) ^ 2 =
        4 * hopfRadius z₁ z₂ * (Complex.normSq w₁ + Complex.normSq w₂) := by
  dsimp only [ksVel3, ksFiberGauge, hopfRadius]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Bidirectional Fock `ℝ³ ↔ S³ \ {S}`, Casimir Scale Lock & Hopf–KS Coulomb Duality (`E142`):**
1. For any `p₀ ≠ 0`, `rzutFockaOdwrotny` is a two-sided inverse to `AtomyMendelejew.rzutFockaS3`
   on all of `ℝ³` and `S³ \ {u₄ = -1}`.
2. Pauli's `SO(4)` energy eigenvalue locks the momentum scale to `p₀ = m k / (ħ n)`.
3. The Kustaanheimo–Stiefel / Hopf projection maps `3D` `1/r` Coulomb dynamics (in the `U(1)`
   gauge slice `ksFiberGauge = 0`) equivalently to a linear `4D` harmonic oscillator on `ℂ²`. -/
theorem fock_stereographic_bijection_and_hopf_ks_coulomb :
    (∀ (p : ℝ × ℝ × ℝ) (p0 : ℝ), p0 ≠ 0 →
      1 + (AtomyMendelejew.rzutFockaS3 p p0).2.2.2 ≠ 0 ∧
      rzutFockaOdwrotny (AtomyMendelejew.rzutFockaS3 p p0) p0 = p) ∧
    (∀ (u : ℝ × ℝ × ℝ × ℝ) (p0 : ℝ), p0 ≠ 0 →
      u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2 = 1 →
      1 + u.2.2.2 ≠ 0 →
      AtomyMendelejew.rzutFockaS3 (rzutFockaOdwrotny u p0) p0 = u) ∧
    (∀ (p0 m k ħ : ℝ) (n : ℕ), 0 < p0 → 0 < m → 0 < k → 0 < ħ → 0 < n →
      (p0 ^ 2 = -2 * m * (-(m * k ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2)) ↔
        p0 = (m * k) / (ħ * (n : ℝ)))) ∧
    (∀ (z₁ z₂ w₁ w₂ : ℂ),
      (hopfPos3 z₁ z₂ 0) ^ 2 + (hopfPos3 z₁ z₂ 1) ^ 2 + (hopfPos3 z₁ z₂ 2) ^ 2 =
        (hopfRadius z₁ z₂) ^ 2 ∧
      (ksVel3 z₁ z₂ w₁ w₂ 0) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 1) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 2) ^ 2 +
        (ksFiberGauge z₁ z₂ w₁ w₂) ^ 2 =
          4 * hopfRadius z₁ z₂ * (Complex.normSq w₁ + Complex.normSq w₂)) ∧
    (∀ (z₁ z₂ w₁ w₂ : ℂ) (m k E : ℝ),
      0 < hopfRadius z₁ z₂ → ksFiberGauge z₁ z₂ w₁ w₂ = 0 →
      ((1 / 2 : ℝ) * m *
          (((ksVel3 z₁ z₂ w₁ w₂ 0 / hopfRadius z₁ z₂) ^ 2) +
           ((ksVel3 z₁ z₂ w₁ w₂ 1 / hopfRadius z₁ z₂) ^ 2) +
           ((ksVel3 z₁ z₂ w₁ w₂ 2 / hopfRadius z₁ z₂) ^ 2)) - k / hopfRadius z₁ z₂ = E ↔
        2 * m * (Complex.normSq w₁ + Complex.normSq w₂) -
          E * (Complex.normSq z₁ + Complex.normSq z₂) = k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p p0 hp0
    rcases p with ⟨px, py, pz⟩
    unfold AtomyMendelejew.rzutFockaS3 rzutFockaOdwrotny
    dsimp only
    have hp0_sq : 0 < p0 ^ 2 := sq_pos_of_ne_zero hp0
    have hd_pos : 0 < p0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 := by positivity
    have hd : p0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 ≠ 0 := hd_pos.ne'
    have hden_eq : 1 + (p0 ^ 2 - (px ^ 2 + py ^ 2 + pz ^ 2)) /
        (p0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) =
        (2 * p0 ^ 2) / (p0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) := by
      field_simp [hd]; ring
    have hden_ne : 1 + (p0 ^ 2 - (px ^ 2 + py ^ 2 + pz ^ 2)) /
        (p0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) ≠ 0 := by
      rw [hden_eq]; positivity
    refine ⟨hden_ne, ?_⟩
    rw [hden_eq]
    ext <;> dsimp only
    · field_simp [hd, hp0]
    · field_simp [hd, hp0]
    · field_simp [hd, hp0]
  · intro u p0 hp0 hu h1u
    rcases u with ⟨u1, u2, u3, u4⟩
    dsimp only at hu h1u ⊢
    unfold rzutFockaOdwrotny AtomyMendelejew.rzutFockaS3
    dsimp only
    have hden_sq_pos : 0 < (1 + u4) ^ 2 := sq_pos_of_ne_zero h1u
    have hp0_sq : 0 < p0 ^ 2 := sq_pos_of_ne_zero hp0
    have hd_eq : p0 ^ 2 + (p0 * u1 / (1 + u4)) ^ 2 + (p0 * u2 / (1 + u4)) ^ 2 +
        (p0 * u3 / (1 + u4)) ^ 2 = (2 * p0 ^ 2) / (1 + u4) := by
      field_simp [h1u]
      linarith [hu]
    have hd_pos : 0 < (2 * p0 ^ 2) / (1 + u4) := by
      rw [← hd_eq]
      positivity
    have hd : (2 * p0 ^ 2) / (1 + u4) ≠ 0 := hd_pos.ne'
    rw [hd_eq]
    ext <;> dsimp only
    · field_simp [hp0, h1u]
    · field_simp [hp0, h1u]
    · field_simp [hp0, h1u]
    · field_simp [hp0, h1u]
      linarith [hu]
  · intro p0 m k ħ n hp0 hm hk hħ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrhs_pos : 0 < (m * k) / (ħ * (n : ℝ)) := by positivity
    have hid : -2 * m * (-(m * k ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2)) =
        ((m * k) / (ħ * (n : ℝ))) ^ 2 := by
      field_simp [hħ.ne', hn_pos.ne']
    rw [hid]
    constructor
    · intro hsq
      have hdiff : (p0 - (m * k) / (ħ * (n : ℝ))) * (p0 + (m * k) / (ħ * (n : ℝ))) = 0 := by
        linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · linarith
      · exfalso; linarith
    · intro heq; rw [heq]
  · intro z₁ z₂ w₁ w₂
    exact ⟨hopf_norm_sq_eq z₁ z₂, ks_four_square_identity z₁ z₂ w₁ w₂⟩
  · intro z₁ z₂ w₁ w₂ m k E hr hgauge
    have hfour := ks_four_square_identity z₁ z₂ w₁ w₂
    rw [hgauge] at hfour
    have hfour' :
        (ksVel3 z₁ z₂ w₁ w₂ 0) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 1) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 2) ^ 2 =
          4 * hopfRadius z₁ z₂ * (Complex.normSq w₁ + Complex.normSq w₂) := by
      linarith
    have hr_ne : hopfRadius z₁ z₂ ≠ 0 := hr.ne'
    have hkin :
        (1 / 2 : ℝ) * m *
            (((ksVel3 z₁ z₂ w₁ w₂ 0 / hopfRadius z₁ z₂) ^ 2) +
             ((ksVel3 z₁ z₂ w₁ w₂ 1 / hopfRadius z₁ z₂) ^ 2) +
             ((ksVel3 z₁ z₂ w₁ w₂ 2 / hopfRadius z₁ z₂) ^ 2)) =
          (2 * m * (Complex.normSq w₁ + Complex.normSq w₂)) / hopfRadius z₁ z₂ := by
      have hsum :
          (ksVel3 z₁ z₂ w₁ w₂ 0 / hopfRadius z₁ z₂) ^ 2 +
            (ksVel3 z₁ z₂ w₁ w₂ 1 / hopfRadius z₁ z₂) ^ 2 +
            (ksVel3 z₁ z₂ w₁ w₂ 2 / hopfRadius z₁ z₂) ^ 2 =
            ((ksVel3 z₁ z₂ w₁ w₂ 0) ^ 2 + (ksVel3 z₁ z₂ w₁ w₂ 1) ^ 2 +
              (ksVel3 z₁ z₂ w₁ w₂ 2) ^ 2) / (hopfRadius z₁ z₂) ^ 2 := by ring
      rw [hsum, hfour']
      field_simp [hr_ne]
      ring
    rw [hkin]
    unfold hopfRadius at *
    rw [sub_div' hr_ne, div_mul_cancel₀ _ hr_ne, div_eq_iff hr_ne]
    constructor <;> intro h <;> linarith

/-! ## 2. Carbon `sp³` Hadamard `O(4)` Hybridization & `E137` Unification (`E143`) -/

/-- Orthogonal `4 × 4` Hadamard hybridization matrix `½ H₄ ∈ O(4)` on shell `n = 2`. -/
noncomputable def sp3Hadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 => (1 : ℝ) / 2
    | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 3 => (1 : ℝ) / 2
    | _, _ => -(1 : ℝ) / 2

/-- Four normalized `sp³` unit bond direction vectors in `ℝ³` projected from `sp3Hadamard`. -/
noncomputable def sp3Dir (i : Fin 4) : Fin 3 → ℝ :=
  fun c => (2 / Real.sqrt 3) * sp3Hadamard i c.succ

private lemma sp3Dir_dot_diag (i : Fin 4) : sp3Dir i ⬝ᵥ sp3Dir i = 1 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases i <;>
    · simp only [dotProduct, sp3Dir, sp3Hadamard, Matrix.of_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      field_simp [hs3_ne]
      rw [hs3_sq]
      norm_num

private lemma sp3Dir_dot_offdiag {i j : Fin 4} (hij : i ≠ j) :
    sp3Dir i ⬝ᵥ sp3Dir j = -1 / 3 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals
    simp only [dotProduct, sp3Dir, sp3Hadamard, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    field_simp [hs3_ne]
    rw [hs3_sq]
    norm_num

/-- **Carbon `sp³` Hadamard `O(4)` Hybridization & `E137` Unification (`E143`):**
1. Shell `n = 2` contains `1` `s`-state (`l = 0`) + `3` `p`-states (`l = 1`) (`4` valence axes).
2. `sp3Hadamard ∈ O(4)` mixes them orthogonally with uniform `1/4` `s` and `3/4` `p` weight.
3. The four `sp3Dir` bond rays are unit vectors, sum to `0`, have pairwise dot product `-1/3`,
   and reproduce the exact `E137` tetrahedral bit-sharing cost `(3a/π) arccos(-1/3)`. -/
theorem sp3_hadamard_hybridization_and_tetrahedral_angle :
    (∑ l ∈ Finset.range 2, (2 * l + 1) = 1 + 3) ∧
    (sp3Hadamard.transpose * sp3Hadamard = 1 ∧ sp3Hadamard * sp3Hadamard.transpose = 1) ∧
    (∀ i : Fin 4,
      (sp3Hadamard i 0) ^ 2 = 1 / 4 ∧
      (sp3Hadamard i 1) ^ 2 + (sp3Hadamard i 2) ^ 2 + (sp3Hadamard i 3) ^ 2 = 3 / 4) ∧
    (∀ i : Fin 4, sp3Dir i ⬝ᵥ sp3Dir i = 1) ∧
    (∑ i : Fin 4, sp3Dir i = 0) ∧
    (∀ i j : Fin 4, i ≠ j → sp3Dir i ⬝ᵥ sp3Dir j = -1 / 3) ∧
    (∀ (a : ℝ) (i j : Fin 4), i ≠ j →
      (3 * a / Real.pi) * Real.arccos (sp3Dir i ⬝ᵥ sp3Dir j) =
        FourSpaceDiversityAndReferenceClock.tetrahedronBitCost a) := by
  refine ⟨by decide, ⟨?_, ?_⟩, ?_, sp3Dir_dot_diag, ?_, fun _ _ hij => sp3Dir_dot_offdiag hij, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sp3Hadamard, Matrix.mul_apply, Function.swap, Fin.sum_univ_four] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sp3Hadamard, Matrix.mul_apply, Function.swap, Fin.sum_univ_four] <;> norm_num
  · intro i
    fin_cases i <;> simp [sp3Hadamard] <;> norm_num
  · ext c
    fin_cases c <;>
      simp [sp3Dir, sp3Hadamard, Fin.sum_univ_four] <;> ring
  · intro a i j hij
    rw [sp3Dir_dot_offdiag hij]
    rfl

/-! ## 3. First-Principles Madelung `(n + l, n)` & Universal Noble Gases (`E144`) -/

/-- Conformal `S³` shell energy `−1/(n + l)²` split by core defect `ε n / (n + l)⁴` (`ε > 0`). -/
noncomputable def s3CoreSubshellEnergy (ε : ℝ) (s : AtomyMendelejew.Podpowloka) : ℝ :=
  -1 / ((s.1 + s.2 : ℕ) : ℝ) ^ 2 + ε * (s.1 : ℝ) / ((s.1 + s.2 : ℕ) : ℝ) ^ 4

/-- Period capacity formula `2 ⌊(k + 2)/2⌋²` (`2, 8, 8, 18, 18, 32, 32, 50, …`). -/
def periodCapacity (k : ℕ) : ℕ :=
  2 * ((k + 2) / 2) ^ 2

private lemma period_sum_three_add_six (m : ℕ) :
    (3 * ∑ j ∈ Finset.range (2 * m + 1), periodCapacity (j + 1) + 6 =
      2 * (m + 1) * (m + 2) * (2 * m + 3)) ∧
    (3 * ∑ j ∈ Finset.range (2 * (m + 1)), periodCapacity (j + 1) + 6 =
      2 * (m + 1) * (m + 2) * (2 * m + 3) + 6 * (m + 2) ^ 2) := by
  have hcap_odd : ∀ r : ℕ, periodCapacity (2 * r + 1) = 2 * (r + 1) ^ 2 := fun r => by
    unfold periodCapacity; rw [show (2 * r + 1 + 2) / 2 = r + 1 by omega]
  have hcap_even : ∀ r : ℕ, periodCapacity (2 * r + 2) = 2 * (r + 2) ^ 2 := fun r => by
    unfold periodCapacity; rw [show (2 * r + 2 + 2) / 2 = r + 2 by omega]
  have h_all : ∀ k : ℕ,
      3 * ∑ j ∈ Finset.range (2 * k + 1), periodCapacity (j + 1) + 6 =
        2 * (k + 1) * (k + 2) * (2 * k + 3) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      change 3 * periodCapacity (2 * 0 + 1) + 6 = 2 * 1 * 2 * 3
      rw [hcap_odd 0]; norm_num
    | succ r ih =>
      calc
        3 * ∑ j ∈ Finset.range (2 * (r + 1) + 1), periodCapacity (j + 1) + 6
            = (3 * ∑ j ∈ Finset.range (2 * r + 1), periodCapacity (j + 1) + 6) +
                3 * periodCapacity (2 * r + 2) + 3 * periodCapacity (2 * (r + 1) + 1) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by ring, Finset.sum_range_succ,
            show 2 * r + 2 = (2 * r + 1) + 1 by ring, Finset.sum_range_succ]
          ring
        _ = 2 * (r + 1) * (r + 2) * (2 * r + 3) +
              3 * (2 * (r + 2) ^ 2) + 3 * (2 * (r + 1 + 1) ^ 2) := by
          rw [ih, hcap_even r, hcap_odd (r + 1)]
        _ = 2 * (r + 1 + 1) * (r + 1 + 2) * (2 * (r + 1) + 3) := by ring
  refine ⟨h_all m, ?_⟩
  calc
    3 * ∑ j ∈ Finset.range (2 * (m + 1)), periodCapacity (j + 1) + 6
        = (3 * ∑ j ∈ Finset.range (2 * m + 1), periodCapacity (j + 1) + 6) +
            3 * periodCapacity (2 * m + 2) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ]
      ring
    _ = 2 * (m + 1) * (m + 2) * (2 * m + 3) + 6 * (m + 2) ^ 2 := by
      rw [h_all m, hcap_even m]; ring

/-- **First-Principles Madelung `(n + l, n)` & Universal Noble-Gas Closure (`E144`):**
1. For EVERY shell ceiling `B : ℕ`, EVERY small finite core scale `0 < ε ≤ 1 / B⁵`, and EVERY pair
   of valid subshells `a, b`, `s3CoreSubshellEnergy ε a ≤ s3CoreSubshellEnergy ε b`
   holds **if and only if** `AtomyMendelejew.leKluczMadelunga a b = true`.
2. Every period `k`'s cumulative subshell sum equals `2 ⌊(k+2)/2⌋²`.
3. Closed-form cumulative noble-gas formula for ALL periods (`2, 10, 18, 36, 54, 86, 118, 168`). -/
theorem madelung_from_s3_core_defect_and_all_periods :
    (∀ (B : ℕ) (ε : ℝ) (a b : AtomyMendelejew.Podpowloka),
      0 < ε → ε ≤ 1 / (B : ℝ) ^ 5 →
      1 ≤ a.1 → a.1 + a.2 ≤ B → 1 ≤ b.1 → b.1 + b.2 ≤ B →
      (s3CoreSubshellEnergy ε a ≤ s3CoreSubshellEnergy ε b ↔
        AtomyMendelejew.leKluczMadelunga a b = true)) ∧
    (∀ k : ℕ, ∑ l ∈ Finset.range (k / 2 + 1), 2 * (2 * l + 1) = periodCapacity k) ∧
    (∀ m : ℕ,
      ∑ j ∈ Finset.range (2 * m + 1), periodCapacity (j + 1) =
        (2 * (m + 1) * (m + 2) * (2 * m + 3) - 6) / 3 ∧
      ∑ j ∈ Finset.range (2 * (m + 1)), periodCapacity (j + 1) =
        (2 * (m + 1) * (m + 2) * (2 * m + 3) + 6 * (m + 2) ^ 2 - 6) / 3) ∧
    (([1, 2, 3, 4, 5, 6, 7] : List ℕ).map (fun K => ∑ j ∈ Finset.range K, periodCapacity (j + 1)) =
      AtomyMendelejew.sumyCzesciowe 0 AtomyMendelejew.dlugosciOkresow ∧
     ∑ j ∈ Finset.range 8, periodCapacity (j + 1) = 168) := by
  refine ⟨?_, ?_, ?_, ⟨by decide, by decide⟩⟩
  · intro B ε a b hε_pos hε_le ha1 haB hb1 hbB
    set sa : ℕ := a.1 + a.2
    set sb : ℕ := b.1 + b.2
    have hsa_ge : 1 ≤ sa := le_trans ha1 (Nat.le_add_right _ _)
    have hsb_ge : 1 ≤ sb := le_trans hb1 (Nat.le_add_right _ _)
    have hsa_pos : (0 : ℝ) < (sa : ℝ) := Nat.cast_pos.mpr hsa_ge
    have hsb_pos : (0 : ℝ) < (sb : ℝ) := Nat.cast_pos.mpr hsb_ge
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (le_trans hsa_ge haB)
    have hsep : ∀ {x y x1 : ℕ}, 1 ≤ x → x < y → 1 ≤ x1 → x1 ≤ x → y ≤ B →
        s3CoreSubshellEnergy ε (x1, x - x1) < -1 / (y : ℝ) ^ 2 := by
      intro x y x1 hx1 hxy hx1_1 hx1_x hyB
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_leB : (x : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans hxy.le hyB
      have hy_leB : (y : ℝ) ≤ (B : ℝ) := by exact_mod_cast hyB
      have hxy_add : (x + 1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
      have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      have hy2_sub : (3 : ℝ) ≤ (y : ℝ) ^ 2 - (x : ℝ) ^ 2 := by nlinarith
      have hgap : (3 : ℝ) / (B : ℝ) ^ 4 ≤ 1 / (x : ℝ) ^ 2 - 1 / (y : ℝ) ^ 2 := by
        rw [div_sub_div _ _ (sq_pos_of_pos hx_pos).ne' (sq_pos_of_pos hy_pos).ne',
          one_mul, mul_one]
        have hden : (x : ℝ) ^ 2 * (y : ℝ) ^ 2 ≤ (B : ℝ) ^ 4 := by
          have hx2 : (x : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith
          have hy2 : (y : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith
          nlinarith
        exact div_le_div₀ (by positivity) hy2_sub (by positivity) hden
      have hcorr_le : ε * (x1 : ℝ) / ((x1 + (x - x1) : ℕ) : ℝ) ^ 4 ≤ 1 / (B : ℝ) ^ 4 := by
        have hsum_eq : x1 + (x - x1) = x := Nat.add_sub_cancel' hx1_x
        rw [hsum_eq]
        have hx1_leB : (x1 : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast le_trans hx1_x (le_trans hxy.le hyB)
        have hnum : ε * (x1 : ℝ) ≤ (1 / (B : ℝ) ^ 5) * (B : ℝ) :=
          mul_le_mul hε_le hx1_leB (Nat.cast_nonneg _) (by positivity)
        have hnum2 : (1 / (B : ℝ) ^ 5) * (B : ℝ) = 1 / (B : ℝ) ^ 4 := by
          field_simp [hB_pos.ne']
        have hden : (1 : ℝ) ≤ (x : ℝ) ^ 4 := one_le_pow₀ hx_ge1
        have hdiv : ε * (x1 : ℝ) / (x : ℝ) ^ 4 ≤ ε * (x1 : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        linarith
      have h3gt1 : (1 : ℝ) / (B : ℝ) ^ 4 < (3 : ℝ) / (B : ℝ) ^ 4 :=
        div_lt_div_of_pos_right (by norm_num) (pow_pos hB_pos 4)
      unfold s3CoreSubshellEnergy
      dsimp only
      have hsum_eq : x1 + (x - x1) = x := Nat.add_sub_cancel' hx1_x
      rw [hsum_eq] at hcorr_le ⊢
      rw [neg_div, neg_div]
      linarith
    rcases lt_trichotomy sa sb with hlt | heq | hgt
    · have ha_eq : a = (a.1, sa - a.1) := by ext <;> [rfl; omega]
      have hlt_b : s3CoreSubshellEnergy ε a < s3CoreSubshellEnergy ε b := by
        have h1 := hsep hsa_ge hlt ha1 (Nat.le_add_right _ _) hbB
        rw [← ha_eq] at h1
        have h2 : 0 ≤ ε * (b.1 : ℝ) / ((sb : ℕ) : ℝ) ^ 4 := by positivity
        have h3 : -1 / (sb : ℝ) ^ 2 ≤ s3CoreSubshellEnergy ε b := by
          unfold s3CoreSubshellEnergy; linarith
        linarith
      have hm_true : AtomyMendelejew.leKluczMadelunga a b = true := by
        unfold AtomyMendelejew.leKluczMadelunga
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hlt
      exact ⟨fun _ => hm_true, fun _ => hlt_b.le⟩
    · unfold s3CoreSubshellEnergy
      change -1 / (sa : ℝ) ^ 2 + ε * (a.1 : ℝ) / (sa : ℝ) ^ 4 ≤
          -1 / (sb : ℝ) ^ 2 + ε * (b.1 : ℝ) / (sb : ℝ) ^ 4 ↔
        AtomyMendelejew.leKluczMadelunga a b = true
      rw [heq]
      have hc : (0 : ℝ) < ε / (sb : ℝ) ^ 4 := div_pos hε_pos (pow_pos hsb_pos 4)
      have hle_iff :
          -1 / (sb : ℝ) ^ 2 + ε * (a.1 : ℝ) / (sb : ℝ) ^ 4 ≤
              -1 / (sb : ℝ) ^ 2 + ε * (b.1 : ℝ) / (sb : ℝ) ^ 4 ↔ a.1 ≤ b.1 := by
        have hid1 : ε * (a.1 : ℝ) / (sb : ℝ) ^ 4 = (ε / (sb : ℝ) ^ 4) * (a.1 : ℝ) := by ring
        have hid2 : ε * (b.1 : ℝ) / (sb : ℝ) ^ 4 = (ε / (sb : ℝ) ^ 4) * (b.1 : ℝ) := by ring
        rw [add_le_add_iff_left, hid1, hid2, mul_le_mul_iff_right₀ hc]
        exact Nat.cast_le
      rw [hle_iff]
      unfold AtomyMendelejew.leKluczMadelunga
      have hneq : ¬ (sa < sb) := by omega
      simp [sa, sb, heq]
    · have hb_eq : b = (b.1, sb - b.1) := by ext <;> [rfl; omega]
      have hlt_a : s3CoreSubshellEnergy ε b < s3CoreSubshellEnergy ε a := by
        have h1 := hsep hsb_ge hgt hb1 (Nat.le_add_right _ _) haB
        rw [← hb_eq] at h1
        have h2 : 0 ≤ ε * (a.1 : ℝ) / ((sa : ℕ) : ℝ) ^ 4 := by positivity
        have h3 : -1 / (sa : ℝ) ^ 2 ≤ s3CoreSubshellEnergy ε a := by
          unfold s3CoreSubshellEnergy; linarith
        linarith
      have hm_false : AtomyMendelejew.leKluczMadelunga a b = false := by
        unfold AtomyMendelejew.leKluczMadelunga
        have h1 : ¬ (a.1 + a.2 < b.1 + b.2) := by omega
        have h2 : ¬ (a.1 + a.2 = b.1 + b.2) := by omega
        simp [h1, h2]
      exact ⟨fun hle => False.elim ((not_le_of_gt hlt_a) hle),
        fun ht => by rw [hm_false] at ht; contradiction⟩
  · intro k
    calc
      ∑ l ∈ Finset.range (k / 2 + 1), 2 * (2 * l + 1)
          = 2 * ∑ l ∈ Finset.range (k / 2 + 1), (2 * l + 1) := by rw [← Finset.mul_sum]
      _ = 2 * (k / 2 + 1) ^ 2 := by rw [AtomyMendelejew.liczba_orbitali_S3_eq_kwadrat]
      _ = periodCapacity k := by
        unfold periodCapacity
        congr 2
        omega
  · intro m
    rcases period_sum_three_add_six m with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
    · rw [← h2, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

/-! ## 4. Modular Clock `ℤ/Nℤ` → Cyclic Hückel Spectrum `2 cos(2πk/N)` (`E145`) -/

/-- Nearest-neighbor cyclic Hückel tight-binding Hamiltonian on the discrete clock ring `ZMod N`. -/
def huckelHamiltonian (N : ℕ) [NeZero N] (α β : ℂ) (ψ : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  α * ψ j + β * (ψ (j + 1) + ψ (j - 1))

/-- Discrete modular clock eigenstate `exp(2π i k j / N)` on `ZMod N`. -/
noncomputable def clockWave (N : ℕ) [NeZero N] (k : ℤ) (j : ZMod N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ))

/-- Exact cyclic Hückel energy eigenvalue `α + 2β cos(2πk / N)`. -/
noncomputable def huckelEigenvalue (N : ℕ) (α β : ℝ) (k : ℤ) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))

private lemma clockWave_shift_succ (N : ℕ) [NeZero N] (k : ℤ) (j : ZMod N) :
    clockWave N k (j + 1) =
      clockWave N k j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases eq_or_ne N 1 with rfl | hN1
  · have hj0 : j = 0 := Subsingleton.elim j 0
    have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    subst hj0
    simp only [clockWave, zero_add, h10, ZMod.val_zero, CharP.cast_eq_zero, mul_zero,
      Complex.exp_zero, one_mul, Nat.cast_one, div_one]
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  · have hN_gt1 : 1 < N := lt_of_le_of_ne hN_pos (Ne.symm hN1)
    have : Fact (1 < N) := ⟨hN_gt1⟩
    have hval1 : (1 : ZMod N).val = 1 := ZMod.val_one N
    have hmod : (j + 1).val = (j.val + 1) % N := by rw [ZMod.val_add, hval1]
    have hdiv : (j + 1).val + ((j.val + 1) / N) * N = j.val + 1 := by
      rw [hmod]
      exact Nat.mod_add_div' (j.val + 1) N
    set q : ℕ := (j.val + 1) / N
    have hcast : (((j + 1).val : ℂ)) = (j.val : ℂ) + 1 - (q : ℂ) * (N : ℂ) := by
      have h1 : (((j + 1).val : ℂ)) + (q : ℂ) * (N : ℂ) = (j.val : ℂ) + 1 := by
        exact_mod_cast hdiv
      linear_combination h1
    unfold clockWave
    rw [hcast]
    have hexp_split :
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j.val : ℂ) + 1 - (q : ℂ) * (N : ℂ)) /
            (N : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) +
            (((-(k * (q : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      field_simp [hN_ne]
      push_cast
      ring
    rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

/-- **Modular Clock `ℤ/Nℤ` → Hückel `α + 2β cos(2πk/N)` & `4m + 2` Aromaticity vs `4m` (`E145`):**
1. Every modular wave `clockWave N k` on `ZMod N` is an exact eigenstate of `huckelHamiltonian N`
   with real eigenvalue `α + 2β cos(2πk/N)` and degenerate conjugate modes `k ↔ −k`.
2. In a closed conjugated π-ring (`β < 0`), benzene (`N = 6`) gives total π-energy `6α + 8β`,
   stabilization gain `2|β| > 0`, and positive gap `2|β|`, whereas cyclobutadiene (`N = 4`)
   has `0` stabilization over `2` ethylenes and `0` HOMO–LUMO gap. -/
theorem huckel_modular_clock_spectrum_and_4m2_aromaticity :
    (∀ (N : ℕ) [NeZero N] (α β : ℝ) (k : ℤ) (j : ZMod N),
      huckelHamiltonian N (α : ℂ) (β : ℂ) (clockWave N k) j =
        ((huckelEigenvalue N α β k : ℝ) : ℂ) * clockWave N k j) ∧
    (∀ (N : ℕ) (α β : ℝ) (k : ℤ),
      huckelEigenvalue N α β (-k) = huckelEigenvalue N α β k) ∧
    (∀ (α β : ℝ), β < 0 →
      (2 * huckelEigenvalue 6 α β 0 + 2 * huckelEigenvalue 6 α β 1 +
          2 * huckelEigenvalue 6 α β (-1) = 6 * α + 8 * β ∧
        (6 * α + 8 * β) - 3 * (2 * α + 2 * β) = 2 * β ∧ 2 * β < 0 ∧
        huckelEigenvalue 6 α β 2 - huckelEigenvalue 6 α β 1 = -2 * β ∧ 0 < -2 * β) ∧
      (2 * huckelEigenvalue 4 α β 0 + huckelEigenvalue 4 α β 1 +
          huckelEigenvalue 4 α β (-1) = 4 * α + 4 * β ∧
        (4 * α + 4 * β) - 2 * (2 * α + 2 * β) = 0 ∧
        huckelEigenvalue 4 α β 1 - huckelEigenvalue 4 α β (-1) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N _ α β k j
    have hs1 := clockWave_shift_succ N k j
    have hs0 := clockWave_shift_succ N k (j - 1)
    rw [sub_add_cancel] at hs0
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))
    have hζ_inv : clockWave N k (j - 1) =
        clockWave N k j * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))) := by
      have hmul := congrArg
        (· * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)))) hs0
      calc
        clockWave N k (j - 1) = clockWave N k (j - 1) *
            (ζ * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)))) := by
          dsimp only [ζ]
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = clockWave N k j *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))) := by
          rw [← mul_assoc]; exact hmul.symm
    have hsum_cos :
        ζ + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))) =
          ((2 * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      dsimp only [ζ]
      rw [harg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos]
      push_cast; ring
    unfold huckelHamiltonian huckelEigenvalue
    rw [hs1, hζ_inv]
    calc
      (α : ℂ) * clockWave N k j +
          (β : ℂ) * (clockWave N k j * ζ +
            clockWave N k j *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))))
          = ((α : ℂ) + (β : ℂ) * (ζ +
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))))) *
              clockWave N k j := by ring
      _ = (((α + 2 * β * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
              clockWave N k j := by
        rw [hsum_cos]; push_cast; ring
  · intro N α β k
    unfold huckelEigenvalue
    have hneg : 2 * Real.pi * ((-k : ℤ) : ℝ) / (N : ℝ) =
        -(2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      push_cast; ring
    rw [hneg, Real.cos_neg]
  · intro α β hβ
    have hc6_0 : Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 := by
      norm_num
    have hc6_1 : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 / 2 := by
      rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by norm_num; ring]
      exact Real.cos_pi_div_three
    have hc6_n1 : Real.cos (2 * Real.pi * ((-1 : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 / 2 := by
      rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) = -(Real.pi / 3) by norm_num; ring,
        Real.cos_neg]
      exact Real.cos_pi_div_three
    have hc6_2 : Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) = -1 / 2 := by
      rw [show 2 * Real.pi * ((2 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
            norm_num; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hc4_0 : Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 := by
      norm_num
    have hc4_1 : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by
      rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring]
      exact Real.cos_pi_div_two
    have hc4_n1 : Real.cos (2 * Real.pi * ((-1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by
      rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = -(Real.pi / 2) by norm_num; ring,
        Real.cos_neg]
      exact Real.cos_pi_div_two
    unfold huckelEigenvalue
    refine ⟨⟨?_, by ring, by linarith, ?_, by linarith⟩, ⟨?_, by ring, ?_⟩⟩
    · rw [hc6_0, hc6_1, hc6_n1]; ring
    · rw [hc6_2, hc6_1]; ring
    · rw [hc4_0, hc4_1, hc4_n1]; ring
    · rw [hc4_1, hc4_n1]; ring

/-! ## 5. Forced Holonomy `j(1/5)` Gauss AGM Aspect `y*`, `α⁻¹` & `α = Z₀ / (2 R_K)` (`E146`) -/

/-- One Gauss arithmetic-geometric mean step `(a, b) ↦ ((a+b)/2, √(ab))`. -/
noncomputable def agmStep (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- `n`-th Gauss arithmetic-geometric mean iterate starting from `(a₀, b₀)`. -/
noncomputable def agmIter (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | n + 1 => agmStep (agmIter a₀ b₀ n)

/-- Gauss arithmetic-geometric mean limit `M(a₀, b₀) = ⨆ n, bₙ` for `0 < b₀ ≤ a₀`. -/
noncomputable def agmReal (a₀ b₀ : ℝ) : ℝ :=
  ⨆ n : ℕ, (agmIter a₀ b₀ n).2

/-- Complete elliptic integral of the first kind `K(m) = π / (2 M(1, √(1 - m)))`. -/
noncomputable def ellipticK (m : ℝ) : ℝ :=
  Real.pi / (2 * agmReal 1 (Real.sqrt (1 - m)))

/-- Modular cell aspect ratio `y*(m) = K(1 - m) / K(m)`. -/
noncomputable def torusAspectY (m : ℝ) : ℝ :=
  ellipticK (1 - m) / ellipticK m

/-- Modular phase-tunneling nome `q(m) = exp(-π y*(m))`. -/
noncomputable def torusNomeQ (m : ℝ) : ℝ :=
  Real.exp (-Real.pi * torusAspectY m)

/-- Geometric inverse fine-structure law `α_geom⁻¹(m) = y*(m) / (q/√2 + q²/3)`. -/
noncomputable def invAlphaGeom (m : ℝ) : ℝ :=
  torusAspectY m / (torusNomeQ m / Real.sqrt 2 + (torusNomeQ m) ^ 2 / 3)

private lemma agmIter_inv {a₀ b₀ : ℝ} (hb0 : 0 < b₀) (hba : b₀ ≤ a₀) :
    ∀ n : ℕ, 0 < (agmIter a₀ b₀ n).2 ∧ (agmIter a₀ b₀ n).2 ≤ (agmIter a₀ b₀ n).1 ∧
      (agmIter a₀ b₀ n).1 - (agmIter a₀ b₀ n).2 ≤ (a₀ - b₀) / 2 ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨hb0, hba, ?_⟩
    simp [agmIter]
  | succ k ih =>
    rcases ih with ⟨hb_pos, hba_k, hgap⟩
    set ak := (agmIter a₀ b₀ k).1
    set bk := (agmIter a₀ b₀ k).2
    have ha_pos : 0 < ak := lt_of_lt_of_le hb_pos hba_k
    have hab_pos : 0 < ak * bk := mul_pos ha_pos hb_pos
    have hsqrt_pos : 0 < Real.sqrt (ak * bk) := Real.sqrt_pos.mpr hab_pos
    have hsq : Real.sqrt (ak * bk) ^ 2 = ak * bk := Real.sq_sqrt hab_pos.le
    have ham_gm : Real.sqrt (ak * bk) ≤ (ak + bk) / 2 := by
      have hnn : 0 ≤ (ak - bk) ^ 2 := sq_nonneg _
      have hid : Real.sqrt (ak * bk) ^ 2 ≤ ((ak + bk) / 2) ^ 2 := by
        rw [hsq]; linarith
      nlinarith
    have hdiff_le : (ak + bk) / 2 - Real.sqrt (ak * bk) ≤ (ak - bk) / 2 := by
      have hge : bk ≤ Real.sqrt (ak * bk) := by
        have hid : bk ^ 2 ≤ Real.sqrt (ak * bk) ^ 2 := by
          rw [hsq]; nlinarith
        nlinarith
      linarith
    refine ⟨hsqrt_pos, ham_gm, ?_⟩
    change (ak + bk) / 2 - Real.sqrt (ak * bk) ≤ (a₀ - b₀) / 2 ^ (k + 1)
    have hid2 : (a₀ - b₀) / 2 ^ (k + 1) = ((a₀ - b₀) / 2 ^ k) / 2 := by
      rw [pow_succ]; ring
    rw [hid2]
    exact le_trans hdiff_le (div_le_div_of_nonneg_right hgap (by norm_num))

private lemma agmIter_monotone {a₀ b₀ : ℝ} (hb0 : 0 < b₀) (hba : b₀ ≤ a₀) :
    ∀ k : ℕ, (agmIter a₀ b₀ k).2 ≤ (agmIter a₀ b₀ (k + 1)).2 ∧
      (agmIter a₀ b₀ (k + 1)).1 ≤ (agmIter a₀ b₀ k).1 := by
  intro k
  rcases agmIter_inv hb0 hba k with ⟨hb_pos, hba_k, _⟩
  have hab_pos := mul_pos (lt_of_lt_of_le hb_pos hba_k) hb_pos
  have hsq : Real.sqrt ((agmIter a₀ b₀ k).1 * (agmIter a₀ b₀ k).2) ^ 2 =
      (agmIter a₀ b₀ k).1 * (agmIter a₀ b₀ k).2 := Real.sq_sqrt hab_pos.le
  have hsqrt_pos : 0 < Real.sqrt ((agmIter a₀ b₀ k).1 * (agmIter a₀ b₀ k).2) :=
    Real.sqrt_pos.mpr hab_pos
  constructor
  · change (agmIter a₀ b₀ k).2 ≤ Real.sqrt ((agmIter a₀ b₀ k).1 * (agmIter a₀ b₀ k).2)
    have hsq_le : (agmIter a₀ b₀ k).2 ^ 2 ≤
        Real.sqrt ((agmIter a₀ b₀ k).1 * (agmIter a₀ b₀ k).2) ^ 2 := by
      rw [hsq]; nlinarith
    nlinarith
  · change ((agmIter a₀ b₀ k).1 + (agmIter a₀ b₀ k).2) / 2 ≤ (agmIter a₀ b₀ k).1
    linarith

private lemma agm_bounds_of_le {a₀ b₀ : ℝ} (hb0 : 0 < b₀) (hba : b₀ ≤ a₀) :
    ∀ n : ℕ, (agmIter a₀ b₀ n).2 ≤ agmReal a₀ b₀ ∧ agmReal a₀ b₀ ≤ (agmIter a₀ b₀ n).1 := by
  have hb_mono : Monotone (fun k => (agmIter a₀ b₀ k).2) :=
    monotone_nat_of_le_succ fun k => (agmIter_monotone hb0 hba k).1
  have ha_anti : Antitone (fun k => (agmIter a₀ b₀ k).1) :=
    antitone_nat_of_succ_le fun k => (agmIter_monotone hb0 hba k).2
  have hbdd : BddAbove (Set.range (fun k => (agmIter a₀ b₀ k).2)) := by
    refine ⟨a₀, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_trans (agmIter_inv hb0 hba k).2.1 (ha_anti (Nat.zero_le k))
  intro n
  refine ⟨le_ciSup hbdd n, ciSup_le ?_⟩
  intro k
  rcases le_total k n with hkn | hnk
  · exact le_trans (hb_mono hkn) (agmIter_inv hb0 hba n).2.1
  · exact le_trans (agmIter_inv hb0 hba k).2.1 (ha_anti hnk)

private lemma agmStep_bracket {a b aL aU bL bU gL gU : ℝ}
    (haL : aL ≤ a) (haU : a ≤ aU) (hbL : bL ≤ b) (hbU : b ≤ bU)
    (hL0 : 0 ≤ aL) (hbL0 : 0 ≤ bL) (hgU0 : 0 ≤ gU)
    (hsqL : gL ^ 2 ≤ aL * bL) (hsqU : aU * bU ≤ gU ^ 2) :
    (aL + bL) / 2 ≤ (agmStep (a, b)).1 ∧ (agmStep (a, b)).1 ≤ (aU + bU) / 2 ∧
    gL ≤ (agmStep (a, b)).2 ∧ (agmStep (a, b)).2 ≤ gU := by
  have hab_lo : gL ^ 2 ≤ a * b := le_trans hsqL (mul_le_mul haL hbL hbL0 (le_trans hL0 haL))
  have hab_hi : a * b ≤ gU ^ 2 :=
    le_trans (mul_le_mul haU hbU (le_trans hbL0 hbL) (le_trans hL0 (le_trans haL haU))) hsqU
  refine ⟨by unfold agmStep; linarith, by unfold agmStep; linarith, ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le hab_lo
  · exact Real.sqrt_le_iff.mpr ⟨hgU0, hab_hi⟩

private lemma sqrt_bracket_two :
    (14142135 / 10 ^ 7 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14142136 / 10 ^ 7 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · have h1 : (14142135 / 10 ^ 7 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hsq]; norm_num
    nlinarith
  · have h2 : Real.sqrt 2 ^ 2 < (14142136 / 10 ^ 7 : ℝ) ^ 2 := by rw [hsq]; norm_num
    nlinarith

private lemma agm45_step3_bounds :
    (473238729 / 500000000 : ℝ) ≤ (agmIter 1 (Real.sqrt (1 - 1 / 5)) 3).2 ∧
    (agmIter 1 (Real.sqrt (1 - 1 / 5)) 3).1 ≤ 47323873 / 50000000 := by
  have h1m : (1 - 1 / 5 : ℝ) = 4 / 5 := by norm_num
  rw [h1m]
  have hb0L : (89442719 / 100000000 : ℝ) ≤ Real.sqrt (4 / 5) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hb0U : Real.sqrt (4 / 5) ≤ 894427191 / 1000000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs1 := agmStep_bracket (le_refl (1 : ℝ)) (le_refl (1 : ℝ)) hb0L hb0U
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (118217701 / 125000000 : ℝ) ^ 2 ≤ 1 * (89442719 / 100000000))
    (by norm_num : (1 : ℝ) * (894427191 / 1000000000) ≤ (94574161 / 100000000) ^ 2)
  change (1 + 89442719 / 100000000 : ℝ) / 2 ≤ (agmIter 1 (Real.sqrt (4 / 5)) 1).1 ∧
    (agmIter 1 (Real.sqrt (4 / 5)) 1).1 ≤ (1 + 894427191 / 1000000000) / 2 ∧
    118217701 / 125000000 ≤ (agmIter 1 (Real.sqrt (4 / 5)) 1).2 ∧
    (agmIter 1 (Real.sqrt (4 / 5)) 1).2 ≤ 94574161 / 100000000 at hs1
  have hs2 := agmStep_bracket hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (189295463 / 200000000 : ℝ) ^ 2 ≤
      ((1 + 89442719 / 100000000) / 2) * (118217701 / 125000000))
    (by norm_num : ((1 + 894427191 / 1000000000 : ℝ) / 2) * (94574161 / 100000000) ≤
      (946477317 / 1000000000) ^ 2)
  have hs3 := agmStep_bracket hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (473238729 / 500000000 : ℝ) ^ 2 ≤
      (((1 + 89442719 / 100000000) / 2 + 118217701 / 125000000) / 2) * (189295463 / 200000000))
    (by norm_num : ((((1 + 894427191 / 1000000000 : ℝ) / 2 + 94574161 / 100000000) / 2) *
      (946477317 / 1000000000)) ≤ (47323873 / 50000000) ^ 2)
  have hup : ((((1 + 894427191 / 1000000000 : ℝ) / 2 + 94574161 / 100000000) / 2 +
      946477317 / 1000000000) / 2) ≤ 47323873 / 50000000 := by norm_num
  exact ⟨hs3.2.2.1, le_trans hs3.2.1 hup⟩

private lemma agm15_step3_bounds :
    (139180627 / 200000000 : ℝ) ≤ (agmIter 1 (Real.sqrt (1 - (1 - 1 / 5))) 3).2 ∧
    (agmIter 1 (Real.sqrt (1 - (1 - 1 / 5))) 3).1 ≤ 695903191 / 1000000000 := by
  have h1m : (1 - (1 - 1 / 5) : ℝ) = 1 / 5 := by norm_num
  rw [h1m]
  have hb0L : (89442719 / 200000000 : ℝ) ≤ Real.sqrt (1 / 5) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hb0U : Real.sqrt (1 / 5) ≤ 111803399 / 250000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs1 := agmStep_bracket (le_refl (1 : ℝ)) (le_refl (1 : ℝ)) hb0L hb0U
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (41796269 / 62500000 : ℝ) ^ 2 ≤ 1 * (89442719 / 200000000))
    (by norm_num : (1 : ℝ) * (111803399 / 250000000) ≤ (334370153 / 500000000) ^ 2)
  change (1 + 89442719 / 200000000 : ℝ) / 2 ≤ (agmIter 1 (Real.sqrt (1 / 5)) 1).1 ∧
    (agmIter 1 (Real.sqrt (1 / 5)) 1).1 ≤ (1 + 111803399 / 250000000) / 2 ∧
    41796269 / 62500000 ≤ (agmIter 1 (Real.sqrt (1 / 5)) 1).2 ∧
    (agmIter 1 (Real.sqrt (1 / 5)) 1).2 ≤ 334370153 / 500000000 at hs1
  have hs2 := agmStep_bracket hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (347816413 / 500000000 : ℝ) ^ 2 ≤
      ((1 + 89442719 / 200000000) / 2) * (41796269 / 62500000))
    (by norm_num : ((1 + 111803399 / 250000000 : ℝ) / 2) * (334370153 / 500000000) ≤
      (695632829 / 1000000000) ^ 2)
  have hs3 := agmStep_bracket hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (139180627 / 200000000 : ℝ) ^ 2 ≤
      (((1 + 89442719 / 200000000) / 2 + 41796269 / 62500000) / 2) * (347816413 / 500000000))
    (by norm_num : ((((1 + 111803399 / 250000000 : ℝ) / 2 + 334370153 / 500000000) / 2) *
      (695632829 / 1000000000)) ≤ (347951569 / 500000000) ^ 2)
  have hup : ((((1 + 111803399 / 250000000 : ℝ) / 2 + 334370153 / 500000000) / 2 +
      695632829 / 1000000000) / 2) ≤ 695903191 / 1000000000 := by norm_num
  exact ⟨hs3.2.2.1, le_trans hs3.2.1 hup⟩

/-- **Forced `j(1/5)`, Certified AGM `y*`, `invAlphaGeom` & `α = Z₀ / (2 R_K)` (`E146`):**
1. Exact Gauss AGM convergence `(a₀ - b₀) / 2^n` and aspect ratio `y*(m) = M(1,√(1-m))/M(1,√m)`.
2. Cardioid `(1/6, 1/2)` holonomy forces `λ = 1/5` (`j(1/5) = 148176/25`), elliptic aspect ratio
   `torusAspectY (1/5) ∈ (1.3600, 1.3601)`, and certified `137.049 < invAlphaGeom (1/5) < 137.051`.
3. **Physical Interpretation (`α = Z₀ / (2 R_K)`):** With `ε₀ μ₀ c² = 1`, `α` equals the ratio of
   free-space impedance `Z₀ = μ₀ c` to twice the von Klitzing resistance quantum `R_K = h / e²`,
   setting Bohr's radius `ħ / (α m_e c)` and Rydberg energy `½ α² m_e c²`. -/
theorem fine_structure_agm_bracket_and_impedance_interpretation :
    (∀ a₀ b₀ : ℝ, 0 < b₀ → b₀ ≤ a₀ → ∀ n : ℕ,
      (agmIter a₀ b₀ n).2 ≤ agmReal a₀ b₀ ∧
      agmReal a₀ b₀ ≤ (agmIter a₀ b₀ n).1 ∧
      (agmIter a₀ b₀ n).1 - (agmIter a₀ b₀ n).2 ≤ (a₀ - b₀) / 2 ^ n) ∧
    (∀ m : ℝ, 0 < m → m < 1 →
      torusAspectY m = agmReal 1 (Real.sqrt (1 - m)) / agmReal 1 (Real.sqrt m)) ∧
    ((Real.sin (Real.pi / 6)) ^ 2 /
        ((Real.sin (Real.pi / 6)) ^ 2 + (Real.sin (Real.pi / 2)) ^ 2) = 1 / 5 ∧
      SilnikFizyczny.jModularny (1 / 2) = 1728 ∧
      SilnikFizyczny.jModularny (1 / 5) = 148176 / 25 ∧
      (13600 / 10000 : ℝ) < torusAspectY (1 / 5) ∧ torusAspectY (1 / 5) < (13601 / 10000 : ℝ) ∧
      (137049 / 1000 : ℝ) < invAlphaGeom (1 / 5) ∧ invAlphaGeom (1 / 5) < (137051 / 1000 : ℝ)) ∧
    (∀ ε₀ μ₀ c ħ m_e e : ℝ,
      0 < ε₀ → 0 < μ₀ → 0 < c → 0 < ħ → 0 < m_e → e ≠ 0 →
      ε₀ * μ₀ * c ^ 2 = 1 →
      let Z₀ := μ₀ * c
      let R_K := (2 * Real.pi * ħ) / e ^ 2
      let α := e ^ 2 / (4 * Real.pi * ε₀ * ħ * c)
      α = Z₀ / (2 * R_K) ∧
      (4 * Real.pi * ε₀ * ħ ^ 2) / (m_e * e ^ 2) = ħ / (α * m_e * c) ∧
      (m_e * e ^ 4) / (2 * (4 * Real.pi * ε₀) ^ 2 * ħ ^ 2) =
        (1 / 2 : ℝ) * α ^ 2 * m_e * c ^ 2) := by
  have hy_aspect : ∀ m : ℝ, 0 < m → m < 1 →
      torusAspectY m = agmReal 1 (Real.sqrt (1 - m)) / agmReal 1 (Real.sqrt m) := by
    intro m hm0 hm1
    have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
    have hs1m_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m_pos
    have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
    have hs1m_le1 : Real.sqrt (1 - m) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hsm_le1 : Real.sqrt m ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hA_pos : 0 < agmReal 1 (Real.sqrt (1 - m)) :=
      lt_of_lt_of_le (agmIter_inv hs1m_pos hs1m_le1 0).1 (agm_bounds_of_le hs1m_pos hs1m_le1 0).1
    have hB_pos : 0 < agmReal 1 (Real.sqrt m) :=
      lt_of_lt_of_le (agmIter_inv hsm_pos hsm_le1 0).1 (agm_bounds_of_le hsm_pos hsm_le1 0).1
    unfold torusAspectY ellipticK
    have hsub : 1 - (1 - m) = m := by ring
    rw [hsub]
    field_simp [Real.pi_ne_zero, hA_pos.ne', hB_pos.ne']
  have hm45_pos : 0 < Real.sqrt (1 - (1 / 5 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have hm45_le1 : Real.sqrt (1 - (1 / 5 : ℝ)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hm15_pos : 0 < Real.sqrt (1 - (1 - (1 / 5 : ℝ))) := Real.sqrt_pos.mpr (by norm_num)
  have hm15_le1 : Real.sqrt (1 - (1 - (1 / 5 : ℝ))) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb45 := agm_bounds_of_le hm45_pos hm45_le1 3
  have hs45 := agm45_step3_bounds
  have hm45_lo : (473238729 / 500000000 : ℝ) ≤ agmReal 1 (Real.sqrt (1 - 1 / 5)) :=
    le_trans hs45.1 hb45.1
  have hm45_hi : agmReal 1 (Real.sqrt (1 - 1 / 5)) ≤ 47323873 / 50000000 :=
    le_trans hb45.2 hs45.2
  have hb15 := agm_bounds_of_le hm15_pos hm15_le1 3
  have hs15 := agm15_step3_bounds
  have h1m_sub : (1 - (1 - (1 / 5 : ℝ))) = 1 / 5 := by norm_num
  have hm15_lo : (139180627 / 200000000 : ℝ) ≤ agmReal 1 (Real.sqrt (1 / 5)) := by
    rw [← h1m_sub]; exact le_trans hs15.1 hb15.1
  have hm15_hi : agmReal 1 (Real.sqrt (1 / 5)) ≤ 695903191 / 1000000000 := by
    rw [← h1m_sub]; exact le_trans hb15.2 hs15.2
  have hy_eq :
      torusAspectY (1 / 5) = agmReal 1 (Real.sqrt (1 - 1 / 5)) / agmReal 1 (Real.sqrt (1 / 5)) :=
    hy_aspect (1 / 5) (by norm_num) (by norm_num)
  have hy_lo : (13600705 / 10 ^ 7 : ℝ) < torusAspectY (1 / 5) := by
    rw [hy_eq, lt_div_iff₀ (lt_of_lt_of_le (by norm_num) hm15_lo)]
    have hmul : (13600705 / 10 ^ 7 : ℝ) * agmReal 1 (Real.sqrt (1 / 5)) ≤
        (13600705 / 10 ^ 7 : ℝ) * (695903191 / 1000000000) := by gcongr
    linarith [hm45_lo]
  have hy_hi : torusAspectY (1 / 5) < 13600707 / 10 ^ 7 := by
    rw [hy_eq, div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hm15_lo)]
    have hmul : (13600707 / 10 ^ 7 : ℝ) * (139180627 / 200000000 : ℝ) ≤
        (13600707 / 10 ^ 7 : ℝ) * agmReal 1 (Real.sqrt (1 / 5)) := by gcongr
    linarith [hm45_hi]
  have hpi_lo : (314159265 / 10 ^ 8 : ℝ) < Real.pi := by
    have hp := Real.pi_gt_d20; norm_num at hp ⊢; linarith
  have hpi_hi : Real.pi < (314159266 / 10 ^ 8 : ℝ) := by
    have hp := Real.pi_lt_d20; norm_num at hp ⊢; linarith
  set u : ℝ := Real.pi * torusAspectY (1 / 5) / 8
  have hu_lo : (5340984 / 10 ^ 7 : ℝ) < u := by
    have hm1 : (314159265 / 10 ^ 8 : ℝ) * (13600705 / 10 ^ 7 : ℝ) <
        Real.pi * torusAspectY (1 / 5) :=
      mul_lt_mul hpi_lo (le_of_lt hy_lo) (by norm_num) (by positivity)
    dsimp only [u]; linarith
  have hu_hi : u < 5340986 / 10 ^ 7 := by
    have hm2 : Real.pi * torusAspectY (1 / 5) <
        (314159266 / 10 ^ 8 : ℝ) * (13600707 / 10 ^ 7 : ℝ) :=
      mul_lt_mul hpi_hi (le_of_lt hy_hi) (by positivity) (by positivity)
    dsimp only [u]; linarith
  have hexp_lo : (17059095 / 10 ^ 7 : ℝ) < Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (5340984 / 10 ^ 7 : ℝ)) (by norm_num) 11
    have hval : (17059095 / 10 ^ 7 : ℝ) <
        ∑ m ∈ Finset.range 11, (5340984 / 10 ^ 7 : ℝ) ^ m / m.factorial := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le hval (hsum.trans (Real.exp_le_exp.2 hu_lo.le))
  have hexp_hi : Real.exp u < 17059099 / 10 ^ 7 := by
    have hbd := Real.exp_bound' (x := (5340986 / 10 ^ 7 : ℝ)) (by norm_num) (by norm_num)
      (n := 11) (by norm_num)
    have hval : (∑ m ∈ Finset.range 11, (5340986 / 10 ^ 7 : ℝ) ^ m / m.factorial) +
        (5340986 / 10 ^ 7 : ℝ) ^ 11 * (11 + 1) / (Nat.factorial 11 * 11) <
        17059099 / 10 ^ 7 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact lt_of_le_of_lt (Real.exp_le_exp.2 hu_hi.le) (lt_of_le_of_lt hbd hval)
  have hq_eq : torusNomeQ (1 / 5) = (Real.exp u)⁻¹ ^ 8 := by
    unfold torusNomeQ
    rw [show (-Real.pi * torusAspectY (1 / 5)) = -(((8 : ℕ) : ℝ) * u) by dsimp [u]; ring,
      Real.exp_neg, Real.exp_natCast_mul, inv_pow]
  have hq_lo : (1394284 / 10 ^ 8 : ℝ) < torusNomeQ (1 / 5) := by
    rw [hq_eq]
    have hinv_lo : (17059099 / 10 ^ 7 : ℝ)⁻¹ < (Real.exp u)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos u) hexp_hi
    have hpow_lo : ((17059099 / 10 ^ 7 : ℝ)⁻¹) ^ 8 < (Real.exp u)⁻¹ ^ 8 :=
      pow_lt_pow_left₀ hinv_lo (by positivity) (by norm_num)
    exact lt_trans (by norm_num : (1394284 / 10 ^ 8 : ℝ) < ((17059099 / 10 ^ 7 : ℝ)⁻¹) ^ 8)
      hpow_lo
  have hq_hi : torusNomeQ (1 / 5) < 1394287 / 10 ^ 8 := by
    rw [hq_eq]
    have hinv_hi : (Real.exp u)⁻¹ < (17059095 / 10 ^ 7 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by positivity) hexp_lo
    have hpow_hi : (Real.exp u)⁻¹ ^ 8 < ((17059095 / 10 ^ 7 : ℝ)⁻¹) ^ 8 :=
      pow_lt_pow_left₀ hinv_hi (by positivity) (by norm_num)
    exact lt_trans hpow_hi
      (by norm_num : ((17059095 / 10 ^ 7 : ℝ)⁻¹) ^ 8 < 1394287 / 10 ^ 8)
  have hs2 := sqrt_bracket_two
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < torusNomeQ (1 / 5) / Real.sqrt 2 + (torusNomeQ (1 / 5)) ^ 2 / 3 := by
    have hq_pos : 0 < torusNomeQ (1 / 5) := Real.exp_pos _
    positivity
  have hden_lo : (1394284 / 10 ^ 8 : ℝ) / (14142136 / 10 ^ 7) + (1394284 / 10 ^ 8) ^ 2 / 3 <
      torusNomeQ (1 / 5) / Real.sqrt 2 + (torusNomeQ (1 / 5)) ^ 2 / 3 := by
    have hq1 : (1394284 / 10 ^ 8 : ℝ) / (14142136 / 10 ^ 7) < torusNomeQ (1 / 5) / Real.sqrt 2 :=
      calc
        (1394284 / 10 ^ 8 : ℝ) / (14142136 / 10 ^ 7)
            < (1394284 / 10 ^ 8 : ℝ) / Real.sqrt 2 :=
          div_lt_div_of_pos_left (by norm_num) hs2_pos hs2.2
        _ < torusNomeQ (1 / 5) / Real.sqrt 2 :=
          div_lt_div_of_pos_right hq_lo hs2_pos
    have hq2 : (1394284 / 10 ^ 8 : ℝ) ^ 2 / 3 < (torusNomeQ (1 / 5)) ^ 2 / 3 := by gcongr
    linarith
  have hden_hi : torusNomeQ (1 / 5) / Real.sqrt 2 + (torusNomeQ (1 / 5)) ^ 2 / 3 <
      (1394287 / 10 ^ 8 : ℝ) / (14142135 / 10 ^ 7) + (1394287 / 10 ^ 8) ^ 2 / 3 := by
    have hq1 : torusNomeQ (1 / 5) / Real.sqrt 2 < (1394287 / 10 ^ 8 : ℝ) / (14142135 / 10 ^ 7) :=
      calc
        torusNomeQ (1 / 5) / Real.sqrt 2
            < (1394287 / 10 ^ 8 : ℝ) / Real.sqrt 2 :=
          div_lt_div_of_pos_right hq_hi hs2_pos
        _ < (1394287 / 10 ^ 8 : ℝ) / (14142135 / 10 ^ 7) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hs2.1
    have hq2 : (torusNomeQ (1 / 5)) ^ 2 / 3 < (1394287 / 10 ^ 8 : ℝ) ^ 2 / 3 := by
      gcongr
    linarith
  refine ⟨?_, hy_aspect, ⟨SilnikFizyczny.lancuch_wymuszony_jedna_piata_j.1,
      SilnikFizyczny.lancuch_wymuszony_jedna_piata_j.2.1,
      SilnikFizyczny.lancuch_wymuszony_jedna_piata_j.2.2,
      by linarith [hy_lo], by linarith [hy_hi], ?_, ?_⟩, ?_⟩
  · intro a₀ b₀ hb0 hba n
    exact ⟨(agm_bounds_of_le hb0 hba n).1, (agm_bounds_of_le hb0 hba n).2,
      (agmIter_inv hb0 hba n).2.2⟩
  · unfold invAlphaGeom
    rw [lt_div_iff₀ hden_pos]
    have hmul :
        (137049 / 1000 : ℝ) * (torusNomeQ (1 / 5) / Real.sqrt 2 + (torusNomeQ (1 / 5)) ^ 2 / 3) <
        (137049 / 1000 : ℝ) *
          ((1394287 / 10 ^ 8 : ℝ) / (14142135 / 10 ^ 7) + (1394287 / 10 ^ 8) ^ 2 / 3) := by
      gcongr
    have hnum : (137049 / 1000 : ℝ) *
        ((1394287 / 10 ^ 8 : ℝ) / (14142135 / 10 ^ 7) + (1394287 / 10 ^ 8) ^ 2 / 3) <
        13600705 / 10 ^ 7 := by norm_num
    linarith
  · unfold invAlphaGeom
    rw [div_lt_iff₀ hden_pos]
    have hmul : (137051 / 1000 : ℝ) *
        ((1394284 / 10 ^ 8 : ℝ) / (14142136 / 10 ^ 7) + (1394284 / 10 ^ 8) ^ 2 / 3) <
        (137051 / 1000 : ℝ) *
          (torusNomeQ (1 / 5) / Real.sqrt 2 + (torusNomeQ (1 / 5)) ^ 2 / 3) := by
      gcongr
    have hnum : (13600707 / 10 ^ 7 : ℝ) < (137051 / 1000 : ℝ) *
        ((1394284 / 10 ^ 8 : ℝ) / (14142136 / 10 ^ 7) + (1394284 / 10 ^ 8) ^ 2 / 3) := by
      norm_num
    linarith
  · intro ε₀ μ₀ c ħ m_e e hε hμ hc hħ hm he hmax
    dsimp only
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · calc
        e ^ 2 / (4 * Real.pi * ε₀ * ħ * c)
            = (e ^ 2 * (ε₀ * μ₀ * c ^ 2)) / (4 * Real.pi * ε₀ * ħ * c) := by rw [hmax, mul_one]
        _ = (μ₀ * c) / (2 * ((2 * Real.pi * ħ) / e ^ 2)) := by
            field_simp [hε.ne', hμ.ne', hc.ne', hħ.ne', he, hpi_ne]; ring
    · field_simp [hε.ne', hc.ne', hħ.ne', hm.ne', he, hpi_ne]
    · field_simp [hε.ne', hc.ne', hħ.ne', he, hpi_ne]

end TorusPhysics.ChemistryMappingsAndFineStructure
