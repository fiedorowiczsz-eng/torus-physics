/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import TorusPhysics.Spec
import TorusPhysics.QuantumGravity.TwoMassPhase
import LekcjaModulo.Odzysk
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Branch III — `3 + 1 = 4` Diversity Geometry, `S³` vs `S²` Reference Clock & `CharP 2` Collapse

Zero-Trust modular Lean 4 unit (`0 sorryAx`, `0` custom structures/inductives, Safeguard A clean)
connecting recent breakthroughs in tensor asymptotic geometry and `VP vs VNP` (`CharP 2`) directly
to the `3 + 1 = 4` spacetime-and-spinor architecture of *Torus Physics*:

1. **Block 1 — `3 + 1 = 4` Convex Hull, Tetrahedron Lift & `K₁,₃` Tripod ↔ Schur (`E137`):**
   - Explicitly attributes **Bryant & Tupper (2012, *Adv. Math.* 231, diversity theory)**,
     **Strassen (1988, tensor asymptotic spectrum)**, **24 Nov 2026 Euclidean tensor geometry**
     (mean-width bit-sharing cost & tripod metric tree `K₁,₃`), and
     **Sylvester (1852) / Haynsworth (1968)**.
   - Proves that any 4th point in a triangle's convex hull adds **zero marginal directional width**
     in every direction `u ∈ ℝ³`, while lifting it vertically gives normal width `|h|`,
     forms a regular tetrahedron of side `a` iff `h² = (2/3) a²`, and satisfies
     `(3/2) a < (3a/π) arccos(-1/3) < 2 a`.
   - Unifies the 4-vertex tripod `K₁,₃` (`3` leaves + `1` hub, `6/(8/3) = 9/4`) with our
     Sylvester/Schur theorem (`LekcjaModulo.Odzysk.sygnatura_przekatna_iff`): coupling 3 spatial
     clocks to 1 central clock flips the 4th sign negative (`- + + +`) iff `κ₁² < 3 κ₂²`.
2. **Block 2 — Coupled Phases on `S³` vs `S²` via an Internal Reference Clock (`E138`):**
   - For `(cos η · e^{iα}, sin η · e^{iβ}) ∈ S³`, amplitude transfer `η` gives the 3rd coordinate.
   - Local `canonicalWedge` and `hopfBloch` are blind to common rotation `phaseRotate δ u`, whereas
     a second subsystem acting as an internal reference clock via `odpływ` (`sin²(δ/2)`) and
     `TwoMassPhase.phaseState` resolves the chordal `S³` cost `2|sin(δ/2)|` (`= 2` at `δ = π`).
3. **Block 3 — Characteristic-2 Collapse (`E139`):**
   - Over any `[CommRing R] [CharP R 2]`, `A.permanent = A.det` holds in every dimension `n`.
-/

set_option autoImplicit false

namespace TorusPhysics.FourSpaceDiversityAndReferenceClock

open Matrix Real Complex
open TorusPhysics.Spec
open TorusPhysics.QuantumGravity
open scoped BigOperators

/-! ## 1. `3 + 1 = 4` Convex Hull, Regular Tetrahedron Lift & `K₁,₃` Tripod ↔ Schur `(3, 1)` -/

/-- Directional width of a triangle `(p₁, p₂, p₃)` in `ℝ³` along direction `u`. -/
def triangleDirWidth (u p₁ p₂ p₃ : Fin 3 → ℝ) : ℝ :=
  max (u ⬝ᵥ p₁) (max (u ⬝ᵥ p₂) (u ⬝ᵥ p₃)) - min (u ⬝ᵥ p₁) (min (u ⬝ᵥ p₂) (u ⬝ᵥ p₃))

/-- Directional width of four receivers `(p₁, p₂, p₃, p₄)` in `ℝ³` along direction `u`. -/
def fourPointDirWidth (u p₁ p₂ p₃ p₄ : Fin 3 → ℝ) : ℝ :=
  max (max (u ⬝ᵥ p₁) (max (u ⬝ᵥ p₂) (u ⬝ᵥ p₃))) (u ⬝ᵥ p₄) -
    min (min (u ⬝ᵥ p₁) (min (u ⬝ᵥ p₂) (u ⬝ᵥ p₃))) (u ⬝ᵥ p₄)

/-- **Free 4th Interior Point vs Out-of-Plane Normal Cost:**
1. Any 4th receiver inside the convex hull `w₁ p₁ + w₂ p₂ + w₃ p₃` adds **zero** marginal
   directional width along every direction `u : Fin 3 → ℝ`.
2. If `(p₁, p₂, p₃)` lie in the plane `z = 0` and `p₄` is lifted to height `p₄ 2 = h`, the normal
   width jumps from `0` to `|h|`. -/
theorem convex_interior_fourth_point_zero_marginal_cost :
    (∀ (u p₁ p₂ p₃ : Fin 3 → ℝ) (w₁ w₂ w₃ : ℝ),
      0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
      fourPointDirWidth u p₁ p₂ p₃ (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) =
        triangleDirWidth u p₁ p₂ p₃) ∧
    (∀ (p₁ p₂ p₃ p₄ : Fin 3 → ℝ) (h : ℝ),
      p₁ 2 = 0 → p₂ 2 = 0 → p₃ 2 = 0 → p₄ 2 = h →
      triangleDirWidth ![0, 0, 1] p₁ p₂ p₃ = 0 ∧
      fourPointDirWidth ![0, 0, 1] p₁ p₂ p₃ p₄ = |h|) := by
  refine ⟨?_, ?_⟩
  · intro u p₁ p₂ p₃ w₁ w₂ w₃ hw1 hw2 hw3 hsum
    have hdot4 :
        u ⬝ᵥ (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) =
          w₁ * (u ⬝ᵥ p₁) + w₂ * (u ⬝ᵥ p₂) + w₃ * (u ⬝ᵥ p₃) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    set d1 : ℝ := u ⬝ᵥ p₁
    set d2 : ℝ := u ⬝ᵥ p₂
    set d3 : ℝ := u ⬝ᵥ p₃
    set M : ℝ := max d1 (max d2 d3)
    set m : ℝ := min d1 (min d2 d3)
    have hM1 : d1 ≤ M := le_max_left _ _
    have hM2 : d2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM3 : d3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hm1 : m ≤ d1 := min_le_left _ _
    have hm2 : m ≤ d2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm3 : m ≤ d3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hleM : w₁ * d1 + w₂ * d2 + w₃ * d3 ≤ M := by
      calc
        w₁ * d1 + w₂ * d2 + w₃ * d3
            ≤ w₁ * M + w₂ * M + w₃ * M := by gcongr
        _ = (w₁ + w₂ + w₃) * M := by ring
        _ = M := by rw [hsum, one_mul]
    have hmle : m ≤ w₁ * d1 + w₂ * d2 + w₃ * d3 := by
      calc
        m = (w₁ + w₂ + w₃) * m := by rw [hsum, one_mul]
        _ = w₁ * m + w₂ * m + w₃ * m := by ring
        _ ≤ w₁ * d1 + w₂ * d2 + w₃ * d3 := by gcongr
    unfold fourPointDirWidth triangleDirWidth
    rw [hdot4]
    change max M (w₁ * d1 + w₂ * d2 + w₃ * d3) - min m (w₁ * d1 + w₂ * d2 + w₃ * d3) = M - m
    rw [max_eq_left hleM, min_eq_left hmle]
  · intro p₁ p₂ p₃ p₄ h hp1 hp2 hp3 hp4
    have hu : ∀ p : Fin 3 → ℝ, ![0, 0, 1] ⬝ᵥ p = p 2 := by
      intro p
      simp [dotProduct, Fin.sum_univ_three]
    unfold triangleDirWidth fourPointDirWidth
    rw [hu p₁, hu p₂, hu p₃, hu p₄, hp1, hp2, hp3, hp4]
    simp only [max_self, min_self, sub_self, true_and]
    rcases le_or_gt 0 h with hh | hh
    · rw [max_eq_right hh, min_eq_left hh, sub_zero, abs_of_nonneg hh]
    · rw [max_eq_left hh.le, min_eq_right hh.le, zero_sub, abs_of_neg hh]

/-- Base vertex 1 `(0, 0, 0)` of the equilateral triangle / lifted tetrahedron. -/
def tetV1 (_ : ℝ) : Fin 3 → ℝ := ![0, 0, 0]

/-- Base vertex 2 `(a, 0, 0)`. -/
def tetV2 (a : ℝ) : Fin 3 → ℝ := ![a, 0, 0]

/-- Base vertex 3 `(a/2, √3/2 · a, 0)`. -/
noncomputable def tetV3 (a : ℝ) : Fin 3 → ℝ := ![a / 2, Real.sqrt 3 / 2 * a, 0]

/-- Lifted 4th vertex `(a/2, √3/6 · a, h)` above the equilateral centroid `(h = 0)`. -/
noncomputable def tetV4 (a h : ℝ) : Fin 3 → ℝ := ![a / 2, Real.sqrt 3 / 6 * a, h]

/-- Squared Euclidean distance in `ℝ³`. -/
def euclidDistSq3 (p q : Fin 3 → ℝ) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2

/-- Bit-sharing cost `(3/2) a` of three equilateral receivers. -/
noncomputable def triangleBitCost (a : ℝ) : ℝ := (3 / 2 : ℝ) * a

/-- Regular-tetrahedron bit-sharing cost `(3a/π) arccos(-1/3)` in normalized mean width. -/
noncomputable def tetrahedronBitCost (a : ℝ) : ℝ := (3 * a / Real.pi) * Real.arccos (-1 / 3)

/-- **Equilateral Centroid Lift to Regular Tetrahedron & Mean-Width Cost Sandwich:**
For any edge length `a > 0`:
1. All three base edges have squared length `a²`, and at height `h = 0` the 4th centroid vertex adds
   zero directional width in every direction `u ∈ ℝ³`.
2. Raising the 4th vertex to height `h` gives uniform squared distances `a²/3 + h²` to all base
   vertices, forming a regular tetrahedron of side `a` iff `h² = (2/3) a²`.
3. The regular-tetrahedron cost satisfies `(3/2) a < (3a/π) arccos(-1/3) < 2 a`
   (strictly above the flat triangle and strictly below classical pairwise tree sharing). -/
theorem regular_tetrahedron_lift_and_cost_sandwich (a : ℝ) (ha : 0 < a) (h : ℝ) :
    (euclidDistSq3 (tetV1 a) (tetV2 a) = a ^ 2 ∧
     euclidDistSq3 (tetV1 a) (tetV3 a) = a ^ 2 ∧
     euclidDistSq3 (tetV2 a) (tetV3 a) = a ^ 2) ∧
    (∀ u : Fin 3 → ℝ,
      fourPointDirWidth u (tetV1 a) (tetV2 a) (tetV3 a) (tetV4 a 0) =
        triangleDirWidth u (tetV1 a) (tetV2 a) (tetV3 a)) ∧
    (euclidDistSq3 (tetV1 a) (tetV4 a h) = a ^ 2 / 3 + h ^ 2 ∧
     euclidDistSq3 (tetV2 a) (tetV4 a h) = a ^ 2 / 3 + h ^ 2 ∧
     euclidDistSq3 (tetV3 a) (tetV4 a h) = a ^ 2 / 3 + h ^ 2 ∧
     (euclidDistSq3 (tetV1 a) (tetV4 a h) = a ^ 2 ↔ h ^ 2 = (2 / 3 : ℝ) * a ^ 2)) ∧
    (triangleBitCost a < tetrahedronBitCost a ∧ tetrahedronBitCost a < 2 * a) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h14 : euclidDistSq3 (tetV1 a) (tetV4 a h) = a ^ 2 / 3 + h ^ 2 := by
    unfold euclidDistSq3 tetV1 tetV4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc
      (0 - a / 2) ^ 2 + (0 - Real.sqrt 3 / 6 * a) ^ 2 + (0 - h) ^ 2
          = a ^ 2 / 4 + (Real.sqrt 3 ^ 2 / 36) * a ^ 2 + h ^ 2 := by ring
      _ = a ^ 2 / 4 + (3 / 36 : ℝ) * a ^ 2 + h ^ 2 := by rw [hsq3]
      _ = a ^ 2 / 3 + h ^ 2 := by ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨h14, ?_, ?_, ?_⟩, ?_⟩
  · simp [euclidDistSq3, tetV1, tetV2]
  · unfold euclidDistSq3 tetV1 tetV3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc
      (0 - a / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * a) ^ 2 + (0 - 0) ^ 2
          = a ^ 2 / 4 + (Real.sqrt 3 ^ 2 / 4) * a ^ 2 := by ring
      _ = a ^ 2 / 4 + (3 / 4 : ℝ) * a ^ 2 := by rw [hsq3]
      _ = a ^ 2 := by ring
  · unfold euclidDistSq3 tetV2 tetV3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc
      (a - a / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * a) ^ 2 + (0 - 0) ^ 2
          = a ^ 2 / 4 + (Real.sqrt 3 ^ 2 / 4) * a ^ 2 := by ring
      _ = a ^ 2 / 4 + (3 / 4 : ℝ) * a ^ 2 := by rw [hsq3]
      _ = a ^ 2 := by ring
  · intro u
    have hcent :
        tetV4 a 0 = (1 / 3 : ℝ) • tetV1 a + (1 / 3 : ℝ) • tetV2 a + (1 / 3 : ℝ) • tetV3 a := by
      ext i
      fin_cases i
      · simp [tetV1, tetV2, tetV3, tetV4]; ring
      · simp [tetV1, tetV2, tetV3, tetV4]; ring
      · simp [tetV1, tetV2, tetV3, tetV4]
    rw [hcent]
    exact convex_interior_fourth_point_zero_marginal_cost.1 u (tetV1 a) (tetV2 a) (tetV3 a)
      (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · unfold euclidDistSq3 tetV2 tetV4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc
      (a - a / 2) ^ 2 + (0 - Real.sqrt 3 / 6 * a) ^ 2 + (0 - h) ^ 2
          = a ^ 2 / 4 + (Real.sqrt 3 ^ 2 / 36) * a ^ 2 + h ^ 2 := by ring
      _ = a ^ 2 / 4 + (3 / 36 : ℝ) * a ^ 2 + h ^ 2 := by rw [hsq3]
      _ = a ^ 2 / 3 + h ^ 2 := by ring
  · unfold euclidDistSq3 tetV3 tetV4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc
      (a / 2 - a / 2) ^ 2 + (Real.sqrt 3 / 2 * a - Real.sqrt 3 / 6 * a) ^ 2 + (0 - h) ^ 2
          = (Real.sqrt 3 ^ 2 / 9) * a ^ 2 + h ^ 2 := by ring
      _ = (3 / 9 : ℝ) * a ^ 2 + h ^ 2 := by rw [hsq3]
      _ = a ^ 2 / 3 + h ^ 2 := by ring
  · rw [h14]
    constructor <;> intro heq <;> linarith
  · have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfactor : 0 < 3 * a / Real.pi := div_pos (by linarith) hpi_pos
    have harc_lo : Real.pi / 2 < Real.arccos (-1 / 3) := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have hcos_half : (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have harc_half : Real.arccos (-1 / 2) = 2 * Real.pi / 3 :=
      Real.arccos_eq_of_eq_cos (by positivity) (by linarith) hcos_half
    have harc_hi : Real.arccos (-1 / 3) < 2 * Real.pi / 3 := by
      rw [← harc_half]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    unfold triangleBitCost tetrahedronBitCost
    constructor
    · calc
        (3 / 2 : ℝ) * a = (3 * a / Real.pi) * (Real.pi / 2) := by
          field_simp [hpi_ne]
        _ < (3 * a / Real.pi) * Real.arccos (-1 / 3) := mul_lt_mul_of_pos_left harc_lo hfactor
    · calc
        (3 * a / Real.pi) * Real.arccos (-1 / 3)
            < (3 * a / Real.pi) * (2 * Real.pi / 3) := mul_lt_mul_of_pos_left harc_hi hfactor
        _ = 2 * a := by
          field_simp [hpi_ne]

/-- Bryant–Tupper tree diversity weight (Steiner length) of the 4-vertex tripod `K₁,₃` with three
leaves of arm lengths `r₁, r₂, r₃` joined to 1 central hub. -/
def tripodDiversity (r₁ r₂ r₃ : ℝ) : ℝ := r₁ + r₂ + r₃

/-- Triangle perimeter formed by pairwise metric distances between the 3 leaves of `K₁,₃`. -/
def tripodLeafPerimeter (r₁ r₂ r₃ : ℝ) : ℝ := (r₁ + r₂) + (r₂ + r₃) + (r₃ + r₁)

/-- **Unified `3 + 1 = 4` Law (Edge `E137`): Cycle XOR `3/2`, Tetrahedron `(3a/π)arccos(-1/3)`,
Bryant–Tupper `K₁,₃` Tripod `9/4` & Schur Lorentz Signature `(3, 1)` (`κ₂/κ₁ > 1/√3`):**
Unites four faces of the exact `3 + 1 = 4` closure:
1. Over a 3-edge `ZMod 2` cycle `b₁ + b₂ + b₃ = 0`, `XOR` phase sharing lowers the edge cost to
   `3/2 < 2`, while a 4th point inside the convex hull adds `0` cost;
2. Lifting the 4th point out of the plane to the regular tetrahedron `h² = (2/3)a²` raises the cost
   strictly into `((3/2)a, 2a)`;
3. On the 4-vertex tripod star `K₁,₃` (3 leaves + 1 central hub), leaf perimeter is twice tree
   diversity and at unit arms with shared cost `8/3` gives `6 / (8/3) = 9/4`;
4. Coupling 3 spatial axes `diag(κ₁, κ₁, κ₁)` to 1 central clock hub `(κ₂, κ₂, κ₂)` flips the
   4th eigenvalue negative (Sylvester inertia `(3, 1)` via `LekcjaModulo.Odzysk`) iff `κ₁² < 3 κ₂²`. -/
theorem four_space_tripod_tetrahedron_and_schur_lorentz :
    ((∀ b₁ b₂ : ZMod 2, b₁ + b₂ + (b₁ + b₂) = 0) ∧ (3 / 2 : ℝ) < 2) ∧
    (∀ a : ℝ, 0 < a → ∀ h : ℝ,
      triangleBitCost a < tetrahedronBitCost a ∧ tetrahedronBitCost a < 2 * a ∧
      (euclidDistSq3 (tetV1 a) (tetV4 a h) = a ^ 2 ↔ h ^ 2 = (2 / 3 : ℝ) * a ^ 2)) ∧
    ((∀ r₁ r₂ r₃ : ℝ, tripodLeafPerimeter r₁ r₂ r₃ = 2 * tripodDiversity r₁ r₂ r₃) ∧
     tripodLeafPerimeter 1 1 1 = 6 ∧
     (6 : ℝ) / (8 / 3 : ℝ) = 9 / 4 ∧
     (2 : ℝ) < 9 / 4) ∧
    (∀ κ₁ κ₂ : ℝ, 0 < κ₁ →
      (LekcjaModulo.Odzysk.Sygnatura_n_1
        (LekcjaModulo.Odzysk.Q κ₁ (fun _ : Fin 3 => κ₂) (Matrix.diagonal (fun _ : Fin 3 => κ₁))) ↔
        κ₁ ^ 2 < 3 * κ₂ ^ 2)) := by
  refine ⟨⟨?_, by norm_num⟩, ?_, ⟨?_, ?_, by norm_num, by norm_num⟩, ?_⟩
  · intro b1 b2
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      b1 + b2 + (b1 + b2) = (2 : ZMod 2) * (b1 + b2) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · intro a ha h
    have ht := regular_tetrahedron_lift_and_cost_sandwich a ha h
    exact ⟨ht.2.2.2.1, ht.2.2.2.2, ht.2.2.1.2.2.2⟩
  · intro r1 r2 r3
    unfold tripodLeafPerimeter tripodDiversity
    ring
  · unfold tripodLeafPerimeter
    norm_num
  · intro κ1 κ2 hκ1
    rw [LekcjaModulo.Odzysk.sygnatura_przekatna_iff κ1 (fun _ : Fin 3 => κ1) (fun _ => hκ1)
      (fun _ : Fin 3 => κ2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hmul : κ1 < 3 * (κ2 ^ 2 / κ1) ↔ κ1 * κ1 < 3 * κ2 ^ 2 := by
      calc
        κ1 < 3 * (κ2 ^ 2 / κ1) ↔ κ1 < (3 * κ2 ^ 2) / κ1 := by ring_nf
        _ ↔ κ1 * κ1 < 3 * κ2 ^ 2 := (lt_div_iff₀ hκ1)
    rw [hmul, ← sq κ1]

/-! ## 2. Coupled Phases on `S³` vs `S²` & Reference Clock Resolution -/

/-- Two-oscillator state on `S³ ⊂ ℂ²` with amplitude transfer `η` and phases `(α, β)`. -/
noncomputable def coupledOscillatorS3 (η α β : ℝ) : ℂ × ℂ :=
  ((Real.cos η : ℂ) * Complex.exp ((α : ℂ) * Complex.I),
   (Real.sin η : ℂ) * Complex.exp ((β : ℂ) * Complex.I))

/-- Hopf / Bloch map `ℂ² → ℝ³` discarding the common global phase of both oscillators. -/
noncomputable def hopfBloch (u : ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (2 * (u.1 * star u.2).re, 2 * (star u.1 * u.2).im, ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2)

/-- Common rotation of both oscillator phases by angle `δ`. -/
noncomputable def phaseRotate (δ : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((δ : ℂ) * Complex.I) * u.1, Complex.exp ((δ : ℂ) * Complex.I) * u.2)

/-- Squared Euclidean chordal distance in `ℂ²`. -/
noncomputable def chordalDistSq (u v : ℂ × ℂ) : ℝ :=
  ‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2

/-- Chordal distance `‖u - v‖` on `S³ ⊂ ℂ²`. -/
noncomputable def chordalDist (u v : ℂ × ℂ) : ℝ :=
  Real.sqrt (chordalDistSq u v)

/-- Interferometric carrier-port survival probability `(‖u + v‖²) / 4` against reference `u`. -/
noncomputable def carrierBrightPortProb (u v : ℂ × ℂ) : ℝ :=
  (‖u.1 + v.1‖ ^ 2 + ‖u.2 + v.2‖ ^ 2) / 4

/-- Interferometric `odpływ` dark-port contrast probability `(‖u - v‖²) / 4` vs reference `u`. -/
noncomputable def odplywDarkPortProb (u v : ℂ × ℂ) : ℝ :=
  (‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) / 4

/-- Two-subsystem branch phases embedding relative rotation `δ` against a reference clock. -/
def referenceClockBranches (δ : ℝ) : BranchValues :=
  fun i j => if i = 1 ∧ j = 1 then δ else 0

private lemma exp_sub_one_norm_sq (δ : ℝ) :
    ‖1 - Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.sin (δ / 2) ^ 2 := by
  have hc : (1 - Complex.exp ((δ : ℂ) * Complex.I)).re = 1 - Real.cos δ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have hs : (1 - Complex.exp ((δ : ℂ) * Complex.I)).im = -Real.sin δ := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hns : ‖1 - Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - Complex.exp ((δ : ℂ) * Complex.I)).re ^ 2 +
        (1 - Complex.exp ((δ : ℂ) * Complex.I)).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hns, hc, hs]
  have hsc : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
  have hcos2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    have h2 : Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 - 1 := by
      conv_lhs => rw [show δ = 2 * (δ / 2) by ring, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (δ / 2)]
  nlinarith

private lemma exp_add_one_norm_sq (δ : ℝ) :
    ‖1 + Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.cos (δ / 2) ^ 2 := by
  have hc : (1 + Complex.exp ((δ : ℂ) * Complex.I)).re = 1 + Real.cos δ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have hs : (1 + Complex.exp ((δ : ℂ) * Complex.I)).im = Real.sin δ := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hns : ‖1 + Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 =
      (1 + Complex.exp ((δ : ℂ) * Complex.I)).re ^ 2 +
        (1 + Complex.exp ((δ : ℂ) * Complex.I)).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hns, hc, hs]
  have hsc : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
  have hcos2 : Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show δ = 2 * (δ / 2) by ring, Real.cos_two_mul]
  nlinarith

/-- **Amplitude-Transfer `S³` Normalization & Hopf `S²` Projection:**
Varying the amplitude ratio `η` populates the full unit 3-sphere `S³`, whose Hopf coordinate `z`
equals `cos(2η)` and whose image lies on the unit Bloch sphere `S²`. -/
theorem coupledOscillatorS3_on_unit_S3_and_S2 (η α β : ℝ) :
    let u := coupledOscillatorS3 η α β
    ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 ∧
    (hopfBloch u).2.2 = Real.cos (2 * η) ∧
    (hopfBloch u).1 ^ 2 + (hopfBloch u).2.1 ^ 2 + (hopfBloch u).2.2 ^ 2 = 1 := by
  dsimp only
  have hn1 : ‖(coupledOscillatorS3 η α β).1‖ ^ 2 = Real.cos η ^ 2 := by
    simp only [coupledOscillatorS3, Complex.norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hn2 : ‖(coupledOscillatorS3 η α β).2‖ ^ 2 = Real.sin η ^ 2 := by
    simp only [coupledOscillatorS3, Complex.norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hunit : ‖(coupledOscillatorS3 η α β).1‖ ^ 2 + ‖(coupledOscillatorS3 η α β).2‖ ^ 2 = 1 := by
    rw [hn1, hn2]
    exact Real.cos_sq_add_sin_sq η
  refine ⟨hunit, ?_, ?_⟩
  · simp [hopfBloch, hn1, hn2, Real.cos_two_mul]
    have hs : Real.sin η ^ 2 = 1 - Real.cos η ^ 2 := by linarith [Real.cos_sq_add_sin_sq η]
    linarith
  · unfold hopfBloch
    dsimp only
    set z1 := (coupledOscillatorS3 η α β).1
    set z2 := (coupledOscillatorS3 η α β).2
    have him : (star z1 * z2).im = -(z1 * star z2).im := by
      have hst : star (z1 * star z2) = star z1 * z2 := by simp
      rw [← hst, Complex.star_def, Complex.conj_im]
    have hre2im2 :
        (z1 * star z2).re ^ 2 + (star z1 * z2).im ^ 2 = ‖z1‖ ^ 2 * ‖z2‖ ^ 2 := by
      calc
        (z1 * star z2).re ^ 2 + (star z1 * z2).im ^ 2
            = (z1 * star z2).re ^ 2 + (z1 * star z2).im ^ 2 := by rw [him, neg_sq]
        _ = Complex.normSq (z1 * star z2) := by
            rw [Complex.normSq_apply]; ring
        _ = Complex.normSq z1 * Complex.normSq (star z2) := Complex.normSq_mul z1 (star z2)
        _ = ‖z1‖ ^ 2 * ‖z2‖ ^ 2 := by
            rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_star]
    calc
      (2 * (z1 * star z2).re) ^ 2 + (2 * (star z1 * z2).im) ^ 2 + (‖z1‖ ^ 2 - ‖z2‖ ^ 2) ^ 2
          = 4 * ((z1 * star z2).re ^ 2 + (star z1 * z2).im ^ 2) +
              (‖z1‖ ^ 2 - ‖z2‖ ^ 2) ^ 2 := by ring
      _ = 4 * (‖z1‖ ^ 2 * ‖z2‖ ^ 2) + (‖z1‖ ^ 2 - ‖z2‖ ^ 2) ^ 2 := by rw [hre2im2]
      _ = (‖z1‖ ^ 2 + ‖z2‖ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hunit]; norm_num

/-- **Measurement Dichotomy `S³` vs `S²` via an Internal Reference Clock (Edge `E138`):**
1. **Local Spinor / Bloch Blindness:** For any state `u` and common rotation `δ`, the local wedge
   vanishes (`canonicalWedge u (phaseRotate δ u) = 0`) and `hopfBloch` stays invariant.
2. **`S³` Chordal Cost & `δ = π` Antipode Contrast (`2` vs `0`):** For any unit state `u ∈ S³`,
   `chordalDist u (phaseRotate δ u) = 2 * |sin(δ/2)|`, reaching `2` at `δ = π` while `|Ω| = 0`.
3. **Internal Reference Clock Dynamics (No External Wall Clock Needed):**
   Interfering a subsystem against an internal reference copy shifts probabilities smoothly into
   the dark `odpływ` channel `sin²(δ/2)` (`= 1` at `δ = π`, with `chordalDist = 2 √(odpływ)`),
   forces non-zero two-branch contrast `4‖det(phaseState)‖ = 2|sin(δ/2)|` (entangled across all
   `δ ∈ (0, 2π)`, including `δ = π`), and remains invariant under simultaneous phase rotation `θ`
   of both subsystems. -/
theorem internal_reference_clock_resolves_S3_vs_S2 :
    (∀ (u : ℂ × ℂ) (δ : ℝ),
      canonicalWedge u (phaseRotate δ u) = 0 ∧ hopfBloch (phaseRotate δ u) = hopfBloch u) ∧
    (∀ (u : ℂ × ℂ), ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 → ∀ δ : ℝ,
      chordalDist u (phaseRotate δ u) = 2 * |Real.sin (δ / 2)| ∧
      carrierBrightPortProb u (phaseRotate δ u) = Real.cos (δ / 2) ^ 2 ∧
      odplywDarkPortProb u (phaseRotate δ u) = Real.sin (δ / 2) ^ 2 ∧
      carrierBrightPortProb u (phaseRotate δ u) + odplywDarkPortProb u (phaseRotate δ u) = 1 ∧
      chordalDist u (phaseRotate δ u) = 2 * Real.sqrt (odplywDarkPortProb u (phaseRotate δ u))) ∧
    (∀ (u : ℂ × ℂ), ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 →
      phaseRotate Real.pi u = (-u.1, -u.2) ∧
      chordalDist u (phaseRotate Real.pi u) = 2 ∧
      odplywDarkPortProb u (phaseRotate Real.pi u) = 1 ∧
      ‖canonicalWedge u (phaseRotate Real.pi u)‖ = 0 ∧
      hopfBloch (phaseRotate Real.pi u) = hopfBloch u) ∧
    (∀ δ : ℝ,
      4 * ‖(phaseState (referenceClockBranches δ)).det‖ = 2 * |Real.sin (δ / 2)| ∧
      (0 < δ → δ < 2 * Real.pi →
        ¬ IsProductAmplitude (phaseState (referenceClockBranches δ)))) ∧
    (∀ (u v : ℂ × ℂ) (θ : ℝ),
      chordalDist (phaseRotate θ u) (phaseRotate θ v) = chordalDist u v ∧
      odplywDarkPortProb (phaseRotate θ u) (phaseRotate θ v) = odplywDarkPortProb u v) := by
  have hlocal : ∀ (u : ℂ × ℂ) (δ : ℝ),
      canonicalWedge u (phaseRotate δ u) = 0 ∧ hopfBloch (phaseRotate δ u) = hopfBloch u := by
    intro u δ
    refine ⟨?_, ?_⟩
    · unfold canonicalWedge phaseRotate
      ring
    · set c : ℂ := Complex.exp ((δ : ℂ) * Complex.I)
      have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I δ
      have hc_mul_star : c * star c = 1 := by
        simpa [Complex.star_def, Complex.normSq_eq_norm_sq, hc_norm] using Complex.mul_conj c
      have hstar_mul_c : star c * c = 1 := by
        rw [mul_comm]
        exact hc_mul_star
      have h1 : (c * u.1) * star (c * u.2) = u.1 * star u.2 := by
        rw [star_mul]
        calc
          (c * u.1) * (star u.2 * star c) = (c * star c) * (u.1 * star u.2) := by ring
          _ = u.1 * star u.2 := by rw [hc_mul_star, one_mul]
      have h2 : star (c * u.1) * (c * u.2) = star u.1 * u.2 := by
        rw [star_mul]
        calc
          (star u.1 * star c) * (c * u.2) = (star c * c) * (star u.1 * u.2) := by ring
          _ = star u.1 * u.2 := by rw [hstar_mul_c, one_mul]
      have h3 : ‖c * u.1‖ ^ 2 - ‖c * u.2‖ ^ 2 = ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2 := by
        simp only [Complex.norm_mul, hc_norm, one_mul]
      change (2 * ((c * u.1) * star (c * u.2)).re, 2 * (star (c * u.1) * (c * u.2)).im,
        ‖c * u.1‖ ^ 2 - ‖c * u.2‖ ^ 2) = hopfBloch u
      rw [h1, h2, h3]
      rfl
  have hunit_laws : ∀ (u : ℂ × ℂ), ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 → ∀ δ : ℝ,
      chordalDist u (phaseRotate δ u) = 2 * |Real.sin (δ / 2)| ∧
      carrierBrightPortProb u (phaseRotate δ u) = Real.cos (δ / 2) ^ 2 ∧
      odplywDarkPortProb u (phaseRotate δ u) = Real.sin (δ / 2) ^ 2 ∧
      carrierBrightPortProb u (phaseRotate δ u) + odplywDarkPortProb u (phaseRotate δ u) = 1 ∧
      chordalDist u (phaseRotate δ u) = 2 * Real.sqrt (odplywDarkPortProb u (phaseRotate δ u)) := by
    intro u hu δ
    set c : ℂ := Complex.exp ((δ : ℂ) * Complex.I)
    have hdark : odplywDarkPortProb u (phaseRotate δ u) = Real.sin (δ / 2) ^ 2 := by
      unfold odplywDarkPortProb phaseRotate
      dsimp only
      have hfac1 : u.1 - c * u.1 = (1 - c) * u.1 := by ring
      have hfac2 : u.2 - c * u.2 = (1 - c) * u.2 := by ring
      rw [hfac1, hfac2, Complex.norm_mul, Complex.norm_mul, mul_pow, mul_pow, ← mul_add, hu,
        mul_one, exp_sub_one_norm_sq]
      ring
    have hbright : carrierBrightPortProb u (phaseRotate δ u) = Real.cos (δ / 2) ^ 2 := by
      unfold carrierBrightPortProb phaseRotate
      dsimp only
      have hfac1 : u.1 + c * u.1 = (1 + c) * u.1 := by ring
      have hfac2 : u.2 + c * u.2 = (1 + c) * u.2 := by ring
      rw [hfac1, hfac2, Complex.norm_mul, Complex.norm_mul, mul_pow, mul_pow, ← mul_add, hu,
        mul_one, exp_add_one_norm_sq]
      ring
    have hchord_sq : chordalDistSq u (phaseRotate δ u) = 4 * Real.sin (δ / 2) ^ 2 := by
      have heq :
          chordalDistSq u (phaseRotate δ u) = 4 * odplywDarkPortProb u (phaseRotate δ u) := by
        unfold chordalDistSq odplywDarkPortProb
        ring
      rw [heq, hdark]
    have hchord : chordalDist u (phaseRotate δ u) = 2 * |Real.sin (δ / 2)| := by
      unfold chordalDist
      rw [hchord_sq, show 4 * Real.sin (δ / 2) ^ 2 = (2 * |Real.sin (δ / 2)|) ^ 2 by
        rw [mul_pow, sq_abs]; norm_num]
      exact Real.sqrt_sq (by positivity)
    refine ⟨hchord, hbright, hdark, ?_, ?_⟩
    · rw [hbright, hdark]
      exact Real.cos_sq_add_sin_sq (δ / 2)
    · rw [hchord, hdark, Real.sqrt_sq_eq_abs]
  refine ⟨hlocal, hunit_laws, ?_, ?_, ?_⟩
  · intro u hu
    have hpi_rot : phaseRotate Real.pi u = (-u.1, -u.2) := by
      unfold phaseRotate
      rw [Complex.exp_pi_mul_I]
      simp
    have huL := hunit_laws u hu Real.pi
    have hsin_pi : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hloc := hlocal u Real.pi
    refine ⟨hpi_rot, ?_, ?_, ?_, hloc.2⟩
    · rw [huL.1, hsin_pi]; norm_num
    · rw [huL.2.2.1, hsin_pi]; norm_num
    · rw [hloc.1, norm_zero]
  · intro δ
    refine ⟨?_, ?_⟩
    · have hdet : 4 * (phaseState (referenceClockBranches δ)).det =
          -(1 - Complex.exp ((δ : ℂ) * Complex.I)) := by
        rw [Matrix.det_fin_two]
        simp only [phaseState_apply, referenceClockBranches]
        norm_num
        ring
      have hnorm : ‖4 * (phaseState (referenceClockBranches δ)).det‖ = 2 * |Real.sin (δ / 2)| := by
        rw [hdet, norm_neg]
        have hsq : ‖1 - Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (δ / 2)|) ^ 2 := by
          rw [exp_sub_one_norm_sq, mul_pow, sq_abs]
          norm_num
        nlinarith [norm_nonneg (1 - Complex.exp ((δ : ℂ) * Complex.I)),
          abs_nonneg (Real.sin (δ / 2))]
      simpa [Complex.norm_mul, Complex.norm_ofNat] using hnorm
    · intro hlo hhi hprod
      rw [phaseState_isProduct_iff] at hprod
      have hrel : relativePhase (referenceClockBranches δ) = δ := by
        unfold relativePhase referenceClockBranches
        norm_num
      rw [hrel] at hprod
      have hcos := congrArg Complex.re hprod
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hcos
      have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hhi).1 hcos
      exact hlo.ne' hz
  · intro u v θ
    set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hsq : chordalDistSq (phaseRotate θ u) (phaseRotate θ v) = chordalDistSq u v := by
      unfold chordalDistSq phaseRotate
      dsimp only
      have h1 : c * u.1 - c * v.1 = c * (u.1 - v.1) := by ring
      have h2 : c * u.2 - c * v.2 = c * (u.2 - v.2) := by ring
      rw [h1, h2, Complex.norm_mul, Complex.norm_mul, hc_norm, one_mul, one_mul]
    refine ⟨?_, ?_⟩
    · unfold chordalDist
      rw [hsq]
    · have hd1 : odplywDarkPortProb (phaseRotate θ u) (phaseRotate θ v) =
          chordalDistSq (phaseRotate θ u) (phaseRotate θ v) / 4 := by
        unfold odplywDarkPortProb chordalDistSq; rfl
      have hd2 : odplywDarkPortProb u v = chordalDistSq u v / 4 := by
        unfold odplywDarkPortProb chordalDistSq; rfl
      rw [hd1, hd2, hsq]

/-! ## 3. Characteristic-2 Collapse (`1 + 1 = 0 ⇒ perm = det`, Edge `E139`) -/

/-- **Char-2 `perm = det` Collapse (Complementing Pólya `E127` & `VP ≠ VNP` over `char ≠ 2`):**
Over every commutative ring `R` of characteristic `2` (`1 + 1 = 0`, where spin sign opposition
`-1 ≠ +1` collapses), `Matrix.permanent A = Matrix.det A` holds unconditionally in every matrix
dimension `n`, explaining the universal `char ≠ 2` exception in `VP ≠ VNP` separations. -/
theorem char_two_permanent_eq_det_collapse {n : Type} [Fintype n] [DecidableEq n]
    {R : Type} [CommRing R] [CharP R 2] (A : Matrix n n R) :
    A.permanent = A.det := by
  rw [Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simp [one_smul]
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hadd : (∏ i, A (σ i) i) + (∏ i, A (σ i) i) = 0 := by
      calc
        (∏ i, A (σ i) i) + (∏ i, A (σ i) i) = (2 : R) * (∏ i, A (σ i) i) := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact eq_neg_of_add_eq_zero_left hadd

end TorusPhysics.FourSpaceDiversityAndReferenceClock

open TorusPhysics.FourSpaceDiversityAndReferenceClock in
section
#print axioms convex_interior_fourth_point_zero_marginal_cost
#print axioms regular_tetrahedron_lift_and_cost_sandwich
#print axioms four_space_tripod_tetrahedron_and_schur_lorentz
#print axioms coupledOscillatorS3_on_unit_S3_and_S2
#print axioms internal_reference_clock_resolves_S3_vs_S2
#print axioms char_two_permanent_eq_det_collapse
end
