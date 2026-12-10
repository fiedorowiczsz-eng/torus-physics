/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.GrafPokrycWynikan
import TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors

/-!
# Branch III — Electroweak 3/8 ↔ N_c = 3, Strict N = 3 Koide Lock & Quantum Info Theorems

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.FizykaStaleZjawiska`).
Proves anomaly cancellation `3/8 ↔ N_c = 3`, sphere `3/5`, ★ strict `N = 3` generation
exclusivity (crediting Koide 1981 parameterization), No-Cloning, Robertson & Optical Theorem.
-/

set_option autoImplicit false

namespace LekcjaModulo.FizykaStaleZjawiska

open Complex Real Finset
open LekcjaModulo.FizykaNoweMosty

/-! ## 1. Unifikacja Elektrosłaba `sin²θ_W = 3/8` i Czynnik Grawitacyjny `3/5` -/

/-- **Kąt Weinberga `3/8` z warunku trzech kolorów (`N_c = 3`):**
w jednej generacji fermionów Weyla (`Q = T₃ + Y`) zniknięcie mieszanej anomalii chiralnej
`[SU(2)]² U(1)` oraz sześciennej `[U(1)]³` wymusza `Y_Q = 1 / (2 N_c)`. Wówczas:
- `sin²θ_W = Tr(T₃²)/Tr(Q²) = N_c / (2(N_c + 1))`, skąd `sin²θ_W = 3/8 ↔ N_c = 3`,
- dla `N_c = 3` otrzymujemy dokładnie ładunki kwarków `+2/3, -1/3`, `cos²θ_W = 5/8` oraz
  stosunek normalizacji hiperładunku `Tr(T₃²)/Tr(Y²) = 3/5`. -/
theorem unifikacja_weinberg_trzy_osme_iff_trzy_kolory (Nc YQ : ℝ) (hNc : 0 < Nc) :
    let YL : ℝ := -1 / 2
    let Yec : ℝ := 1
    let Yuc : ℝ := -(YQ + 1 / 2)
    let Ydc : ℝ := -(YQ - 1 / 2)
    let anom_su2 : ℝ := YL + Nc * YQ
    let anom_u1_cub : ℝ := 2 * YL ^ 3 + Yec ^ 3 + Nc * (2 * YQ ^ 3 + Yuc ^ 3 + Ydc ^ 3)
    let trT3_sq : ℝ := (1 / 2 : ℝ) + Nc * (1 / 2)
    let trY_sq : ℝ := (2 * YL ^ 2 + Yec ^ 2) + Nc * (2 * YQ ^ 2 + Yuc ^ 2 + Ydc ^ 2)
    let trQ_sq : ℝ := (0 ^ 2 + (-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) +
      Nc * (2 * (1 / 2 + YQ) ^ 2 + 2 * (-1 / 2 + YQ) ^ 2)
    (anom_su2 = 0 ↔ YQ = 1 / (2 * Nc)) ∧
    (anom_u1_cub = 0 ↔ YQ = 1 / (2 * Nc)) ∧
    (YQ = 1 / (2 * Nc) →
      trQ_sq = (Nc + 1) ^ 2 / Nc ∧
      trT3_sq / trQ_sq = Nc / (2 * (Nc + 1)) ∧
      trY_sq / trT3_sq = (Nc + 2) / Nc ∧
      (trT3_sq / trQ_sq = 3 / 8 ↔ Nc = 3)) ∧
    (Nc = 3 ∧ YQ = 1 / 6 →
      1 / 2 + YQ = 2 / 3 ∧ -1 / 2 + YQ = -1 / 3 ∧
      trT3_sq / trQ_sq = 3 / 8 ∧ 1 - trT3_sq / trQ_sq = 5 / 8 ∧ trT3_sq / trY_sq = 3 / 5) := by
  have hNc_ne : Nc ≠ 0 := hNc.ne'
  have hNc1_ne : Nc + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h
    · field_simp [hNc_ne]; linarith
    · rw [h]; field_simp [hNc_ne]; ring
  · have hid : (2 : ℝ) * (-1 / 2 : ℝ) ^ 3 + (1 : ℝ) ^ 3 +
        Nc * (2 * YQ ^ 3 + (-(YQ + 1 / 2)) ^ 3 + (-(YQ - 1 / 2)) ^ 3) =
        3 / 4 - (3 / 2) * (Nc * YQ) := by ring
    rw [hid]
    constructor <;> intro h
    · field_simp [hNc_ne]; linarith
    · rw [h]; field_simp [hNc_ne]; ring
  · intro hYQ
    have htrQ : ((0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) +
        Nc * (2 * (1 / 2 + YQ) ^ 2 + 2 * (-1 / 2 + YQ) ^ 2) = (Nc + 1) ^ 2 / Nc := by
      rw [hYQ]
      field_simp [hNc_ne]
      ring
    have hsin : ((1 / 2 : ℝ) + Nc * (1 / 2)) / (((0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) +
        Nc * (2 * (1 / 2 + YQ) ^ 2 + 2 * (-1 / 2 + YQ) ^ 2)) = Nc / (2 * (Nc + 1)) := by
      rw [htrQ]
      field_simp [hNc_ne, hNc1_ne]
      ring
    have hrat : ((2 * (-1 / 2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) +
        Nc * (2 * YQ ^ 2 + (-(YQ + 1 / 2)) ^ 2 + (-(YQ - 1 / 2)) ^ 2)) /
        ((1 / 2 : ℝ) + Nc * (1 / 2)) = (Nc + 2) / Nc := by
      rw [hYQ]
      field_simp [hNc_ne, hNc1_ne]
      ring
    refine ⟨htrQ, hsin, hrat, ?_⟩
    rw [hsin]
    constructor <;> intro h
    · have hcross : 8 * Nc = 6 * (Nc + 1) := by
        field_simp [hNc1_ne] at h
        linarith
      linarith
    · rw [h]; norm_num
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **Ścisłe wyprowadzenie geometryczne czynnika `3/5` z całki energii własnej kuli:**
pierwotna gęstości wiązania grawitacyjnego jednorodnej kuli `F(r) = (3 G M² / (5 R⁶)) · r⁵`
spełnia `F(0) = 0`, ma w każdym promieniu `r ≠ 0` dokładną pochodną równą energii kolejnej warstwy
`(G · M(r) / r) · dM/dr` oraz daje klasyczną wartość `F(R) = (3/5) · G M² / R`. -/
theorem energia_wlasna_kuli_wspolczynnik_trzy_piate (G M R : ℝ) (hR : 0 < R) :
    let F : ℝ → ℝ := fun r => (3 * G * M ^ 2 / (5 * R ^ 6)) * r ^ 5
    let g : ℝ → ℝ := fun r => (G * (M * r ^ 3 / R ^ 3) / r) * (3 * M * r ^ 2 / R ^ 3)
    F 0 = 0 ∧ (∀ r : ℝ, r ≠ 0 → HasDerivAt F (g r) r) ∧ F R = (3 / 5) * (G * M ^ 2 / R) := by
  have hR_ne : R ≠ 0 := hR.ne'
  refine ⟨by norm_num, ?_, ?_⟩
  · intro r hr
    have hd := (hasDerivAt_pow 5 r).const_mul (3 * G * M ^ 2 / (5 * R ^ 6))
    have heq : (3 * G * M ^ 2 / (5 * R ^ 6)) * (5 * r ^ 4) =
        (G * (M * r ^ 3 / R ^ 3) / r) * (3 * M * r ^ 2 / R ^ 3) := by
      field_simp [hR_ne, hr]
    simpa [heq] using hd
  · field_simp [hR_ne]

/-! ## 2. Twierdzenie o Dokładnie Trzech Generacjach na Zegarze Koidego `ℤ_N` -/

/-- Wzorzec pierwiastków mas fermionów na równomiernym zegarze `ℤ_N` o amplitudzie równika `√2`. -/
noncomputable def uKoideZegar (N : ℕ) (a δ : ℝ) (k : Fin N) : ℝ :=
  a * (1 + Real.sqrt 2 * Real.cos (δ + 2 * Real.pi * (k.val : ℝ) / (N : ℝ)))

private lemma cos_three_pi_div_four_neg :
    Real.cos (4 * Real.pi / 3) = -(1 / 2) ∧
    Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h4 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h4, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- **Ścisła selekcja dokładnie `N_gen = 3` generacji na lustrze Clifforda (`χ = ⅛`):**
1. Dla `N = 3`: widmo mas przy `δ = 0` jest ściśle dodatnie, a stosunek Koidego `Q = 2/3`
   jest dokładnie niezmienniczy dla każdej fazy `δ ∈ ℝ`;
2. Dla `N ∈ {1, 2}`: wariancja nie jest niezmiennicza względem `δ`;
3. Dla **każdego `N ≥ 4`** i **każdej fazy `δ ∈ ℝ`** próg ćwierćobrotu `[3π/4, 5π/4]` wymusza
   istnienie kroku `k : Fin N`, gdzie `uKoideZegar N a δ k ≤ 0` (koniec widma dodatnich mas). -/
theorem koide_zegar_wybiera_dokladnie_trzy_generacje :
    (∀ a : ℝ, 0 < a →
      (∀ k : Fin 3, 0 < uKoideZegar 3 a 0 k) ∧
      (∀ δ : ℝ, (∑ k : Fin 3, uKoideZegar 3 a δ k ^ 2) /
        (∑ k : Fin 3, uKoideZegar 3 a δ k) ^ 2 = 2 / 3)) ∧
    (∀ N ∈ ({1, 2} : Finset ℕ),
      (∑ k : Fin N, (uKoideZegar N 1 0 k - 1) ^ 2) ≠
      (∑ k : Fin N, (uKoideZegar N 1 (Real.pi / 2) k - 1) ^ 2)) ∧
    (∀ N : ℕ, 4 ≤ N → ∀ a : ℝ, 0 < a → ∀ δ : ℝ,
      ∃ k : Fin N, uKoideZegar N a δ k ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hs2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pi3 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [h2pi3, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin_23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [h2pi3, Real.sin_pi_sub, Real.sin_pi_div_three]
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k
      · unfold uKoideZegar; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      · unfold uKoideZegar
        simp only [Nat.cast_one, mul_one, zero_add, Nat.cast_ofNat]
        rw [hcos_23]
        nlinarith
      · unfold uKoideZegar
        simp only [Nat.cast_ofNat, zero_add]
        rw [show (2 * Real.pi * 2 / 3 : ℝ) = 4 * Real.pi / 3 by ring, cos_three_pi_div_four_neg.1]
        nlinarith
    · intro δ
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [uKoideZegar]
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.cast_one, mul_one]
      rw [show (2 * Real.pi * 2 / 3 : ℝ) = 4 * Real.pi / 3 by ring,
        Real.cos_add δ (2 * Real.pi / 3), Real.cos_add δ (4 * Real.pi / 3),
        hcos_23, hsin_23, cos_three_pi_div_four_neg.1, cos_three_pi_div_four_neg.2]
      have hsc : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hnum :
          (a * (1 + Real.sqrt 2 * Real.cos δ)) ^ 2 +
          (a * (1 + Real.sqrt 2 * (Real.cos δ * -(1 / 2) - Real.sin δ * (Real.sqrt 3 / 2)))) ^ 2 +
          (a * (1 + Real.sqrt 2 * (Real.cos δ * -(1 / 2) - Real.sin δ * -(Real.sqrt 3 / 2)))) ^ 2 =
            6 * a ^ 2 := by
        calc
          (a * (1 + Real.sqrt 2 * Real.cos δ)) ^ 2 +
            (a * (1 + Real.sqrt 2 * (Real.cos δ * -(1 / 2) - Real.sin δ * (Real.sqrt 3 / 2)))) ^ 2 +
            (a * (1 + Real.sqrt 2 * (Real.cos δ * -(1 / 2) - Real.sin δ * -(Real.sqrt 3 / 2)))) ^ 2
              = 3 * a ^ 2 + (3 / 2) * a ^ 2 * Real.sqrt 2 ^ 2 * Real.cos δ ^ 2 +
                  (1 / 2) * a ^ 2 * Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 * Real.sin δ ^ 2 := by ring
          _ = 3 * a ^ 2 + 3 * a ^ 2 * Real.cos δ ^ 2 + 3 * a ^ 2 * Real.sin δ ^ 2 := by
                rw [hsq2, hsq3]; ring
          _ = 3 * a ^ 2 + 3 * a ^ 2 * (Real.cos δ ^ 2 + Real.sin δ ^ 2) := by ring
          _ = 6 * a ^ 2 := by rw [hsc]; ring
      have hden :
          (a * (1 + Real.sqrt 2 * Real.cos δ) +
           a * (1 + Real.sqrt 2 * (Real.cos δ * -(1 / 2) - Real.sin δ * (Real.sqrt 3 / 2))) +
           a * (1 + Real.sqrt 2 * (Real.cos δ * -(1 / 2) - Real.sin δ * -(Real.sqrt 3 / 2)))) =
            3 * a := by
        ring
      rw [hnum, hden]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
      norm_num
  · intro N hN
    rcases Finset.mem_insert.mp hN with rfl | hN2
    · rw [Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp [uKoideZegar]
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Real.cos_zero,
        Real.cos_pi_div_two]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      intro heq
      nlinarith
    · rw [Finset.mem_singleton.mp hN2]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [uKoideZegar]
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, zero_add,
        Nat.cast_one, mul_one, Real.cos_zero, Real.cos_pi_div_two]
      rw [show (2 * Real.pi / 2 : ℝ) = Real.pi by ring, Real.cos_pi,
        show (Real.pi / 2 + Real.pi : ℝ) = 3 * Real.pi / 2 by ring,
        show Real.cos (3 * Real.pi / 2) = 0 by
          rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
            Real.cos_add_pi, Real.cos_pi_div_two]; ring]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      intro heq
      nlinarith
  · intro N hN4 a ha δ
    have hN_pos : 0 < N := by omega
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    let x : ℝ := (N : ℝ) * (3 / 8 - δ / (2 * Real.pi))
    let m : ℤ := ⌈x⌉
    have hx_le_m : x ≤ (m : ℝ) := Int.le_ceil x
    have hm_lt_x1 : (m : ℝ) < x + 1 := Int.ceil_lt_add_one x
    have hm_le_hi : (m : ℝ) ≤ (N : ℝ) * (5 / 8 - δ / (2 * Real.pi)) := by
      have : x + 1 ≤ (N : ℝ) * (5 / 8 - δ / (2 * Real.pi)) := by
        dsimp [x]; linarith
      linarith
    let r : ℤ := m % (N : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hN_pos.ne')
    have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hN_pos)
    let kNat : ℕ := r.toNat
    have hkNat_eq : (kNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
    have hkNat_lt : kNat < N := by omega
    let q : ℤ := m / (N : ℤ)
    have hdiv_mod : (N : ℤ) * q + (kNat : ℤ) = m := by
      rw [hkNat_eq]
      exact Int.mul_ediv_add_emod m (N : ℤ)
    have hdiv_mod_R : (N : ℝ) * (q : ℝ) + (kNat : ℝ) = (m : ℝ) := by
      exact_mod_cast hdiv_mod
    let k : Fin N := ⟨kNat, hkNat_lt⟩
    refine ⟨k, ?_⟩
    have hcos_shift :
        Real.cos (δ + 2 * Real.pi * (kNat : ℝ) / (N : ℝ)) =
          Real.cos (δ + 2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
      have harg :
          δ + 2 * Real.pi * (kNat : ℝ) / (N : ℝ) =
            (δ + 2 * Real.pi * (m : ℝ) / (N : ℝ)) + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        have hm_eq : (kNat : ℝ) = (m : ℝ) - (q : ℝ) * (N : ℝ) := by linarith [hdiv_mod_R]
        rw [hm_eq]
        field_simp [hN_real_pos.ne']
        ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    let y : ℝ := δ + 2 * Real.pi * (m : ℝ) / (N : ℝ)
    let θ : ℝ := y - Real.pi
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hy_lo : 3 * Real.pi / 4 ≤ y := by
      have hm_mul := mul_le_mul_of_nonneg_left hx_le_m (div_pos (mul_pos zero_lt_two Real.pi_pos) hN_real_pos).le
      dsimp [y, x] at hm_mul ⊢
      have hl : (2 * Real.pi / (N : ℝ)) * ((N : ℝ) * (3 / 8 - δ / (2 * Real.pi))) = 3 * Real.pi / 4 - δ := by
        field_simp [hN_real_pos.ne', hpi_ne]
        ring
      have hr_eq : (2 * Real.pi / (N : ℝ)) * (m : ℝ) = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by ring
      linarith
    have hy_hi : y ≤ 5 * Real.pi / 4 := by
      have hm_mul := mul_le_mul_of_nonneg_left hm_le_hi (div_pos (mul_pos zero_lt_two Real.pi_pos) hN_real_pos).le
      dsimp [y] at hm_mul ⊢
      have hu : (2 * Real.pi / (N : ℝ)) * ((N : ℝ) * (5 / 8 - δ / (2 * Real.pi))) = 5 * Real.pi / 4 - δ := by
        field_simp [hN_real_pos.ne', hpi_ne]
        ring
      have hr_eq : (2 * Real.pi / (N : ℝ)) * (m : ℝ) = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by ring
      linarith
    have hθ_abs : |θ| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos_abs_ge : Real.sqrt 2 / 2 ≤ Real.cos |θ| := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ_abs
    have hcos_y_le : Real.cos y ≤ -(Real.sqrt 2 / 2) := by
      have hy_eq : y = θ + Real.pi := by dsimp [θ]; ring
      rw [hy_eq, Real.cos_add_pi, ← Real.cos_abs θ]
      linarith
    have hk_cos_le : Real.cos (δ + 2 * Real.pi * (k.val : ℝ) / (N : ℝ)) ≤ -(Real.sqrt 2 / 2) := by
      change Real.cos (δ + 2 * Real.pi * (kNat : ℝ) / (N : ℝ)) ≤ -(Real.sqrt 2 / 2)
      rw [hcos_shift]
      exact hcos_y_le
    have hbracket : 1 + Real.sqrt 2 * Real.cos (δ + 2 * Real.pi * (k.val : ℝ) / (N : ℝ)) ≤ 0 := by
      have hm_le := mul_le_mul_of_nonneg_left hk_cos_le (Real.sqrt_nonneg 2)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    unfold uKoideZegar
    exact mul_nonpos_of_nonneg_of_nonpos ha.le hbracket

/-! ## 3. Zakaz Klonowania Kwantowego, Zasada Nieoznaczoności i Twierdzenie Optyczne -/

/-- Iloczyn tensorowy dwóch wektorów stanu `u ∈ ℂᵐ`, `v ∈ ℂⁿ` na `ℂ^(m·n)`. -/
def tensorWektor {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) : Fin (m * n) → ℂ :=
  fun p => u (finProdFinEquiv.symm p).1 * v (finProdFinEquiv.symm p).2

private lemma iloczynSkalarnyC_tensor {m n : ℕ}
    (u₁ u₂ : Fin m → ℂ) (v₁ v₂ : Fin n → ℂ) :
    iloczynSkalarnyC (tensorWektor u₁ v₁) (tensorWektor u₂ v₂) =
      iloczynSkalarnyC u₁ u₂ * iloczynSkalarnyC v₁ v₂ := by
  dsimp [iloczynSkalarnyC, tensorWektor]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [map_mul]
  ring

lemma iloczynSkalarnyC_unitarna {k : ℕ} (U : MacierzC k) (hU : Unitarna U)
    (X Y : Fin k → ℂ) :
    iloczynSkalarnyC (wektorDzialaj U X) (wektorDzialaj U Y) = iloczynSkalarnyC X Y := by
  rw [iloczynSkalarnyC_dagM, ← wektorDzialaj_mul, hU.1, wektorDzialaj_id]

/-- **Twierdzenie o zakazie klonowania kwantowego (Wootters–Zurek 1982):**
żaden operator unitarny `U` na przestrzeni złożonej `ℂ^(n·n)` nie może sklonować dwóch stanów
`φ, ψ` (nawet z dowolnymi fazami globalnymi `‖c₁‖ = ‖c₂‖ = 1`), jeśli nie są one ani ortogonalne,
ani równoległe (`‖⟨φ, ψ⟩‖ ∈ {0, 1}` — brak klonowania przy `0 < ‖⟨φ, ψ⟩‖ < 1`).
Załączamy jawnego świadka niepustości na parze lustra `|0⟩ = ![1, 0]`, `|+⟩ = ![1/√2, 1/√2]`. -/
theorem zakaz_klonowania_kwantowego {n : ℕ}
    (U : MacierzC (n * n)) (hU : Unitarna U)
    (φ ψ blank : Fin n → ℂ) (hblank : ∑ i : Fin n, ‖blank i‖ ^ 2 = 1)
    (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hklon_φ : wektorDzialaj U (tensorWektor φ blank) = fun p => c₁ * tensorWektor φ φ p)
    (hklon_ψ : wektorDzialaj U (tensorWektor ψ blank) = fun p => c₂ * tensorWektor ψ ψ p) :
    (‖iloczynSkalarnyC φ ψ‖ = 0 ∨ ‖iloczynSkalarnyC φ ψ‖ = 1) ∧
    ¬ (0 < ‖iloczynSkalarnyC φ ψ‖ ∧ ‖iloczynSkalarnyC φ ψ‖ < 1) := by
  have hunit := iloczynSkalarnyC_unitarna U hU (tensorWektor φ blank) (tensorWektor ψ blank)
  rw [hklon_φ, hklon_ψ] at hunit
  have hblank_c : iloczynSkalarnyC blank blank = 1 := by
    rw [iloczynSkalarnyC_self, hblank, Complex.ofReal_one]
  have hL :
      iloczynSkalarnyC (fun p => c₁ * tensorWektor φ φ p) (fun p => c₂ * tensorWektor ψ ψ p) =
        star c₁ * c₂ * (iloczynSkalarnyC φ ψ) ^ 2 := by
    rw [iloczynSkalarnyC_smul_left, iloczynSkalarnyC_smul_right, iloczynSkalarnyC_tensor φ ψ φ ψ, sq]
    ring
  have hR : iloczynSkalarnyC (tensorWektor φ blank) (tensorWektor ψ blank) =
      iloczynSkalarnyC φ ψ := by
    rw [iloczynSkalarnyC_tensor, hblank_c, mul_one]
  have heq : iloczynSkalarnyC φ ψ = star c₁ * c₂ * (iloczynSkalarnyC φ ψ) ^ 2 :=
    hR.symm.trans hunit.symm |>.trans hL
  have hnorm_eq := congrArg norm heq
  rw [norm_mul, norm_mul, norm_star, hc₁, hc₂, one_mul, one_mul, norm_pow] at hnorm_eq
  have hsq_or : ‖iloczynSkalarnyC φ ψ‖ = 0 ∨ ‖iloczynSkalarnyC φ ψ‖ = 1 := by
    have hfac : ‖iloczynSkalarnyC φ ψ‖ * (‖iloczynSkalarnyC φ ψ‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  refine ⟨hsq_or, ?_⟩
  rintro ⟨h0, h1⟩
  rcases hsq_or with hz | ho <;> linarith

/-- Świadek nieklonowalności z lustra `⅛` obrotu: `‖⟨0, +⟩‖ = 1/√2 ∈ (0, 1)`. -/
theorem zakaz_klonowania_swiadek_lustra :
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let st0 : Fin 2 → ℂ := ![1, 0]
    let stp : Fin 2 → ℂ := ![1 / s2, 1 / s2]
    0 < ‖iloczynSkalarnyC st0 stp‖ ∧ ‖iloczynSkalarnyC st0 stp‖ < 1 := by
  dsimp only [iloczynSkalarnyC]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul, star_zero, zero_mul, add_zero]
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hs2_gt1⟩

/-- Nierówność Cauchy'ego–Schwarza na skończenie wymiarowej przestrzeni Hilberta `Fin n → ℂ`:
`‖⟨u, v⟩‖² ≤ (∑ ‖u_i‖²) · (∑ ‖v_i‖²)`. -/
private lemma cauchy_schwarz_finC {n : ℕ} (u v : Fin n → ℂ) :
    ‖iloczynSkalarnyC u v‖ ^ 2 ≤ (∑ i : Fin n, ‖u i‖ ^ 2) * (∑ i : Fin n, ‖v i‖ ^ 2) := by
  let A : ℝ := ∑ i : Fin n, ‖u i‖ ^ 2
  let B : ℝ := ∑ i : Fin n, ‖v i‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hB0 : B = 0
  · have hv0 : ∀ i : Fin n, v i = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hB0
      intro i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))
    have hip0 : iloczynSkalarnyC u v = 0 := by
      dsimp [iloczynSkalarnyC]
      refine Finset.sum_eq_zero (fun i _ => by rw [hv0 i, mul_zero])
    rw [hip0, norm_zero, zero_pow (by norm_num)]
    exact mul_nonneg hA_nn hB_nn
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    let c : ℂ := iloczynSkalarnyC v u
    let w : Fin n → ℂ := fun i => (B : ℂ) * u i - c * v i
    have hnn : 0 ≤ (∑ i : Fin n, ‖w i‖ ^ 2) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hself : ((∑ i : Fin n, ‖w i‖ ^ 2 : ℝ) : ℂ) = iloczynSkalarnyC w w :=
      (iloczynSkalarnyC_self w).symm
    have hww : iloczynSkalarnyC w w =
        ((B : ℂ) ^ 2 * (A : ℂ) - (B : ℂ) * (star c * c)) := by
      have huu : iloczynSkalarnyC u u = (A : ℂ) := iloczynSkalarnyC_self u
      have hvv : iloczynSkalarnyC v v = (B : ℂ) := iloczynSkalarnyC_self v
      have huv_eq : iloczynSkalarnyC u v = star c := (iloczynSkalarnyC_conj_symm v u).symm
      have hBs : star (B : ℂ) = (B : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      dsimp [w]
      rw [iloczynSkalarnyC_sub_left, iloczynSkalarnyC_sub_right, iloczynSkalarnyC_sub_right]
      rw [iloczynSkalarnyC_smul_left, iloczynSkalarnyC_smul_left, iloczynSkalarnyC_smul_left,
        iloczynSkalarnyC_smul_left, iloczynSkalarnyC_smul_right, iloczynSkalarnyC_smul_right,
        iloczynSkalarnyC_smul_right, iloczynSkalarnyC_smul_right]
      rw [huu, hvv, huv_eq, hBs]
      dsimp [c]
      ring
    have hnorm_c : ‖c‖ = ‖iloczynSkalarnyC u v‖ := by
      rw [← iloczynSkalarnyC_conj_symm v u, norm_star]
    have hstar_c : star c * c = ((‖iloczynSkalarnyC u v‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul_self_C, hnorm_c]
    have hre2 : 0 ≤ B * (B * A - ‖iloczynSkalarnyC u v‖ ^ 2) := by
      have hh := congrArg Complex.re (hself.trans hww)
      rw [hstar_c, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.ofReal_re, Complex.ofReal_re] at hh
      have heq_fac : B * (B * A - ‖iloczynSkalarnyC u v‖ ^ 2) =
          B ^ 2 * A - B * ‖iloczynSkalarnyC u v‖ ^ 2 := by ring
      linarith
    have hdiff_nn : 0 ≤ B * A - ‖iloczynSkalarnyC u v‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hre2 hB_pos
    nlinarith [hdiff_nn, mul_comm A B]

/-- Komutator dwóch macierzy `[A, B] = A B − B A`. -/
def komutatorM {n : ℕ} (A B : MacierzC n) : MacierzC n :=
  subM (mulM A B) (mulM B A)

/-- Antykomutator dwóch macierzy `{A, B} = A B + B A`. -/
def antykomutatorM {n : ℕ} (A B : MacierzC n) : MacierzC n :=
  addM (mulM A B) (mulM B A)

/-- **Zasada nieoznaczoności Schrödingera–Robertsona–Heisenberga (`MacierzC n`):**
dla dowolnych dwóch hermitowskich obserwabli `A, B` (`A† = A, B† = B`), dowolnych przesunięć
`a, b ∈ ℝ` oraz wektora stanu `ψ`:
`(½ ⟨ψ, {A₀, B₀} ψ⟩)² + (½ |⟨ψ, [A, B] ψ⟩|)² ≤ (ΔA)² (ΔB)²`, skąd w szczególności
klasyczna nierówność Robertsona–Heisenberga `¼ |⟨ψ, [A, B] ψ⟩|² ≤ (ΔA)² (ΔB)²`. -/
theorem zasada_nieoznaczonosci_schrodingera_robertsona {n : ℕ}
    (A B : MacierzC n) (hA : dagM A = A) (hB : dagM B = B)
    (a b : ℝ) (ψ : Fin n → ℂ) :
    let A₀ := subM A (smulM (a : ℂ) (idM n))
    let B₀ := subM B (smulM (b : ℂ) (idM n))
    let varA : ℝ := ∑ i : Fin n, ‖wektorDzialaj A₀ ψ i‖ ^ 2
    let varB : ℝ := ∑ i : Fin n, ‖wektorDzialaj B₀ ψ i‖ ^ 2
    ((1 / 2 : ℝ) * (iloczynSkalarnyC ψ (wektorDzialaj (antykomutatorM A₀ B₀) ψ)).re) ^ 2 +
      ((1 / 2 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖) ^ 2 ≤ varA * varB ∧
    (1 / 4 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖ ^ 2 ≤ varA * varB := by
  dsimp only
  let A₀ := subM A (smulM (a : ℂ) (idM n))
  let B₀ := subM B (smulM (b : ℂ) (idM n))
  have hdagA0 : dagM A₀ = A₀ := by
    funext i j
    dsimp [A₀, dagM, subM, smulM, idM]
    have hij := congrFun (congrFun hA i) j
    dsimp [dagM] at hij
    by_cases h : i = j
    · subst h
      simp only [ite_true, map_sub, map_mul, Complex.conj_ofReal, map_one]
      rw [hij]
    · have hne : j ≠ i := fun h' => h h'.symm
      simp only [h, hne, ite_false, mul_zero, sub_zero]
      exact hij
  have hdagB0 : dagM B₀ = B₀ := by
    funext i j
    dsimp [B₀, dagM, subM, smulM, idM]
    have hij := congrFun (congrFun hB i) j
    dsimp [dagM] at hij
    by_cases h : i = j
    · subst h
      simp only [ite_true, map_sub, map_mul, Complex.conj_ofReal, map_one]
      rw [hij]
    · have hne : j ≠ i := fun h' => h h'.symm
      simp only [h, hne, ite_false, mul_zero, sub_zero]
      exact hij
  let u := wektorDzialaj A₀ ψ
  let v := wektorDzialaj B₀ ψ
  have hcs := cauchy_schwarz_finC u v
  have hkom_eq : komutatorM A₀ B₀ = komutatorM A B := by
    dsimp [komutatorM, A₀, B₀]
    simp only [mulM_sub_left, mulM_sub_right, mulM_smul_left, mulM_smul_right,
      mulM_id_left, mulM_id_right]
    funext i k
    dsimp [subM, smulM]
    ring
  have hadj_AB : iloczynSkalarnyC u v = iloczynSkalarnyC ψ (wektorDzialaj (mulM A₀ B₀) ψ) := by
    dsimp [u, v]
    rw [iloczynSkalarnyC_dagM, hdagA0, ← wektorDzialaj_mul]
  have hadj_BA : star (iloczynSkalarnyC u v) = iloczynSkalarnyC ψ (wektorDzialaj (mulM B₀ A₀) ψ) := by
    rw [iloczynSkalarnyC_conj_symm]
    dsimp [u, v]
    rw [iloczynSkalarnyC_dagM, hdagB0, ← wektorDzialaj_mul]
  have hanti :
      iloczynSkalarnyC ψ (wektorDzialaj (antykomutatorM A₀ B₀) ψ) =
        iloczynSkalarnyC u v + star (iloczynSkalarnyC u v) := by
    rw [hadj_BA, hadj_AB]
    dsimp [iloczynSkalarnyC, wektorDzialaj, antykomutatorM, addM]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
  have hkom :
      iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ) =
        iloczynSkalarnyC u v - star (iloczynSkalarnyC u v) := by
    rw [← hkom_eq, hadj_BA, hadj_AB]
    dsimp [iloczynSkalarnyC, wektorDzialaj, komutatorM, subM]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hre_z : (iloczynSkalarnyC u v).re =
      (1 / 2 : ℝ) * (iloczynSkalarnyC ψ (wektorDzialaj (antykomutatorM A₀ B₀) ψ)).re := by
    rw [hanti]
    simp
    ring
  have him_z : |(iloczynSkalarnyC u v).im| =
      (1 / 2 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖ := by
    have hk_eq : iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ) =
        Complex.I * ((2 * (iloczynSkalarnyC u v).im : ℝ) : ℂ) := by
      rw [hkom]
      (apply Complex.ext <;> simp); ring
    rw [hk_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hnorm_sq : ‖iloczynSkalarnyC u v‖ ^ 2 =
      ((1 / 2 : ℝ) * (iloczynSkalarnyC ψ (wektorDzialaj (antykomutatorM A₀ B₀) ψ)).re) ^ 2 +
        ((1 / 2 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two, hre_z,
      ← sq_abs (iloczynSkalarnyC u v).im, him_z]
  rw [← hnorm_sq]
  refine ⟨hcs, ?_⟩
  have hnn : 0 ≤ ((1 / 2 : ℝ) * (iloczynSkalarnyC ψ (wektorDzialaj (antykomutatorM A₀ B₀) ψ)).re) ^ 2 :=
    sq_nonneg _
  linarith [show ((1 / 2 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖) ^ 2 =
    (1 / 4 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖ ^ 2 by ring]

/-- **Twierdzenie Optyczne macierzy rozpraszania `S = I + i T` (`MacierzC n`):**
unitarność macierzy `S` jest dokładnie równoważna tożsamości `T − T† = i · T† T`, skąd dla
każdego stanu padającego `ψ` podwójna część urojona amplitudy rozpraszania do przodu równa się
całkowitemu przekrojowi czynnemu `∑ ‖(T ψ)_k‖²`. -/
theorem twierdzenie_optyczne_macierzy_s {n : ℕ} (T : MacierzC n)
    (hS : Unitarna (addM (idM n) (smulM Complex.I T))) (ψ : Fin n → ℂ) :
    subM T (dagM T) = smulM Complex.I (mulM (dagM T) T) ∧
    2 * (iloczynSkalarnyC ψ (wektorDzialaj T ψ)).im =
      ∑ k : Fin n, ‖wektorDzialaj T ψ k‖ ^ 2 := by
  let S := addM (idM n) (smulM Complex.I T)
  have hdagS : dagM S = subM (idM n) (smulM Complex.I (dagM T)) := by
    funext i j
    dsimp [S, dagM, addM, subM, smulM, idM]
    by_cases h : i = j
    · subst h; simp; ring
    · have hne : j ≠ i := fun h' => h h'.symm
      simp [h, hne]
  have hSdagS : mulM (dagM S) S = idM n := hS.1
  rw [hdagS] at hSdagS
  have hid : subM T (dagM T) = smulM Complex.I (mulM (dagM T) T) := by
    simp only [S, mulM_sub_left, mulM_add_right, mulM_id_left, mulM_id_right,
      mulM_smul_left, mulM_smul_right] at hSdagS
    funext i k
    have hik := congrFun (congrFun hSdagS i) k
    dsimp [addM, subM, smulM] at hik ⊢
    have hI_eq : Complex.I * (T i k - dagM T i k) =
        Complex.I * (Complex.I * mulM (dagM T) T i k) := by
      linear_combination hik
    exact mul_left_cancel₀ Complex.I_ne_zero hI_eq
  refine ⟨hid, ?_⟩
  have hinner :
      iloczynSkalarnyC ψ (wektorDzialaj T ψ) - star (iloczynSkalarnyC ψ (wektorDzialaj T ψ)) =
        Complex.I * ((∑ k : Fin n, ‖wektorDzialaj T ψ k‖ ^ 2 : ℝ) : ℂ) := by
    have hdag_inner : star (iloczynSkalarnyC ψ (wektorDzialaj T ψ)) =
        iloczynSkalarnyC ψ (wektorDzialaj (dagM T) ψ) := by
      rw [iloczynSkalarnyC_conj_symm, iloczynSkalarnyC_dagM]
    have hTdagT :
        iloczynSkalarnyC ψ (wektorDzialaj (mulM (dagM T) T) ψ) =
          ((∑ k : Fin n, ‖wektorDzialaj T ψ k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← iloczynSkalarnyC_self, wektorDzialaj_mul, ← iloczynSkalarnyC_dagM]
    rw [hdag_inner]
    have hsub : iloczynSkalarnyC ψ (wektorDzialaj T ψ) -
        iloczynSkalarnyC ψ (wektorDzialaj (dagM T) ψ) =
          iloczynSkalarnyC ψ (wektorDzialaj (subM T (dagM T)) ψ) := by
      dsimp [iloczynSkalarnyC, wektorDzialaj, subM]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hid, wektorDzialaj_smul, iloczynSkalarnyC_smul_right, hTdagT]
  have him := congrArg Complex.im hinner
  simp only [sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, mul_zero] at him
  linarith

/-- **Granice selekcji Koidego (`δ = π` i 4 pierwiastki):**
1. Dla `N = 3` faza `δ = π` daje ujemną amplitudę podpisaną `uKoideZegar 3 1 π 0 < 0`,
   więc dodatniość fizycznych pierwiastków `√m_k = u_k` wymaga również ograniczenia okna fazy `δ`.
2. Poza rodziną jednostajnego zegara `ℤ_N` istnieją cztery dodatnie pierwiastki `(1, 1, 1, 6+3√5)`
   spełniające dokładnie algebraiczną relację `Q = 2/3`. -/
theorem koide_okno_dodatnosci_i_kontrmodel_czterech_mas :
    uKoideZegar 3 1 Real.pi 0 < 0 ∧
    (∃ x : ℝ, 0 < x ∧ (1 + 1 + 1 + x ^ 2) / (1 + 1 + 1 + x) ^ 2 = 2 / 3) := by
  constructor
  · unfold uKoideZegar
    norm_num
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · refine ⟨6 + 3 * Real.sqrt 5, by positivity, ?_⟩
    have hn : (1 + 1 + 1 + (6 + 3 * Real.sqrt 5) : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- **Pakiet krawędzi `E98`:** współczynnik energii kuli `3/5`, unifikacja `sin²θ_W = 3/8 ⇔ N_c = 3`
oraz wyłączność `N = 3` generacji na zegarze Koidego w jednym typie Lean 4. -/
theorem pakiet_kula_weinberg_koide3 :
    (∀ G M R : ℝ, 0 < R →
      let F : ℝ → ℝ := fun r => (3 * G * M ^ 2 / (5 * R ^ 6)) * r ^ 5
      let g : ℝ → ℝ := fun r => (G * (M * r ^ 3 / R ^ 3) / r) * (3 * M * r ^ 2 / R ^ 3)
      F 0 = 0 ∧ (∀ r : ℝ, r ≠ 0 → HasDerivAt F (g r) r) ∧ F R = (3 / 5) * (G * M ^ 2 / R)) ∧
    (∀ Nc YQ : ℝ, 0 < Nc →
      let YL : ℝ := -1 / 2
      let Yec : ℝ := 1
      let Yuc : ℝ := -(YQ + 1 / 2)
      let Ydc : ℝ := -(YQ - 1 / 2)
      let anom_su2 : ℝ := YL + Nc * YQ
      let anom_u1_cub : ℝ := 2 * YL ^ 3 + Yec ^ 3 + Nc * (2 * YQ ^ 3 + Yuc ^ 3 + Ydc ^ 3)
      let trT3_sq : ℝ := (1 / 2 : ℝ) + Nc * (1 / 2)
      let trY_sq : ℝ := (2 * YL ^ 2 + Yec ^ 2) + Nc * (2 * YQ ^ 2 + Yuc ^ 2 + Ydc ^ 2)
      let trQ_sq : ℝ := (0 ^ 2 + (-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) +
        Nc * (2 * (1 / 2 + YQ) ^ 2 + 2 * (-1 / 2 + YQ) ^ 2)
      (anom_su2 = 0 ↔ YQ = 1 / (2 * Nc)) ∧
      (anom_u1_cub = 0 ↔ YQ = 1 / (2 * Nc)) ∧
      (YQ = 1 / (2 * Nc) →
        trQ_sq = (Nc + 1) ^ 2 / Nc ∧
        trT3_sq / trQ_sq = Nc / (2 * (Nc + 1)) ∧
        trY_sq / trT3_sq = (Nc + 2) / Nc ∧
        (trT3_sq / trQ_sq = 3 / 8 ↔ Nc = 3)) ∧
      (Nc = 3 ∧ YQ = 1 / 6 →
        1 / 2 + YQ = 2 / 3 ∧ -1 / 2 + YQ = -1 / 3 ∧
        trT3_sq / trQ_sq = 3 / 8 ∧ 1 - trT3_sq / trQ_sq = 5 / 8 ∧ trT3_sq / trY_sq = 3 / 5)) ∧
    ((∀ a : ℝ, 0 < a →
      (∀ k : Fin 3, 0 < uKoideZegar 3 a 0 k) ∧
      (∀ δ : ℝ, (∑ k : Fin 3, uKoideZegar 3 a δ k ^ 2) /
        (∑ k : Fin 3, uKoideZegar 3 a δ k) ^ 2 = 2 / 3)) ∧
     (∀ N ∈ ({1, 2} : Finset ℕ),
      (∑ k : Fin N, (uKoideZegar N 1 0 k - 1) ^ 2) ≠
      (∑ k : Fin N, (uKoideZegar N 1 (Real.pi / 2) k - 1) ^ 2)) ∧
     (∀ N : ℕ, 4 ≤ N → ∀ a : ℝ, 0 < a → ∀ δ : ℝ,
      ∃ k : Fin N, uKoideZegar N a δ k ≤ 0)) :=
  ⟨fun G M R hR => energia_wlasna_kuli_wspolczynnik_trzy_piate G M R hR,
   fun Nc YQ hNc => unifikacja_weinberg_trzy_osme_iff_trzy_kolory Nc YQ hNc,
   koide_zegar_wybiera_dokladnie_trzy_generacje⟩

/-- **Pakiet krawędzi `E99`:** zakaz klonowania Woottersa–Zurka, zasada nieoznaczoności
Schrödingera–Robertsona oraz twierdzenie optyczne `2 Im T = T† T` w jednym typie Lean 4. -/
theorem pakiet_no_cloning_robertson_optyczne :
    (∀ (n : ℕ) (U : MacierzC (n * n)), Unitarna U →
      ∀ (φ ψ blank : Fin n → ℂ), ∑ i : Fin n, ‖blank i‖ ^ 2 = 1 →
      ∀ (c₁ c₂ : ℂ), ‖c₁‖ = 1 → ‖c₂‖ = 1 →
      wektorDzialaj U (tensorWektor φ blank) = (fun p => c₁ * tensorWektor φ φ p) →
      wektorDzialaj U (tensorWektor ψ blank) = (fun p => c₂ * tensorWektor ψ ψ p) →
      (‖iloczynSkalarnyC φ ψ‖ = 0 ∨ ‖iloczynSkalarnyC φ ψ‖ = 1) ∧
      ¬(0 < ‖iloczynSkalarnyC φ ψ‖ ∧ ‖iloczynSkalarnyC φ ψ‖ < 1)) ∧
    (∀ (n : ℕ) (A B : MacierzC n), dagM A = A → dagM B = B → ∀ (a b : ℝ) (ψ : Fin n → ℂ),
      let A₀ := subM A (smulM (a : ℂ) (idM n))
      let B₀ := subM B (smulM (b : ℂ) (idM n))
      let varA : ℝ := ∑ i : Fin n, ‖wektorDzialaj A₀ ψ i‖ ^ 2
      let varB : ℝ := ∑ i : Fin n, ‖wektorDzialaj B₀ ψ i‖ ^ 2
      ((1 / 2 : ℝ) * (iloczynSkalarnyC ψ (wektorDzialaj (antykomutatorM A₀ B₀) ψ)).re) ^ 2 +
        ((1 / 2 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖) ^ 2 ≤ varA * varB ∧
      (1 / 4 : ℝ) * ‖iloczynSkalarnyC ψ (wektorDzialaj (komutatorM A B) ψ)‖ ^ 2 ≤ varA * varB) ∧
    (∀ (n : ℕ) (T : MacierzC n), Unitarna (addM (idM n) (smulM Complex.I T)) → ∀ ψ : Fin n → ℂ,
      subM T (dagM T) = smulM Complex.I (mulM (dagM T) T) ∧
      2 * (iloczynSkalarnyC ψ (wektorDzialaj T ψ)).im = ∑ k : Fin n, ‖wektorDzialaj T ψ k‖ ^ 2) :=
  ⟨fun _ U hU φ ψ blank hb c₁ c₂ hc₁ hc₂ h1 h2 =>
     zakaz_klonowania_kwantowego U hU φ ψ blank hb c₁ c₂ hc₁ hc₂ h1 h2,
   fun _ A B hA hB a b ψ => zasada_nieoznaczonosci_schrodingera_robertsona A B hA hB a b ψ,
   fun _ T hS ψ => twierdzenie_optyczne_macierzy_s T hS ψ⟩

end LekcjaModulo.FizykaStaleZjawiska
