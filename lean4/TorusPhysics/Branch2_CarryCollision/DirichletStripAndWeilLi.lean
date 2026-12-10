/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.GaussSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan

/-!
# Branch II — Track B: Primitive Dirichlet Critical Strip, ‖τ(χ)‖ = √N & Weil–Li Divergence

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.LabAbcGRH`).
Proves `Goal_24` (critical-strip zero confinement, Gauss sum `√N`, and off-line Weil–Li blow-up).
-/

set_option autoImplicit false

namespace LekcjaModulo.LabAbcGRH

open scoped BigOperators
open Complex Finset

/-! ## Tor B: Pas krytyczny Dirichleta, suma Gaussa `√N`, szufladka i niestabilność Weila–Li -/

/-- **Pas krytyczny i suma Gaussa dla prymitywnych charakterów Dirichleta `L(s, χ)`:**
1. Na prawej półpłaszczyźnie `Re s ≥ 1` funkcja `L(s, χ)` nie zeruje się (poza biegunem `χ = 1, s = 1`).
2. Wszystkie zera uzupełnionej funkcji `completedLFunction χ s` (dla `χ ≠ 1` — wszystkie; dla `χ = 1`
   przy `s ≠ 0, s ≠ 1`) są ściśle uwięzione w pasie krytycznym `0 < Re s < 1`.
3. Równanie funkcyjne ustala ścisłą symetrię zer: `Λ(s, χ) = 0 ↔ Λ(1 - s, χ⁻¹) = 0`.
4. Liczba główna leży dokładnie na okręgu jednostkowym `‖rootNumber χ‖ = 1`, zaś norma sumy Gaussa
   wynosi dokładnie `‖gaussSum χ stdAddChar‖ = √N`. -/
theorem dirichlet_pas_krytyczny_i_suma_gaussa {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    (∀ s : ℂ, 1 ≤ s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ s : ℂ, (χ ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
      DirichletCharacter.completedLFunction χ s = 0 → 0 < s.re ∧ s.re < 1) ∧
    (∀ s : ℂ,
      DirichletCharacter.completedLFunction χ s = 0 ↔
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0) ∧
    ‖DirichletCharacter.rootNumber χ‖ = 1 ∧
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hroot0 : DirichletCharacter.rootNumber χ ≠ 0 :=
    DirichletCharacter.rootNumber_ne_zero hχ
  have hsymm :
      ∀ s : ℂ,
        DirichletCharacter.completedLFunction χ s = 0 ↔
          DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 := by
    intro s
    have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hχ (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [hfe]
    have hpow0 : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
    have hpref0 : (N : ℂ) ^ ((1 - s) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
      mul_ne_zero hpow0 hroot0
    constructor
    · intro hprod
      rcases mul_eq_zero.mp hprod with hpre | hres
      · exact False.elim (hpref0 hpre)
      · exact hres
    · intro hres
      rw [hres, mul_zero]
  refine ⟨fun s hs hχs => χ.LFunction_ne_zero_of_one_le_re hχs hs, ?_, hsymm,
    DirichletCharacter.norm_rootNumber hχ,
    DirichletCharacter.norm_gaussSum_stdAddChar hχ⟩
  intro s hvalid hzero
  have hlt1 : s.re < 1 := by
    by_contra hge
    have hs1 : 1 ≤ s.re := not_lt.mp hge
    have hχs1 : χ ≠ 1 ∨ s ≠ 1 := by
      rcases hvalid with hne | ⟨_, hne1⟩
      · exact Or.inl hne
      · exact Or.inr hne1
    exact χ.completedLFunction_ne_zero_of_one_le_re hχs1 hs1 hzero
  have hgt0 : 0 < s.re := by
    by_contra hle
    have hs0 : s.re ≤ 0 := not_lt.mp hle
    have hs1_re : 1 ≤ (1 - s).re := by
      simp only [sub_re, one_re]
      linarith
    have hχs1_inv : χ⁻¹ ≠ 1 ∨ (1 - s) ≠ 1 := by
      rcases hvalid with hne | ⟨hne0, _⟩
      · exact Or.inl (fun hinv => hne (inv_eq_one.mp hinv))
      · exact Or.inr (fun heq1 => hne0 (by
          have : s = 0 := by
            have := congrArg (fun z : ℂ => 1 - z) heq1
            simpa using this
          exact this))
    have hzero_inv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 :=
      (hsymm s).mp hzero
    exact χ⁻¹.completedLFunction_ne_zero_of_one_le_re hχs1_inv hs1_re hzero_inv
  exact ⟨hgt0, hlt1⟩

/-- **Twierdzenie Dirichleta o równoczesnej aproksymacji diofantycznej (zasada szufladkowa `M^d`):**
dla każdego wymiaru `d`, rozdzielczości `1 ≤ M` i wektora częstości `α : Fin d → ℝ`
istnieje wspólny mnożnik całkowity `1 ≤ q ≤ M ^ d`, przybliżający wszystkie składowe
modulo `1` z błędem ostro mniejszym niż `1 / M`. -/
theorem dirichlet_jednoczesne_przyblizenie (d M : ℕ) (hM : 1 ≤ M) (α : Fin d → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ^ d ∧
      ∀ i : Fin d, ∃ n : ℤ, |(q : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ) := by
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  let box : Fin (M ^ d + 1) → (Fin d → Fin M) := fun k i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((k.val : ℝ) * α i)), by
      have h0 : 0 ≤ (M : ℝ) * Int.fract ((k.val : ℝ) * α i) :=
        mul_nonneg hM_pos.le (Int.fract_nonneg _)
      have hlt : (M : ℝ) * Int.fract ((k.val : ℝ) * α i) < (M : ℝ) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos
      exact (Nat.floor_lt h0).mpr hlt⟩
  have hcard : Fintype.card (Fin d → Fin M) < Fintype.card (Fin (M ^ d + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hdiff_coord : ∀ a b : Fin (M ^ d + 1), box a = box b → a.val < b.val →
      1 ≤ b.val - a.val ∧ b.val - a.val ≤ M ^ d ∧
      ∀ i : Fin d, ∃ n : ℤ, |((b.val - a.val : ℕ) : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ) := by
    intro a b hab halt
    refine ⟨by omega, by omega, fun i => ?_⟩
    let ca : ℕ := Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * α i))
    let cb : ℕ := Nat.floor ((M : ℝ) * Int.fract ((b.val : ℝ) * α i))
    have hcab : ca = cb := by
      have hi := congrFun hab i
      exact congrArg Fin.val hi
    have ha_lo : (ca : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * α i) :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    have ha_hi : (M : ℝ) * Int.fract ((a.val : ℝ) * α i) < (ca : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (cb : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * α i) :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    have hb_hi : (M : ℝ) * Int.fract ((b.val : ℝ) * α i) < (cb : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [← hcab] at hb_lo hb_hi
    have habs_M :
        |(M : ℝ) * Int.fract ((b.val : ℝ) * α i) - (M : ℝ) * Int.fract ((a.val : ℝ) * α i)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_fr :
        |Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i)| < 1 / (M : ℝ) := by
      have heq_f :
          |(M : ℝ) * (Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i))| < 1 := by
        simpa only [mul_sub] using habs_M
      rw [abs_mul, abs_of_pos hM_pos] at heq_f
      exact (lt_div_iff₀' hM_pos).mpr heq_f
    refine ⟨⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋, ?_⟩
    have hcast_q : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
      exact Nat.cast_sub halt.le
    have hident :
        ((b.val - a.val : ℕ) : ℝ) * α i -
          ((⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋ : ℤ) : ℝ) =
        Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i) := by
      rw [hcast_q]
      simp only [Int.fract, Int.cast_sub]
      ring
    rw [hident]
    exact habs_fr
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨k2.val - k1.val, hdiff_coord k1 k2 heq hlt⟩
  · exact ⟨k1.val - k2.val, hdiff_coord k2 k1 heq.symm hgt⟩

/-- **Szufladkowy powrót `d` faz na torusie (`cos(q·θᵢ) ≥ ½`):**
dla dowolnych `d` częstości `θ : Fin d → ℝ` istnieje czas `1 ≤ q ≤ 6^d`, w którym wszystkie
fazy równocześnie wracają do łuku `[-π/3, π/3]`, dając `½ ≤ cos(q · θᵢ)`. -/
theorem szufladkowy_powrot_fazy_cos_polowa (d : ℕ) (θ : Fin d → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 6 ^ d ∧ ∀ i : Fin d, 1 / 2 ≤ Real.cos ((q : ℝ) * θ i) := by
  obtain ⟨q, hq1, hqd, happrox⟩ :=
    dirichlet_jednoczesne_przyblizenie d 6 (by norm_num) (fun i => θ i / (2 * Real.pi))
  refine ⟨q, hq1, hqd, fun i => ?_⟩
  obtain ⟨n, hn⟩ := happrox i
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : |(q : ℝ) * θ i - (n : ℝ) * (2 * Real.pi)| < Real.pi / 3 := by
    have hmul :
        |((q : ℝ) * (θ i / (2 * Real.pi)) - (n : ℝ)) * (2 * Real.pi)| <
          (1 / 6 : ℝ) * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos h2pi_pos]
      exact mul_lt_mul_of_pos_right hn h2pi_pos
    have hid :
        ((q : ℝ) * (θ i / (2 * Real.pi)) - (n : ℝ)) * (2 * Real.pi) =
          (q : ℝ) * θ i - (n : ℝ) * (2 * Real.pi) := by
      field_simp [h2pi_pos.ne']
    rw [hid] at hmul
    linarith [hmul]
  let δ : ℝ := (q : ℝ) * θ i - (n : ℝ) * (2 * Real.pi)
  have hcos_eq : Real.cos ((q : ℝ) * θ i) = Real.cos |δ| := by
    rw [← Real.cos_sub_int_mul_two_pi ((q : ℝ) * θ i) n]
    change Real.cos δ = Real.cos |δ|
    exact (Real.cos_abs δ).symm
  have hmono : Real.cos (Real.pi / 3) ≤ Real.cos |δ| := by
    refine Real.antitoneOn_cos ?_ ?_ (le_of_lt hdiff)
    · exact ⟨abs_nonneg δ, by linarith [Real.pi_pos, hdiff]⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_three] at hmono
  linarith [hcos_eq, hmono]

/-- Sparowany wkład Weila–Li z pary sprzężonej równaniem funkcyjnym `{ρ, 1 - ρ}`. -/
noncomputable def wkladCzworakiLi (ρ : ℂ) (n : ℕ) : ℝ :=
  ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re

/-- Pomocnicze rozwiniecie części rzeczywistej `n`-tej potęgi niezerowej liczby zespolonej
współczynnikowo przez `‖z‖^n * cos(n · arg z)`. -/
private lemma complex_pow_re_eq_norm_mul_cos (z : ℂ) (n : ℕ) :
    (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
  have hpol : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hpow :
      z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpol]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [hpow, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Pomocnicza ucieczka wyrazu `z₁^n` przy `1 < ‖z₁‖` wobec ograniczonego `‖z₂‖ < 1`:
powoduje dowolnie duży spadek poniżej `-B` za pomocą `szufladkowy_powrot_fazy_cos_polowa`. -/
private lemma weil_li_ucieczka_jednostronna {z₁ z₂ : ℂ}
    (hz1 : 1 < ‖z₁‖) (hz2 : ‖z₂‖ ≤ 1) (B : ℝ) :
    ∃ n : ℕ, ((1 - z₁ ^ n) + (1 - z₂ ^ n)).re < -B := by
  have hdelta_pos : 0 < ‖z₁‖ - 1 := sub_pos.mpr hz1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (|B| + 4)) / (‖z₁‖ - 1))
  have hN₀_mul : 2 * (|B| + 4) < (N₀ : ℝ) * (‖z₁‖ - 1) :=
    (div_lt_iff₀ hdelta_pos).mp hN₀
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hcz : N₀ = 0 := by omega
    rw [hcz, Nat.cast_zero, zero_mul] at hN₀_mul
    have habs : 0 ≤ |B| + 4 := by positivity
    linarith
  obtain ⟨q, hq1, _, hcos⟩ :=
    szufladkowy_powrot_fazy_cos_polowa 1 (fun _ => (N₀ : ℝ) * Complex.arg z₁)
  let n : ℕ := q * N₀
  have hn_ge : N₀ ≤ n := by
    dsimp [n]
    exact Nat.le_mul_of_pos_left N₀ (by omega)
  have hcos_n : 1 / 2 ≤ Real.cos ((n : ℝ) * Complex.arg z₁) := by
    have hq := hcos 0
    have heq : (n : ℝ) * Complex.arg z₁ = (q : ℝ) * ((N₀ : ℝ) * Complex.arg z₁) := by
      dsimp [n]
      push_cast
      ring
    simpa only [heq] using hq
  have hbern : 1 + (n : ℝ) * (‖z₁‖ - 1) ≤ ‖z₁‖ ^ n := by
    have hH : (-2 : ℝ) ≤ ‖z₁‖ - 1 := by linarith
    simpa only [add_sub_cancel] using one_add_mul_le_pow hH n
  have hnorm_big : 2 * (|B| + 4) < ‖z₁‖ ^ n := by
    have hn_real : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
    have hmul_le : (N₀ : ℝ) * (‖z₁‖ - 1) ≤ (n : ℝ) * (‖z₁‖ - 1) :=
      mul_le_mul_of_nonneg_right hn_real hdelta_pos.le
    linarith [hN₀_mul, hmul_le, hbern]
  have hz1_re : |B| + 4 < (z₁ ^ n).re := by
    rw [complex_pow_re_eq_norm_mul_cos z₁ n]
    have hhalf : (1 / 2 : ℝ) * ‖z₁‖ ^ n ≤ ‖z₁‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z₁) := by
      nlinarith [pow_pos (by linarith : (0 : ℝ) < ‖z₁‖) n]
    linarith
  have hz2_re : -(z₂ ^ n).re ≤ 1 := by
    have hle1 : ‖z₂ ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z₂) hz2
    have habs : |(z₂ ^ n).re| ≤ ‖z₂ ^ n‖ := Complex.abs_re_le_norm (z₂ ^ n)
    have hlo : -‖z₂ ^ n‖ ≤ (z₂ ^ n).re := (abs_le.mp habs).1
    linarith
  refine ⟨n, ?_⟩
  have hB_le : B ≤ |B| := le_abs_self B
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
  linarith

/-- **Ostra niestabilność kryterium Weila–Li poza prostą krytyczną:**
dla dowolnego punktu `ρ` w pasie krytycznym (`0 < Re ρ < 1`):
1. Jeśli `Re ρ = 1/2`, sparowany wkład `wkladCzworakiLi ρ n` jest nieujemny dla każdego `n`
   (złożone z `RHObwarzanek.norm_one_sub_inv_eq_one_iff`).
2. Jeśli `Re ρ ≠ 1/2`, dla dowolnego `B : ℝ` istnieje `n : ℕ`, dla którego `wkladCzworakiLi ρ n < -B`
   (również przy dowolnie dużym wykładniku, dzięki powrotowi fazy Dirichleta). -/
theorem weil_li_niestabilnosc_poza_prosta (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (ρ.re = 1 / 2 → ∀ n : ℕ, 0 ≤ wkladCzworakiLi ρ n) ∧
    (ρ.re ≠ 1 / 2 → ∀ B : ℝ, ∃ n : ℕ, wkladCzworakiLi ρ n < -B) := by
  have hρ0 : ρ ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  have h1ρ0 : 1 - ρ ≠ 0 := by
    intro hz
    have heq : ρ = 1 := sub_eq_zero.mp hz |>.symm
    rw [heq, Complex.one_re] at h1
    exact lt_irrefl _ h1
  constructor
  · intro hhalf n
    have hnorm1 : ‖1 - 1 / ρ‖ = 1 :=
      (RHObwarzanek.norm_one_sub_inv_eq_one_iff hρ0).mpr hhalf
    have hhalf2 : (1 - ρ).re = 1 / 2 := by
      simp only [sub_re, one_re, hhalf]
      norm_num
    have hnorm2 : ‖1 - 1 / (1 - ρ)‖ = 1 :=
      (RHObwarzanek.norm_one_sub_inv_eq_one_iff h1ρ0).mpr hhalf2
    have ht1 : 0 ≤ (1 - (1 - 1 / ρ) ^ n).re :=
      (RHObwarzanek.pure_rotation hnorm1 n).2
    have ht2 : 0 ≤ (1 - (1 - 1 / (1 - ρ)) ^ n).re :=
      (RHObwarzanek.pure_rotation hnorm2 n).2
    dsimp [wkladCzworakiLi]
    exact add_nonneg ht1 ht2
  · intro hne B
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt1 : 1 < ‖1 - 1 / ρ‖ := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt_n | heq_n
        · have hre_gt := (RHObwarzanek.norm_one_sub_inv_lt_one_iff hρ0).mp hlt_n
          linarith
        · have hre_eq := (RHObwarzanek.norm_one_sub_inv_eq_one_iff hρ0).mp heq_n
          linarith
      have hre_sym : 1 / 2 < (1 - ρ).re := by
        simp only [sub_re, one_re]
        linarith
      have hlt2 : ‖1 - 1 / (1 - ρ)‖ ≤ 1 :=
        ((RHObwarzanek.norm_one_sub_inv_lt_one_iff h1ρ0).mpr hre_sym).le
      exact weil_li_ucieczka_jednostronna hgt1 hlt2 B
    · have hlt1 : ‖1 - 1 / ρ‖ ≤ 1 :=
        ((RHObwarzanek.norm_one_sub_inv_lt_one_iff hρ0).mpr hgt).le
      have hre_sym : (1 - ρ).re < 1 / 2 := by
        simp only [sub_re, one_re]
        linarith
      have hgt2 : 1 < ‖1 - 1 / (1 - ρ)‖ := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt_n | heq_n
        · have hre_gt := (RHObwarzanek.norm_one_sub_inv_lt_one_iff h1ρ0).mp hlt_n
          linarith
        · have hre_eq := (RHObwarzanek.norm_one_sub_inv_eq_one_iff h1ρ0).mp heq_n
          linarith
      obtain ⟨n, hn⟩ := weil_li_ucieczka_jednostronna hgt2 hlt1 B
      refine ⟨n, ?_⟩
      dsimp [wkladCzworakiLi]
      rw [add_comm]
      exact hn

/-- Zbiorcze twierdzenie Toru B (`Dirichlet GRH` — pas krytyczny, suma Gaussa `√N`,
szufladka fazy oraz niestabilność czwórki Weila–Li poza prostą `Re = ½`). -/
theorem dirichlet_grh_czworka_zestaw :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      (∀ s : ℂ, 1 ≤ s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) ∧
      (∀ s : ℂ, (χ ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
        DirichletCharacter.completedLFunction χ s = 0 → 0 < s.re ∧ s.re < 1) ∧
      (∀ s : ℂ,
        DirichletCharacter.completedLFunction χ s = 0 ↔
          DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0) ∧
      ‖DirichletCharacter.rootNumber χ‖ = 1 ∧
      ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N) ∧
    (∀ (d M : ℕ), 1 ≤ M → ∀ (α : Fin d → ℝ),
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ^ d ∧
        ∀ i : Fin d, ∃ n : ℤ, |(q : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ)) ∧
    (∀ (ρ : ℂ), 0 < ρ.re → ρ.re < 1 →
      (ρ.re = 1 / 2 → ∀ n : ℕ,
        0 ≤ ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re) ∧
      (ρ.re ≠ 1 / 2 → ∀ B : ℝ, ∃ n : ℕ,
        ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re < -B)) := by
  refine ⟨fun N _ χ hχ => dirichlet_pas_krytyczny_i_suma_gaussa χ hχ,
    dirichlet_jednoczesne_przyblizenie, ?_⟩
  intro ρ h0 h1
  exact weil_li_niestabilnosc_poza_prosta ρ h0 h1

end LekcjaModulo.LabAbcGRH
