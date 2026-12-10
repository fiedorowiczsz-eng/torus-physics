/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan

/-!
# Branch I — Unconditional Levi ben Gerson {2,3} & Lebesgue x² + 1 ≠ yⁿ Catalan Theorems

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.SkolemDomino`).
Proves unconditional Catalan closures for `{2,3}` and Lebesgue (1850) (`Goal_27`).
-/

set_option autoImplicit false

namespace LekcjaModulo.SkolemDomino

open scoped BigOperators
open Complex Finset

/-! ## 5. Domknięcia bezwarunkowe Iteracji 2: Catalan (Levi ben Gerson & Lebesgue), AKS, Hurwitz oraz pełny Skolem eliptyczny -/

private lemma three_pow_mod8_cases (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ k ih =>
    rcases ih with hk | hk
    · right; rw [pow_succ, Nat.mul_mod, hk]
    · left; rw [pow_succ, Nat.mul_mod, hk]

private lemma two_pow_mod3_cases (n : ℕ) :
    (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨heven, hodd⟩
    constructor <;> intro hk
    · have hk1 : k % 2 = 1 := by omega
      rw [pow_succ, Nat.mul_mod, hodd hk1]
    · have hk0 : k % 2 = 0 := by omega
      rw [pow_succ, Nat.mul_mod, heven hk0]

private lemma eq_pow_two_of_dvd_two_pow {x m : ℕ} (hx : 0 < x) (hdvd : x ∣ 2 ^ m) :
    ∃ u : ℕ, x = 2 ^ u := by
  induction x using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx) with h1 | hn1
    · exact ⟨0, h1.symm⟩
    · have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
      have h2 : n.minFac ∣ 2 := hmin.dvd_of_dvd_pow ((Nat.minFac_dvd n).trans hdvd)
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | hm2
      · exact False.elim (hmin.ne_one h1)
      · have h2dvd : 2 ∣ n := hm2 ▸ Nat.minFac_dvd n
        obtain ⟨u, hu⟩ := ih (n / 2) (by omega) (by omega)
          (Nat.dvd_trans ⟨2, by omega⟩ hdvd)
        refine ⟨u + 1, ?_⟩
        rw [pow_succ', ← hu]
        omega

/-- **Bezwarunkowe Twierdzenie Leviego ben Gersona (Catalan dla zegarów `{2, 3}`):**
jedynym rozwiązaniem równania `|2^m - 3^n| = 1` dla wykładników `m, n ≥ 2` jest `3² − 2³ = 1`. -/
theorem catalan_levi_ben_gerson_2_3_bezwarunkowy (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (2 ^ m = 3 ^ n + 1 ∨ 3 ^ n = 2 ^ m + 1) ↔ (m = 3 ∧ n = 2) := by
  constructor
  · rintro (h | h)
    · exfalso
      rcases eq_or_lt_of_le hm with rfl | hm3
      · have h9 : 9 ≤ 3 ^ n := by
          calc
            9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      · have h8dvd : 8 ∣ 2 ^ m := by
          rw [show m = 3 + (m - 3) by omega, pow_add]
          exact dvd_mul_of_dvd_left (by norm_num) _
        have hmod8 : 2 ^ m % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8dvd
        rcases three_pow_mod8_cases n with h3 | h3
        · have : (3 ^ n + 1) % 8 = 2 := by omega
          rw [h] at hmod8
          omega
        · have : (3 ^ n + 1) % 8 = 4 := by omega
          rw [h] at hmod8
          omega
    · have hm_odd : m % 2 = 1 := by
        by_contra hnot
        have hm_even : m % 2 = 0 := by omega
        have h2mod3 : 2 ^ m % 3 = 1 := (two_pow_mod3_cases m).1 hm_even
        have h3dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
        have h3mod : 3 ^ n % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
        omega
      have hm3 : 3 ≤ m := by omega
      have h8dvd : 8 ∣ 2 ^ m := by
        rw [show m = 3 + (m - 3) by omega, pow_add]
        exact dvd_mul_of_dvd_left (by norm_num) _
      have hmod8_2m : 2 ^ m % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8dvd
      have h3mod8 : 3 ^ n % 8 = 1 := by omega
      have hn_even : n % 2 = 0 := by
        by_contra hnot
        have hn_odd : n % 2 = 1 := by omega
        have hn1 : 3 ^ n % 8 = 3 := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk, pow_add, pow_mul, Nat.mul_mod]
          have h9 : (3 ^ 2) ^ (n / 2) % 8 = 1 := by
            rw [Nat.pow_mod]; norm_num
          rw [h9]
          norm_num
        omega
      obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
      have hr1 : 1 ≤ r := by omega
      have h3r_gt1 : 1 < 3 ^ r := by
        calc
          1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
      have hfac : (3 ^ r - 1) * (3 ^ r + 1) = 2 ^ m := by
        have hfacZ : (((3 ^ r - 1) * (3 ^ r + 1) : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
          have hz2 : ((3 ^ (2 * r) : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) + 1 := by exact_mod_cast h
          have h3sq : ((3 ^ (2 * r) : ℕ) : ℤ) = ((3 ^ r : ℕ) : ℤ) ^ 2 := by
            push_cast
            rw [← pow_mul, mul_comm]
          zify [h3r_gt1.le]
          calc
            (((3 ^ r : ℕ) : ℤ) - 1) * (((3 ^ r : ℕ) : ℤ) + 1)
                = ((3 ^ r : ℕ) : ℤ) ^ 2 - 1 := by ring
            _ = ((3 ^ (2 * r) : ℕ) : ℤ) - 1 := by rw [← h3sq]
            _ = ((2 ^ m : ℕ) : ℤ) := by linarith [hz2]
        exact_mod_cast hfacZ
      obtain ⟨u, hu⟩ := eq_pow_two_of_dvd_two_pow (by omega : 0 < 3 ^ r - 1) ⟨3 ^ r + 1, hfac.symm⟩
      obtain ⟨v, hv⟩ := eq_pow_two_of_dvd_two_pow (by omega : 0 < 3 ^ r + 1) ⟨3 ^ r - 1, by rw [mul_comm]; exact hfac.symm⟩
      have huv : 2 ^ u + 2 = 2 ^ v := by omega
      have hu1 : u = 1 := by
        rcases eq_or_ne u 0 with rfl | hu0
        · have hv_eq : 2 ^ v = 3 := by omega
          have : 2 ^ v % 2 = 0 := by
            have hv0 : v ≠ 0 := by rintro rfl; omega
            have h2d : 2 ∣ 2 ^ v := dvd_pow_self 2 hv0
            exact Nat.dvd_iff_mod_eq_zero.mp h2d
          omega
        · by_contra hu_ne1
          have hu2 : 2 ≤ u := by omega
          have hv2 : 2 ≤ v := by
            by_contra hv_lt
            have hv1 : v ≤ 1 := by omega
            have h2v_le : 2 ^ v ≤ 2 := by
              rcases eq_or_ne v 0 with rfl | hvn0
              · norm_num
              · have : v = 1 := by omega
                subst this; norm_num
            have h4u : 4 ≤ 2 ^ u := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu2
            omega
          have h4u : 4 ∣ 2 ^ u := by
            rw [show u = 2 + (u - 2) by omega, pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
          have h4v : 4 ∣ 2 ^ v := by
            rw [show v = 2 + (v - 2) by omega, pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
          have h4sub : 4 ∣ 2 := by
            have := Nat.dvd_sub h4v h4u
            rwa [show 2 ^ v - 2 ^ u = 2 by omega] at this
          omega
      rw [hu1] at hu
      have hr_eq1 : r = 1 := by
        have h3r3 : 3 ^ r = 3 := by omega
        by_contra hrne1
        have hr2 : 2 ≤ r := by omega
        have h9 : 9 ≤ 3 ^ r := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
        omega
      subst hr_eq1
      have hm_eq3 : m = 3 := by
        by_contra hne3
        rcases lt_or_gt_of_ne hne3 with hlt | hgt
        · have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      exact ⟨hm_eq3, rfl⟩
  · rintro ⟨rfl, rfl⟩
    right
    norm_num

private lemma gaussian_unit_cases (u : GaussianInt) (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  have h2 : u.re.natAbs * u.re.natAbs + u.im.natAbs * u.im.natAbs = 1 := by
    simpa [GaussianInt.natAbs_norm_eq] using h1
  rcases u with ⟨r, i⟩
  dsimp at h2
  have hr : r.natAbs ≤ 1 := by nlinarith
  have hi : i.natAbs ≤ 1 := by nlinarith
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  have hi_cases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases hr_cases with rfl | rfl | rfl <;> rcases hi_cases with rfl | rfl | rfl <;> simp_all

private lemma gaussian_im_pow_dvd (a b : ℤ) :
    ∀ n : ℕ, b ∣ ((⟨a, b⟩ : GaussianInt) ^ n).im := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change b ∣ (((⟨a, b⟩ : GaussianInt) ^ k).re * b + ((⟨a, b⟩ : GaussianInt) ^ k).im * a)
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private lemma gaussian_imag_odd_pow_re (b : ℤ) (k : ℕ) :
    (((⟨0, b⟩ : GaussianInt) ^ (2 * k + 1)).re = 0) ∧
    (((⟨0, b⟩ : GaussianInt) ^ (2 * k + 1)).im = (-1) ^ k * b ^ (2 * k + 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]
    have hsq : (⟨0, b⟩ : GaussianInt) ^ 2 = ⟨-(b ^ 2), 0⟩ := by
      rw [pow_two]
      refine Zsqrtd.ext ?_ ?_ <;> simp <;> ring
    rw [hsq]
    rcases ih with ⟨ihre, ihim⟩
    constructor
    · simp [ihre]
    · simp [ihre, ihim]
      ring

private lemma factor_two_pow (m : ℕ) (hm : 0 < m) :
    ∃ s u : ℕ, m = 2 ^ s * u ∧ u % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · have hn2_pos : 0 < n / 2 := by omega
      have hn2_lt : n / 2 < n := by omega
      obtain ⟨s, u, hsu, hu⟩ := ih (n / 2) hn2_lt hn2_pos
      refine ⟨s + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← hsu]
      omega
    · refine ⟨0, n, ?_, by omega⟩
      ring

private lemma le_two_pow_pred (t : ℕ) (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega, pow_succ]
      have hge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega

private lemma choose_two_t_rel (n t : ℕ) (ht : 2 ≤ t) (htn : 2 * t ≤ n) :
    t * (2 * t - 1) * n.choose (2 * t) = n.choose 2 * (n - 2).choose (2 * t - 2) := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) (2 * t - 1)
  have h2 := Nat.add_one_mul_choose_eq (n - 2) (2 * t - 2)
  have h3 := Nat.add_one_mul_choose_eq (n - 1) 1
  have h4 := Nat.add_one_mul_choose_eq (n - 2) 0
  have hn2 : 2 ≤ n := le_trans (by omega) htn
  rw [show n - 1 + 1 = n by omega, show 2 * t - 1 + 1 = 2 * t by omega] at h1
  rw [show n - 2 + 1 = n - 1 by omega, show 2 * t - 2 + 1 = 2 * t - 1 by omega] at h2
  rw [show n - 1 + 1 = n by omega, show 1 + 1 = 2 by omega] at h3
  rw [show n - 2 + 1 = n - 1 by omega, show 0 + 1 = 1 by omega, Nat.choose_zero_right, mul_one] at h4
  have hprod_left : (2 * t) * (2 * t - 1) * n.choose (2 * t) = n * (n - 1) * (n - 2).choose (2 * t - 2) := by
    calc
      (2 * t) * (2 * t - 1) * n.choose (2 * t)
          = (n.choose (2 * t) * (2 * t)) * (2 * t - 1) := by ring
      _ = (n * (n - 1).choose (2 * t - 1)) * (2 * t - 1) := by rw [h1]
      _ = n * ((n - 1).choose (2 * t - 1) * (2 * t - 1)) := by ring
      _ = n * ((n - 1) * (n - 2).choose (2 * t - 2)) := by rw [h2]
      _ = n * (n - 1) * (n - 2).choose (2 * t - 2) := by ring
  have hprod_right : 2 * n.choose 2 = n * (n - 1) := by
    have h4' : (n - 1).choose 1 = n - 1 := by linarith [h4]
    calc
      2 * n.choose 2 = n.choose 2 * 2 := by ring
      _ = n * (n - 1).choose 1 := h3.symm
      _ = n * (n - 1) := by rw [h4']
  rw [← hprod_right] at hprod_left
  have h2eq : 2 * (t * (2 * t - 1) * n.choose (2 * t)) = 2 * (n.choose 2 * (n - 2).choose (2 * t - 2)) := by
    linarith [hprod_left]
  exact Nat.mul_left_cancel (by norm_num) h2eq

private lemma gaussian_intCast_mul_im_eq_zero (c : ℤ) (w : GaussianInt) :
    ((c : GaussianInt) * w).im = c * w.im := by
  simp

private lemma sum_range_two_mul_ite_even (m : ℕ) (g : ℕ → ℤ) :
    (∑ r ∈ Finset.range (2 * m + 2), if r % 2 = 0 then g (r / 2) else 0) =
      ∑ t ∈ Finset.range (m + 1), g t := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (2 * j + 2 + 1) % 2 = 1 := by omega
    have hev : (2 * j + 2) % 2 = 0 := by omega
    rw [hodd, hev]
    simp [ih, Finset.sum_range_succ, show (2 * j + 2) / 2 = j + 1 by omega]

private lemma gaussian_add_odd_pow_im (a b : ℤ) (hb : b ^ 2 = 1) (k : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * k + 1)).im =
      ∑ t ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
  let u : GaussianInt := ⟨0, b⟩
  have hdecomp : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + u := by
    ext <;> simp [u]
  have hu_sq : u ^ 2 = -1 := by
    rw [pow_two]
    refine Zsqrtd.ext ?_ ?_
    · simp [u]; linarith [hb]
    · simp [u]
  have hu_even : ∀ m : ℕ, u ^ (2 * m) = ((-1 : ℤ) ^ m : GaussianInt) := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ih, hu_sq]
      push_cast
      ring
  have hu_odd : ∀ m : ℕ, u ^ (2 * m + 1) = ((-1 : ℤ) ^ m : GaussianInt) * u := by
    intro m
    rw [pow_succ, hu_even]
  rw [hdecomp, add_pow]
  have him_sum :
      (∑ r ∈ Finset.range (2 * k + 2),
        ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r))).im =
      ∑ r ∈ Finset.range (2 * k + 2),
        ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r)).im := by
    have hlin : ∀ S : Finset ℕ, ∀ f : ℕ → GaussianInt,
        (∑ r ∈ S, f r).im = ∑ r ∈ S, (f r).im := by
      intro S f
      induction S using Finset.induction with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, ih]
    exact hlin _ _
  rw [him_sum]
  have him_term : ∀ r : ℕ, r ≤ 2 * k + 1 →
      ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r)).im =
        if r % 2 = 0 then (-1 : ℤ) ^ (k - r / 2) * b * a ^ r * ((2 * k + 1).choose r : ℤ) else 0 := by
    intro r hr
    by_cases hev : r % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hexp : 2 * k + 1 - r = 2 * (k - r / 2) + 1 := by omega
      rw [hexp, hu_odd]
      have hcast_a : (a : GaussianInt) ^ r = ((a ^ r : ℤ) : GaussianInt) := by push_cast; rfl
      have hcast_neg : ((-1 : ℤ) : GaussianInt) ^ (k - r / 2) = (((-1 : ℤ) ^ (k - r / 2) : ℤ) : GaussianInt) := by
        push_cast; rfl
      have hcast_ch : (↑((2 * k + 1).choose r) : GaussianInt) = (((2 * k + 1).choose r : ℤ) : GaussianInt) := by
        push_cast; rfl
      rw [hcast_a, hcast_neg, hcast_ch]
      have hcomb :
          (((a ^ r : ℤ) : GaussianInt) * ((((-1 : ℤ) ^ (k - r / 2) : ℤ) : GaussianInt) * u) *
            (((2 * k + 1).choose r : ℤ) : GaussianInt)) =
          (((a ^ r * (-1 : ℤ) ^ (k - r / 2) * ((2 * k + 1).choose r : ℤ) : ℤ) : GaussianInt) * u) := by
        push_cast; ring
      rw [hcomb, gaussian_intCast_mul_im_eq_zero]
      dsimp [u]
      ring
    · simp only [hev, ↓reduceIte]
      have hexp : 2 * k + 1 - r = 2 * (k - r / 2) := by omega
      rw [hexp, hu_even]
      have hcast_re :
          ((a : GaussianInt) ^ r * ((-1 : ℤ) : GaussianInt) ^ (k - r / 2) *
            ↑((2 * k + 1).choose r)) =
          (((a ^ r * (-1 : ℤ) ^ (k - r / 2) * ((2 * k + 1).choose r : ℤ) : ℤ) : GaussianInt)) := by
        push_cast; rfl
      rw [hcast_re]
      rfl
  have hsum_clean :
      ∑ r ∈ Finset.range (2 * k + 2),
        ((a : GaussianInt) ^ r * u ^ (2 * k + 1 - r) * ↑((2 * k + 1).choose r)).im =
      ∑ r ∈ Finset.range (2 * k + 2),
        (if r % 2 = 0 then
          (-1 : ℤ) ^ (k - r / 2) * b * a ^ (2 * (r / 2)) * ((2 * k + 1).choose (2 * (r / 2)) : ℤ)
         else 0) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [him_term r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    by_cases hev : r % 2 = 0
    · simp only [hev, ↓reduceIte, show 2 * (r / 2) = r by omega]
    · simp only [hev, ↓reduceIte]
  rw [hsum_clean]
  exact sum_range_two_mul_ite_even k
    (fun t => (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ))

private lemma gaussian_norm_pow (q : GaussianInt) (n : ℕ) :
    (q ^ n).norm = q.norm ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- **Bezwarunkowe Twierdzenie Lebesgue'a (1850):** równanie Catalana `x² + 1 = yⁿ`
nie ma ani jednego rozwiązania w liczbach naturalnych dla `x ≥ 1` i `n ≥ 2`. -/
theorem catalan_lebesgue_x2_plus_1_bezwarunkowy (x y n : ℕ) (hx : 1 ≤ x) (hn : 2 ≤ n) :
    x ^ 2 + 1 ≠ y ^ n := by
  intro heq
  by_cases h2 : 2 ∣ n
  · rcases h2 with ⟨k, rfl⟩
    have hsq : x ^ 2 + 1 = (y ^ k) ^ 2 := by
      calc x ^ 2 + 1 = y ^ (2 * k) := heq
        _ = (y ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    rcases le_or_gt (y ^ k) x with hle | hlt
    · have : (y ^ k) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    · have h1 : x + 1 ≤ y ^ k := hlt
      have h2sq : (x + 1) ^ 2 ≤ (y ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : x ^ 2 + 2 * x + 1 ≤ x ^ 2 + 1 := by nlinarith
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hy_odd : y % 2 = 1 := by
      by_contra hnot
      have hy2 : 2 ∣ y := by omega
      have h4y : 4 ∣ y ^ (2 * k + 1) := by
        obtain ⟨q, rfl⟩ := hy2
        rw [show (2 * q) ^ (2 * k + 1) = 4 * (2 ^ (2 * k - 1) * q ^ (2 * k + 1)) by
          rw [mul_pow, show (2 : ℕ) ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) by
            rw [show 2 * k + 1 = 2 + (2 * k - 1) by omega, pow_add]; norm_num]
          ring]
        exact dvd_mul_right _ _
      have hmod4 : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with h | h | h | h
        · left; rw [pow_two, Nat.mul_mod, h]
        · right; rw [pow_two, Nat.mul_mod, h]
        · left; rw [pow_two, Nat.mul_mod, h]
        · right; rw [pow_two, Nat.mul_mod, h]
      have h4eq : y ^ (2 * k + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4y
      omega
    have hx_even : x % 2 = 0 := by
      by_contra hnot
      have hx_odd : x % 2 = 1 := by omega
      have hx2_mod : x ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hx_odd]
      have hy_pow_mod : y ^ (2 * k + 1) % 2 = 1 := by
        have : ∀ t : ℕ, y ^ t % 2 = 1 := by
          intro t; induction t with
          | zero => norm_num
          | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hy_odd]
        exact this _
      omega
    obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
    let z₁ : GaussianInt := ⟨((2 * m : ℕ) : ℤ), 1⟩
    let z₂ : GaussianInt := ⟨((2 * m : ℕ) : ℤ), -1⟩
    have hprod : z₁ * z₂ = ((y : ℤ) : GaussianInt) ^ (2 * k + 1) := by
      have hz : z₁ * z₂ = ⟨((2 * m : ℕ) : ℤ) ^ 2 + 1, 0⟩ := by
        refine Zsqrtd.ext ?_ ?_ <;> simp [z₁, z₂] <;> ring
      have hyc : ((y : ℤ) : GaussianInt) ^ (2 * k + 1) = ⟨((y ^ (2 * k + 1) : ℕ) : ℤ), 0⟩ := by
        rw [← Int.cast_pow]
        refine Zsqrtd.ext ?_ rfl
        change (y : ℤ) ^ (2 * k + 1) = ((y ^ (2 * k + 1) : ℕ) : ℤ)
        push_cast
        rfl
      rw [hz, hyc]
      ext
      · dsimp; exact_mod_cast heq
      · simp
    have hcop : IsCoprime z₁ z₂ := by
      refine ⟨⟨0, 2 * (m : ℤ) ^ 2⟩, ⟨2 * (m : ℤ), 1 - 2 * (m : ℤ) ^ 2⟩, ?_⟩
      refine Zsqrtd.ext ?_ ?_ <;> simp [z₁, z₂] <;> ring
    obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
    rcases hw with ⟨u, hu⟩
    have hpow_u : ∃ u₀ : GaussianInt, u₀ ^ (2 * k + 1) = (u : GaussianInt) := by
      rcases gaussian_unit_cases (u : GaussianInt) u.isUnit with h | h | h | h
      · refine ⟨⟨1, 0⟩, ?_⟩
        rw [h]; change (1 : GaussianInt) ^ (2 * k + 1) = 1; exact one_pow _
      · refine ⟨⟨-1, 0⟩, ?_⟩
        rw [h]
        change ((-1 : ℤ) : GaussianInt) ^ (2 * k + 1) = ((-1 : ℤ) : GaussianInt)
        rw [← Int.cast_pow, show (-1 : ℤ) ^ (2 * k + 1) = -1 by
          rw [pow_succ, pow_mul]; norm_num]
      · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1m
        · refine ⟨⟨0, 1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re 1 k).1 ?_
          rw [(gaussian_imag_odd_pow_re 1 k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
          rw [h1]; norm_num
        · refine ⟨⟨0, -1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re (-1) k).1 ?_
          rw [(gaussian_imag_odd_pow_re (-1) k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          have h2p : (-1 : ℤ) ^ (2 * (2 * r + 1) + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1, h2p]; norm_num
      · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1m
        · refine ⟨⟨0, -1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re (-1) k).1 ?_
          rw [(gaussian_imag_odd_pow_re (-1) k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
          have h2p : (-1 : ℤ) ^ (2 * (2 * r) + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1, h2p]; norm_num
        · refine ⟨⟨0, 1⟩, ?_⟩
          rw [h]
          refine Zsqrtd.ext (gaussian_imag_odd_pow_re 1 k).1 ?_
          rw [(gaussian_imag_odd_pow_re 1 k).2]
          obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
          have h1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1]; norm_num
    obtain ⟨u₀, hu₀⟩ := hpow_u
    let q : GaussianInt := w * u₀
    have hqz : q ^ (2 * k + 1) = z₁ := by
      dsimp [q]
      rw [mul_pow, hu₀, hu]
    let a : ℤ := q.re
    let b : ℤ := q.im
    have hq_eq : q = ⟨a, b⟩ := rfl
    have hbdvd1 : b ∣ 1 := by
      have him := congrArg Zsqrtd.im hqz
      rw [hq_eq] at him
      have hdiv := gaussian_im_pow_dvd a b (2 * k + 1)
      rw [him] at hdiv
      exact hdiv
    have hb_cases : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hbdvd1)
    have hb_sq : b ^ 2 = 1 := by rcases hb_cases with h | h <;> simp [h]
    have hnorm_eq : (a ^ 2 + b ^ 2) ^ (2 * k + 1) = ((2 * m : ℕ) : ℤ) ^ 2 + 1 := by
      have h1 := congrArg Zsqrtd.norm hqz
      rw [gaussian_norm_pow, hq_eq] at h1
      have hqnorm : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
        simp [Zsqrtd.norm]; ring
      have hz1norm : z₁.norm = ((2 * m : ℕ) : ℤ) ^ 2 + 1 := by
        simp [z₁, Zsqrtd.norm]; ring
      rwa [hqnorm, hz1norm] at h1
    have ha_even : 2 ∣ a := by
      by_contra ha_odd
      have hmod_a : a % 2 = 1 := by omega
      have ha2_mod : a ^ 2 % 2 = 1 := by
        rw [pow_two, Int.mul_emod, hmod_a]; norm_num
      have hsq_mod : (a ^ 2 + b ^ 2) % 2 = 0 := by
        rw [hb_sq]; omega
      have h2dvd_base : (2 : ℤ) ∣ a ^ 2 + b ^ 2 := Int.dvd_of_emod_eq_zero hsq_mod
      have h2dvd_pow : (2 : ℤ) ∣ (a ^ 2 + b ^ 2) ^ (2 * k + 1) :=
        dvd_pow h2dvd_base (by omega)
      rw [hnorm_eq] at h2dvd_pow
      have h0 : (((2 * m : ℕ) : ℤ) ^ 2 + 1) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd_pow
      have h1 : (((2 * m : ℕ) : ℤ) ^ 2 + 1) % 2 = 1 := by
        rw [show ((2 * m : ℕ) : ℤ) ^ 2 + 1 = 4 * (m : ℤ) ^ 2 + 1 by push_cast; ring]
        omega
      omega
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      have hre := congrArg Zsqrtd.re hqz
      rw [hq_eq, ha0] at hre
      rw [(gaussian_imag_odd_pow_re b k).1] at hre
      dsimp [z₁] at hre
      omega
    have him_eq : (1 : ℤ) =
        ∑ t ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      have h1 := congrArg Zsqrtd.im hqz
      rw [hq_eq, gaussian_add_odd_pow_im a b hb_sq k] at h1
      simpa [z₁] using h1.symm
    have hsplit0 :
        ∑ t ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) =
        (-1 : ℤ) ^ k * b +
        ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
      simp
    rw [hsplit0] at him_eq
    have h4_sum : (4 : ℤ) ∣
        ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      refine Finset.dvd_sum (fun t ht => ?_)
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      obtain ⟨c, hac⟩ := ha_even
      have h4a : (4 : ℤ) ∣ a ^ (2 * t) := by
        rw [hac, show 2 * t = 2 + (2 * t - 2) by omega, pow_add, show (2 * c) ^ 2 = 4 * c ^ 2 by ring]
        exact dvd_mul_of_dvd_left (dvd_mul_right 4 _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4a _) _
    have hb_sign : (-1 : ℤ) ^ k * b = 1 := by
      have h4_diff : (4 : ℤ) ∣ 1 - (-1 : ℤ) ^ k * b := by
        have hsum_eq :
            ∑ t ∈ Finset.Ico 1 (k + 1),
              (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) =
              1 - (-1 : ℤ) ^ k * b := by linarith [him_eq]
        rwa [← hsum_eq]
      have hnegk : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1m
        · left; obtain ⟨r, rfl⟩ := Nat.even_iff.mpr hk0; rw [show r + r = 2 * r by ring, pow_mul]; norm_num
        · right; obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
          rw [pow_succ, pow_mul]; norm_num
      rcases hnegk with hk_sgn | hk_sgn <;> rcases hb_cases with hb_sgn | hb_sgn <;>
        simp [hk_sgn, hb_sgn] at h4_diff ⊢ <;> omega
    have hb_eq : b = (-1 : ℤ) ^ k := by
      have := congrArg (fun z => (-1 : ℤ) ^ k * z) hb_sign
      have hsq1 : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      calc
        b = 1 * b := (one_mul b).symm
        _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * b := by rw [hsq1]
        _ = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * b) := by ring
        _ = (-1 : ℤ) ^ k := by rw [hb_sign, mul_one]
    have hzero_sum :
        0 = ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
      have h0 : 0 = ∑ t ∈ Finset.Ico 1 (k + 1),
          (-1 : ℤ) ^ (k - t) * b * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
        linarith [him_eq, hb_sign]
      rw [h0]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
      have hpow_sgn : (-1 : ℤ) ^ (k - t) * b = (-1 : ℤ) ^ t := by
        rw [hb_eq, ← pow_add]
        have hkt : (k - t) + k = 2 * (k - t) + t := by omega
        rw [hkt, pow_add, pow_mul]
        norm_num
      rw [hpow_sgn]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hzero_sum
      have hc3 : ((2 * 1 + 1).choose (2 * 1) : ℤ) = 3 := by decide
      rw [hc3] at hzero_sum
      have ha2_eq0 : a ^ 2 = 0 := by
        have : a ^ (2 * 1) = a ^ 2 := by ring
        rw [this] at hzero_sum
        nlinarith
      exact ha_ne0 (sq_eq_zero_iff.mp ha2_eq0)
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)] at hzero_sum
      have hterm1 :
          (-1 : ℤ) ^ 1 * a ^ (2 * 1) * ((2 * k + 1).choose (2 * 1) : ℤ) =
            -((2 * k + 1).choose 2 : ℤ) * a ^ 2 := by ring
      have hmain_eq :
          ((2 * k + 1).choose 2 : ℤ) * a ^ 2 =
            ∑ t ∈ Finset.Ico 2 (k + 1),
              (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
        linarith [hzero_sum, hterm1]
      let M : ℕ := (2 * k + 1).choose 2 * a.natAbs ^ 2
      have hM_pos : 0 < M := by
        have hch_pos : 0 < (2 * k + 1).choose 2 := Nat.choose_pos (by omega)
        have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne0
        exact mul_pos hch_pos (pow_pos ha_nat_pos 2)
      obtain ⟨v, q_odd, hMv, hq_odd⟩ := factor_two_pow M hM_pos
      have hM_dvd_rhs : (2 ^ (v + 1) : ℤ) ∣
          ∑ t ∈ Finset.Ico 2 (k + 1),
            (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) := by
        refine Finset.dvd_sum (fun t ht => ?_)
        have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
        let Xt : ℕ := (2 * k + 1).choose (2 * t) * a.natAbs ^ (2 * t)
        have hrel := choose_two_t_rel (2 * k + 1) t ht2 (by omega)
        have hXrel : t * (2 * t - 1) * Xt = M * (2 * k - 1).choose (2 * t - 2) * a.natAbs ^ (2 * t - 2) := by
          dsimp [Xt, M]
          have hpow_a : a.natAbs ^ (2 * t) = a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2) := by
            rw [← pow_add, show 2 + (2 * t - 2) = 2 * t by omega]
          rw [hpow_a]
          have hksub : 2 * k + 1 - 2 = 2 * k - 1 := by omega
          rw [hksub] at hrel
          calc
            t * (2 * t - 1) * ((2 * k + 1).choose (2 * t) * (a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2)))
                = (t * (2 * t - 1) * (2 * k + 1).choose (2 * t)) * a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2) := by ring
            _ = ((2 * k + 1).choose 2 * (2 * k - 1).choose (2 * t - 2)) * a.natAbs ^ 2 * a.natAbs ^ (2 * t - 2) := by
                rw [hrel]
            _ = ((2 * k + 1).choose 2 * a.natAbs ^ 2) * (2 * k - 1).choose (2 * t - 2) * a.natAbs ^ (2 * t - 2) := by ring
        obtain ⟨c, hac⟩ := ha_even
        have h2a_nat : 2 ∣ a.natAbs := by
          have : a.natAbs = 2 * c.natAbs := by
            rw [hac, Int.natAbs_mul]; norm_num
          exact ⟨c.natAbs, this⟩
        have ha_2t2 : 2 ^ (2 * t - 2) ∣ a.natAbs ^ (2 * t - 2) := pow_dvd_pow_of_dvd h2a_nat _
        obtain ⟨s, u, htu, hu_odd⟩ := factor_two_pow t (by omega)
        have hle_t : 2 ^ s ≤ 2 ^ (t - 1) := by
          calc
            2 ^ s = 2 ^ s * 1 := (mul_one _).symm
            _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ (by omega)
            _ = t := htu.symm
            _ ≤ 2 ^ (t - 1) := le_two_pow_pred t (by omega)
        have hs_le : s ≤ t - 1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_t
        have hs1_le : s + 1 ≤ 2 * t - 2 := by omega
        have h2s1_dvd : 2 ^ (s + 1) ∣ a.natAbs ^ (2 * t - 2) :=
          (Nat.pow_dvd_pow 2 hs1_le).trans ha_2t2
        have hdiv_prod : 2 ^ (v + 1 + s) ∣ t * (2 * t - 1) * Xt := by
          rw [hXrel, hMv, show v + 1 + s = v + (s + 1) by ring, pow_add]
          calc
            2 ^ v * 2 ^ (s + 1) ∣ 2 ^ v * a.natAbs ^ (2 * t - 2) := Nat.mul_dvd_mul_left _ h2s1_dvd
            _ ∣ (2 ^ v * a.natAbs ^ (2 * t - 2)) * (q_odd * (2 * k - 1).choose (2 * t - 2)) :=
              dvd_mul_right _ _
            _ = 2 ^ v * q_odd * (2 * k - 1).choose (2 * t - 2) * a.natAbs ^ (2 * t - 2) := by ring
        have hlhs_rw : t * (2 * t - 1) * Xt = 2 ^ s * (u * (2 * t - 1) * Xt) := by
          rw [htu]; ring
        have hpow_rw : 2 ^ (v + 1 + s) = 2 ^ s * 2 ^ (v + 1) := by
          rw [show v + 1 + s = s + (v + 1) by ring, pow_add]
        rw [hlhs_rw, hpow_rw] at hdiv_prod
        have hcancel_2s : 2 ^ (v + 1) ∣ u * (2 * t - 1) * Xt :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) s) hdiv_prod
        have hodd_prod : (u * (2 * t - 1)) % 2 = 1 := by
          have h2tm1 : (2 * t - 1) % 2 = 1 := by omega
          rw [Nat.mul_mod, hu_odd, h2tm1]
        have hcop_2 : Nat.Coprime (2 ^ (v + 1)) (u * (2 * t - 1)) := by
          rw [Nat.coprime_pow_left_iff (Nat.succ_pos v)]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have h2v1_Xt : 2 ^ (v + 1) ∣ Xt := hcop_2.dvd_of_dvd_mul_left hcancel_2s
        have h2v1_Z : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ ((Xt : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2v1_Xt
        have hcast_eq :
            (-1 : ℤ) ^ t * a ^ (2 * t) * ((2 * k + 1).choose (2 * t) : ℤ) =
              (-1 : ℤ) ^ t * ((Xt : ℕ) : ℤ) := by
          dsimp [Xt]
          have hsqabs : a ^ (2 * t) = (a.natAbs : ℤ) ^ (2 * t) := by
            calc
              a ^ (2 * t) = (a ^ 2) ^ t := by rw [← pow_mul]
              _ = ((a.natAbs : ℤ) ^ 2) ^ t := by rw [Int.natAbs_sq]
              _ = (a.natAbs : ℤ) ^ (2 * t) := by rw [← pow_mul]
          rw [hsqabs]
          push_cast
          ring
        rw [hcast_eq]
        exact dvd_mul_of_dvd_right h2v1_Z _
      rw [← hmain_eq] at hM_dvd_rhs
      have hM_Z : ((M : ℕ) : ℤ) = ((2 * k + 1).choose 2 : ℤ) * a ^ 2 := by
        dsimp [M]
        push_cast
        rw [sq_abs]
      rw [← hM_Z] at hM_dvd_rhs
      have h2v1_M : 2 ^ (v + 1) ∣ M := by exact_mod_cast hM_dvd_rhs
      rw [hMv, pow_succ] at h2v1_M
      have h2q : 2 ∣ q_odd := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) v) h2v1_M
      omega

end LekcjaModulo.SkolemDomino
