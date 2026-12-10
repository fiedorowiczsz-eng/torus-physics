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
# Branch I — Polynomial AKS Equivalence, Sharp √5 Hurwitz & Elliptic 4-Ray Skolem

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.SkolemDomino`).
Proves polynomial AKS primality criterion, sharp `1/(√5 q²)` Hurwitz bound on φ, and order-2 elliptic Skolem (`Goal_27`).
-/

set_option autoImplicit false

namespace LekcjaModulo.SkolemDomino

open scoped BigOperators
open Complex Finset

private lemma abs_int_cast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

private lemma prime_dvd_finset_prod_range {p : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (f : ℕ → ℕ), p ∣ ∏ i ∈ Finset.range m, f i → ∃ i ∈ Finset.range m, p ∣ f i := by
  intro m
  induction m with
  | zero =>
    intro f h
    simp only [Finset.range_zero, Finset.prod_empty] at h
    exact False.elim (hp.ne_one (Nat.dvd_one.mp h))
  | succ k ih =>
    intro f h
    rw [Finset.prod_range_succ] at h
    rcases hp.dvd_mul.mp h with hprod | hk
    · obtain ⟨i, hi, hid⟩ := ih f hprod
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hid⟩
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩

private lemma prime_dvd_choose_self_lt {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  have hrel := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
  have hp1 : p - 1 + 1 = p := by omega
  have hk1 : k - 1 + 1 = k := by omega
  rw [hp1, hk1] at hrel
  have hdvd : p ∣ p.choose k * k := ⟨(p - 1).choose (k - 1), hrel.symm⟩
  rcases hp.dvd_mul.mp hdvd with h | hk
  · exact h
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_dvd hk0 hk) hkp)

/-- **Bezwarunkowe wielomianowe kryterium pierwszości AKS w `(ZMod n)[X]`:**
dla `n ≥ 2` i `gcd(a, n) = 1` zachodzi dokładna równoważność
`(X + a)ⁿ = Xⁿ + a ↔ n.Prime` (w pierścieniu wielomianów nie ma liczb Carmichaela). -/
theorem aks_wielomianowe_kryterium_pierwszosci (n a : ℕ) (hn : 2 ≤ n) (hcop : Nat.Coprime a n) :
    (Polynomial.X + Polynomial.C (a : ZMod n)) ^ n =
      Polynomial.X ^ n + Polynomial.C (a : ZMod n) ↔ n.Prime := by
  constructor
  · intro heq
    by_contra hn_not
    let p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_lt : p < n := by
      rcases eq_or_lt_of_le hp_le with hEq | hLt
      · exfalso; apply hn_not; rw [← hEq]; exact hp
      · exact hLt
    have hcoeff_eq := congrArg (fun f : Polynomial (ZMod n) => f.coeff (n - p)) heq
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at hcoeff_eq
    have hnp_gt0 : 0 < n - p := by omega
    have hnp_lt : n - p < n := by have := hp.two_le; omega
    rw [if_neg hnp_lt.ne, if_neg hnp_gt0.ne', add_zero] at hcoeff_eq
    rw [show n - (n - p) = p by omega, Nat.choose_symm hp_le] at hcoeff_eq
    let u := ZMod.unitOfCoprime a hcop
    have hu_cast : (u : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
    rw [← hu_cast] at hcoeff_eq
    have hmul_inv : ((u⁻¹ ^ p : (ZMod n)ˣ) : ZMod n) *
        ((((u : ZMod n) ^ p) * (n.choose p : ZMod n))) = 0 := by
      rw [hcoeff_eq, mul_zero]
    have hinv_cancel : ((u⁻¹ ^ p : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) ^ p) = 1 := by
      push_cast
      rw [← mul_pow]
      have h2 : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (u : ZMod n) = 1 := by
        simpa using congrArg (Units.val : (ZMod n)ˣ → ZMod n) (inv_mul_cancel u)
      rw [h2, one_pow]
    have hch_zero : (n.choose p : ZMod n) = 0 := by
      calc (n.choose p : ZMod n) = 1 * (n.choose p : ZMod n) := (one_mul _).symm
        _ = (((u⁻¹ ^ p : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) ^ p)) * (n.choose p : ZMod n) := by
            rw [hinv_cancel]
        _ = 0 := by rw [mul_assoc, hmul_inv]
    have hn_dvd_ch : n ∣ n.choose p := (ZMod.natCast_eq_zero_iff (n.choose p) n).mp hch_zero
    have hrel := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    have hn1 : n - 1 + 1 = n := by omega
    rw [hp1, hn1] at hrel
    have hnp_dvd : n * p ∣ n * (n - 1).choose (p - 1) := by
      rw [hrel]
      exact mul_dvd_mul_right hn_dvd_ch p
    have hp_dvd_ch1 : p ∣ (n - 1).choose (p - 1) :=
      Nat.dvd_of_mul_dvd_mul_left (by omega) hnp_dvd
    have hp_dvd_desc : p ∣ (n - 1).descFactorial (p - 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right hp_dvd_ch1 _
    rw [Nat.descFactorial_eq_prod_range] at hp_dvd_desc
    obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod_range hp (p - 1) (fun i => n - 1 - i) hp_dvd_desc
    have hi_lt : i < p - 1 := Finset.mem_range.mp hi
    have hip_lt : i + 1 < p := by have := hp.two_le; omega
    have hi1_le_n : i + 1 ≤ n := le_trans hip_lt.le hp_le
    have hid' : p ∣ n - (i + 1) := by rwa [show n - (i + 1) = n - 1 - i by omega]
    have hpi1 : p ∣ i + 1 := (Nat.dvd_sub_iff_right hi1_le_n hp_dvd).mp hid'
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos i) hpi1) hip_lt
  · intro hp
    letI := Fact.mk hp
    ext k
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · rw [if_neg hkn.ne]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [ZMod.pow_card]
      · rw [if_neg hk0, add_zero]
        have hdvd : n ∣ n.choose k := prime_dvd_choose_self_lt hp (Nat.pos_of_ne_zero hk0) hkn
        have hzero : (n.choose k : ZMod n) = 0 :=
          (ZMod.natCast_eq_zero_iff (n.choose k) n).mpr hdvd
        rw [hzero, mul_zero]
    · simp [show k ≠ 0 by omega]
    · rw [if_neg hnk.ne', if_neg (by omega), add_zero, Nat.choose_eq_zero_of_lt hnk]
      simp

private lemma golden_ratio_denom_ne_zero (p : ℤ) (q : ℕ) (hq : 0 < q) :
    p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
  intro heq
  have h5_irr : Irrational (Real.sqrt 5) :=
    Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  let r : ℚ := ((2 * p - (q : ℤ) : ℤ) : ℚ) / (q : ℚ)
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr_sq : (r : ℝ) ^ 2 = 5 := by
    have hrQ : r ^ 2 = 5 := by
      dsimp [r]
      field_simp [hq_ne]
      exact_mod_cast (by linear_combination 4 * heq : (2 * p - (q : ℤ)) ^ 2 = (q : ℤ) ^ 2 * 5)
    exact_mod_cast hrQ
  have hcases : Real.sqrt 5 = (r : ℝ) ∨ Real.sqrt 5 = ((-r : ℚ) : ℝ) := by
    have hdiff : (Real.sqrt 5 - (r : ℝ)) * (Real.sqrt 5 + (r : ℝ)) = 0 := by
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination hsq5 - hr_sq
    rcases mul_eq_zero.mp hdiff with h | h
    · left; linarith
    · right; push_cast; linarith
  rcases hcases with h | h
  · exact h5_irr.ne_rat r h
  · exact h5_irr.ne_rat (-r) h

/-- **Ostre Twierdzenie Hurwitza i Złoty Podział:**
(1) Dla każdej liczby niewymiernej `ξ` istnieje nieskończenie wiele przybliżeń `|ξ − t| < 1 / (√5 · q²)`;
(2) Dla złotego podziału `φ = (1 + √5)/2`, każda granica z stałą `√5` jest nieprzekraczalnie ostra:
dla każdego `ε > 0` i bliskiego ułamka `|φ − p/q| ≤ ε`, zachodzi `1 / ((√5 + ε) q²) ≤ |φ − p/q|`. -/
theorem hurwitz_ostry_zloty_podzial_bezwarunkowy :
    (∀ ξ : ℝ, Irrational ξ →
      {t : ℚ | |ξ - (t : ℝ)| < 1 / (Real.sqrt 5 * (t.den : ℝ) ^ 2)}.Infinite) ∧
    (let φ : ℝ := (1 + Real.sqrt 5) / 2
     φ ^ 2 - φ - 1 = 0 ∧
     Irrational φ ∧
     ∀ (ε : ℝ), 0 < ε → ∀ (p : ℤ) (q : ℕ), 0 < q →
       |φ - (p : ℝ) / (q : ℝ)| ≤ ε →
       1 / ((Real.sqrt 5 + ε) * (q : ℝ) ^ 2) ≤ |φ - (p : ℝ) / (q : ℝ)|) := by
  refine ⟨fun ξ hξ => Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hξ, ?_⟩
  dsimp only
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_eq : ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by
    linear_combination (1 / 4 : ℝ) * h5sq
  have hphi_irr : Irrational ((1 + Real.sqrt 5) / 2) := by
    rw [irrational_iff_ne_rational]
    intro a b hb hrat
    have h5_irr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    let r : ℚ := (2 * a - b : ℤ) / (b : ℤ)
    have hb_ne : ((b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hb
    have hsqrt5_eq : Real.sqrt 5 = ((r : ℚ) : ℝ) := by
      dsimp [r]
      push_cast
      symm
      rw [div_eq_iff hb_ne]
      have hmul : ((1 + Real.sqrt 5) / 2) * (b : ℝ) = (a : ℝ) := by
        calc
          ((1 + Real.sqrt 5) / 2) * (b : ℝ) = ((a : ℝ) / (b : ℝ)) * (b : ℝ) := by rw [hrat]
          _ = (a : ℝ) := div_mul_cancel₀ _ hb_ne
      linarith [hmul]
    exact h5_irr.ne_rat r hsqrt5_eq
  refine ⟨hphi_eq, hphi_irr, fun ε hε p q hq hclose => ?_⟩
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let φ_bar : ℝ := (1 - Real.sqrt 5) / 2
  let x : ℝ := (p : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hdenom_ne : p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := golden_ratio_denom_ne_zero p q hq
  have hnat_ge1 : (1 : ℝ) ≤ |((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| := by
    have hn : 1 ≤ (p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2).natAbs := Int.natAbs_pos.mpr hdenom_ne
    rw [abs_int_cast_eq_natAbs]
    exact_mod_cast hn
  have hfactor :
      ((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ) =
        (q : ℝ) ^ 2 * ((x - φ) * (x - φ_bar)) := by
    dsimp [x, φ, φ_bar]
    push_cast
    field_simp [hq_ne]
    ring_nf
    rw [h5sq]
    ring
  have hquad_pos : 0 < Real.sqrt 5 + ε := by linarith [Real.sqrt_nonneg 5]
  have hdenom_pos : 0 < (Real.sqrt 5 + ε) * (q : ℝ) ^ 2 := mul_pos hquad_pos (sq_pos_of_ne_zero hq_ne)
  have hbar_le : |x - φ_bar| ≤ Real.sqrt 5 + ε := by
    have hsplit : x - φ_bar = (x - φ) + Real.sqrt 5 := by
      dsimp [φ, φ_bar]; ring
    rw [hsplit]
    calc
      |(x - φ) + Real.sqrt 5| ≤ |x - φ| + |Real.sqrt 5| := abs_add_le _ _
      _ = |φ - x| + Real.sqrt 5 := by rw [abs_sub_comm, abs_of_nonneg (Real.sqrt_nonneg 5)]
      _ ≤ ε + Real.sqrt 5 := by linarith
      _ = Real.sqrt 5 + ε := add_comm _ _
  have hmain : 1 ≤ (q : ℝ) ^ 2 * |φ - x| * (Real.sqrt 5 + ε) := by
    calc
      1 ≤ |((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| := hnat_ge1
      _ = |(q : ℝ) ^ 2 * ((x - φ) * (x - φ_bar))| := by rw [hfactor]
      _ = (q : ℝ) ^ 2 * |φ - x| * |x - φ_bar| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q : ℝ)), abs_sub_comm x φ, mul_assoc]
      _ ≤ (q : ℝ) ^ 2 * |φ - x| * (Real.sqrt 5 + ε) := by
          refine mul_le_mul_of_nonneg_left hbar_le ?_
          exact mul_nonneg (sq_nonneg (q : ℝ)) (abs_nonneg _)
  rw [div_le_iff₀ hdenom_pos]
  linarith [hmain]

private def companionSeq (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => a * companionSeq a b (k + 1) + b * companionSeq a b k

private lemma companionSeq_zero (a b : ℤ) : companionSeq a b 0 = 0 := rfl
private lemma companionSeq_one (a b : ℤ) : companionSeq a b 1 = 1 := rfl
private lemma companionSeq_succ_succ (a b : ℤ) (k : ℕ) :
    companionSeq a b (k + 2) = a * companionSeq a b (k + 1) + b * companionSeq a b k := rfl

private lemma shift_eq_mul_companion (a b : ℤ) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) (m : ℕ) (hm : u m = 0) :
    ∀ k : ℕ, u (m + k) = u (m + 1) * companionSeq a b k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [companionSeq_zero, hm]
    | 1 => simp [companionSeq_one]
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [show m + (j + 2) = (m + j) + 2 by ring, hrec (m + j),
        show m + j + 1 = m + (j + 1) by ring, ih1, ih0, companionSeq_succ_succ]
      ring

private lemma backward_zero_propagation (a b : ℤ) (hb : b ≠ 0) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    ∀ m : ℕ, u m = 0 → u (m + 1) = 0 → u 0 = 0 ∧ u 1 = 0 := by
  intro m
  induction m with
  | zero => exact fun h0 h1 => ⟨h0, h1⟩
  | succ k ih =>
    intro hk1 hk2
    have hstep := hrec k
    rw [hk1, hk2] at hstep
    have hbk : b * u k = 0 := by linarith
    have hk0 : u k = 0 := (mul_eq_zero.mp hbk).resolve_left hb
    exact ih hk0 hk1

private def chebHalf (p₀ q₀ : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => p₀
  | k + 2 => p₀ * chebHalf p₀ q₀ (k + 1) - q₀ ^ 2 * chebHalf p₀ q₀ k

private lemma chebHalf_zero (p₀ q₀ : ℤ) : chebHalf p₀ q₀ 0 = 2 := rfl
private lemma chebHalf_one (p₀ q₀ : ℤ) : chebHalf p₀ q₀ 1 = p₀ := rfl
private lemma chebHalf_succ_succ (p₀ q₀ : ℤ) (k : ℕ) :
    chebHalf p₀ q₀ (k + 2) = p₀ * chebHalf p₀ q₀ (k + 1) - q₀ ^ 2 * chebHalf p₀ q₀ k := rfl

private lemma chebHalf_pow_mod (p₀ q₀ : ℤ) :
    ∀ k : ℕ, 1 ≤ k → q₀ ^ 2 ∣ chebHalf p₀ q₀ k - p₀ ^ k := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [chebHalf_one]
    | 2 =>
      rw [chebHalf_succ_succ, chebHalf_one, chebHalf_zero]
      exact ⟨-2, by ring⟩
    | j + 3 =>
      have ih2 := ih (j + 2) (by omega) (by omega)
      have ih1 := ih (j + 1) (by omega) (by omega)
      rw [chebHalf_succ_succ]
      have hdecomp :
          chebHalf p₀ q₀ (j + 2 + 1) = p₀ * chebHalf p₀ q₀ (j + 2) - q₀ ^ 2 * chebHalf p₀ q₀ (j + 1) := rfl
      have halg :
          p₀ * chebHalf p₀ q₀ (j + 2) - q₀ ^ 2 * chebHalf p₀ q₀ (j + 1) - p₀ ^ (j + 3) =
            p₀ * (chebHalf p₀ q₀ (j + 2) - p₀ ^ (j + 2)) - q₀ ^ 2 * chebHalf p₀ q₀ (j + 1) := by ring
      rw [halg]
      exact dvd_sub (dvd_mul_of_dvd_right ih2 _) (dvd_mul_right _ _)

private lemma companionSeq_complex_binet (a b : ℤ) (s : ℝ)
    (hs : s ^ 2 = -((a : ℝ) ^ 2 + 4 * (b : ℝ))) :
    let l₁ : ℂ := ((a : ℂ) + (s : ℂ) * Complex.I) / 2
    let l₂ : ℂ := ((a : ℂ) - (s : ℂ) * Complex.I) / 2
    ∀ k : ℕ, (l₁ - l₂) * (companionSeq a b k : ℂ) = l₁ ^ k - l₂ ^ k := by
  intro l₁ l₂ k
  have hsC : (s : ℂ) ^ 2 = -((a : ℂ) ^ 2 + 4 * (b : ℂ)) := by exact_mod_cast hs
  have hl1_sq : l₁ ^ 2 = (a : ℂ) * l₁ + (b : ℂ) := by
    dsimp [l₁]
    ring_nf
    rw [Complex.I_sq, hsC]
    ring
  have hl2_sq : l₂ ^ 2 = (a : ℂ) * l₂ + (b : ℂ) := by
    dsimp [l₂]
    ring_nf
    rw [Complex.I_sq, hsC]
    ring
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [companionSeq_zero]
    | 1 => simp [companionSeq_one]
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [companionSeq_succ_succ]
      push_cast
      have hl1p : l₁ ^ (j + 2) = (a : ℂ) * l₁ ^ (j + 1) + (b : ℂ) * l₁ ^ j := by
        calc l₁ ^ (j + 2) = l₁ ^ 2 * l₁ ^ j := by ring
          _ = ((a : ℂ) * l₁ + (b : ℂ)) * l₁ ^ j := by rw [hl1_sq]
          _ = (a : ℂ) * l₁ ^ (j + 1) + (b : ℂ) * l₁ ^ j := by ring
      have hl2p : l₂ ^ (j + 2) = (a : ℂ) * l₂ ^ (j + 1) + (b : ℂ) * l₂ ^ j := by
        calc l₂ ^ (j + 2) = l₂ ^ 2 * l₂ ^ j := by ring
          _ = ((a : ℂ) * l₂ + (b : ℂ)) * l₂ ^ j := by rw [hl2_sq]
          _ = (a : ℂ) * l₂ ^ (j + 1) + (b : ℂ) * l₂ ^ j := by ring
      calc
        (l₁ - l₂) * ((a : ℂ) * (companionSeq a b (j + 1) : ℂ) + (b : ℂ) * (companionSeq a b j : ℂ))
            = (a : ℂ) * ((l₁ - l₂) * (companionSeq a b (j + 1) : ℂ)) +
              (b : ℂ) * ((l₁ - l₂) * (companionSeq a b j : ℂ)) := by ring
        _ = (a : ℂ) * (l₁ ^ (j + 1) - l₂ ^ (j + 1)) + (b : ℂ) * (l₁ ^ j - l₂ ^ j) := by
            rw [ih1, ih0]
        _ = ((a : ℂ) * l₁ ^ (j + 1) + (b : ℂ) * l₁ ^ j) -
              ((a : ℂ) * l₂ ^ (j + 1) + (b : ℂ) * l₂ ^ j) := by ring
        _ = l₁ ^ (j + 2) - l₂ ^ (j + 2) := by rw [← hl1p, ← hl2p]

private lemma chebHalf_complex_eq (a b : ℤ) (g p₀ q₀ : ℤ)
    (hp : a ^ 2 + 2 * b = g * p₀) (hq : -b = g * q₀) (s : ℝ)
    (hs : s ^ 2 = -((a : ℝ) ^ 2 + 4 * (b : ℝ))) :
    let l₁ : ℂ := ((a : ℂ) + (s : ℂ) * Complex.I) / 2
    let l₂ : ℂ := ((a : ℂ) - (s : ℂ) * Complex.I) / 2
    ∀ k : ℕ, ((g ^ k * chebHalf p₀ q₀ k : ℤ) : ℂ) = l₁ ^ (2 * k) + l₂ ^ (2 * k) := by
  intro l₁ l₂ k
  have hsC : (s : ℂ) ^ 2 = -((a : ℂ) ^ 2 + 4 * (b : ℂ)) := by exact_mod_cast hs
  have hpC : (g : ℂ) * (p₀ : ℂ) = (a : ℂ) ^ 2 + 2 * (b : ℂ) := by exact_mod_cast hp.symm
  have hqC : (g : ℂ) * (q₀ : ℂ) = -(b : ℂ) := by exact_mod_cast hq.symm
  have hl_sum2 : l₁ ^ 2 + l₂ ^ 2 = (g : ℂ) * (p₀ : ℂ) := by
    dsimp [l₁, l₂]
    rw [hpC]
    ring_nf
    rw [Complex.I_sq, hsC]
    ring
  have hl_prod2 : l₁ ^ 2 * l₂ ^ 2 = ((g : ℂ) * (q₀ : ℂ)) ^ 2 := by
    have hmul : l₁ * l₂ = (g : ℂ) * (q₀ : ℂ) := by
      dsimp [l₁, l₂]
      rw [hqC]
      ring_nf
      rw [Complex.I_sq, hsC]
      ring
    rw [← mul_pow, hmul]
  have hl_rec : ∀ m : ℕ,
      l₁ ^ (2 * (m + 2)) + l₂ ^ (2 * (m + 2)) =
        (g : ℂ) * (p₀ : ℂ) * (l₁ ^ (2 * (m + 1)) + l₂ ^ (2 * (m + 1))) -
          ((g : ℂ) * (q₀ : ℂ)) ^ 2 * (l₁ ^ (2 * m) + l₂ ^ (2 * m)) := by
    intro m
    calc
      l₁ ^ (2 * (m + 2)) + l₂ ^ (2 * (m + 2))
          = (l₁ ^ 2 + l₂ ^ 2) * (l₁ ^ (2 * (m + 1)) + l₂ ^ (2 * (m + 1))) -
              (l₁ ^ 2 * l₂ ^ 2) * (l₁ ^ (2 * m) + l₂ ^ (2 * m)) := by ring
      _ = (g : ℂ) * (p₀ : ℂ) * (l₁ ^ (2 * (m + 1)) + l₂ ^ (2 * (m + 1))) -
            ((g : ℂ) * (q₀ : ℂ)) ^ 2 * (l₁ ^ (2 * m) + l₂ ^ (2 * m)) := by
          rw [hl_sum2, hl_prod2]
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebHalf_zero]; norm_num
    | 1 => simp [chebHalf_one, hl_sum2]
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [chebHalf_succ_succ]
      calc
        ((g ^ (j + 2) * (p₀ * chebHalf p₀ q₀ (j + 1) - q₀ ^ 2 * chebHalf p₀ q₀ j) : ℤ) : ℂ)
            = ((g : ℂ) * (p₀ : ℂ)) * ((g ^ (j + 1) * chebHalf p₀ q₀ (j + 1) : ℤ) : ℂ) -
                ((g : ℂ) * (q₀ : ℂ)) ^ 2 * ((g ^ j * chebHalf p₀ q₀ j : ℤ) : ℂ) := by
              push_cast; ring
        _ = l₁ ^ (2 * (j + 2)) + l₂ ^ (2 * (j + 2)) := by
              rw [ih1, ih0, hl_rec j]

private lemma elliptic_ray_drop (a b : ℤ) (hdisc : a ^ 2 + 4 * b < 0) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hray : a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) :
    ∀ n : ℕ, u n = 0 → ∃ m ∈ Finset.range 6, u m = 0 := by
  have hb_neg : b < 0 := by nlinarith [sq_nonneg a]
  have hb_ne0 : b ≠ 0 := hb_neg.ne
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm0
    by_cases hm6 : m < 6
    · exact ⟨m, Finset.mem_range.mpr hm6, hm0⟩
    · have hm6' : 6 ≤ m := by omega
      rcases hray with rfl | h1 | h2 | h3
      · have hstep := hrec (m - 2)
        rw [show m - 2 + 2 = m by omega, hm0, zero_mul, zero_add] at hstep
        have hm2_0 : u (m - 2) = 0 := (mul_eq_zero.mp hstep.symm).resolve_left hb_ne0
        exact ih (m - 2) (by omega) hm2_0
      · have ha_ne0 : a ≠ 0 := by
          intro ha0
          rw [ha0] at h1
          omega
        let k := m - 3
        have h3eq : u (k + 3) = a * b * u k := by
          have s1 := hrec (k + 1)
          have s0 := hrec k
          rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at s1
          have ha2 : a ^ 2 = -b := by linarith
          calc u (k + 3) = a * (a * u (k + 1) + b * u k) + b * u (k + 1) := by rw [s1, s0]
            _ = (a ^ 2 + b) * u (k + 1) + a * b * u k := by ring
            _ = a * b * u k := by rw [h1, zero_mul, zero_add]
        rw [show k + 3 = m by omega, hm0] at h3eq
        have hm3_0 : u k = 0 := (mul_eq_zero.mp h3eq.symm).resolve_left (mul_ne_zero ha_ne0 hb_ne0)
        exact ih k (by omega) hm3_0
      · let k := m - 4
        have h4eq : u (k + 4) = -(b ^ 2) * u k := by
          have s2 := hrec (k + 2)
          have s1 := hrec (k + 1)
          have s0 := hrec k
          rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at s2
          rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at s1
          have ha2 : a ^ 2 = -2 * b := by linarith
          calc u (k + 4) = a * (a * (a * u (k + 1) + b * u k) + b * u (k + 1)) + b * (a * u (k + 1) + b * u k) := by
                rw [s2, s1, s0]
            _ = (a ^ 2 + 2 * b) * (a * u (k + 1) + b * u k) - b ^ 2 * u k := by ring
            _ = -(b ^ 2) * u k := by rw [h2]; ring
        rw [show k + 4 = m by omega, hm0] at h4eq
        have hb2_ne0 : -(b ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hb_ne0)
        have hm4_0 : u k = 0 := (mul_eq_zero.mp h4eq.symm).resolve_left hb2_ne0
        exact ih k (by omega) hm4_0
      · have h6eq : u (m - 6 + 6) = b ^ 3 * u (m - 6) := by
          let k := m - 6
          have s0 : u (k + 2) = a * u (k + 1) + b * u k := hrec k
          have s1 : u (k + 3) = a * u (k + 2) + b * u (k + 1) := hrec (k + 1)
          have s2 : u (k + 4) = a * u (k + 3) + b * u (k + 2) := hrec (k + 2)
          have s3 : u (k + 5) = a * u (k + 4) + b * u (k + 3) := hrec (k + 3)
          have s4 : u (k + 6) = a * u (k + 5) + b * u (k + 4) := hrec (k + 4)
          have ha2 : a ^ 2 = -3 * b := by linarith
          have t3 : u (k + 3) = (-2 * b) * u (k + 1) + (a * b) * u k := by
            rw [s1, s0]
            calc
              a * (a * u (k + 1) + b * u k) + b * u (k + 1)
                  = (a ^ 2 + b) * u (k + 1) + a * b * u k := by ring
              _ = (-2 * b) * u (k + 1) + a * b * u k := by rw [ha2]; ring
          have t4 : u (k + 4) = (-a * b) * u (k + 1) + (-2 * b ^ 2) * u k := by
            rw [s2, t3, s0]
            calc
              a * (-2 * b * u (k + 1) + a * b * u k) + b * (a * u (k + 1) + b * u k)
                  = (-a * b) * u (k + 1) + (a ^ 2 + b) * b * u k := by ring
              _ = (-a * b) * u (k + 1) + (-2 * b ^ 2) * u k := by rw [ha2]; ring
          have t5 : u (k + 5) = b ^ 2 * u (k + 1) + (-a * b ^ 2) * u k := by
            rw [s3, t4, t3]
            calc
              a * ((-a * b) * u (k + 1) + (-2 * b ^ 2) * u k) +
                  b * ((-2 * b) * u (k + 1) + (a * b) * u k)
                  = (-(a ^ 2) * b - 2 * b ^ 2) * u (k + 1) + (-a * b ^ 2) * u k := by ring
              _ = b ^ 2 * u (k + 1) + (-a * b ^ 2) * u k := by rw [ha2]; ring
          calc u (k + 6) = a * u (k + 5) + b * u (k + 4) := s4
            _ = a * (b ^ 2 * u (k + 1) + (-a * b ^ 2) * u k) +
                b * ((-a * b) * u (k + 1) + (-2 * b ^ 2) * u k) := by rw [t5, t4]
            _ = -(a ^ 2 + 3 * b) * b ^ 2 * u k + b ^ 3 * u k := by ring
            _ = b ^ 3 * u k := by rw [h3]; ring
        rw [show m - 6 + 6 = m by omega, hm0] at h6eq
        have hb3_ne0 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb_ne0
        have hm6_0 : u (m - 6) = 0 := (mul_eq_zero.mp h6eq.symm).resolve_left hb3_ne0
        exact ih (m - 6) (by omega) hm6_0

/-- **Bezwarunkowy Skolem Eliptyczny rzędu `k = 2` (`a² + 4b < 0`, dowolne `b`):**
(1) Na dokładnie 4 promieniach cyklotomicznych (`a = 0`, `a² + b = 0`, `a² + 2b = 0`, `a² + 3b = 0`),
ciąg wraca proporcjonalnie co `2, 3, 4` lub `6` kroków, więc problem zera rozstrzyga się w `Finset.range 6`;
(2) Poza tymi 4 promieniami każdy nietrywialny ciąg (`u₀ ≠ 0 ∨ u₁ ≠ 0`) przyjmuje wartość `0` co najwyżej raz w całym `ℕ`! -/
theorem skolem_rzad2_eliptyczny_promienie_i_krotnosc_bezwarunkowy (a b : ℤ) (hdisc : a ^ 2 + 4 * b < 0)
    (u : ℕ → ℤ) (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) :
    ((a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) →
      ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range 6, u n = 0)) ∧
    (¬ (a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) →
      (u 0 ≠ 0 ∨ u 1 ≠ 0) → ∀ m n : ℕ, u m = 0 → u n = 0 → m = n) := by
  have hb_neg : b < 0 := by nlinarith [sq_nonneg a]
  have hb_ne0 : b ≠ 0 := hb_neg.ne
  constructor
  · intro hray
    constructor
    · rintro ⟨n, hn⟩
      exact elliptic_ray_drop a b hdisc u hrec hray n hn
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩
  · intro hnotray hu01 m n hm hn
    by_contra hmn
    have hcomp_zero : ∀ i j : ℕ, i < j → u i = 0 → u j = 0 → companionSeq a b (j - i) = 0 := by
      intro i j hij hi hj
      have hshift := shift_eq_mul_companion a b u hrec i hi (j - i)
      rw [show i + (j - i) = j by omega, hj] at hshift
      have hui1 : u (i + 1) ≠ 0 := by
        intro hz
        have hbot := backward_zero_propagation a b hb_ne0 u hrec i hi hz
        rcases hu01 with h0 | h1
        · exact h0 hbot.1
        · exact h1 hbot.2
      exact (mul_eq_zero.mp hshift.symm).resolve_left hui1
    obtain ⟨d, hd_pos, hFd⟩ : ∃ d : ℕ, 1 ≤ d ∧ companionSeq a b d = 0 := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact ⟨n - m, by omega, hcomp_zero m n hlt hm hn⟩
      · exact ⟨m - n, by omega, hcomp_zero n m hgt hn hm⟩
    have hΔ_pos : (0 : ℝ) < -((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
      have : a ^ 2 + 4 * b ≤ -1 := by omega
      have hR : (a : ℝ) ^ 2 + 4 * (b : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    let s : ℝ := Real.sqrt (-((a : ℝ) ^ 2 + 4 * (b : ℝ)))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
    have hs_sq : s ^ 2 = -((a : ℝ) ^ 2 + 4 * (b : ℝ)) := Real.sq_sqrt hΔ_pos.le
    let l₁ : ℂ := ((a : ℂ) + (s : ℂ) * Complex.I) / 2
    let l₂ : ℂ := ((a : ℂ) - (s : ℂ) * Complex.I) / 2
    have hbinet := companionSeq_complex_binet a b s hs_sq d
    rw [hFd, Int.cast_zero, mul_zero] at hbinet
    have hl1d_eq : l₁ ^ d = l₂ ^ d := sub_eq_zero.mp hbinet.symm
    have hl2_star : l₂ = star l₁ := by
      dsimp [l₁, l₂]
      apply Complex.ext <;> simp [div_eq_mul_inv] <;> norm_num <;> ring
    have hl1d_conj : star (l₁ ^ d) = l₁ ^ d := by
      calc
        star (l₁ ^ d) = (star l₁) ^ d := star_pow l₁ d
        _ = l₂ ^ d := by rw [hl2_star]
        _ = l₁ ^ d := hl1d_eq.symm
    have hl1d_im : (l₁ ^ d).im = 0 := by
      have him := congrArg Complex.im hl1d_conj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hl1d_sq_eq : (l₁ ^ d) ^ 2 = (((l₁ ^ d).re ^ 2 : ℝ) : ℂ) := by
      have hre : l₁ ^ d = (((l₁ ^ d).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hl1d_im])
      conv_lhs => rw [hre]
      push_cast; rfl
    have hprod_l : l₁ * l₂ = ((-b : ℤ) : ℂ) := by
      have hsC : (s : ℂ) ^ 2 = -((a : ℂ) ^ 2 + 4 * (b : ℂ)) := by exact_mod_cast hs_sq
      dsimp [l₁, l₂]
      push_cast
      ring_nf
      rw [Complex.I_sq, hsC]
      ring
    have hl1_2d_sq : (l₁ ^ (2 * d)) ^ 2 = ((((-b : ℤ) ^ d : ℤ) : ℝ) : ℂ) ^ 2 := by
      have hl1_2d : l₁ ^ (2 * d) = (l₁ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      have hmid : (l₁ ^ d) ^ 2 = l₁ ^ d * l₂ ^ d := by rw [← hl1d_eq]; ring
      rw [hl1_2d, hmid, ← mul_pow, hprod_l]
      push_cast; rfl
    have hq_pos_real : (0 : ℝ) < ((-b : ℤ) : ℝ) ^ d := by
      have hpos : (0 : ℝ) < ((-b : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < -b)
      exact pow_pos hpos d
    have hl1_2d_val : l₁ ^ (2 * d) = (((-b : ℤ) ^ d : ℤ) : ℂ) := by
      have hl1_2d : l₁ ^ (2 * d) = (l₁ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hl1_2d, hl1d_sq_eq]
      have hr : ((l₁ ^ d).re ^ 2 : ℝ) ^ 2 = (((-b : ℤ) : ℝ) ^ d) ^ 2 := by
        have hC := congrArg Complex.re hl1_2d_sq
        rw [hl1_2d, hl1d_sq_eq] at hC
        simpa [← Complex.ofReal_pow] using hC
      have hnonneg : 0 ≤ (l₁ ^ d).re ^ 2 := sq_nonneg _
      have hsame : (l₁ ^ d).re ^ 2 = ((-b : ℤ) : ℝ) ^ d := by
        nlinarith [hq_pos_real]
      rw [hsame]
      push_cast; rfl
    have hl2_2d_val : l₂ ^ (2 * d) = (((-b : ℤ) ^ d : ℤ) : ℂ) := by
      have hl2_2d : l₂ ^ (2 * d) = (l₂ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hl2_2d, ← hl1d_eq]
      have hl1_2d : l₁ ^ (2 * d) = (l₁ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rwa [← hl1_2d]
    let p : ℤ := a ^ 2 + 2 * b
    let q : ℤ := -b
    have hp_ne0 : p ≠ 0 := by intro hp0; apply hnotray; right; right; left; exact hp0
    have hq_pos : 0 < q := by dsimp [q]; omega
    let gNat : ℕ := Int.gcd p q
    have hg_pos_nat : 0 < gNat := Int.gcd_pos_of_ne_zero_right p hq_pos.ne'
    let g : ℤ := (gNat : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr hg_pos_nat
    obtain ⟨p₀, hp0⟩ : g ∣ p := Int.gcd_dvd_left p q
    obtain ⟨q₀, hq0⟩ : g ∣ q := Int.gcd_dvd_right p q
    have hcop0 : IsCoprime p₀ q₀ := by
      have hbez := Int.gcd_eq_gcd_ab p q
      have hcomb : p₀ * Int.gcdA p q + q₀ * Int.gcdB p q = 1 := by
        apply mul_left_cancel₀ hg_pos.ne'
        calc
          g * (p₀ * Int.gcdA p q + q₀ * Int.gcdB p q)
              = (g * p₀) * Int.gcdA p q + (g * q₀) * Int.gcdB p q := by ring
          _ = p * Int.gcdA p q + q * Int.gcdB p q := by rw [← hp0, ← hq0]
          _ = (Int.gcd p q : ℤ) := hbez.symm
          _ = g * 1 := (mul_one g).symm
      exact ⟨Int.gcdA p q, Int.gcdB p q, by linear_combination hcomb⟩
    have hq0_pos : 0 < q₀ := by nlinarith [hq0, hq_pos, hg_pos]
    have hchebC := chebHalf_complex_eq a b g p₀ q₀ hp0 hq0 s hs_sq d
    rw [hl1_2d_val, hl2_2d_val] at hchebC
    have hcheb_Z : g ^ d * chebHalf p₀ q₀ d = 2 * q ^ d := by
      have hC : ((g ^ d * chebHalf p₀ q₀ d : ℤ) : ℂ) = ((2 * q ^ d : ℤ) : ℂ) := by
        rw [hchebC]
        dsimp [q]
        push_cast; ring
      exact_mod_cast hC
    rw [hq0, mul_pow] at hcheb_Z
    have hhd : chebHalf p₀ q₀ d = 2 * q₀ ^ d :=
      mul_left_cancel₀ (pow_ne_zero d hg_pos.ne') (by linear_combination hcheb_Z)
    have hq0_dvd_hd : q₀ ∣ chebHalf p₀ q₀ d := by
      rw [hhd]
      exact dvd_mul_of_dvd_right (dvd_pow_self q₀ (by omega)) 2
    have hq0_dvd_mod := (dvd_pow_self q₀ (by norm_num : 2 ≠ 0)).trans (chebHalf_pow_mod p₀ q₀ d hd_pos)
    have hq0_dvd_p0d : q₀ ∣ p₀ ^ d := by
      have := dvd_sub hq0_dvd_hd hq0_dvd_mod
      rwa [sub_sub_cancel] at this
    have hcop_pow : IsCoprime (p₀ ^ d) q₀ := hcop0.pow_left
    have hq0_unit : IsUnit q₀ := by
      rcases hcop_pow with ⟨u₁, u₂, hu⟩
      rcases hq0_dvd_p0d with ⟨t, ht⟩
      refine isUnit_of_dvd_one ⟨u₁ * t + u₂, ?_⟩
      calc
        (1 : ℤ) = u₁ * p₀ ^ d + u₂ * q₀ := hu.symm
        _ = u₁ * (q₀ * t) + u₂ * q₀ := by rw [ht]
        _ = q₀ * (u₁ * t + u₂) := by ring
    have hq0_eq1 : q₀ = 1 := by
      rcases Int.isUnit_iff.mp hq0_unit with h | h
      · exact h
      · omega
    have hq_eq_g : q = g := by rw [hq0, hq0_eq1, mul_one]
    have hq_dvd_p : q ∣ p := by rw [hp0, hq_eq_g]; exact dvd_mul_right _ _
    have hq_dvd_a2 : (-b) ∣ a ^ 2 := by
      dsimp [p, q] at hq_dvd_p
      have hsub : (-b) ∣ (a ^ 2 + 2 * b) + 2 * (-b) := dvd_add hq_dvd_p (dvd_mul_left (-b) 2)
      simpa [add_assoc] using (by convert hsub using 1; ring : (-b) ∣ a ^ 2)
    rcases hq_dvd_a2 with ⟨k, hk⟩
    have hk_nn : 0 ≤ k := by nlinarith [sq_nonneg a, hq_pos]
    have hk_lt4 : k < 4 := by nlinarith [hdisc, hq_pos]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    apply hnotray
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left
      have ha2_0 : a ^ 2 = 0 := by linarith [hk]
      exact sq_eq_zero_iff.mp ha2_0
    · right; left; linarith [hk]
    · right; right; left; linarith [hk]
    · right; right; right; linarith [hk]

end LekcjaModulo.SkolemDomino
