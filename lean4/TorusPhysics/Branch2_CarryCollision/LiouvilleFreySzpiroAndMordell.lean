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
# Branch II — Liouville Bound, Power Roth, Modified Frey–Szpiro ⇔ abc & Mordell Family

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.SkolemDomino`).
Proves `Goal_03` Liouville, `Goal_04` Mordell empty family, and `Goal_12` Frey–Szpiro ⇔ EffectiveAbc + Reyssat refutations.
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

/-! ## 3. Bezwarunkowe Twierdzenie Liouville'a, Efektywny Roth z `abc`, Krzywa Freya–Szpiro i Rodzina Krzywych Mordella -/

private lemma pow_sub_pow_factor_sum (x α : ℝ) :
    ∀ k : ℕ, x ^ k - α ^ k = (x - α) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit :
        ∑ j ∈ Finset.range m, x ^ j * α ^ (m - j) =
          α * ∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit]
    calc
      x ^ (m + 1) - α ^ (m + 1) = x ^ m * (x - α) + α * (x ^ m - α ^ m) := by ring
      _ = x ^ m * (x - α) + α * ((x - α) * ∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j)) := by
        rw [ih]
      _ = (x - α) * (α * ∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j) + x ^ m) := by ring

/-- **Bezwarunkowe Twierdzenie Liouville'a (1844):** dla każdego wielomianu całkowitego `P` stopnia `d`,
rzeczywistego pierwiastka `α` i dowolnej liczby wymiernej `p / q` (`q > 0`) niebędącej pierwiastkiem `P`
oraz spełniającej `|α − p/q| ≤ 1`, zachodzi jawne dolne ograniczenie `1 ≤ M_P · q^d · |α − p/q|`. -/
theorem twierdzenie_liouvillea_bezwarunkowe (d : ℕ) (c : Fin (d + 1) → ℤ) (α : ℝ)
    (hroot : ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) = 0)
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hnot_root : ∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) ≠ 0)
    (hclose : |((p : ℝ) / q) - α| ≤ 1) :
    let R : ℝ := |α| + 1
    let M : ℝ := ∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * R ^ (k - 1 : ℕ)
    1 ≤ M * (q : ℝ) ^ d * |α - (p : ℝ) / q| := by
  dsimp only
  let x : ℝ := (p : ℝ) / q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne0 : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hpoly_x :
      (∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)) * (q : ℝ) ^ d =
        ((∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) : ℤ) : ℝ) := by
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk_le : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hqd : (q : ℝ) ^ d = (q : ℝ) ^ (k : ℕ) * (q : ℝ) ^ (d - (k : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    dsimp [x]
    rw [div_pow, hqd]
    have hqk_ne0 : (q : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hq_ne0
    field_simp [hqk_ne0]
  have hint_ge1 : (1 : ℝ) ≤ |((∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) : ℤ) : ℝ)| := by
    have hnat : 1 ≤ (∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k)).natAbs :=
      Int.natAbs_pos.mpr hnot_root
    rw [abs_int_cast_eq_natAbs]
    exact_mod_cast hnat
  have hx_diff :
      ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ) =
        (x - α) * ∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j) := by
    have h1 :
        ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ) =
          ∑ k : Fin (d + 1), (c k : ℝ) * (x ^ (k : ℕ) - α ^ (k : ℕ)) := by
      have hsub :
          ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ) -
            ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) =
            ∑ k : Fin (d + 1), ((c k : ℝ) * x ^ (k : ℕ) - (c k : ℝ) * α ^ (k : ℕ)) := by
        rw [Finset.sum_sub_distrib]
      calc
        ∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)
            = (∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)) -
                ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) := by rw [hroot, sub_zero]
        _ = ∑ k : Fin (d + 1), ((c k : ℝ) * x ^ (k : ℕ) - (c k : ℝ) * α ^ (k : ℕ)) := hsub
        _ = ∑ k : Fin (d + 1), (c k : ℝ) * (x ^ (k : ℕ) - α ^ (k : ℕ)) := by
          refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_sub_pow_factor_sum x α (k : ℕ)]
    ring
  have hx_le_R : |x| ≤ |α| + 1 := by
    calc
      |x| = |(x - α) + α| := by ring_nf
      _ ≤ |x - α| + |α| := abs_add_le _ _
      _ ≤ |α| + 1 := by dsimp [x] at hclose ⊢; linarith
  have hα_le_R : |α| ≤ |α| + 1 := by linarith
  have hsum_bound :
      |∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| ≤
        ∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ) := by
    calc
      |∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)|
          ≤ ∑ k : Fin (d + 1), |(c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hinner :
            |∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| ≤
              (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1) := by
          calc
            |∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)|
                ≤ ∑ j ∈ Finset.range k, |x ^ j * α ^ (k - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range k, (|α| + 1) ^ ((k : ℕ) - 1) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj_lt : j < (k : ℕ) := Finset.mem_range.mp hj
              rw [abs_mul, abs_pow, abs_pow]
              have h1 : |x| ^ j ≤ (|α| + 1) ^ j := pow_le_pow_left₀ (abs_nonneg _) hx_le_R j
              have h2 : |α| ^ (k - 1 - j) ≤ (|α| + 1) ^ (k - 1 - j) :=
                pow_le_pow_left₀ (abs_nonneg _) hα_le_R (k - 1 - j)
              calc
                |x| ^ j * |α| ^ (k - 1 - j)
                    ≤ (|α| + 1) ^ j * (|α| + 1) ^ (k - 1 - j) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = (|α| + 1) ^ (j + (k - 1 - j)) := (pow_add _ _ _).symm
                _ = (|α| + 1) ^ ((k : ℕ) - 1) := by congr 1; omega
            _ = (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1) := by simp
        rw [abs_mul]
        calc
          |(c k : ℝ)| * |∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)|
              ≤ |(c k : ℝ)| * ((k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1)) :=
            mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
          _ = |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1) := by ring
  have hcomm : |x - α| = |α - (p : ℝ) / q| := by rw [abs_sub_comm]
  calc
    1 ≤ |((∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - k) : ℤ) : ℝ)| := hint_ge1
    _ = |∑ k : Fin (d + 1), (c k : ℝ) * x ^ (k : ℕ)| * |(q : ℝ) ^ d| := by
      rw [← hpoly_x, abs_mul]
    _ = |x - α| * |∑ k : Fin (d + 1), (c k : ℝ) * ∑ j ∈ Finset.range k, x ^ j * α ^ (k - 1 - j)| *
          (q : ℝ) ^ d := by
      rw [hx_diff, abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le d)]
    _ ≤ |x - α| * (∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ)) *
          (q : ℝ) ^ d := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le d)
      exact mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg _)
    _ = (∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ (k - 1 : ℕ)) * (q : ℝ) ^ d *
          |α - (p : ℝ) / q| := by
      rw [hcomm]; ring

/-- **Krawędź `abc ⟹ Efektywny Thue–Roth`:** dla aproksymacji potęgowej `|a x^n − b y^n| = D`
(`b y^n + D = a x^n`), hipoteza `abc(7/6)` bije barierę wykładnika Liouville'a aż do progu `2 + ε`
Rotha (`a x^n` vs `D^7 x^{14}`). -/
theorem krawedz_abc_do_rotha_potegowego {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 7 6 K)
    {a b x y D n : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hD : 0 < D)
    (hy_le : y ≤ a * x)
    (hcop : Nat.Coprime (b * y ^ n) D) (heq : b * y ^ n + D = a * x ^ n) :
    (a * x ^ n) ^ 6 < K ^ 6 * (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by
  have hby_pos : 0 < b * y ^ n := mul_pos hb (pow_pos hy n)
  have hmain := habc (b * y ^ n) D (a * x ^ n) hby_pos hD heq hcop
  have hsub :
      ((b * y ^ n) * D * (a * x ^ n)).primeFactors ⊆ (a * b * x * y * D).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨hp_p, hp_d, _⟩
    refine ⟨hp_p, ?_, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hx.ne') hy.ne') hD.ne'⟩
    rcases hp_p.dvd_mul.mp hp_d with hleft | hax
    · rcases hp_p.dvd_mul.mp hleft with hby | hDp
      · rcases hp_p.dvd_mul.mp hby with hbp | hyp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hbp a) x) y) D
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hyp) (a * b * x)) D
      · exact dvd_mul_of_dvd_right hDp (a * b * x * y)
    · rcases hp_p.dvd_mul.mp hax with hap | hxp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hap b) x) y) D
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hxp) (a * b)) y) D
  have hrad_dvd :
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ∣ a * b * x * y * D :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hrad_le :
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ≤ a * b * x * y * D :=
    Nat.le_of_dvd (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hx) hy) hD) hrad_dvd
  have hrad7 :
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ^ 7 ≤
        (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by
    calc
      GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ^ 7
          ≤ (a * b * x * y * D) ^ 7 := Nat.pow_le_pow_left hrad_le 7
      _ ≤ (a * b * x * (a * x) * D) ^ 7 := by gcongr
      _ = (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by ring
  calc
    (a * x ^ n) ^ 6 < K ^ 6 * GrafPokrycWynikan.radykal ((b * y ^ n) * D * (a * x ^ n)) ^ 7 := hmain
    _ ≤ K ^ 6 * ((a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7) := Nat.mul_le_mul_left _ hrad7
    _ = K ^ 6 * (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 := by ring

/-- Wyróżnik modelowy krzywej eliptycznej Freya–Hellegouarcha `E_{a,b}: y² = x(x − a)(x + b)` dla `a + b = c`. -/
def wyroznikFreya (a b c : ℕ) : ℕ :=
  16 * (a * b * c) ^ 2

/-- Radykał wyróżnika (górny niezmiennik przewodnika semistabilnego) krzywej Freya `E_{a,b}`. -/
def przewodnikFreya (a b c : ℕ) : ℕ :=
  GrafPokrycWynikan.radykal (16 * (a * b * c) ^ 2)

/-- Jawny predykat zmodyfikowanej hipotezy Szpiro na rodzinie krzywych eliptycznych Freya–Hellegouarcha
dla względnie pierwszych trójek `a + b = c` (`Prop`, nie jest zakładany jako aksjomat). -/
def HipotezaSzpiroZmodyfikowana (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (wyroznikFreya a b c) ^ q < K ^ q * (przewodnikFreya a b c) ^ (6 * p)

/-- **Most Krzywej Freya–Hellegouarcha (`y² = x(x−a)(x+b)`):**
zmodyfikowana hipoteza Szpiro na rodzinie krzywych Freya `E_{a,b}` implikuje bezpośrednio
słabą efektywną hipotezę `abc`. -/
theorem krzywa_freya_szpiro_daje_slabe_abc {p q K : ℕ} (hq : 0 < q)
    (hszp : HipotezaSzpiroZmodyfikowana p q K) :
    GrafPokrycWynikan.HipotezaAbcWykladnik (3 * p) q (2 ^ (3 * p) * K) := by
  intro a b c ha hb habc hcop
  let Δ : ℕ := wyroznikFreya a b c
  let G : ℕ := przewodnikFreya a b c
  let N : ℕ := 2 * GrafPokrycWynikan.radykal (a * b * c)
  have hc_pos : 0 < c := by omega
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hrad_pos : 0 < GrafPokrycWynikan.radykal (a * b * c) :=
    Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)
  have hsub : Δ.primeFactors ⊆ insert 2 (a * b * c).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    rcases hr with ⟨hr_p, hr_d, _⟩
    dsimp [Δ, wyroznikFreya] at hr_d
    rcases hr_p.dvd_mul.mp hr_d with h16 | hpow2
    · have h16_eq : (16 : ℕ) = 2 ^ 4 := rfl
      rw [h16_eq] at h16
      have hr2 : r ∣ 2 := hr_p.dvd_of_dvd_pow h16
      rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with h1 | rfl
      · exact False.elim (hr_p.ne_one h1)
      · exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr_p, hr_p.dvd_of_dvd_pow hpow2, habc_pos.ne'⟩)
  have hG_le_N : G ≤ N := by
    have hdvd : GrafPokrycWynikan.radykal Δ ∣ ∏ r ∈ insert 2 (a * b * c).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hprod_le : (∏ r ∈ insert 2 (a * b * c).primeFactors, r) ≤ N := by
      by_cases h2 : 2 ∈ (a * b * c).primeFactors
      · rw [Finset.insert_eq_of_mem h2]
        dsimp [N]
        unfold GrafPokrycWynikan.radykal
        omega
      · rw [Finset.prod_insert h2]
        rfl
    exact le_trans (Nat.le_of_dvd (Finset.prod_pos (fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr0
      · norm_num
      · exact (Nat.prime_of_mem_primeFactors hr0).pos)) hdvd) hprod_le
  have hszp_raw := hszp a b c ha hb habc hcop
  have hszp_app : Δ ^ q < K ^ q * N ^ (6 * p) :=
    lt_of_lt_of_le hszp_raw (Nat.mul_le_mul_left (K ^ q) (Nat.pow_le_pow_left hG_le_N (6 * p)))
  have hc2q_le_Δq : (c ^ 2) ^ q ≤ Δ ^ q := by
    have hc2_le_Δ : c ^ 2 ≤ Δ := by
      dsimp [Δ, wyroznikFreya]
      have hab1 : 1 ≤ a * b := Nat.succ_le_of_lt (mul_pos ha hb)
      calc
        c ^ 2 = 1 * c ^ 2 := (one_mul _).symm
        _ ≤ 16 * (a * b) ^ 2 * c ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 16 * (a * b * c) ^ 2 := by ring
    exact Nat.pow_le_pow_left hc2_le_Δ q
  have hN_pow :
      N ^ (6 * p) =
        (2 ^ (3 * p)) ^ 2 * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
    dsimp [N]; ring
  have hbound2 :
      (c ^ q) ^ 2 < ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
    have hKq_ge1 : 1 ≤ K ^ q := by
      by_cases hK0 : K = 0
      · exfalso
        rw [hK0, zero_pow hq.ne', zero_mul] at hszp_app
        omega
      · exact Nat.one_le_pow q K (Nat.pos_of_ne_zero hK0)
    have hK_pow : K ^ q ≤ (K ^ q) ^ 2 := by nlinarith
    have h2pow : 2 ^ (6 * p) ≤ (2 ^ (3 * p * q)) ^ 2 := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc
        6 * p = 3 * p * 1 * 2 := by ring
        _ ≤ 3 * p * q * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (3 * p) hq)
    have hcomb :
        (2 ^ (3 * p)) ^ 2 * K ^ q ≤ ((2 ^ (3 * p) * K) ^ q) ^ 2 := by
      calc
        (2 ^ (3 * p)) ^ 2 * K ^ q = 2 ^ (6 * p) * K ^ q := by ring
        _ ≤ (2 ^ (3 * p * q)) ^ 2 * (K ^ q) ^ 2 := Nat.mul_le_mul h2pow hK_pow
        _ = ((2 ^ (3 * p) * K) ^ q) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2; ring
    have hright :
        K ^ q * N ^ (6 * p) ≤
          ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
      rw [hN_pow]
      calc
        K ^ q * ((2 ^ (3 * p)) ^ 2 * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2)
            = ((2 ^ (3 * p)) ^ 2 * K ^ q) * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by
          ring
        _ ≤ ((2 ^ (3 * p) * K) ^ q) ^ 2 * (GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 :=
          Nat.mul_le_mul_right _ hcomb
        _ = ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := by ring
    calc
      (c ^ q) ^ 2 = (c ^ 2) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 2]
      _ ≤ Δ ^ q := hc2q_le_Δq
      _ < K ^ q * N ^ (6 * p) := hszp_app
      _ ≤ ((2 ^ (3 * p) * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (3 * p)) ^ 2 := hright
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hbound2

/-- **Odwrotna równoważność Freya–Szpiro (`abc ⟹ Szpiro`):**
efektywna hipoteza `abc(p/q)` implikuje zmodyfikowaną hipotezę Szpiro na całej rodzinie
krzywych eliptycznych Freya–Hellegouarcha `y² = x(x−a)(x+b)`. -/
theorem slabe_abc_daje_szpiro_freya {p q K : ℕ} (_hq : 0 < q)
    (habc_hyp : GrafPokrycWynikan.HipotezaAbcWykladnik p q K) :
    HipotezaSzpiroZmodyfikowana p q (16 * K ^ 6) := by
  intro a b c ha hb habc hcop
  have hc_pos : 0 < c := by omega
  have hac : a ≤ c := by omega
  have hbc : b ≤ c := by omega
  have habc_le_c3 : a * b * c ≤ c ^ 3 := by
    calc
      a * b * c ≤ c * c * c := Nat.mul_le_mul_right c (Nat.mul_le_mul hac hbc)
      _ = c ^ 3 := by ring
  have hΔ_le : wyroznikFreya a b c ≤ 16 * c ^ 6 := by
    unfold wyroznikFreya
    have hsq : (a * b * c) ^ 2 ≤ (c ^ 3) ^ 2 := Nat.pow_le_pow_left habc_le_c3 2
    calc
      16 * (a * b * c) ^ 2 ≤ 16 * (c ^ 3) ^ 2 := Nat.mul_le_mul_left 16 hsq
      _ = 16 * c ^ 6 := by ring
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hsub : (a * b * c).primeFactors ⊆ (16 * (a * b * c) ^ 2).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    rcases hr with ⟨hr_p, hr_d, _⟩
    exact ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hr_d (by norm_num)) 16, by positivity⟩
  have hrad_le_G : GrafPokrycWynikan.radykal (a * b * c) ≤ przewodnikFreya a b c := by
    unfold przewodnikFreya GrafPokrycWynikan.radykal
    have hdvd : (∏ r ∈ (a * b * c).primeFactors, r) ∣ ∏ r ∈ (16 * (a * b * c) ^ 2).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Nat.le_of_dvd (Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)) hdvd
  have hmain := habc_hyp a b c ha hb habc hcop
  have hmain6 : (c ^ q) ^ 6 < (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
    Nat.pow_lt_pow_left hmain (by norm_num)
  have h16_pos : 0 < 16 ^ q := pow_pos (by norm_num) q
  calc
    (wyroznikFreya a b c) ^ q ≤ (16 * c ^ 6) ^ q := Nat.pow_le_pow_left hΔ_le q
    _ = 16 ^ q * (c ^ q) ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 6 q]
    _ < 16 ^ q * (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
      Nat.mul_lt_mul_of_pos_left hmain6 h16_pos
    _ = (16 * K ^ 6) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by
      have hK_rew : (K ^ q) ^ 6 = (K ^ 6) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 6]
      have hp_rew : (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 =
          GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by rw [← pow_mul, mul_comm p 6]
      rw [mul_pow, hK_rew, hp_rew, mul_pow, ← mul_assoc, ← mul_pow]
    _ ≤ (16 * K ^ 6) ^ q * (przewodnikFreya a b c) ^ (6 * p) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le_G (6 * p))

/-- **Test negatywny (anty-tautologia Freya–Szpiro):**
dla naiwnej granicy z wykładnikiem `ε = 0` i stałą `K = 1` (`Δ ≤ rad(Δ)^6`), trójka Reyssata
(`2 + 3¹⁰·109 = 23⁵`) obala tezę, dowodząc, że założenia `HipotezaSzpiroZmodyfikowana`
są niesprzeczne i wpuszczają nietrywialne krzywe eliptyczne Freya. -/
theorem reyssat_obala_naiwne_szpiro_freya :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        wyroznikFreya a b c ≤ (przewodnikFreya a b c) ^ 6) := by
  intro h
  have hrey := h 2 (3 ^ 10 * 109) (23 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG_rey : przewodnikFreya 2 (3 ^ 10 * 109) (23 ^ 5) = 15042 := by
    have hfac_eq :
        (16 * (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 2).primeFactors =
          (2 * (3 ^ 10 * 109) * 23 ^ 5).primeFactors := by
      ext r
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr_p, hr_d, _⟩
        refine ⟨hr_p, ?_, by norm_num⟩
        rcases hr_p.dvd_mul.mp hr_d with h16 | hsq
        · have h16_eq : (16 : ℕ) = 2 ^ 4 := rfl
          rw [h16_eq] at h16
          have hr2 := hr_p.dvd_of_dvd_pow h16
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 _) _
        · exact hr_p.dvd_of_dvd_pow hsq
      · rintro ⟨hr_p, hr_d, _⟩
        exact ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hr_d (by norm_num)) 16, by positivity⟩
    have hrad_rey :
        GrafPokrycWynikan.radykal (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 :=
      GrafPokrycWynikan.filtr_trojka_reyssata.2.2.2.1
    unfold przewodnikFreya GrafPokrycWynikan.radykal at hrad_rey ⊢
    rw [hfac_eq, hrad_rey]
  rw [hG_rey] at hrey
  dsimp [wyroznikFreya] at hrey
  norm_num at hrey

/-- Niezmiennik `c₄(E_{a,b}) = 16(a² + ab + b²)` krzywej eliptycznej Freya–Hellegouarcha
`y² = x(x − a)(x + b)` dla względnie pierwszej trójki `a + b = c`.
Pełna (zmodyfikowana) hipoteza Szpiro ogranicza `max(Δ, c₄³)` przez `K · rad(Δ)^(6 + ε)`. -/
def c4Freya (a b : ℕ) : ℕ :=
  16 * (a ^ 2 + a * b + b ^ 2)

/-- Pełny predykat zmodyfikowanej hipotezy Szpiro na rodzinie krzywych Freya (`max(Δ, c₄³)`),
dający dokładną równoważność z efektywną hipotezą `abc` dla wykładnika `p/q` (`1 + ε`). -/
def HipotezaSzpiroPelnaFreya (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (max (wyroznikFreya a b c) ((c4Freya a b) ^ 3)) ^ q <
      K ^ q * (przewodnikFreya a b c) ^ (6 * p)

private theorem c_sq_le_two_quad {a b c : ℕ} (habc : a + b = c) :
    c ^ 2 ≤ 2 * (a ^ 2 + a * b + b ^ 2) := by
  calc
    c ^ 2 = (a + b) ^ 2 := by rw [habc]
    _ ≤ (a + b) ^ 2 + (a ^ 2 + b ^ 2) := Nat.le_add_right _ _
    _ = 2 * (a ^ 2 + a * b + b ^ 2) := by ring

/-- **Dokładny most Freya–Szpiro → `abc(1 + ε)` (bez utraty wykładnika):**
pełna zmodyfikowana hipoteza Szpiro na `max(Δ, c₄³)` implikuje efektywną hipotezę `abc`
z dokładnie tym samym wykładnikiem wymiernym `p/q` (w szczególności `1 + ε` dla dowolnego `ε > 0`),
ponieważ `c² ≤ 2(a² + ab + b²) ⟹ c⁶ ≤ 8(a² + ab + b²)³ ≤ c₄³`. -/
theorem krzywa_freya_pelne_szpiro_daje_abc {p q K : ℕ} (hq : 0 < q)
    (hszp : HipotezaSzpiroPelnaFreya p q K) :
    GrafPokrycWynikan.HipotezaAbcWykladnik p q (2 ^ p * K) := by
  intro a b c ha hb habc hcop
  let Δ : ℕ := wyroznikFreya a b c
  let G : ℕ := przewodnikFreya a b c
  let N : ℕ := 2 * GrafPokrycWynikan.radykal (a * b * c)
  have hc_pos : 0 < c := by omega
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hsub : Δ.primeFactors ⊆ insert 2 (a * b * c).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    rcases hr with ⟨hr_p, hr_d, _⟩
    dsimp [Δ, wyroznikFreya] at hr_d
    rcases hr_p.dvd_mul.mp hr_d with h16 | hpow2
    · have h16_eq : (16 : ℕ) = 2 ^ 4 := rfl
      rw [h16_eq] at h16
      have hr2 : r ∣ 2 := hr_p.dvd_of_dvd_pow h16
      rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with h1 | rfl
      · exact False.elim (hr_p.ne_one h1)
      · exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr_p, hr_p.dvd_of_dvd_pow hpow2, habc_pos.ne'⟩)
  have hG_le_N : G ≤ N := by
    have hdvd : GrafPokrycWynikan.radykal Δ ∣ ∏ r ∈ insert 2 (a * b * c).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hprod_le : (∏ r ∈ insert 2 (a * b * c).primeFactors, r) ≤ N := by
      by_cases h2 : 2 ∈ (a * b * c).primeFactors
      · rw [Finset.insert_eq_of_mem h2]
        change GrafPokrycWynikan.radykal (a * b * c) ≤ 2 * GrafPokrycWynikan.radykal (a * b * c)
        omega
      · rw [Finset.prod_insert h2]
        exact le_rfl
    have hpos_prod : 0 < ∏ r ∈ insert 2 (a * b * c).primeFactors, r :=
      Finset.prod_pos (fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Nat.prime_two.pos
        · exact (Nat.prime_of_mem_primeFactors hr').pos)
    exact le_trans (Nat.le_of_dvd hpos_prod hdvd) hprod_le
  have hc2_le_quad := c_sq_le_two_quad habc
  have hc6_le_c4 : c ^ 6 ≤ (c4Freya a b) ^ 3 := by
    have h2 : c ^ 6 = (c ^ 2) ^ 3 := by ring
    have h8 : (2 * (a ^ 2 + a * b + b ^ 2)) ^ 3 ≤ (16 * (a ^ 2 + a * b + b ^ 2)) ^ 3 := by
      refine Nat.pow_le_pow_left ?_ 3
      omega
    rw [h2]
    exact le_trans (Nat.pow_le_pow_left hc2_le_quad 3) h8
  have hc6_le_max : c ^ 6 ≤ max Δ ((c4Freya a b) ^ 3) :=
    le_trans hc6_le_c4 (le_max_right _ _)
  have hszp_raw := hszp a b c ha hb habc hcop
  have hszp_app : (max Δ ((c4Freya a b) ^ 3)) ^ q < K ^ q * N ^ (6 * p) :=
    lt_of_lt_of_le hszp_raw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG_le_N (6 * p)))
  have hK_pos : 0 < K := by
    by_contra hK0
    have hKzero : K = 0 := by omega
    rw [hKzero, zero_pow hq.ne', zero_mul] at hszp_app
    exact Nat.not_lt_zero _ hszp_app
  have hbound6 : (c ^ q) ^ 6 < ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by
    have hc6q : (c ^ 6) ^ q ≤ (max Δ ((c4Freya a b) ^ 3)) ^ q := Nat.pow_le_pow_left hc6_le_max q
    have hN_pow : N ^ (6 * p) = (2 ^ (6 * p)) * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by
      dsimp [N]
      rw [mul_pow, ← pow_mul, mul_comm p 6]
    have hK_pow : K ^ q ≤ (K ^ q) ^ 6 := by
      have h1 : 1 ≤ K ^ q := Nat.one_le_pow q K hK_pos
      calc
        K ^ q = K ^ q * 1 := (mul_one _).symm
        _ ≤ K ^ q * (K ^ q) ^ 5 := Nat.mul_le_mul_left _ (Nat.one_le_pow 5 _ h1)
        _ = (K ^ q) ^ 6 := by ring
    have h2pow : 2 ^ (6 * p) ≤ (2 ^ (p * q)) ^ 6 := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc
        6 * p = p * 1 * 6 := by ring
        _ ≤ p * q * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left p hq)
    have hcomb : 2 ^ (6 * p) * K ^ q ≤ ((2 ^ p * K) ^ q) ^ 6 := by
      calc
        2 ^ (6 * p) * K ^ q ≤ (2 ^ (p * q)) ^ 6 * (K ^ q) ^ 6 := Nat.mul_le_mul h2pow hK_pow
        _ = ((2 ^ p * K) ^ q) ^ 6 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p q]
          ring
    have hright :
        K ^ q * N ^ (6 * p) ≤
          ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by
      rw [hN_pow]
      calc
        K ^ q * (2 ^ (6 * p) * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6)
            = (2 ^ (6 * p) * K ^ q) * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by ring
        _ ≤ ((2 ^ p * K) ^ q) ^ 6 * (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
          Nat.mul_le_mul_right _ hcomb
        _ = ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := by ring
    calc
      (c ^ q) ^ 6 = (c ^ 6) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 6]
      _ ≤ (max Δ ((c4Freya a b) ^ 3)) ^ q := hc6q
      _ < K ^ q * N ^ (6 * p) := hszp_app
      _ ≤ ((2 ^ p * K) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 := hright
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 6 ≠ 0)).mp hbound6

/-- **Dokładny most odwrotny `abc(1 + ε) → PelnaSzpiro`:**
efektywna hipoteza `abc(p/q)` implikuje pełną zmodyfikowaną hipotezę Szpiro na `max(Δ, c₄³)`
z dokładnie tym samym wykładnikiem `p/q`, ponieważ `a² + ab + b² ≤ (a + b)² = c²`. -/
theorem abc_daje_pelne_szpiro_freya {p q K : ℕ} (_hq : 0 < q)
    (habc_hyp : GrafPokrycWynikan.HipotezaAbcWykladnik p q K) :
    HipotezaSzpiroPelnaFreya p q (4096 * K ^ 6) := by
  intro a b c ha hb habc hcop
  have hc_pos : 0 < c := by omega
  have hac : a ≤ c := by omega
  have hbc : b ≤ c := by omega
  have habc_le_c3 : a * b * c ≤ c ^ 3 := by
    calc
      a * b * c ≤ c * c * c := Nat.mul_le_mul_right c (Nat.mul_le_mul hac hbc)
      _ = c ^ 3 := by ring
  have hΔ_le : wyroznikFreya a b c ≤ 4096 * c ^ 6 := by
    unfold wyroznikFreya
    have hsq : (a * b * c) ^ 2 ≤ (c ^ 3) ^ 2 := Nat.pow_le_pow_left habc_le_c3 2
    calc
      16 * (a * b * c) ^ 2 ≤ 16 * (c ^ 3) ^ 2 := Nat.mul_le_mul_left 16 hsq
      _ = 16 * c ^ 6 := by ring
      _ ≤ 4096 * c ^ 6 := by omega
  have hc4_le : (c4Freya a b) ^ 3 ≤ 4096 * c ^ 6 := by
    have hquad_le : a ^ 2 + a * b + b ^ 2 ≤ c ^ 2 := by
      calc
        a ^ 2 + a * b + b ^ 2 ≤ a ^ 2 + a * b + b ^ 2 + a * b := Nat.le_add_right _ _
        _ = (a + b) ^ 2 := by ring
        _ = c ^ 2 := by rw [habc]
    have hstep : c4Freya a b ≤ 16 * c ^ 2 := by
      unfold c4Freya
      exact Nat.mul_le_mul_left 16 hquad_le
    calc
      (c4Freya a b) ^ 3 ≤ (16 * c ^ 2) ^ 3 := Nat.pow_le_pow_left hstep 3
      _ = 4096 * c ^ 6 := by ring
  have hmax_le : max (wyroznikFreya a b c) ((c4Freya a b) ^ 3) ≤ 4096 * c ^ 6 :=
    max_le hΔ_le hc4_le
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc_pos
  have hsub : (a * b * c).primeFactors ⊆ (16 * (a * b * c) ^ 2).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    rcases hr with ⟨hr_p, hr_d, _⟩
    exact ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hr_d (by norm_num)) 16,
      mul_ne_zero (by norm_num) (pow_ne_zero 2 habc_pos.ne')⟩
  have hrad_le_G : GrafPokrycWynikan.radykal (a * b * c) ≤ przewodnikFreya a b c := by
    unfold przewodnikFreya GrafPokrycWynikan.radykal
    have hdvd : (∏ r ∈ (a * b * c).primeFactors, r) ∣ ∏ r ∈ (16 * (a * b * c) ^ 2).primeFactors, r :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Nat.le_of_dvd (Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)) hdvd
  have hmain := habc_hyp a b c ha hb habc hcop
  have hmain6 : (c ^ q) ^ 6 < (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
    Nat.pow_lt_pow_left hmain (by norm_num)
  have h4096_pos : 0 < 4096 ^ q := pow_pos (by norm_num) q
  calc
    (max (wyroznikFreya a b c) ((c4Freya a b) ^ 3)) ^ q ≤ (4096 * c ^ 6) ^ q :=
      Nat.pow_le_pow_left hmax_le q
    _ = 4096 ^ q * (c ^ q) ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 6 q]
    _ < 4096 ^ q * (K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 :=
      Nat.mul_lt_mul_of_pos_left hmain6 h4096_pos
    _ = (4096 * K ^ 6) ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by
      have hK_rew : (K ^ q) ^ 6 = (K ^ 6) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm q 6]
      have hp_rew : (GrafPokrycWynikan.radykal (a * b * c) ^ p) ^ 6 =
          GrafPokrycWynikan.radykal (a * b * c) ^ (6 * p) := by rw [← pow_mul, mul_comm p 6]
      rw [mul_pow, hK_rew, hp_rew, mul_pow, ← mul_assoc, ← mul_pow]
    _ ≤ (4096 * K ^ 6) ^ q * (przewodnikFreya a b c) ^ (6 * p) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le_G (6 * p))

/-- **Test negatywny pełnego Szpiro:** trójka Reyssata obala również wariant jednostkowy `ε = 0, K = 1`
dla `max(Δ, c₄³)`. -/
theorem reyssat_obala_naiwne_pelne_szpiro_freya :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        max (wyroznikFreya a b c) ((c4Freya a b) ^ 3) ≤ (przewodnikFreya a b c) ^ 6) := by
  intro h
  exact reyssat_obala_naiwne_szpiro_freya fun a b c ha hb habc hcop =>
    le_trans (le_max_left _ _) (h a b c ha hb habc hcop)

private lemma istnieje_pierwsza_trzy_mod_cztery :
    ∀ N : ℕ, N % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    intro hn3
    by_cases hn_prime : n.Prime
    · exact ⟨n, hn_prime, hn3, dvd_rfl⟩
    · have hn_ge3 : 3 ≤ n := by omega
      let p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_ne2 : p ≠ 2 := by
        rintro h2
        have h2d : 2 ∣ n := h2 ▸ hp_dvd
        omega
      have hp_mod2 : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with h2 | hodd
        · exact False.elim (hp_ne2 h2)
        · exact hodd
      by_cases hp3 : p % 4 = 3
      · exact ⟨p, hp_prime, hp3, hp_dvd⟩
      · have hp1 : p % 4 = 1 := by omega
        let m := n / p
        have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
        have hmul : p * m = n := Nat.mul_div_cancel' hp_dvd
        have hmul_mod : (p * m) % 4 = (p % 4 * (m % 4)) % 4 := Nat.mul_mod p m 4
        rw [hmul, hn3, hp1, one_mul] at hmul_mod
        have hm3 : m % 4 = 3 := by omega
        obtain ⟨q, hq_p, hq3, hq_dvd_m⟩ := ih m hm_lt hm3
        exact ⟨q, hq_p, hq3, hq_dvd_m.trans (Nat.div_dvd_of_dvd hp_dvd)⟩

/-- **Bezwarunkowa nieskończona rodzina krzywych Mordella (`y² = x³ + 8(2t+1)³ − 1`):**
żadna krzywa tej nieskończonej rodziny (w tym klasyczne `y² = x³ + 7` dla `t = 0`) nie ma
ani jednego punktu całkowitego `(x, y) ∈ ℤ × ℤ`. -/
theorem mordell_brak_punktow_rodzina (t x y : ℤ) :
    y ^ 2 ≠ x ^ 3 + (8 * (2 * t + 1) ^ 3 - 1) := by
  intro hy
  let c : ℤ := 2 * t + 1
  have hy4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases this with h | h | h | h
    · left; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
    · right; have : y = 4 * (y / 4) + 1 := by omega
      rw [this]; ring_nf; omega
    · left; have : y = 4 * (y / 4) + 2 := by omega
      rw [this]; ring_nf; omega
    · right; have : y = 4 * (y / 4) + 3 := by omega
      rw [this]; ring_nf; omega
  have hc2 : c ^ 2 % 4 = 1 := by
    dsimp [c]
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]; omega
  have h8c3 : (8 * c ^ 3 - 1) % 4 = 3 := by omega
  have hx4 : x % 4 = 1 := by
    have hx_cases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx_cases with h | h | h | h
    · exfalso; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
      have hx3 : (4 * k) ^ 3 = 4 * (16 * k ^ 3) := by ring
      rw [hx3] at hy; omega
    · exact h
    · exfalso; have h2 : x = 4 * (x / 4) + 2 := by omega
      rw [h2] at hy
      have : (4 * (x / 4) + 2) ^ 3 = 4 * (16 * (x / 4) ^ 3 + 24 * (x / 4) ^ 2 + 12 * (x / 4) + 2) := by ring
      rw [this] at hy; omega
    · exfalso; have h3 : x = 4 * (x / 4) + 3 := by omega
      rw [h3] at hy
      have : (4 * (x / 4) + 3) ^ 3 = 4 * (16 * (x / 4) ^ 3 + 36 * (x / 4) ^ 2 + 27 * (x / 4) + 6) + 3 := by ring
      rw [this] at hy; omega
  let A : ℤ := (x - c) ^ 2 + 3 * c ^ 2
  have hfac : y ^ 2 + 1 = (x + 2 * c) * A := by
    dsimp [A]
    linarith [show x ^ 3 + 8 * c ^ 3 = (x + 2 * c) * ((x - c) ^ 2 + 3 * c ^ 2) by ring]
  have hc_ne0 : c ≠ 0 := by dsimp [c]; omega
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne0
  have hA_pos : 0 < A := by dsimp [A]; linarith [sq_nonneg (x - c)]
  have hxc_even : ∃ k : ℤ, x - c = 2 * k := ⟨2 * (x / 4) - t, by dsimp [c]; omega⟩
  have hA_mod4 : A % 4 = 3 := by
    rcases hxc_even with ⟨k, hk⟩
    have hA_eq : A = 4 * k ^ 2 + 3 * c ^ 2 := by dsimp [A]; rw [hk]; ring
    rw [hA_eq]; omega
  have hAnat_mod4 : A.natAbs % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp_mod4, hp_dvd_nat⟩ := istnieje_pierwsza_trzy_mod_cztery A.natAbs hAnat_mod4
  have hp_dvd_A : (p : ℤ) ∣ A := by
    have hnat_eq : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA_pos.le
    rw [← hnat_eq]
    exact_mod_cast hp_dvd_nat
  have hp_dvd_y2p1 : (p : ℤ) ∣ y ^ 2 + 1 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hp_dvd_A (x + 2 * c)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hz_eq : ((y : ZMod p) ^ 2) = -1 := by
    have hz : ((y ^ 2 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_y2p1
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by rw [← sq]; exact hz_eq.symm⟩
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  exact hne3 hp_mod4

end LekcjaModulo.SkolemDomino
