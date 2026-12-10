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
# Branch II — Silverman (abc ⟹ ∞ Non-Wieferich), Weil–Li S¹ Criterion & Witness Density ½

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.SkolemDomino`).
Proves `Goal_13` Silverman bridge, `Goal_05` Weil–Li unit circle criterion, and `Goal_06` witness density ½.
-/

set_option autoImplicit false

namespace LekcjaModulo.SkolemDomino

open scoped BigOperators
open Complex Finset

/-! ## 2. Twierdzenie Silvermana (1988): `abc ⟹` nieskończenie wiele liczb nie-Wiefericha -/

private lemma pow_one_add_sq (m r : ℕ) :
    ∃ q : ℕ, (1 + m) ^ r = 1 + r * m + q * m ^ 2 := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨k + q + q * m, ?_⟩
    rw [pow_succ, hq]
    ring

/-- Jeśli liczba pierwsza `p` dzieli `2^n - 1` dokładnie w pierwszej potędze (`p ∣ 2^n - 1`,
`p² ∤ 2^n - 1`), to `p` jest liczbą pierwszą nie-Wiefericha (`2^(p-1) ≢ 1 (mod p²)`). -/
theorem czynnik_jednokrotny_nie_wieferich {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp_dvd : p ∣ 2 ^ n - 1) (hp2_ndvd : ¬ p ^ 2 ∣ 2 ^ n - 1) :
    ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 2 ^ n - (2 ^ n - 1) := Nat.dvd_sub heven hp_dvd
    rw [Nat.sub_sub_self hpow_pos] at h1
    omega
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp_ne2.symm
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hz : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    rw [ZMod.natCast_eq_zero_iff] at hz
    rcases (Nat.dvd_prime Nat.prime_two).mp hz with h1 | h2p
    · exact hp.ne_one h1
    · exact hp_ne2 h2p
  have hpow_n_eq : (2 : ZMod p) ^ n = 1 := by
    have hz : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    have hpow_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [Nat.cast_sub hpow_ge1, Nat.cast_pow] at hz
    simpa [sub_eq_zero] using hz
  have hpow_pm1_eq : (2 : ZMod p) ^ (p - 1) = 1 := by
    have hcard : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
    have hp_sub : p - 1 + 1 = p := by omega
    have hmul_eq : (2 : ZMod p) ^ (p - 1) * (2 : ZMod p) = 1 * (2 : ZMod p) := by
      calc
        (2 : ZMod p) ^ (p - 1) * 2 = (2 : ZMod p) ^ (p - 1 + 1) := (pow_succ _ _).symm
        _ = (2 : ZMod p) ^ p := by rw [hp_sub]
        _ = 2 := hcard
        _ = 1 * 2 := (one_mul _).symm
    exact mul_right_cancel₀ h2_ne0 hmul_eq
  let d : ℕ := orderOf (2 : ZMod p)
  have hfin : IsOfFinOrder (2 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow_n_eq⟩
  have hd_pos : 0 < d := orderOf_pos_iff.mpr hfin
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hpow_n_eq
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow_pm1_eq
  have hpow_d_eq : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have hp_dvd_d : p ∣ 2 ^ d - 1 := by
    have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge1, Nat.cast_pow]
    simpa [sub_eq_zero] using hpow_d_eq
  rcases hp_dvd_d with ⟨k, hk⟩
  have h2d_eq : 2 ^ d = 1 + k * p := by
    have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hk' : 2 ^ d - 1 = k * p := by rw [hk, mul_comm]
    omega
  rcases hd_dvd_n with ⟨r₁, hr1⟩
  have hk_ndvd : ¬ p ∣ k := by
    intro hpk
    rcases pow_one_add_sq (k * p) r₁ with ⟨q₁, hq1⟩
    have h2n_eq : 2 ^ n = (1 + k * p) ^ r₁ := by
      rw [← h2d_eq, ← pow_mul, hr1]
    have hpow_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hsub : 2 ^ n - 1 = r₁ * k * p + q₁ * k ^ 2 * p ^ 2 := by
      rw [h2n_eq, hq1]
      ring_nf
      omega
    rcases hpk with ⟨k', rfl⟩
    apply hp2_ndvd
    rw [hsub]
    refine ⟨r₁ * k' + q₁ * (p * k') ^ 2, ?_⟩
    ring
  rcases hd_dvd_pm1 with ⟨r₂, hr2⟩
  have hr2_pos : 0 < r₂ := by
    by_contra hr0
    have hr_zero : r₂ = 0 := by omega
    rw [hr_zero, mul_zero] at hr2
    omega
  have hr2_lt_p : r₂ < p := by
    have hr2_le : r₂ ≤ p - 1 := by
      calc
        r₂ = 1 * r₂ := (one_mul _).symm
        _ ≤ d * r₂ := Nat.mul_le_mul_right r₂ hd_pos
        _ = p - 1 := hr2.symm
    omega
  have hr2_ndvd : ¬ p ∣ r₂ := Nat.not_dvd_of_pos_of_lt hr2_pos hr2_lt_p
  intro hp2_wief
  rcases pow_one_add_sq (k * p) r₂ with ⟨q₂, hq2⟩
  have h2pm1_eq : 2 ^ (p - 1) = (1 + k * p) ^ r₂ := by
    rw [← h2d_eq, ← pow_mul, hr2]
  have h2pm1_ge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by norm_num)
  have hsub2 : 2 ^ (p - 1) - 1 = r₂ * k * p + q₂ * k ^ 2 * p ^ 2 := by
    rw [h2pm1_eq, hq2]
    ring_nf
    omega
  have hp2_term : p ^ 2 ∣ r₂ * k * p := by
    have hmul_eq : r₂ * k * p = (2 ^ (p - 1) - 1) - q₂ * k ^ 2 * p ^ 2 := by omega
    rw [hmul_eq]
    exact Nat.dvd_sub hp2_wief ⟨q₂ * k ^ 2, by ring⟩
  have hp_dvd_rk : p ∣ r₂ * k := by
    rcases hp2_term with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : p * (r₂ * k) = p * (p * m) := by
      calc
        p * (r₂ * k) = r₂ * k * p := by ring
        _ = p ^ 2 * m := hm
        _ = p * (p * m) := by ring
    exact Nat.mul_left_cancel hp.pos hm'
  rcases hp.dvd_mul.mp hp_dvd_rk with h1 | h2
  · exact hr2_ndvd h1
  · exact hk_ndvd h2

private lemma four_pow_gt (m : ℕ) : m < 2 ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      ring
    omega

/-- **Twierdzenie Silvermana (1988, `abc ⟹` nieskończenie wiele liczb pierwszych nie-Wiefericha):**
przy założeniu efektywnej hipotezy `abc(6/5)` istnieje nieskończenie wiele liczb pierwszych `p`, dla
których `2^(p-1) ≢ 1 (mod p²)`. -/
theorem krawedz_abc_nieskonczenie_wiele_nie_wiefericha {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 6 5 K) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  intro B
  by_contra hnone
  push Not at hnone
  let PB : ℕ := ∏ m ∈ Finset.Icc 1 B, m
  let n : ℕ := 64 * K ^ 5 * PB ^ 3 + 2
  have hn_ge2 : 2 ≤ n := by omega
  let M : ℕ := 2 ^ n - 1
  have h2n_ge4 : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn_ge2
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hM_ne0 : M ≠ 0 := hM_pos.ne'
  have hK_pos : 0 < K := by
    have htri := habc 1 1 2 (by norm_num) (by norm_num) rfl (by norm_num)
    by_contra hK0
    have hK_eq : K = 0 := by omega
    rw [hK_eq] at htri
    norm_num at htri
  let S₁ : Finset ℕ := M.primeFactors.filter (fun p => M.factorization p = 1)
  let S₂ : Finset ℕ := M.primeFactors \ S₁
  have hS1_sub : S₁ ⊆ M.primeFactors := Finset.filter_subset _ _
  have hS1_le_B : S₁ ⊆ Finset.Icc 1 B := by
    intro p hpS
    rw [Finset.mem_filter] at hpS
    rcases hpS with ⟨hpM, _⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hp2_ndvd : ¬ p ^ 2 ∣ M := by
      intro hp2
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_prime.ne_zero) hM_ne0).mpr hp2
      have h2le : (p ^ 2).factorization p ≤ M.factorization p := hle p
      rw [Nat.factorization_pow, hp_prime.factorization] at h2le
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at h2le
      omega
    have hnw := czynnik_jednokrotny_nie_wieferich (by omega) hp_prime hp_dvd hp2_ndvd
    have hp_le_B : p ≤ B := by
      by_contra hgt
      have hlt : B < p := Nat.lt_of_not_ge hgt
      exact hnw (hnone p hlt hp_prime)
    exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le_B⟩
  have hP1_le_PB : (∏ p ∈ S₁, p) ≤ PB := by
    refine Finset.prod_le_prod_of_subset_of_one_le hS1_le_B ?_
    intro m hm _
    exact (Finset.mem_Icc.mp hm).1
  have hM_fac : M = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM_ne0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hS1_eq1 : (∏ p ∈ S₁, p ^ M.factorization p) = ∏ p ∈ S₁, p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hfac : M.factorization p = 1 := (Finset.mem_filter.mp hp).2
    rw [hfac, pow_one]
  have hS2_ge2 : (∏ p ∈ S₂, p ^ 2) ≤ ∏ p ∈ S₂, p ^ M.factorization p := by
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hpM : p ∈ M.primeFactors := Finset.sdiff_subset hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hpM).pos
    have hp_nz : M.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hpM
    have hp_ne1 : M.factorization p ≠ 1 := by
      intro h1
      apply (Finset.mem_sdiff.mp hp).2
      exact Finset.mem_filter.mpr ⟨hpM, h1⟩
    exact Nat.pow_le_pow_right hp_pos (by omega)
  have hM_split : M = (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ^ M.factorization p := by
    have hsdiff := Finset.prod_sdiff hS1_sub (f := fun p => p ^ M.factorization p)
    calc
      M = ∏ p ∈ M.primeFactors, p ^ M.factorization p := hM_fac
      _ = (∏ p ∈ S₂, p ^ M.factorization p) * (∏ p ∈ S₁, p ^ M.factorization p) := hsdiff.symm
      _ = (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ^ M.factorization p := by rw [hS1_eq1, mul_comm]
  have hrad_split : GrafPokrycWynikan.radykal M = (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
    unfold GrafPokrycWynikan.radykal
    have hsdiff := Finset.prod_sdiff hS1_sub (f := fun p => p)
    rw [← hsdiff, mul_comm]
  have hrad_sq : GrafPokrycWynikan.radykal M ^ 2 ≤ (∏ p ∈ S₁, p) * M := by
    calc
      GrafPokrycWynikan.radykal M ^ 2
          = (∏ p ∈ S₁, p) ^ 2 * (∏ p ∈ S₂, p) ^ 2 := by rw [hrad_split]; ring
      _ = (∏ p ∈ S₁, p) * ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p ^ 2)) := by
        rw [Finset.prod_pow]; ring
      _ ≤ (∏ p ∈ S₁, p) * ((∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ^ M.factorization p) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS2_ge2)
      _ = (∏ p ∈ S₁, p) * M := by rw [← hM_split]
  have hrad_full :
      GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ≤ 2 * GrafPokrycWynikan.radykal M := by
    have hsub : (M * 1 * 2 ^ n).primeFactors ⊆ insert 2 M.primeFactors := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hq_p, hq_d, _⟩
      rcases hq_p.dvd_mul.mp hq_d with hM1 | h2pow
      · rw [mul_one] at hM1
        exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq_p, hM1, hM_ne0⟩)
      · have hq2 : q ∣ 2 := hq_p.dvd_of_dvd_pow h2pow
        rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with h1 | rfl
        · exact False.elim (hq_p.ne_one h1)
        · exact Finset.mem_insert_self 2 _
    have hdvd : GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ∣ ∏ p ∈ insert 2 M.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hle1 : GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ≤ ∏ p ∈ insert 2 M.primeFactors, p :=
      Nat.le_of_dvd (Finset.prod_pos (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hqM
        · norm_num
        · exact (Nat.prime_of_mem_primeFactors hqM).pos)) hdvd
    have h2_notin : 2 ∉ M.primeFactors := by
      intro h2M
      have h2d := Nat.dvd_of_mem_primeFactors h2M
      have hpow2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 2 ^ n - M := Nat.dvd_sub hpow2 h2d
      have hsub1 : 2 ^ n - M = 1 := by dsimp [M]; omega
      rw [hsub1] at h1
      omega
    rw [Finset.prod_insert h2_notin] at hle1
    exact hle1
  have habc_app := habc M 1 (2 ^ n) hM_pos (by norm_num) (by dsimp [M]; omega) (by simp)
  have h2n5 : (2 ^ n) ^ 5 < 64 * K ^ 5 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by
    have hrad_pow6 :
        GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ^ 6 ≤ 64 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by
      calc
        GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ^ 6
            ≤ (2 * GrafPokrycWynikan.radykal M) ^ 6 := Nat.pow_le_pow_left hrad_full 6
        _ = 64 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by ring
    calc
      (2 ^ n) ^ 5 < K ^ 5 * GrafPokrycWynikan.radykal (M * 1 * 2 ^ n) ^ 6 := habc_app
      _ ≤ K ^ 5 * (64 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3) := Nat.mul_le_mul_left _ hrad_pow6
      _ = 64 * K ^ 5 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := by ring
  have h2n_bound : 2 ^ (5 * n) < 64 * K ^ 5 * PB ^ 3 * 2 ^ (3 * n) := by
    have hM_lt : M < 2 ^ n := by dsimp [M]; omega
    have hrad_lt : GrafPokrycWynikan.radykal M ^ 2 ≤ PB * 2 ^ n := by
      calc
        GrafPokrycWynikan.radykal M ^ 2 ≤ (∏ p ∈ S₁, p) * M := hrad_sq
        _ ≤ PB * 2 ^ n := Nat.mul_le_mul hP1_le_PB hM_lt.le
    have hpow3 : (GrafPokrycWynikan.radykal M ^ 2) ^ 3 ≤ PB ^ 3 * 2 ^ (3 * n) := by
      calc
        (GrafPokrycWynikan.radykal M ^ 2) ^ 3 ≤ (PB * 2 ^ n) ^ 3 := Nat.pow_le_pow_left hrad_lt 3
        _ = PB ^ 3 * 2 ^ (3 * n) := by rw [mul_pow, ← pow_mul, mul_comm n 3]
    calc
      2 ^ (5 * n) = (2 ^ n) ^ 5 := by rw [← pow_mul, mul_comm]
      _ < 64 * K ^ 5 * (GrafPokrycWynikan.radykal M ^ 2) ^ 3 := h2n5
      _ ≤ 64 * K ^ 5 * (PB ^ 3 * 2 ^ (3 * n)) := Nat.mul_le_mul_left _ hpow3
      _ = 64 * K ^ 5 * PB ^ 3 * 2 ^ (3 * n) := by ring
  have hsplit5 : 2 ^ (5 * n) = 2 ^ (2 * n) * 2 ^ (3 * n) := by
    rw [← pow_add, show 2 * n + 3 * n = 5 * n by ring]
  rw [hsplit5] at h2n_bound
  have hcancel := Nat.lt_of_mul_lt_mul_right h2n_bound
  have hn_lt := four_pow_gt n
  omega

/-- Wariant teoriomnogościowy Twierdzenia Silvermana: pod `abc(6/5)` zbiór liczb pierwszych
nie-Wiefericha jest nieskończony (`Set.Infinite`). -/
theorem krawedz_abc_nieskonczony_zbior_nie_wiefericha {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 6 5 K) :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} :=
  Set.infinite_of_forall_exists_gt fun B => by
    obtain ⟨p, hB, hp, hnw⟩ := krawedz_abc_nieskonczenie_wiele_nie_wiefericha habc B
    exact ⟨p, ⟨hp, hnw⟩, hB⟩


/-! ## 4. Kryterium Weila–Li oraz Derandomizacja Świadków pod GRH -/

/-- **Kryterium okręgu jednostkowego Weila–Li:** dla każdego nietrywialnego miejsca `ρ ≠ 0, 1`:
`(1) Re(ρ) = ½ ↔ ‖1 − 1/ρ‖ = 1` (okrąg jednostkowy),
`(2) ½ < Re(ρ) ↔ ‖1 − 1/ρ‖ < 1` (wnętrze koła jednostkowego), oraz
`(3) ρ.re < ½ ↔ 1 < ‖1 − 1/ρ‖` (eksplozja poza prostą krytyczną).
Na prostej krytycznej oba symetryczne czynniki `(1 − 1/ρ)` i `(1 − 1/(1−ρ))` leżą na okręgu
jednostkowym i dają czysto nieujemną sumę części rzeczywistych `λ_n(ρ) ≥ 0`. -/
theorem kryterium_li_okrag_jednostkowy (ρ : ℂ) (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    ((ρ.re = 1 / 2 ↔ ‖1 - 1 / ρ‖ = 1) ∧
     (1 / 2 < ρ.re ↔ ‖1 - 1 / ρ‖ < 1) ∧
     (ρ.re < 1 / 2 ↔ 1 < ‖1 - 1 / ρ‖)) ∧
    (ρ.re = 1 / 2 →
      1 - 1 / (1 - ρ) = star (1 - 1 / ρ) ∧
      ∀ n : ℕ, 0 ≤ ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re) := by
  have h1mρ_ne0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hident : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp [h0]
  have hnorm_iff_sq : ∀ z : ℂ, (‖z‖ = 1 ↔ Complex.normSq z = 1) := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; rw [h, one_pow]
    · intro h; nlinarith [norm_nonneg z]
  have hlt1_iff_sq : ∀ z : ℂ, (‖z‖ < 1 ↔ Complex.normSq z < 1) := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have hgt1_iff_sq : ∀ z : ℂ, (1 < ‖z‖ ↔ 1 < Complex.normSq z) := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have hns_rho_pos : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr h0
  have hns_z : Complex.normSq ((ρ - 1) / ρ) = Complex.normSq (ρ - 1) / Complex.normSq ρ := by
    rw [map_div₀]
  have hdiff_ns : Complex.normSq (ρ - 1) - Complex.normSq ρ = 1 - 2 * ρ.re := by
    simp only [Complex.normSq_apply, sub_re, sub_im, one_re, one_im]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hident, hnorm_iff_sq, hns_z, div_eq_one_iff_eq hns_rho_pos.ne']
    constructor <;> intro h <;> linarith [hdiff_ns]
  · rw [hident, hlt1_iff_sq, hns_z, div_lt_one hns_rho_pos]
    constructor <;> intro h <;> linarith [hdiff_ns]
  · rw [hident, hgt1_iff_sq, hns_z, one_lt_div hns_rho_pos]
    constructor <;> intro h <;> linarith [hdiff_ns]
  · intro hre
    have hunit : ‖1 - 1 / ρ‖ = 1 := by
      rw [hident, hnorm_iff_sq, hns_z, div_eq_one_iff_eq hns_rho_pos.ne']
      linarith [hdiff_ns]
    have hstar : 1 - 1 / (1 - ρ) = star (1 - 1 / ρ) := by
      have hns1 : Complex.normSq (1 - 1 / ρ) = 1 := (hnorm_iff_sq _).mp hunit
      have hmul_c : (1 - 1 / ρ) * star (1 - 1 / ρ) = (1 : ℂ) := by
        calc
          (1 - 1 / ρ) * star (1 - 1 / ρ) = (Complex.normSq (1 - 1 / ρ) : ℂ) := by
            simpa [Complex.star_def] using Complex.mul_conj (1 - 1 / ρ)
          _ = 1 := by rw [hns1, Complex.ofReal_one]
      have h1m_eq : 1 - 1 / (1 - ρ) = -ρ / (1 - ρ) := by
        field_simp [h1mρ_ne0]; ring
      have hprod : (1 - 1 / ρ) * (1 - 1 / (1 - ρ)) = 1 := by
        rw [hident, h1m_eq]
        field_simp [h0, h1mρ_ne0]
        ring
      have hne0 : 1 - 1 / ρ ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hunit
        norm_num at hunit
      exact mul_left_cancel₀ hne0 (by rw [hprod, hmul_c])
    refine ⟨hstar, fun n => ?_⟩
    rw [hstar, ← star_pow]
    have hconj : ((1 - (1 - 1 / ρ) ^ n) + (1 - star ((1 - 1 / ρ) ^ n))).re =
        2 * (1 - ((1 - 1 / ρ) ^ n).re) := by
      simp only [add_re, sub_re, one_re, Complex.star_def, Complex.conj_re]
      ring
    rw [hconj]
    have hre_le_norm : ((1 - 1 / ρ) ^ n).re ≤ ‖(1 - 1 / ρ) ^ n‖ := Complex.re_le_norm _
    have hpow_norm : ‖(1 - 1 / ρ) ^ n‖ = 1 := by rw [norm_pow, hunit, one_pow]
    linarith

/-- **Bezwarunkowe twierdzenie o gęstości świadków w `(ZMod N)ˣ` (twierdzenie Lagrange'a):**
każda właściwa podgrupa `H ≠ ⊤` ma co najwyżej połowę wszystkich elementów (co najmniej `50%`
resztek względnie pierwszych z `N` to świadkowie). -/
theorem gestosc_swiadkow_podgrupy_polowa {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (hH : H ≠ ⊤) :
    2 * Nat.card H ≤ Nat.card (ZMod N)ˣ := by
  have hmul : Nat.card H * H.index = Nat.card (ZMod N)ˣ := Subgroup.card_mul_index H
  have hgt1 : 1 < H.index := Subgroup.one_lt_index_of_ne_top hH
  calc
    2 * Nat.card H = Nat.card H * 2 := by ring
    _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hgt1
    _ = Nat.card (ZMod N)ˣ := hmul

/-- Jawny predykat granicy świadków Ankeny–Miller–Bacha z `GRH` (`O(log² N)` jako `Prop`,
nie zakładany jako aksjomat). -/
def HipotezaSwiadkaAnkenyBacha (B : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ),
    H ≠ ⊤ → ∃ a : ℕ, a ≤ B N ∧ ∃ ha : Nat.Coprime a N, ZMod.unitOfCoprime a ha ∉ H

/-- **Krawędź `GRH ⟹ Deterministyczny Test Świadków`:** jeśli każda właściwa podgrupa
`H ⊂ (ZMod N)ˣ` pomija świadka `a ≤ B N`, to równość `H = ⊤` rozstrzyga się deterministycznie
w skończonej pętli `a ∈ Finset.range (B N + 1)`. -/
theorem krawedz_grh_deterministyczny_swiadek {B : ℕ → ℕ}
    (hbach : HipotezaSwiadkaAnkenyBacha B) {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    H = ⊤ ↔
      ∀ a ∈ Finset.range (B N + 1), ∀ ha : Nat.Coprime a N, ZMod.unitOfCoprime a ha ∈ H := by
  constructor
  · rintro rfl a _ ha
    trivial
  · intro hall
    by_contra hne
    obtain ⟨a, ha_le, ha_cop, hnotin⟩ := hbach N H hne
    exact hnotin (hall a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)) ha_cop)

end LekcjaModulo.SkolemDomino
