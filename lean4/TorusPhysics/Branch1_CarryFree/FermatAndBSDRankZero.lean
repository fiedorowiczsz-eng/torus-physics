/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan
import TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors
import TorusPhysics.Branch2_CarryCollision.ClayMillenniumCorridors

/-!
# Branch I — Unconditional Fermat (n = 3, 4 & Multiples) & BSD Rank-0 E₁/E₂ Classification

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.MilenijneMosty`).
Proves unconditional Fermat for `3 ∣ n ∨ 4 ∣ n` and rational point classification for `n = 1, 2` (`Goal_27`).
-/

set_option autoImplicit false

namespace LekcjaModulo.MilenijneMosty

open Complex Real Finset
open LekcjaModulo

/-! ## 8. Bezwarunkowe Domknięcia Pięciu Granic (Fermat `n=3,4`, BSD Rząd 0 `E₁/E₂`,
    Skolem Rzędu `d` z Dominującego Pierwiastka, Lagarias `p^k` & `n=12`, PNT / Dirichlet / Zera Dzeta) -/

/-- **Bezwarunkowe Wielkie Twierdzenie Fermata dla wykładników `n = 3, 4`,
równania `a⁴ + b⁴ ≠ c²` oraz nieskończonej rodziny wielokrotności `3 ∣ n ∨ 4 ∣ n`:**
złożenie formalnych dowodów Eulera (`FLT.Three`) i Fermata (`FLT.Four`) w 100% bez żadnych hipotez. -/
theorem fermat_bezwarunkowy_3_4_wielokrotnosci :
    (∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 3 + b ^ 3 ≠ c ^ 3) ∧
    (∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 4) ∧
    (∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 2) ∧
    (∀ (n : ℕ), 1 ≤ n → (3 ∣ n ∨ 4 ∣ n) →
      ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n) := by
  have hflt3 : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 3 + b ^ 3 ≠ c ^ 3 :=
    fun a b c ha hb hc => (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) a b c ha hb hc
  have hflt4 : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 4 :=
    fun a b c ha hb hc => (fermatLastTheoremFor_iff_int.mp fermatLastTheoremFour) a b c ha hb hc
  refine ⟨hflt3, hflt4, fun a b c ha hb => not_fermat_42 ha hb, ?_⟩
  intro n hn hdvd a b c ha hb hc
  rcases hdvd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k ≠ 0 := by omega
    intro heq
    have hpow : (a ^ k) ^ 3 + (b ^ k) ^ 3 = (c ^ k) ^ 3 := by
      calc
        (a ^ k) ^ 3 + (b ^ k) ^ 3 = a ^ (3 * k) + b ^ (3 * k) := by
          rw [← pow_mul, ← pow_mul, mul_comm k 3]
        _ = c ^ (3 * k) := heq
        _ = (c ^ k) ^ 3 := by rw [← pow_mul, mul_comm k 3]
    exact hflt3 (a ^ k) (b ^ k) (c ^ k)
      (pow_ne_zero k ha) (pow_ne_zero k hb) (pow_ne_zero k hc) hpow
  · have hk : k ≠ 0 := by omega
    intro heq
    have hpow : (a ^ k) ^ 4 + (b ^ k) ^ 4 = (c ^ k) ^ 4 := by
      calc
        (a ^ k) ^ 4 + (b ^ k) ^ 4 = a ^ (4 * k) + b ^ (4 * k) := by
          rw [← pow_mul, ← pow_mul, mul_comm k 4]
        _ = c ^ (4 * k) := heq
        _ = (c ^ k) ^ 4 := by rw [← pow_mul, mul_comm k 4]
    exact hflt4 (a ^ k) (b ^ k) (c ^ k)
      (pow_ne_zero k ha) (pow_ne_zero k hb) (pow_ne_zero k hc) hpow

private lemma int_dvd_pow_of_prime {p : ℕ} (hp : p.Prime) {x : ℤ} {k : ℕ}
    (h : (p : ℤ) ∣ x ^ k) : (p : ℤ) ∣ x := by
  have hnat : p ∣ x.natAbs ^ k := by
    have h1 : (p : ℤ).natAbs ∣ (x ^ k).natAbs := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using h1
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hnat)

private lemma not_fermat_sub_42 : ∀ (m : ℕ) (a b c : ℤ),
    a.natAbs = m → b ≠ 0 → c ≠ 0 → a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b c hma hb hc heq
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      rw [ha0] at heq
      have hb4 : 0 < b ^ 4 := pow_pos (sq_pos_of_ne_zero hb) 2 |> fun h => by
        calc (0 : ℤ) < (b ^ 2) ^ 2 := h
          _ = b ^ 4 := by ring
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      linarith
    let gNat : ℕ := Int.gcd a b
    have hg_pos_nat : 0 < gNat := Int.gcd_pos_of_ne_zero_left b ha_ne0
    let g : ℤ := (gNat : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr hg_pos_nat
    obtain ⟨a₁, ha₁⟩ : g ∣ a := Int.gcd_dvd_left a b
    obtain ⟨b₁, hb₁⟩ : g ∣ b := Int.gcd_dvd_right a b
    have hg4_dvd_c2 : g ^ 4 ∣ c ^ 2 := by
      rw [← heq, ha₁, hb₁, mul_pow, mul_pow, ← mul_sub]
      exact dvd_mul_right _ _
    have hg2_dvd_c : g ^ 2 ∣ c := by
      rw [show g ^ 4 = (g ^ 2) ^ 2 by ring] at hg4_dvd_c2
      exact (Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hg4_dvd_c2
    obtain ⟨c₁, hc₁⟩ := hg2_dvd_c
    have ha1_ne0 : a₁ ≠ 0 := by intro h; apply ha_ne0; rw [ha₁, h, mul_zero]
    have hb1_ne0 : b₁ ≠ 0 := by intro h; apply hb; rw [hb₁, h, mul_zero]
    have hc1_ne0 : c₁ ≠ 0 := by intro h; apply hc; rw [hc₁, h, mul_zero]
    have heq₁ : a₁ ^ 4 - b₁ ^ 4 = c₁ ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hg_pos.ne')
      calc
        g ^ 4 * (a₁ ^ 4 - b₁ ^ 4) = (g * a₁) ^ 4 - (g * b₁) ^ 4 := by ring
        _ = a ^ 4 - b ^ 4 := by rw [← ha₁, ← hb₁]
        _ = c ^ 2 := heq
        _ = (g ^ 2 * c₁) ^ 2 := by rw [hc₁]
        _ = g ^ 4 * c₁ ^ 2 := by ring
    have hcop₁ : Int.gcd a₁ b₁ = 1 := by
      by_contra hne
      let p : ℕ := (Int.gcd a₁ b₁).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp_a1 : (p : ℤ) ∣ a₁ :=
        (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left a₁ b₁)
      have hp_b1 : (p : ℤ) ∣ b₁ :=
        (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right a₁ b₁)
      have hpg_a : (gNat * p : ℕ) ∣ a.natAbs := by
        have hz : ((gNat * p : ℕ) : ℤ) ∣ a := by
          rw [ha₁, Nat.cast_mul]; exact mul_dvd_mul_left g hp_a1
        exact Int.natCast_dvd.mp hz
      have hpg_b : (gNat * p : ℕ) ∣ b.natAbs := by
        have hz : ((gNat * p : ℕ) : ℤ) ∣ b := by
          rw [hb₁, Nat.cast_mul]; exact mul_dvd_mul_left g hp_b1
        exact Int.natCast_dvd.mp hz
      have hpg_gcd : gNat * p ∣ Int.gcd a b := Nat.dvd_gcd hpg_a hpg_b
      have hpg_dvd_g : gNat * p ∣ gNat * 1 := by
        change gNat * p ∣ gNat at hpg_gcd
        simpa [mul_one] using hpg_gcd
      have hp_dvd1 : p ∣ 1 := (Nat.mul_dvd_mul_iff_left hg_pos_nat).mp hpg_dvd_g
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd1)
    let a₀ : ℤ := (a₁.natAbs : ℤ)
    let b₀ : ℤ := (b₁.natAbs : ℤ)
    let c₀ : ℤ := (c₁.natAbs : ℤ)
    have ha0_pos : 0 < a₀ := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha1_ne0)
    have hb0_pos : 0 < b₀ := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hb1_ne0)
    have hc0_pos : 0 < c₀ := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hc1_ne0)
    have hcop₀ : Int.gcd a₀ b₀ = 1 := by
      change Nat.gcd (a₁.natAbs : ℤ).natAbs (b₁.natAbs : ℤ).natAbs = 1
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      exact hcop₁
    have heq₀ : a₀ ^ 4 - b₀ ^ 4 = c₀ ^ 2 := by
      have ha_sq : a₀ ^ 2 = a₁ ^ 2 := by dsimp [a₀]; rw [Int.natAbs_sq]
      have hb_sq : b₀ ^ 2 = b₁ ^ 2 := by dsimp [b₀]; rw [Int.natAbs_sq]
      have hc_sq : c₀ ^ 2 = c₁ ^ 2 := by dsimp [c₀]; rw [Int.natAbs_sq]
      calc
        a₀ ^ 4 - b₀ ^ 4 = (a₀ ^ 2) ^ 2 - (b₀ ^ 2) ^ 2 := by ring
        _ = (a₁ ^ 2) ^ 2 - (b₁ ^ 2) ^ 2 := by rw [ha_sq, hb_sq]
        _ = a₁ ^ 4 - b₁ ^ 4 := by ring
        _ = c₁ ^ 2 := heq₁
        _ = c₀ ^ 2 := hc_sq.symm
    have ha1_le_m : a₁.natAbs ≤ m := by
      have ha_nat : a.natAbs = gNat * a₁.natAbs := by
        rw [ha₁, Int.natAbs_mul]; simp [g, gNat]
      rw [← hma, ha_nat]
      exact Nat.le_mul_of_pos_left a₁.natAbs hg_pos_nat
    have ha0_odd : a₀ % 2 = 1 := by
      by_contra hnot
      have ha_ev : a₀ % 2 = 0 := by omega
      have hb_odd : b₀ % 2 = 1 := by
        by_contra hbn
        have hb_ev : b₀ % 2 = 0 := by omega
        have h2d : 2 ∣ Int.gcd a₀ b₀ := Nat.dvd_gcd (by omega) (by omega)
        rw [hcop₀] at h2d
        omega
      obtain ⟨x, hx⟩ : ∃ x : ℤ, a₀ = 2 * x := ⟨a₀ / 2, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y : ℤ, b₀ = 2 * y + 1 := ⟨b₀ / 2, by omega⟩
      have hmod4 : (c₀ ^ 2) % 4 = 3 := by
        rw [← heq₀, hx, hy]
        have h1 : (2 * x) ^ 4 = 4 * (4 * x ^ 4) := by ring
        have h2 : (2 * y + 1) ^ 4 = 4 * (4 * y ^ 4 + 8 * y ^ 3 + 6 * y ^ 2 + 2 * y) + 1 := by ring
        rw [h1, h2]
        omega
      have hc_mod : c₀ % 2 = 0 ∨ c₀ % 2 = 1 := by omega
      rcases hc_mod with h | h
      · obtain ⟨z, hz⟩ : ∃ z : ℤ, c₀ = 2 * z := ⟨c₀ / 2, by omega⟩
        rw [hz, show (2 * z) ^ 2 = 4 * z ^ 2 by ring] at hmod4
        omega
      · obtain ⟨z, hz⟩ : ∃ z : ℤ, c₀ = 2 * z + 1 := ⟨c₀ / 2, by omega⟩
        rw [hz, show (2 * z + 1) ^ 2 = 4 * (z ^ 2 + z) + 1 by ring] at hmod4
        omega
    have hb_cases : b₀ % 2 = 0 ∨ b₀ % 2 = 1 := by omega
    rcases hb_cases with hb_ev | hb_odd
    · have hc_odd : c₀ % 2 = 1 := by
        obtain ⟨x, hx⟩ : ∃ x : ℤ, a₀ = 2 * x + 1 := ⟨a₀ / 2, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y : ℤ, b₀ = 2 * y := ⟨b₀ / 2, by omega⟩
        have hc2_odd : (c₀ ^ 2) % 2 = 1 := by
          rw [← heq₀, hx, hy]
          rw [show (2 * x + 1) ^ 4 - (2 * y) ^ 4 =
            2 * (8 * x ^ 4 + 16 * x ^ 3 + 12 * x ^ 2 + 4 * x - 8 * y ^ 4) + 1 by ring]
          omega
        by_contra hcn
        have hc_ev : c₀ % 2 = 0 := by omega
        obtain ⟨z, hz⟩ : ∃ z : ℤ, c₀ = 2 * z := ⟨c₀ / 2, by omega⟩
        rw [hz, show (2 * z) ^ 2 = 2 * (2 * z ^ 2) by ring] at hc2_odd
        omega
      have ha2_odd : (a₀ ^ 2) % 2 = 1 := by
        obtain ⟨x, hx⟩ : ∃ x : ℤ, a₀ = 2 * x + 1 := ⟨a₀ / 2, by omega⟩
        rw [hx, show (2 * x + 1) ^ 2 = 2 * (2 * x ^ 2 + 2 * x) + 1 by ring]; omega
      let u : ℤ := (a₀ ^ 2 + c₀) / 2
      let v : ℤ := (a₀ ^ 2 - c₀) / 2
      have hc0_lt_a2 : c₀ < a₀ ^ 2 := by
        have hb4_pos : 0 < b₀ ^ 4 := by
          have hb2_pos : 0 < b₀ ^ 2 := sq_pos_of_pos hb0_pos
          calc (0 : ℤ) < (b₀ ^ 2) ^ 2 := sq_pos_of_pos hb2_pos
            _ = b₀ ^ 4 := by ring
        have hlt4 : c₀ ^ 2 < (a₀ ^ 2) ^ 2 := by linarith [heq₀]
        by_contra hge
        have hle : a₀ ^ 2 ≤ c₀ := le_of_not_gt hge
        have hsq_le : (a₀ ^ 2) ^ 2 ≤ c₀ ^ 2 := pow_le_pow_left₀ (sq_nonneg a₀) hle 2
        linarith
      have hu_eq : 2 * u = a₀ ^ 2 + c₀ := by dsimp [u]; omega
      have hv_eq : 2 * v = a₀ ^ 2 - c₀ := by dsimp [v]; omega
      have hu_pos : 0 < u := by omega
      have hv_pos : 0 < v := by omega
      have huv_sum : u + v = a₀ ^ 2 := by linarith
      have huv_sub : u - v = c₀ := by linarith
      obtain ⟨y, hy⟩ : ∃ y : ℤ, b₀ = 2 * y := ⟨b₀ / 2, by omega⟩
      have huv_prod' : u * v = (2 * y ^ 2) ^ 2 := by
        apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
        calc
          4 * (u * v) = (2 * u) * (2 * v) := by ring
          _ = (a₀ ^ 2 + c₀) * (a₀ ^ 2 - c₀) := by rw [hu_eq, hv_eq]
          _ = a₀ ^ 4 - c₀ ^ 2 := by ring
          _ = b₀ ^ 4 := by linarith [heq₀]
          _ = (2 * y) ^ 4 := by rw [hy]
          _ = 4 * (2 * y ^ 2) ^ 2 := by ring
      have huv_cop : u.gcd v = 1 := by
        by_contra hne
        let p : ℕ := (u.gcd v).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_u : (p : ℤ) ∣ u :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left u v)
        have hp_v : (p : ℤ) ∣ v :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right u v)
        have hp_a2 : (p : ℤ) ∣ a₀ ^ 2 := by rw [← huv_sum]; exact dvd_add hp_u hp_v
        have hp_a : (p : ℤ) ∣ a₀ := int_dvd_pow_of_prime hp hp_a2
        have hp_ne2 : p ≠ 2 := by
          intro h2; rw [h2] at hp_a; omega
        have hp_uv : (p : ℤ) ∣ (2 * y ^ 2) ^ 2 := by rw [← huv_prod']; exact dvd_mul_of_dvd_left hp_u v
        have hp_2y2 : (p : ℤ) ∣ 2 * y ^ 2 := int_dvd_pow_of_prime hp hp_uv
        have hp_2y2' : p ∣ 2 * y.natAbs ^ 2 := by
          have : (p : ℤ) ∣ ((2 * y.natAbs ^ 2 : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_sq]
            exact hp_2y2
          exact Int.natCast_dvd_natCast.mp this
        have hp_y : p ∣ y.natAbs := by
          rcases hp.dvd_mul.mp hp_2y2' with h2 | hy2
          · exfalso; exact hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
          · exact hp.dvd_of_dvd_pow hy2
        have hp_b : p ∣ b₀.natAbs := by
          have hbz : (p : ℤ) ∣ b₀ := by
            rw [hy]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hp_y) 2
          exact Int.natCast_dvd.mp hbz
        have hp_g : p ∣ Int.gcd a₀ b₀ := Nat.dvd_gcd (Int.natCast_dvd.mp hp_a) hp_b
        rw [hcop₀] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      obtain ⟨r, hr_sq⟩ := Int.sq_of_gcd_eq_one huv_cop huv_prod'
      obtain ⟨s, hs_sq⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact huv_cop)
        (by rw [mul_comm]; exact huv_prod')
      have hr : u = r ^ 2 := by
        rcases hr_sq with h | h
        · exact h
        · have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
          linarith
      have hs : v = s ^ 2 := by
        rcases hs_sq with h | h
        · exact h
        · have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
          linarith
      let r₁ : ℤ := (r.natAbs : ℤ)
      let s₁ : ℤ := (s.natAbs : ℤ)
      have hr₁ : u = r₁ ^ 2 := by rw [hr]; dsimp [r₁]; rw [Int.natAbs_sq]
      have hs₁ : v = s₁ ^ 2 := by rw [hs]; dsimp [s₁]; rw [Int.natAbs_sq]
      have hr1_pos : 0 < r₁ := by
        by_contra hle
        have h0 : r₁ = 0 := le_antisymm (le_of_not_gt hle) (Int.natCast_nonneg _)
        rw [h0, zero_pow (by norm_num)] at hr₁; linarith
      have hs1_pos : 0 < s₁ := by
        by_contra hle
        have h0 : s₁ = 0 := le_antisymm (le_of_not_gt hle) (Int.natCast_nonneg _)
        rw [h0, zero_pow (by norm_num)] at hs₁; linarith
      have hrs_cop : r₁.gcd s₁ = 1 := by
        by_contra hne
        let p : ℕ := (r₁.gcd s₁).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_r : (p : ℤ) ∣ r₁ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left r₁ s₁)
        have hp_s : (p : ℤ) ∣ s₁ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right r₁ s₁)
        have hp_u : (p : ℤ) ∣ u := by rw [hr₁]; exact dvd_pow hp_r (by norm_num)
        have hp_v : (p : ℤ) ∣ v := by rw [hs₁]; exact dvd_pow hp_s (by norm_num)
        have hp_g : p ∣ u.gcd v := Nat.dvd_gcd (Int.natCast_dvd.mp hp_u) (Int.natCast_dvd.mp hp_v)
        rw [huv_cop] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      have hrs_prod : r₁ * s₁ = 2 * (y.natAbs : ℤ) ^ 2 := by
        have hsq : (r₁ * s₁) ^ 2 = (2 * (y.natAbs : ℤ) ^ 2) ^ 2 := by
          calc
            (r₁ * s₁) ^ 2 = r₁ ^ 2 * s₁ ^ 2 := by ring
            _ = u * v := by rw [← hr₁, ← hs₁]
            _ = (2 * y ^ 2) ^ 2 := huv_prod'
            _ = (2 * (y.natAbs : ℤ) ^ 2) ^ 2 := by rw [Int.natAbs_sq]
        have hdiff : (r₁ * s₁ - 2 * (y.natAbs : ℤ) ^ 2) * (r₁ * s₁ + 2 * (y.natAbs : ℤ) ^ 2) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hdiff with h | h
        · exact sub_eq_zero.mp h
        · have hy2_nn : 0 ≤ 2 * (y.natAbs : ℤ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
          have hpos : 0 < r₁ * s₁ := mul_pos hr1_pos hs1_pos
          linarith
      have hy0_ne : (y.natAbs : ℤ) ≠ 0 := by
        intro hy0; rw [hy0] at hrs_prod; simp at hrs_prod
        rcases hrs_prod with h | h <;> linarith
      have hrs_par : (∃ e o : ℤ, 0 < e ∧ 0 < o ∧ e.gcd o = 1 ∧ 2 ∣ e ∧
          e * o = 2 * (y.natAbs : ℤ) ^ 2 ∧ e ^ 2 + o ^ 2 = a₀ ^ 2) := by
        have h2dvd : (2 : ℤ) ∣ r₁ * s₁ := ⟨(y.natAbs : ℤ) ^ 2, hrs_prod⟩
        have h2nat : 2 ∣ r₁.natAbs * s₁.natAbs := by
          have h2_natAbs : (2 : ℤ).natAbs ∣ (r₁ * s₁).natAbs := Int.natAbs_dvd_natAbs.mpr h2dvd
          simpa [Int.natAbs_mul] using h2_natAbs
        rcases Nat.prime_two.dvd_mul.mp h2nat with hr2 | hs2
        · refine ⟨r₁, s₁, hr1_pos, hs1_pos, hrs_cop, ?_, hrs_prod, ?_⟩
          · exact (Int.natCast_dvd_natCast.mpr hr2).trans (by simp [r₁])
          · rw [← hr₁, ← hs₁]; exact huv_sum
        · refine ⟨s₁, r₁, hs1_pos, hr1_pos, by rw [Int.gcd_comm]; exact hrs_cop, ?_, ?_, ?_⟩
          · exact (Int.natCast_dvd_natCast.mpr hs2).trans (by simp [s₁])
          · rw [mul_comm]; exact hrs_prod
          · rw [← hr₁, ← hs₁]; linarith [huv_sum]
      rcases hrs_par with ⟨e, o, he_pos, ho_pos, heo_cop, ⟨e', he'⟩, heo_prod, heo_sum⟩
      have he'_pos : 0 < e' := by linarith
      have heo'_prod : e' * o = (y.natAbs : ℤ) ^ 2 := by rw [he'] at heo_prod; linarith
      have heo'_cop : e'.gcd o = 1 := by
        by_contra hne
        let p : ℕ := (e'.gcd o).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_e' : (p : ℤ) ∣ e' :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left e' o)
        have hp_o : (p : ℤ) ∣ o :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right e' o)
        have hp_e : (p : ℤ) ∣ e := by rw [he']; exact dvd_mul_of_dvd_right hp_e' 2
        have hp_g : p ∣ e.gcd o := Nat.dvd_gcd (Int.natCast_dvd.mp hp_e) (Int.natCast_dvd.mp hp_o)
        rw [heo_cop] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      obtain ⟨p₁, hp₁_sq⟩ := Int.sq_of_gcd_eq_one heo'_cop heo'_prod
      obtain ⟨q₁, hq₁_sq⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact heo'_cop)
        (by rw [mul_comm]; exact heo'_prod)
      have hp₁_eq : e' = p₁ ^ 2 := by
        rcases hp₁_sq with h | h
        · exact h
        · have : 0 ≤ p₁ ^ 2 := sq_nonneg p₁; linarith
      have hq₁_eq : o = q₁ ^ 2 := by
        rcases hq₁_sq with h | h
        · exact h
        · have : 0 ≤ q₁ ^ 2 := sq_nonneg q₁; linarith
      have hp1_ne0 : p₁ ≠ 0 := by intro h0; rw [h0] at hp₁_eq; norm_num at hp₁_eq; linarith
      have hq1_ne0 : q₁ ≠ 0 := by intro h0; rw [h0] at hq₁_eq; norm_num at hq₁_eq; linarith
      have h4_eq : 4 * p₁ ^ 4 + q₁ ^ 4 = a₀ ^ 2 := by
        calc
          4 * p₁ ^ 4 + q₁ ^ 4 = (2 * p₁ ^ 2) ^ 2 + (q₁ ^ 2) ^ 2 := by ring
          _ = e ^ 2 + o ^ 2 := by rw [he', hp₁_eq, hq₁_eq]
          _ = a₀ ^ 2 := heo_sum
      have hp1q1_cop : p₁.gcd q₁ = 1 := by
        by_contra hne
        let p : ℕ := (p₁.gcd q₁).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_p1 : (p : ℤ) ∣ p₁ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left p₁ q₁)
        have hp_q1 : (p : ℤ) ∣ q₁ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right p₁ q₁)
        have hp_e : (p : ℤ) ∣ e := by
          rw [he', hp₁_eq]; exact dvd_mul_of_dvd_right (dvd_pow hp_p1 (by norm_num)) 2
        have hp_o : (p : ℤ) ∣ o := by rw [hq₁_eq]; exact dvd_pow hp_q1 (by norm_num)
        have hp_g : p ∣ e.gcd o := Nat.dvd_gcd (Int.natCast_dvd.mp hp_e) (Int.natCast_dvd.mp hp_o)
        rw [heo_cop] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      have hq1_odd : q₁ ^ 2 % 2 = 1 := by
        have hne2 : ¬ (2 : ℤ) ∣ o := by
          intro h2o
          have h2g : 2 ∣ e.gcd o :=
            Nat.dvd_gcd (Int.natCast_dvd.mp ⟨e', he'⟩) (Int.natCast_dvd.mp h2o)
          rw [heo_cop] at h2g; omega
        rw [← hq₁_eq]; omega
      have hq12_lt_a0 : q₁ ^ 2 < a₀ := by
        have hp4_pos : 0 < 4 * p₁ ^ 4 := by
          have hp1_sq_pos : 0 < p₁ ^ 2 := sq_pos_of_ne_zero hp1_ne0
          have hp1_4_pos : 0 < (p₁ ^ 2) ^ 2 := sq_pos_of_pos hp1_sq_pos
          calc (0 : ℤ) < 4 * (p₁ ^ 2) ^ 2 := by linarith
            _ = 4 * p₁ ^ 4 := by ring
        have hlt2 : (q₁ ^ 2) ^ 2 < a₀ ^ 2 := by
          calc (q₁ ^ 2) ^ 2 = q₁ ^ 4 := by ring
            _ < 4 * p₁ ^ 4 + q₁ ^ 4 := by linarith
            _ = a₀ ^ 2 := h4_eq
        by_contra hge
        have hle : a₀ ≤ q₁ ^ 2 := le_of_not_gt hge
        have hsq_le : a₀ ^ 2 ≤ (q₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0_pos.le hle 2
        linarith
      let A : ℤ := (a₀ + q₁ ^ 2) / 2
      let B : ℤ := (a₀ - q₁ ^ 2) / 2
      have hA_eq : 2 * A = a₀ + q₁ ^ 2 := by dsimp [A]; omega
      have hB_eq : 2 * B = a₀ - q₁ ^ 2 := by dsimp [B]; omega
      have hq1_sq_pos : 0 < q₁ ^ 2 := sq_pos_of_ne_zero hq1_ne0
      have hA_pos : 0 < A := by omega
      have hB_pos : 0 < B := by omega
      have hAB_sub : A - B = q₁ ^ 2 := by linarith
      have hAB_prod : A * B = p₁ ^ 4 := by
        apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
        calc
          4 * (A * B) = (2 * A) * (2 * B) := by ring
          _ = (a₀ + q₁ ^ 2) * (a₀ - q₁ ^ 2) := by rw [hA_eq, hB_eq]
          _ = a₀ ^ 2 - q₁ ^ 4 := by ring
          _ = 4 * p₁ ^ 4 := by linarith [h4_eq]
      have hAB_cop : A.gcd B = 1 := by
        by_contra hne
        let p : ℕ := (A.gcd B).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_A : (p : ℤ) ∣ A :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left A B)
        have hp_B : (p : ℤ) ∣ B :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right A B)
        have hp_q2 : (p : ℤ) ∣ q₁ ^ 2 := by rw [← hAB_sub]; exact dvd_sub hp_A hp_B
        have hp_p4 : (p : ℤ) ∣ p₁ ^ 4 := by rw [← hAB_prod]; exact dvd_mul_of_dvd_left hp_A B
        have hp_q1 : (p : ℤ) ∣ q₁ := int_dvd_pow_of_prime hp hp_q2
        have hp_p1 : (p : ℤ) ∣ p₁ := int_dvd_pow_of_prime hp hp_p4
        have hp_g : p ∣ p₁.gcd q₁ := Nat.dvd_gcd (Int.natCast_dvd.mp hp_p1) (Int.natCast_dvd.mp hp_q1)
        rw [hp1q1_cop] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      have hmul4 : A * B = (p₁ ^ 2) ^ 2 := by rw [hAB_prod]; ring
      obtain ⟨r₂, hr₂_sq⟩ := Int.sq_of_gcd_eq_one hAB_cop hmul4
      obtain ⟨s₂, hs₂_sq⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hAB_cop)
        (by rw [mul_comm]; exact hmul4)
      have hr₂ : A = r₂ ^ 2 := by
        rcases hr₂_sq with h | h
        · exact h
        · have : 0 ≤ r₂ ^ 2 := sq_nonneg r₂; linarith
      have hs₂ : B = s₂ ^ 2 := by
        rcases hs₂_sq with h | h
        · exact h
        · have : 0 ≤ s₂ ^ 2 := sq_nonneg s₂; linarith
      let r₃ : ℤ := (r₂.natAbs : ℤ)
      let s₃ : ℤ := (s₂.natAbs : ℤ)
      have hr₃ : A = r₃ ^ 2 := by rw [hr₂]; dsimp [r₃]; rw [Int.natAbs_sq]
      have hs₃ : B = s₃ ^ 2 := by rw [hs₂]; dsimp [s₃]; rw [Int.natAbs_sq]
      have hr3_pos : 0 < r₃ := by
        by_contra hle
        have h0 : r₃ = 0 := le_antisymm (le_of_not_gt hle) (Int.natCast_nonneg _)
        rw [h0, zero_pow (by norm_num)] at hr₃; linarith
      have hs3_pos : 0 < s₃ := by
        by_contra hle
        have h0 : s₃ = 0 := le_antisymm (le_of_not_gt hle) (Int.natCast_nonneg _)
        rw [h0, zero_pow (by norm_num)] at hs₃; linarith
      have hrs3_cop : r₃.gcd s₃ = 1 := by
        by_contra hne
        let p : ℕ := (r₃.gcd s₃).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_r : (p : ℤ) ∣ r₃ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left r₃ s₃)
        have hp_s : (p : ℤ) ∣ s₃ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right r₃ s₃)
        have hp_A : (p : ℤ) ∣ A := by rw [hr₃]; exact dvd_pow hp_r (by norm_num)
        have hp_B : (p : ℤ) ∣ B := by rw [hs₃]; exact dvd_pow hp_s (by norm_num)
        have hp_g : p ∣ A.gcd B := Nat.dvd_gcd (Int.natCast_dvd.mp hp_A) (Int.natCast_dvd.mp hp_B)
        rw [hAB_cop] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      have hrs3_prod : r₃ * s₃ = (p₁.natAbs : ℤ) ^ 2 := by
        have hsq : (r₃ * s₃) ^ 2 = ((p₁.natAbs : ℤ) ^ 2) ^ 2 := by
          calc
            (r₃ * s₃) ^ 2 = r₃ ^ 2 * s₃ ^ 2 := by ring
            _ = A * B := by rw [← hr₃, ← hs₃]
            _ = p₁ ^ 4 := hAB_prod
            _ = (p₁ ^ 2) ^ 2 := by ring
            _ = ((p₁.natAbs : ℤ) ^ 2) ^ 2 := by rw [Int.natAbs_sq]
        have hdiff : (r₃ * s₃ - (p₁.natAbs : ℤ) ^ 2) * (r₃ * s₃ + (p₁.natAbs : ℤ) ^ 2) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hdiff with h | h
        · exact sub_eq_zero.mp h
        · have hp2_nn : 0 ≤ (p₁.natAbs : ℤ) ^ 2 := sq_nonneg _
          have hpos : 0 < r₃ * s₃ := mul_pos hr3_pos hs3_pos
          linarith
      obtain ⟨x, hx_sq⟩ := Int.sq_of_gcd_eq_one hrs3_cop hrs3_prod
      obtain ⟨w, hw_sq⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hrs3_cop)
        (by rw [mul_comm]; exact hrs3_prod)
      have hx : r₃ = x ^ 2 := by
        rcases hx_sq with h | h
        · exact h
        · have : 0 ≤ x ^ 2 := sq_nonneg x; linarith
      have hw : s₃ = w ^ 2 := by
        rcases hw_sq with h | h
        · exact h
        · have : 0 ≤ w ^ 2 := sq_nonneg w; linarith
      have hw_ne : w ≠ 0 := by intro hw0; rw [hw0] at hw; norm_num at hw; linarith
      have hx4 : A = x ^ 4 := by rw [hr₃, hx]; ring
      have hw4 : B = w ^ 4 := by rw [hs₃, hw]; ring
      have hx_sub : x ^ 4 - w ^ 4 = q₁ ^ 2 := by rw [← hx4, ← hw4]; exact hAB_sub
      have hx_nat_lt : x.natAbs < m := by
        have hx4_lt : (x.natAbs : ℤ) ^ 4 < (a₀.natAbs : ℤ) := by
          have hx4_nat : (x.natAbs : ℤ) ^ 4 = x ^ 4 := by
            have : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
            calc (x.natAbs : ℤ) ^ 4 = ((x.natAbs : ℤ) ^ 2) ^ 2 := by ring
              _ = (x ^ 2) ^ 2 := by rw [this]
              _ = x ^ 4 := by ring
          have ha0_nat : (a₀.natAbs : ℤ) = a₀ := Int.natAbs_of_nonneg ha0_pos.le
          rw [hx4_nat, ha0_nat, ← hx4]
          linarith [hA_eq, hq12_lt_a0]
        have hx_le4 : x.natAbs ≤ x.natAbs ^ 4 := Nat.le_self_pow (by norm_num) x.natAbs
        have hx_nat_lt_a0 : x.natAbs < a₀.natAbs := by
          have : x.natAbs ^ 4 < a₀.natAbs := by exact_mod_cast hx4_lt
          omega
        have ha0_eq : a₀.natAbs = a₁.natAbs := Int.natAbs_natCast a₁.natAbs
        omega
      exact ih x.natAbs hx_nat_lt x w q₁ rfl hw_ne hq1_ne0 hx_sub
    · have hc_ev : c₀ % 2 = 0 := by
        obtain ⟨x, hx⟩ : ∃ x : ℤ, a₀ = 2 * x + 1 := ⟨a₀ / 2, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y : ℤ, b₀ = 2 * y + 1 := ⟨b₀ / 2, by omega⟩
        have hc2_ev : (c₀ ^ 2) % 2 = 0 := by
          rw [← heq₀, hx, hy]
          rw [show (2 * x + 1) ^ 4 - (2 * y + 1) ^ 4 =
            2 * (8 * x ^ 4 + 16 * x ^ 3 + 12 * x ^ 2 + 4 * x -
              (8 * y ^ 4 + 16 * y ^ 3 + 12 * y ^ 2 + 4 * y)) by ring]
          omega
        by_contra hcn
        have hc_odd : c₀ % 2 = 1 := by omega
        obtain ⟨z, hz⟩ : ∃ z : ℤ, c₀ = 2 * z + 1 := ⟨c₀ / 2, by omega⟩
        rw [hz, show (2 * z + 1) ^ 2 = 2 * (2 * z ^ 2 + 2 * z) + 1 by ring] at hc2_ev
        omega
      have ha2_odd : (a₀ ^ 2) % 2 = 1 := by
        obtain ⟨x, hx⟩ : ∃ x : ℤ, a₀ = 2 * x + 1 := ⟨a₀ / 2, by omega⟩
        rw [hx, show (2 * x + 1) ^ 2 = 2 * (2 * x ^ 2 + 2 * x) + 1 by ring]; omega
      have hb2_odd : (b₀ ^ 2) % 2 = 1 := by
        obtain ⟨y, hy⟩ : ∃ y : ℤ, b₀ = 2 * y + 1 := ⟨b₀ / 2, by omega⟩
        rw [hy, show (2 * y + 1) ^ 2 = 2 * (2 * y ^ 2 + 2 * y) + 1 by ring]; omega
      let u : ℤ := (a₀ ^ 2 + b₀ ^ 2) / 2
      let v : ℤ := (a₀ ^ 2 - b₀ ^ 2) / 2
      have hb2_pos : 0 < b₀ ^ 2 := sq_pos_of_pos hb0_pos
      have hb2_lt_a2 : b₀ ^ 2 < a₀ ^ 2 := by
        have hc2_pos : 0 < c₀ ^ 2 := sq_pos_of_pos hc0_pos
        have hlt4 : (b₀ ^ 2) ^ 2 < (a₀ ^ 2) ^ 2 := by linarith [heq₀]
        by_contra hge
        have hle : a₀ ^ 2 ≤ b₀ ^ 2 := le_of_not_gt hge
        have hsq_le : (a₀ ^ 2) ^ 2 ≤ (b₀ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg a₀) hle 2
        linarith
      have hu_eq : 2 * u = a₀ ^ 2 + b₀ ^ 2 := by dsimp [u]; omega
      have hv_eq : 2 * v = a₀ ^ 2 - b₀ ^ 2 := by dsimp [v]; omega
      have hu_pos : 0 < u := by omega
      have hv_pos : 0 < v := by omega
      have huv_sum : u + v = a₀ ^ 2 := by linarith
      have huv_sub : u - v = b₀ ^ 2 := by linarith
      obtain ⟨z, hz⟩ : ∃ z : ℤ, c₀ = 2 * z := ⟨c₀ / 2, by omega⟩
      have huv_prod : u * v = z ^ 2 := by
        apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
        calc
          4 * (u * v) = (2 * u) * (2 * v) := by ring
          _ = (a₀ ^ 2 + b₀ ^ 2) * (a₀ ^ 2 - b₀ ^ 2) := by rw [hu_eq, hv_eq]
          _ = a₀ ^ 4 - b₀ ^ 4 := by ring
          _ = c₀ ^ 2 := heq₀
          _ = (2 * z) ^ 2 := by rw [hz]
          _ = 4 * z ^ 2 := by ring
      have huv_cop : u.gcd v = 1 := by
        by_contra hne
        let p : ℕ := (u.gcd v).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_u : (p : ℤ) ∣ u :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left u v)
        have hp_v : (p : ℤ) ∣ v :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right u v)
        have hp_a2 : (p : ℤ) ∣ a₀ ^ 2 := by rw [← huv_sum]; exact dvd_add hp_u hp_v
        have hp_b2 : (p : ℤ) ∣ b₀ ^ 2 := by rw [← huv_sub]; exact dvd_sub hp_u hp_v
        have hp_a : (p : ℤ) ∣ a₀ := int_dvd_pow_of_prime hp hp_a2
        have hp_b : (p : ℤ) ∣ b₀ := int_dvd_pow_of_prime hp hp_b2
        have hp_g : p ∣ Int.gcd a₀ b₀ :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hp_a) (Int.natCast_dvd.mp hp_b)
        rw [hcop₀] at hp_g
        exact hp.ne_one (Nat.dvd_one.mp hp_g)
      obtain ⟨p, hp_sq⟩ := Int.sq_of_gcd_eq_one huv_cop huv_prod
      obtain ⟨q, hq_sq⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact huv_cop)
        (by rw [mul_comm]; exact huv_prod)
      have hp_eq : u = p ^ 2 := by
        rcases hp_sq with h | h
        · exact h
        · have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
          linarith
      have hq_eq : v = q ^ 2 := by
        rcases hq_sq with h | h
        · exact h
        · have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
          linarith
      have hq_ne0 : q ≠ 0 := by
        intro hq0; rw [hq0] at hq_eq; simp at hq_eq; linarith
      have hab_ne0 : a₀ * b₀ ≠ 0 := mul_ne_zero ha0_pos.ne' hb0_pos.ne'
      have hsub_next : p ^ 4 - q ^ 4 = (a₀ * b₀) ^ 2 := by
        calc
          p ^ 4 - q ^ 4 = (p ^ 2 + q ^ 2) * (p ^ 2 - q ^ 2) := by ring
          _ = (u + v) * (u - v) := by rw [← hp_eq, ← hq_eq]
          _ = a₀ ^ 2 * b₀ ^ 2 := by rw [huv_sum, huv_sub]
          _ = (a₀ * b₀) ^ 2 := by ring
      have hp2_lt_a02 : p ^ 2 < a₀ ^ 2 := by
        have h2p : 2 * p ^ 2 = a₀ ^ 2 + b₀ ^ 2 := by rw [← hp_eq]; exact hu_eq
        linarith
      have hp_nat_lt : p.natAbs < m := by
        have hz : (p.natAbs : ℤ) ^ 2 < (a₀.natAbs : ℤ) ^ 2 := by
          rw [Int.natAbs_sq, Int.natAbs_sq]; exact hp2_lt_a02
        have hnat_sq : p.natAbs ^ 2 < a₀.natAbs ^ 2 := by exact_mod_cast hz
        have hnat_lt : p.natAbs < a₀.natAbs := by
          by_contra hle
          have hle' : a₀.natAbs ≤ p.natAbs := le_of_not_gt hle
          have hsq_le : a₀.natAbs ^ 2 ≤ p.natAbs ^ 2 := Nat.pow_le_pow_left hle' 2
          omega
        have ha0_eq : a₀.natAbs = a₁.natAbs := Int.natAbs_natCast a₁.natAbs
        omega
      exact ih p.natAbs hp_nat_lt p q (a₀ * b₀) rfl hq_ne0 hab_ne0 hsub_next

/-- **Bezwarunkowe zamknięcie BSD rzędu 0 dla `E₁ : y² = x³ − x` i `E₂ : y² = x³ − 4x`
oraz nieprzystawalności `n = 1, 2`:**
metodą nieskończonego schodzenia Fermata (`a⁴ − b⁴ ≠ c²`) dowodzimy bezwarunkowo, że
krzywe eliptyczne `E₁(ℚ)` i `E₂(ℚ)` mają dokładnie 3 punkty skręcenia `y = 0` i **zero**
punktów wymiernych o `y ≠ 0` (rząd Mordella–Weila `0`), co wyklucza istnienie
trójkątów przystających o polu `1` lub `2`. -/
theorem bsd_fermat_n1_n2_nieprzystajace_i_rzad_zero :
    (∀ a b c : ℤ, b ≠ 0 → c ≠ 0 → a ^ 4 - b ^ 4 ≠ c ^ 2) ∧
    (∀ x y : ℚ, y ^ 2 = x ^ 3 - x ↔ ((x = 0 ∨ x = 1 ∨ x = -1) ∧ y = 0)) ∧
    (∀ x y : ℚ, y ^ 2 = x ^ 3 - 4 * x ↔ ((x = 0 ∨ x = 2 ∨ x = -2) ∧ y = 0)) ∧
    (¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * 1) ∧
    (¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * 2) := by
  have hsub : ∀ a b c : ℤ, b ≠ 0 → c ≠ 0 → a ^ 4 - b ^ 4 ≠ c ^ 2 :=
    fun a b c hb hc => not_fermat_sub_42 a.natAbs a b c rfl hb hc
  have hE1 : ∀ x y : ℚ, y ^ 2 = x ^ 3 - x ↔ ((x = 0 ∨ x = 1 ∨ x = -1) ∧ y = 0) := by
    intro x y
    constructor
    · intro hcurve
      have hy0 : y = 0 := by
        by_contra hy_ne
        let D : ℤ := (x.den : ℤ) * (y.den : ℤ)
        have hxden : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.den_pos
        have hyden : (0 : ℤ) < (y.den : ℤ) := by exact_mod_cast y.den_pos
        have hD_pos : 0 < D := mul_pos hxden hyden
        let X : ℤ := x.num * (y.den : ℤ)
        let Y : ℤ := y.num * (x.den : ℤ)
        have hXQ : (X : ℚ) = (D : ℚ) * x := by
          have hxr : ((x.num : ℚ) / (x.den : ℚ)) = x := Rat.num_div_den x
          have hdx_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
          dsimp [X, D]
          push_cast
          calc
            (x.num : ℚ) * (y.den : ℚ) = (x.den : ℚ) * (y.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
              field_simp [hdx_ne]
            _ = (x.den : ℚ) * (y.den : ℚ) * x := by rw [hxr]
        have hYQ : (Y : ℚ) = (D : ℚ) * y := by
          have hyr : ((y.num : ℚ) / (y.den : ℚ)) = y := Rat.num_div_den y
          have hdy_ne : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
          dsimp [Y, D]
          push_cast
          calc
            (y.num : ℚ) * (x.den : ℚ) = (x.den : ℚ) * (y.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ)) := by
              field_simp [hdy_ne]
            _ = (x.den : ℚ) * (y.den : ℚ) * y := by rw [hyr]
        have hidQ : (x ^ 2 + 1) ^ 4 - (2 * y) ^ 4 = (x ^ 4 - 6 * x ^ 2 + 1) ^ 2 := by
          linear_combination -16 * (y ^ 2 + (x ^ 3 - x)) * hcurve
        have hidZ_Q :
            (((X ^ 2 + D ^ 2) ^ 4 - (2 * D * Y) ^ 4 : ℤ) : ℚ) =
              (((X ^ 4 - 6 * X ^ 2 * D ^ 2 + D ^ 4) ^ 2 : ℤ) : ℚ) := by
          push_cast
          rw [hXQ, hYQ]
          calc
            ((D * x) ^ 2 + D ^ 2) ^ 4 - (2 * D * (D * y)) ^ 4
                = (D : ℚ) ^ 8 * ((x ^ 2 + 1) ^ 4 - (2 * y) ^ 4) := by ring
            _ = (D : ℚ) ^ 8 * (x ^ 4 - 6 * x ^ 2 + 1) ^ 2 := by rw [hidQ]
            _ = ((D * x) ^ 4 - 6 * (D * x) ^ 2 * D ^ 2 + D ^ 4) ^ 2 := by ring
        have hidZ : (X ^ 2 + D ^ 2) ^ 4 - (2 * D * Y) ^ 4 = (X ^ 4 - 6 * X ^ 2 * D ^ 2 + D ^ 4) ^ 2 := by
          exact_mod_cast hidZ_Q
        have hB_ne : 2 * D * Y ≠ 0 := by
          intro h0
          have h0Q : (2 * D * Y : ℚ) = 0 := by exact_mod_cast h0
          rw [hYQ] at h0Q
          have hDQ_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
          rcases mul_eq_zero.mp h0Q with h | h
          · exact absurd h (mul_ne_zero (by norm_num) hDQ_ne)
          · rcases mul_eq_zero.mp h with hD0 | hy0'
            · exact hDQ_ne hD0
            · exact hy_ne hy0'
        have hC_ne : X ^ 4 - 6 * X ^ 2 * D ^ 2 + D ^ 4 ≠ 0 := by
          intro h0
          have h0Q : (X ^ 4 - 6 * X ^ 2 * D ^ 2 + D ^ 4 : ℚ) = 0 := by exact_mod_cast h0
          rw [hXQ] at h0Q
          have hDQ_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
          have hxfac : x ^ 4 - 6 * x ^ 2 + 1 = 0 := by
            have hD4 : (D : ℚ) ^ 4 * (x ^ 4 - 6 * x ^ 2 + 1) = 0 := by linear_combination h0Q
            exact (mul_eq_zero.mp hD4).resolve_left (pow_ne_zero 4 hDQ_ne)
          let q2 : ℚ := (x ^ 2 - 3) / 2
          have hsq_R : ((q2 : ℚ) : ℝ) ^ 2 = 2 := by
            have hsqQ : q2 ^ 2 = 2 := by
              dsimp [q2]; linear_combination (1 / 4 : ℚ) * hxfac
            exact_mod_cast hsqQ
          have h2eq : Real.sqrt 2 = ((q2 : ℚ) : ℝ) ∨
              Real.sqrt 2 = ((-q2 : ℚ) : ℝ) := by
            have hdiff : (Real.sqrt 2 - ((q2 : ℚ) : ℝ)) *
                (Real.sqrt 2 + ((q2 : ℚ) : ℝ)) = 0 := by
              have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              linear_combination h2s - hsq_R
            rcases mul_eq_zero.mp hdiff with h | h
            · left; linarith
            · right; push_cast; linarith
          rcases h2eq with h | h
          · exact irrational_sqrt_two.ne_rat q2 h
          · exact irrational_sqrt_two.ne_rat (-q2) h
        exact hsub (X ^ 2 + D ^ 2) (2 * D * Y) (X ^ 4 - 6 * X ^ 2 * D ^ 2 + D ^ 4) hB_ne hC_ne hidZ
      rw [hy0] at hcurve
      have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -hcurve
      rcases mul_eq_zero.mp hfac with h01 | h1
      · rcases mul_eq_zero.mp h01 with rfl | hsub1
        · exact ⟨Or.inl rfl, hy0⟩
        · exact ⟨Or.inr (Or.inl (sub_eq_zero.mp hsub1)), hy0⟩
      · exact ⟨Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1)), hy0⟩
    · rintro ⟨rfl | rfl | rfl, rfl⟩ <;> norm_num
  have hE2 : ∀ x y : ℚ, y ^ 2 = x ^ 3 - 4 * x ↔ ((x = 0 ∨ x = 2 ∨ x = -2) ∧ y = 0) := by
    intro x y
    constructor
    · intro hcurve
      have hy0 : y = 0 := by
        by_contra hy_ne
        have hx_ne : x ≠ 0 := by
          intro hx0; rw [hx0] at hcurve; norm_num at hcurve; exact hy_ne hcurve
        let D : ℤ := (x.den : ℤ) * (y.den : ℤ)
        have hxden : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.den_pos
        have hyden : (0 : ℤ) < (y.den : ℤ) := by exact_mod_cast y.den_pos
        have hD_pos : 0 < D := mul_pos hxden hyden
        let X : ℤ := x.num * (y.den : ℤ)
        let Y : ℤ := y.num * (x.den : ℤ)
        have hXQ : (X : ℚ) = (D : ℚ) * x := by
          have hxr : ((x.num : ℚ) / (x.den : ℚ)) = x := Rat.num_div_den x
          have hdx_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
          dsimp [X, D]; push_cast
          calc (x.num : ℚ) * (y.den : ℚ) = (x.den : ℚ) * (y.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
                field_simp [hdx_ne]
            _ = (x.den : ℚ) * (y.den : ℚ) * x := by rw [hxr]
        have hYQ : (Y : ℚ) = (D : ℚ) * y := by
          have hyr : ((y.num : ℚ) / (y.den : ℚ)) = y := Rat.num_div_den y
          have hdy_ne : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
          dsimp [Y, D]; push_cast
          calc (y.num : ℚ) * (x.den : ℚ) = (x.den : ℚ) * (y.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ)) := by
                field_simp [hdy_ne]
            _ = (x.den : ℚ) * (y.den : ℚ) * y := by rw [hyr]
        have hidQ : y ^ 4 + (2 * x) ^ 4 = (x * (x ^ 2 + 4)) ^ 2 := by
          linear_combination (y ^ 2 + (x ^ 3 - 4 * x)) * hcurve
        have hidZ_Q :
            (((D * Y) ^ 4 + (2 * D * X) ^ 4 : ℤ) : ℚ) =
              (((D * X * (X ^ 2 + 4 * D ^ 2)) ^ 2 : ℤ) : ℚ) := by
          push_cast; rw [hXQ, hYQ]
          calc
            (D * (D * y)) ^ 4 + (2 * D * (D * x)) ^ 4
                = (D : ℚ) ^ 8 * (y ^ 4 + (2 * x) ^ 4) := by ring
            _ = (D : ℚ) ^ 8 * (x * (x ^ 2 + 4)) ^ 2 := by rw [hidQ]
            _ = (D * (D * x) * ((D * x) ^ 2 + 4 * D ^ 2)) ^ 2 := by ring
        have hidZ : (D * Y) ^ 4 + (2 * D * X) ^ 4 = (D * X * (X ^ 2 + 4 * D ^ 2)) ^ 2 := by
          exact_mod_cast hidZ_Q
        have hA_ne : D * Y ≠ 0 := by
          intro h0
          have h0Q : (D * Y : ℚ) = 0 := by exact_mod_cast h0
          rw [hYQ] at h0Q
          have hDQ_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
          rcases mul_eq_zero.mp h0Q with hD0 | hdy0
          · exact hDQ_ne hD0
          · exact hy_ne ((mul_eq_zero.mp hdy0).resolve_left hDQ_ne)
        have hB_ne : 2 * D * X ≠ 0 := by
          intro h0
          have h0Q : (2 * D * X : ℚ) = 0 := by exact_mod_cast h0
          rw [hXQ] at h0Q
          have hDQ_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
          rcases mul_eq_zero.mp h0Q with h | hdx0
          · exact absurd h (mul_ne_zero (by norm_num) hDQ_ne)
          · exact hx_ne ((mul_eq_zero.mp hdx0).resolve_left hDQ_ne)
        exact not_fermat_42 hA_ne hB_ne hidZ
      rw [hy0] at hcurve
      have hfac : x * (x - 2) * (x + 2) = 0 := by linear_combination -hcurve
      rcases mul_eq_zero.mp hfac with h02 | h2
      · rcases mul_eq_zero.mp h02 with rfl | hsub2
        · exact ⟨Or.inl rfl, hy0⟩
        · exact ⟨Or.inr (Or.inl (sub_eq_zero.mp hsub2)), hy0⟩
      · exact ⟨Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2)), hy0⟩
    · rintro ⟨rfl | rfl | rfl, rfl⟩ <;> norm_num
  refine ⟨hsub, hE1, hE2, ?_, ?_⟩
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    have hbij := (bsd_bijekcja_trojkatow_i_krzywej_przystajacej 1 (by norm_num)).1 a b c
      ⟨ha, hb, hc, hpyth, harea⟩
    rcases hbij with ⟨⟨_, hy_pos, hcurve⟩, _⟩
    have hcurve' : (trojkatNaPunktBSD 1 a b c).2 ^ 2 =
        (trojkatNaPunktBSD 1 a b c).1 ^ 3 - (trojkatNaPunktBSD 1 a b c).1 := by
      simpa using hcurve
    have hy0 := ((hE1 _ _).mp hcurve').2
    linarith
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    have hbij := (bsd_bijekcja_trojkatow_i_krzywej_przystajacej 2 (by norm_num)).1 a b c
      ⟨ha, hb, hc, hpyth, harea⟩
    rcases hbij with ⟨⟨_, hy_pos, hcurve⟩, _⟩
    have hcurve' : (trojkatNaPunktBSD 2 a b c).2 ^ 2 =
        (trojkatNaPunktBSD 2 a b c).1 ^ 3 - 4 * (trojkatNaPunktBSD 2 a b c).1 := by
      linarith [hcurve]
    have hy0 := ((hE2 _ _).mp hcurve').2
    linarith

end LekcjaModulo.MilenijneMosty
