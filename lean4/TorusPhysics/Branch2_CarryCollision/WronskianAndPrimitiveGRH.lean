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
import TorusPhysics.Branch2_CarryCollision.UnaryNoGoAndBezoutWedge
import TorusPhysics.Branch2_CarryCollision.DirichletStripAndWeilLi

/-!
# Branch II — Full Torus Collider: {log p} Independence, Integer Wronskian & GRH ↔ Weil–Li

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.LabAbcGRH`).
Proves `Goal_25` (multiplicative Mason–Stothers half, Reyssat wall, bidirectional primitive GRH, mirror refutation).
-/

set_option autoImplicit false

namespace LekcjaModulo.LabAbcGRH

open scoped BigOperators
open Complex Finset

/-! ## Zderzacz Torusa (Fala 1.8): Pełna ścieżka `abc` (Wronskian arytmetyczny) & `GRH` -/

/-- W dowolnym skończonym zbiorze liczb pierwszych `S` logarytmy `{Real.log p | p ∈ S}`
są liniowo niezależne nad `ℤ` (dowód z `padicValRat` dla nieskończonej wieży zegarów pierwszych). -/
theorem niezaleznosc_liniowa_log_pierwszych
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ℕ → ℤ)
    (hsum : ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) = 0) :
    ∀ p ∈ S, w p = 0 := by
  let q : ℚ := ∏ p ∈ S, (p : ℚ) ^ (w p)
  have hterm_pos : ∀ p ∈ S, (0 : ℝ) < (p : ℝ) ^ (w p) := fun p hp =>
    zpow_pos (Nat.cast_pos.mpr (hS p hp).pos) _
  have hqR_eq : (q : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (w p) := by
    dsimp [q]
    push_cast
    rfl
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by
    rw [hqR_eq]
    exact Finset.prod_pos hterm_pos
  have hlog_q : Real.log (q : ℝ) = 0 := by
    rw [hqR_eq, Real.log_prod (fun p hp => (hterm_pos p hp).ne')]
    calc
      ∑ p ∈ S, Real.log ((p : ℝ) ^ (w p))
        = ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            exact Real.log_zpow (p : ℝ) (w p)
      _ = 0 := hsum
  have hqR_one : (q : ℝ) = 1 := Real.eq_one_of_pos_of_log_eq_zero hqR_pos hlog_q
  have hq_one : q = 1 := by
    have : ((q : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [hqR_one]; simp
    exact_mod_cast this
  have hpadic_prod :
      ∀ (p₀ : ℕ) [Fact p₀.Prime] (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        padicValRat p₀ (∏ p ∈ T, (p : ℚ) ^ (w p)) =
          ∑ p ∈ T, w p * padicValRat p₀ (p : ℚ) := by
    intro p₀ _ T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [padicValRat.one]
    | @insert a T ha ih =>
      intro hT
      have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have ha_prime : a.Prime := hT a (Finset.mem_insert_self a T)
      have ha_ne : (a : ℚ) ^ (w a) ≠ 0 :=
        zpow_ne_zero _ (Nat.cast_ne_zero.mpr ha_prime.ne_zero)
      have hprod_ne : (∏ p ∈ T, (p : ℚ) ^ (w p)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hT' p hp).ne_zero)
      rw [Finset.prod_insert ha, padicValRat.mul ha_ne hprod_ne,
        padicValRat.zpow (a : ℚ), ih hT', Finset.sum_insert ha]
  intro p₀ hp₀
  have hp₀_prime : p₀.Prime := hS p₀ hp₀
  have : Fact p₀.Prime := ⟨hp₀_prime⟩
  have hzero_val : (0 : ℤ) = ∑ p ∈ S, w p * padicValRat p₀ (p : ℚ) := by
    calc
      (0 : ℤ) = padicValRat p₀ (1 : ℚ) := by simp
      _ = padicValRat p₀ q := by rw [hq_one]
      _ = ∑ p ∈ S, w p * padicValRat p₀ (p : ℚ) := hpadic_prod p₀ S hS
  have hsingle :
      ∑ p ∈ S, w p * padicValRat p₀ (p : ℚ) = w p₀ * padicValRat p₀ (p₀ : ℚ) := by
    refine Finset.sum_eq_single p₀ (fun p hp hpne => ?_) (fun hnot => False.elim (hnot hp₀))
    have : Fact p.Prime := ⟨hS p hp⟩
    have hval0 : padicValRat p₀ (p : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_primes hpne.symm, Nat.cast_zero]
    rw [hval0, mul_zero]
  rw [hsingle, padicValRat.self hp₀_prime.one_lt, mul_one] at hzero_val
  exact hzero_val.symm

/-- Radykał każdej liczby naturalnej jest ostro dodatni (nawet dla `0`, iloczyn pusty wynosi `1`). -/
theorem radykal_pos (n : ℕ) : 0 < GrafPokrycWynikan.radykal n := by
  unfold GrafPokrycWynikan.radykal
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Multiplikatywność radykału na względnie pierwszych liczbach naturalnych. -/
theorem radykal_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    GrafPokrycWynikan.radykal (a * b) =
      GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b := by
  unfold GrafPokrycWynikan.radykal
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

/-- Pochodna arytmetyczna dodatniej potęgi liczby pierwszej `(p^k)' = k · p^(k - 1)`. -/
theorem pochodnaArytm_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    GrafPokrycWynikan.pochodnaArytm (p ^ k) = k * p ^ (k - 1) := by
  unfold GrafPokrycWynikan.pochodnaArytm
  have hfac : (p ^ k).factorization = Finsupp.single p k := by
    rw [Nat.factorization_pow, hp.factorization]
    simp [Finsupp.smul_single]
  rw [hfac, Finsupp.sum_single_index (by simp)]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hpow, Nat.mul_div_cancel _ hp.pos]

/-- Własność podzielności pochodnej arytmetycznej: dla każdego `n : ℕ`, `n ∣ rad(n) · n'`. -/
theorem nat_dvd_radykal_mul_pochodnaArytm (n : ℕ) :
    n ∣ GrafPokrycWynikan.radykal n * GrafPokrycWynikan.pochodnaArytm n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [radykal_prime_pow hp hk, pochodnaArytm_prime_pow hp hk]
    have hpow : p * (k * p ^ (k - 1)) = p ^ k * k := by
      have hk1 : p * p ^ (k - 1) = p ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      calc
        p * (k * p ^ (k - 1)) = (p * p ^ (k - 1)) * k := by ring
        _ = p ^ k * k := by rw [hk1]
    rw [hpow]
    exact dvd_mul_right _ _
  | zero =>
    unfold GrafPokrycWynikan.pochodnaArytm
    simp
  | one =>
    exact one_dvd _
  | coprime a b ha1 hb1 hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [radykal_mul_coprime ha0 hb0 hcop, GrafPokrycWynikan.pochodnaArytm_mul ha0 hb0]
    have heq :
        (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b) *
            (GrafPokrycWynikan.pochodnaArytm a * b + a * GrafPokrycWynikan.pochodnaArytm b) =
          (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.pochodnaArytm a) *
              (GrafPokrycWynikan.radykal b * b) +
            (GrafPokrycWynikan.radykal a * a) *
              (GrafPokrycWynikan.radykal b * GrafPokrycWynikan.pochodnaArytm b) := by
      ring
    rw [heq]
    exact dvd_add
      (mul_dvd_mul iha (dvd_mul_left b _))
      (mul_dvd_mul (dvd_mul_left a _) ihb)

/-- Każda wielokrotność bezradykalna `n / rad(n)` dzieli pochodną arytmetyczną `n'`. -/
theorem quot_radykal_dvd_pochodnaArytm (n : ℕ) :
    n / GrafPokrycWynikan.radykal n ∣ GrafPokrycWynikan.pochodnaArytm n := by
  have hdvd := nat_dvd_radykal_mul_pochodnaArytm n
  have hmul : GrafPokrycWynikan.radykal n * (n / GrafPokrycWynikan.radykal n) = n :=
    Nat.mul_div_cancel' (GrafPokrycWynikan.radykal_dvd n)
  conv_lhs at hdvd => rw [← hmul]
  exact Nat.dvd_of_mul_dvd_mul_left (radykal_pos n) hdvd

private lemma div_radykal_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    (a * b) / GrafPokrycWynikan.radykal (a * b) =
      (a / GrafPokrycWynikan.radykal a) * (b / GrafPokrycWynikan.radykal b) := by
  have hra : 0 < GrafPokrycWynikan.radykal a := radykal_pos a
  have hrb : 0 < GrafPokrycWynikan.radykal b := radykal_pos b
  have hrab : 0 < GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b := mul_pos hra hrb
  have hmul_eq :
      a * b =
        ((a / GrafPokrycWynikan.radykal a) * (b / GrafPokrycWynikan.radykal b)) *
          (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b) := by
    have ha_eq : (a / GrafPokrycWynikan.radykal a) * GrafPokrycWynikan.radykal a = a :=
      Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd a)
    have hb_eq : (b / GrafPokrycWynikan.radykal b) * GrafPokrycWynikan.radykal b = b :=
      Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd b)
    calc
      a * b =
          ((a / GrafPokrycWynikan.radykal a) * GrafPokrycWynikan.radykal a) *
            ((b / GrafPokrycWynikan.radykal b) * GrafPokrycWynikan.radykal b) := by
            rw [ha_eq, hb_eq]
      _ = ((a / GrafPokrycWynikan.radykal a) * (b / GrafPokrycWynikan.radykal b)) *
            (GrafPokrycWynikan.radykal a * GrafPokrycWynikan.radykal b) := by ring
  rw [radykal_mul_coprime ha hb hcop, hmul_eq, Nat.mul_div_left _ hrab]

/-- **Bezwarunkowa multiplikatywna połowa Masona–Stothersa nad `ℤ`:**
dla każdej względnie pierwszej pary `a, b > 0` bezwarunkowo zachodzi podzielność
`((a * b) / rad(a * b)) ∣ (a · b' - a' · b)` w Wronskianie arytmetycznym. -/
theorem wronskian_arytmetyczny_podzielnosc_ab {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (((a * b) / GrafPokrycWynikan.radykal (a * b) : ℕ) : ℤ) ∣
      ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)) := by
  let ga : ℕ := a / GrafPokrycWynikan.radykal a
  let gb : ℕ := b / GrafPokrycWynikan.radykal b
  let W : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
    (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
  have hga_a : ga ∣ a := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd a)
  have hgb_b : gb ∣ b := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd b)
  have hga_da : ga ∣ GrafPokrycWynikan.pochodnaArytm a := quot_radykal_dvd_pochodnaArytm a
  have hgb_db : gb ∣ GrafPokrycWynikan.pochodnaArytm b := quot_radykal_dvd_pochodnaArytm b
  have hgaW : (ga : ℤ) ∣ W := by
    dsimp [W]
    exact dvd_sub
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hga_a) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hga_da) _)
  have hgbW : (gb : ℤ) ∣ W := by
    dsimp [W]
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgb_db) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgb_b) _)
  have hcop_g : IsCoprime (ga : ℤ) (gb : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hcop.coprime_dvd_left hga_a).coprime_dvd_right hgb_b)
  rw [div_radykal_mul_coprime ha.ne' hb.ne' hcop, Nat.cast_mul]
  exact hcop_g.mul_dvd hgaW hgbW

/-- **Warunkowe domknięcie `abc` przy zerowym defekcie addytywności `c' = a' + b'`:**
pokazuje dokładnie, że jedyną brakującą przeszkodą między wielomianowym `Mason–Stothers` a `abc`
jest defekt addytywności pochodnej arytmetycznej nad `ℕ` (wraz z trywialnym oszacowaniem `|W| < K·ab`). -/
theorem wronskian_arytmetyczny_domyka_abc_gdy_addytywna {a b c K : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hadd : GrafPokrycWynikan.pochodnaArytm c =
      GrafPokrycWynikan.pochodnaArytm a + GrafPokrycWynikan.pochodnaArytm b)
    (hW0 : (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
      (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ) ≠ 0)
    (hWbd : ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
      (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)).natAbs < K * a * b) :
    c < K * GrafPokrycWynikan.radykal (a * b * c) := by
  have hc_pos : 0 < c := by omega
  let W : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
    (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
  have hW_c :
      W = (c : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm c : ℤ) * (b : ℤ) := by
    have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
    have hdcZ :
        (GrafPokrycWynikan.pochodnaArytm c : ℤ) =
          (GrafPokrycWynikan.pochodnaArytm a : ℤ) + (GrafPokrycWynikan.pochodnaArytm b : ℤ) := by
      exact_mod_cast hadd
    dsimp [W]
    rw [hcZ, hdcZ]
    ring
  let gab : ℕ := (a * b) / GrafPokrycWynikan.radykal (a * b)
  let gc : ℕ := c / GrafPokrycWynikan.radykal c
  have hgab_W : (gab : ℤ) ∣ W := wronskian_arytmetyczny_podzielnosc_ab ha hb hcop
  have hgc_c : gc ∣ c := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd c)
  have hgc_dc : gc ∣ GrafPokrycWynikan.pochodnaArytm c := quot_radykal_dvd_pochodnaArytm c
  have hgc_W : (gc : ℤ) ∣ W := by
    rw [hW_c]
    exact dvd_sub
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgc_c) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgc_dc) _)
  have hcop_ac : Nat.Coprime a c := by
    rw [← habc, add_comm a b]
    exact Nat.coprime_add_self_right.mpr hcop
  have hcop_bc : Nat.Coprime b c := by
    rw [← habc]
    exact Nat.coprime_add_self_right.mpr hcop.symm
  have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
  have hgab_ab : gab ∣ a * b := Nat.div_dvd_of_dvd (GrafPokrycWynikan.radykal_dvd (a * b))
  have hcop_gg : IsCoprime (gab : ℤ) (gc : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hcop_abc.coprime_dvd_left hgab_ab).coprime_dvd_right hgc_c)
  have hdvd_full : ((gab * gc : ℕ) : ℤ) ∣ W := by
    rw [Nat.cast_mul]
    exact hcop_gg.mul_dvd hgab_W hgc_W
  have hdvd_nat : gab * gc ∣ W.natAbs := Int.natCast_dvd.mp hdvd_full
  have hle_W : gab * gc ≤ W.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hW0) hdvd_nat
  have hlt_K : gab * gc < K * a * b := lt_of_le_of_lt hle_W hWbd
  have hdiv_mul_eq : gab * gc = (a * b * c) / GrafPokrycWynikan.radykal (a * b * c) :=
    (div_radykal_mul_coprime (mul_ne_zero ha.ne' hb.ne') hc_pos.ne' hcop_abc).symm
  rw [hdiv_mul_eq] at hlt_K
  have hr_pos : 0 < GrafPokrycWynikan.radykal (a * b * c) :=
    radykal_pos (a * b * c)
  have hmul_lt :
      ((a * b * c) / GrafPokrycWynikan.radykal (a * b * c)) *
          GrafPokrycWynikan.radykal (a * b * c) <
        (K * a * b) * GrafPokrycWynikan.radykal (a * b * c) :=
    Nat.mul_lt_mul_of_pos_right hlt_K hr_pos
  have hdiv_cancel :
      ((a * b * c) / GrafPokrycWynikan.radykal (a * b * c)) *
          GrafPokrycWynikan.radykal (a * b * c) =
        a * b * c :=
    Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd (a * b * c))
  rw [hdiv_cancel] at hmul_lt
  have hreord : a * b * c < (a * b) * (K * GrafPokrycWynikan.radykal (a * b * c)) := by
    calc
      a * b * c < K * a * b * GrafPokrycWynikan.radykal (a * b * c) := hmul_lt
      _ = (a * b) * (K * GrafPokrycWynikan.radykal (a * b * c)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hreord

/-- **Ściana Wronskiana na trójce Reyssata (`2 + 3¹⁰·109 = 23⁵`):**
część bezwielokrotna `ab/rad(ab) = 3⁹` bezwarunkowo dzieli Wronskian `W`, ale defekt addytywności
`c' ≠ a' + b'` sprawia, że czynnik `c/rad(c) = 23⁴` nie dzieli już `W` (oraz `b' > b`). -/
theorem reyssat_wronskian_bariera_addytywna :
    let a : ℕ := 2
    let b : ℕ := 3 ^ 10 * 109
    let c : ℕ := 23 ^ 5
    let W : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
      (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
    GrafPokrycWynikan.pochodnaArytm a = 1 ∧
    GrafPokrycWynikan.pochodnaArytm b = 21513519 ∧
    GrafPokrycWynikan.pochodnaArytm c = 1399205 ∧
    GrafPokrycWynikan.pochodnaArytm c ≠
      GrafPokrycWynikan.pochodnaArytm a + GrafPokrycWynikan.pochodnaArytm b ∧
    b < GrafPokrycWynikan.pochodnaArytm b ∧
    ((3 ^ 9 : ℕ) : ℤ) ∣ W ∧
    ¬ (((23 ^ 4 : ℕ) : ℤ) ∣ W) := by
  have h2p : Nat.Prime 2 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h109p : Nat.Prime 109 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have hda : GrafPokrycWynikan.pochodnaArytm 2 = 1 :=
    GrafPokrycWynikan.pochodnaArytm_prime h2p
  have hd3p : GrafPokrycWynikan.pochodnaArytm (3 ^ 10) = 10 * 3 ^ 9 :=
    pochodnaArytm_prime_pow h3p (by norm_num)
  have hd109 : GrafPokrycWynikan.pochodnaArytm 109 = 1 :=
    GrafPokrycWynikan.pochodnaArytm_prime h109p
  have hdb : GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) = 21513519 := by
    rw [GrafPokrycWynikan.pochodnaArytm_mul (by norm_num) (by norm_num), hd3p, hd109]
    norm_num
  have hdc : GrafPokrycWynikan.pochodnaArytm (23 ^ 5) = 1399205 := by
    rw [pochodnaArytm_prime_pow h23p (by norm_num)]
    norm_num
  refine ⟨hda, hdb, hdc, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hda, hdb]
    norm_num
  · rw [hda, hdb]
    norm_num

/-- **Bezwarunkowe uwięzienie wszystkich nietrywialnych zer `L(s, χ)` w pasie `0 < Re s < 1`:**
dla każdego prymitywnego charakteru `χ : DirichletCharacter ℂ N` warunki wykluczające zera trywialne
i bieguny wymuszają ściśle `0 < s.re ∧ s.re < 1` z samej `LFunction χ s = 0` (`0 sorry`). -/
theorem dirichlet_lfunction_nietrywialne_zera_w_pasie {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (s : ℂ)
    (hL : DirichletCharacter.LFunction χ s = 0)
    (htriv_even : ¬ ∃ n : ℕ, s = -2 * (n + 1))
    (htriv_odd : N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1)
    (hne0 : N ≠ 1 → s ≠ 0)
    (hne1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra hge
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hne1) (not_lt.mp hge) hL
  have hgt0 : 0 < s.re := by
    by_contra hle
    have hs0 : s.re ≤ 0 := not_lt.mp hle
    have hcond := (DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hχ hs0).mp hL
    rcases hcond with ⟨hgam, hN_or_s⟩
    rcases χ.even_or_odd with hev | hodd
    · rcases (DirichletCharacter.gammaFactor_eq_zero_iff_of_even hev).mp hgam with ⟨n, hn⟩
      rcases n with _ | m
      · have hs_zero : s = 0 := by simpa using hn
        rcases hN_or_s with hN1 | hs_ne
        · exact hne0 hN1 hs_zero
        · exact hs_ne hs_zero
      · refine htriv_even ⟨m, ?_⟩
        rw [hn]
        push_cast
        ring
    · have hN1 : N ≠ 1 := by
        intro hEq1
        subst hEq1
        have heven1 : (χ : DirichletCharacter ℂ 1).Even := by
          unfold DirichletCharacter.Even
          have hm1 : (-1 : ZMod 1) = 1 := by decide
          rw [hm1, map_one]
        have heq_neg : (1 : ℂ) = -1 := by
          calc
            (1 : ℂ) = χ (-1) := heven1.symm
            _ = -1 := hodd
        norm_num at heq_neg
      rcases (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd).mp hgam with ⟨n, hn⟩
      refine htriv_odd hN1 ⟨n, ?_⟩
      linear_combination hn
  exact ⟨hgt0, hlt1⟩

/-- **Dokładna równoważność dwustronna (`↔`) dla prymitywnej `DirichletGRH`:**
prymitywna hipoteza Riemanna dla wszystkich `L(s, χ)` zachodzi wtedy i tylko wtedy, gdy na każdym
nietrywialnym zerze `s` pary Weila–Li pozostają nieujemne dla wszystkich `n`. -/
theorem dirichlet_grh_iff_weil_li_dodatniosc :
    GrafPokrycWynikan.UogolnionaHipotezaRiemannaDirichlet ↔
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive →
        ∀ (s : ℂ),
          DirichletCharacter.LFunction χ s = 0 →
          (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
          (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
          (N ≠ 1 → s ≠ 0) →
          s ≠ 1 →
          ∀ n : ℕ, 0 ≤ wkladCzworakiLi s n) := by
  constructor
  · intro hgrh N _ χ hχ s hL hte hto hne0 hne1 n
    have hstrip := dirichlet_lfunction_nietrywialne_zera_w_pasie χ hχ s hL hte hto hne0 hne1
    have hhalf := hgrh N χ hχ s hL hte hto hne0 hne1
    exact (weil_li_niestabilnosc_poza_prosta s hstrip.1 hstrip.2).1 hhalf n
  · intro hli N _ χ hχ s hL hte hto hne0 hne1
    have hstrip := dirichlet_lfunction_nietrywialne_zera_w_pasie χ hχ s hL hte hto hne0 hne1
    by_contra hne_half
    obtain ⟨n, hneg⟩ := (weil_li_niestabilnosc_poza_prosta s hstrip.1 hstrip.2).2 hne_half 0
    have hpos := hli N χ hχ s hL hte hto hne0 hne1 n
    linarith

/-- **Twierdzenie rozgraniczające (dlaczego sama symetria lustra i pas `0 < Re < 1` nie wystarczają):**
istnieje funkcja analityczna `P : ℂ → ℂ` spełniająca dokładnie równanie funkcyjne `P(1 - s) = P(s)`,
rzeczywistość typu Hardy'ego `Z(t)` na prostej `Re s = ½` (`Im(P(½ + it)) = 0`) oraz ścisłe uwięzienie
wszystkich zer w pasie krytycznym `0 < Re s < 1`, która mimo to posiada zera poza prostą `Re s ≠ ½`. -/
theorem lustro_i_pas_krytyczny_nie_wymuszaja_prostej :
    ∃ P : ℂ → ℂ,
      (∀ s : ℂ, P (1 - s) = P s) ∧
      (∀ t : ℝ, (P (1 / 2 + (t : ℂ) * Complex.I)).im = 0) ∧
      (∀ s : ℂ, P s = 0 → 0 < s.re ∧ s.re < 1) ∧
      (∃ s : ℂ, P s = 0 ∧ s.re ≠ 1 / 2) := by
  let ρ0 : ℂ := 1 / 4 + Complex.I
  let ρ1 : ℂ := 1 / 4 - Complex.I
  let P : ℂ → ℂ := fun s =>
    (s - ρ0) * ((1 - s) - ρ0) * (s - ρ1) * ((1 - s) - ρ1)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro s
    dsimp [P]
    rw [sub_sub_cancel]
    ring
  · intro t
    dsimp [P, ρ0, ρ1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    ring
  · intro s hs
    dsimp [P] at hs
    rcases mul_eq_zero.mp hs with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have heq : s = ρ0 := sub_eq_zero.mp h1
          rw [heq]
          dsimp [ρ0]
          norm_num
        · have heq : 1 - s = ρ0 := sub_eq_zero.mp h2
          have hsre : s.re = 1 - ρ0.re := by
            have := congrArg Complex.re heq
            simp only [sub_re, one_re] at this
            linarith
          have hr0 : ρ0.re = 1 / 4 := by dsimp [ρ0]; norm_num
          rw [hsre, hr0]
          norm_num
      · have heq : s = ρ1 := sub_eq_zero.mp h3
        rw [heq]
        dsimp [ρ1]
        norm_num
    · have heq : 1 - s = ρ1 := sub_eq_zero.mp h4
      have hsre : s.re = 1 - ρ1.re := by
        have := congrArg Complex.re heq
        simp only [sub_re, one_re] at this
        linarith
      have hr1 : ρ1.re = 1 / 4 := by dsimp [ρ1]; norm_num
      rw [hsre, hr1]
      norm_num
  · refine ⟨ρ0, ?_, ?_⟩
    · dsimp [P]
      simp
    · dsimp [ρ0]
      norm_num

/-- **Zbiorczy Zderzacz Torusa (`Goal_25` — pełna ścieżka `abc` + `Dirichlet GRH`):**
łączy bezwarunkową multiplikatywną podzielność Wronskiana `W_ℤ(a,b)` i warunkowe domknięcie `abc`
przy zerowym defekcie `c'=a'+b'`, ścianę Reyssata, liniową niezależność `{log p}` dla dowolnego
zbioru liczb pierwszych, dokładną równoważność `UogolnionaHipotezaRiemannaDirichlet ↔ Weil–Li ≥ 0`
oraz analityczny kontrprzykład wykluczający zamknięcie samej symetrii lustra bez iloczynu Eulera. -/
theorem zderzacz_torusa_abc_i_grh_zestaw :
    (∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
      (((a * b) / GrafPokrycWynikan.radykal (a * b) : ℕ) : ℤ) ∣
        ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
          (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ))) ∧
    (∀ (a b c K : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      GrafPokrycWynikan.pochodnaArytm c =
        GrafPokrycWynikan.pochodnaArytm a + GrafPokrycWynikan.pochodnaArytm b →
      (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ) ≠ 0 →
      ((a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)).natAbs < K * a * b →
      c < K * GrafPokrycWynikan.radykal (a * b * c)) ∧
    (GrafPokrycWynikan.pochodnaArytm (23 ^ 5) ≠
      GrafPokrycWynikan.pochodnaArytm 2 + GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109)) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (w : ℕ → ℤ),
      ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) = 0 → ∀ p ∈ S, w p = 0) ∧
    (GrafPokrycWynikan.UogolnionaHipotezaRiemannaDirichlet ↔
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive →
        ∀ (s : ℂ),
          DirichletCharacter.LFunction χ s = 0 →
          (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
          (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
          (N ≠ 1 → s ≠ 0) →
          s ≠ 1 →
          ∀ n : ℕ, 0 ≤ ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re)) ∧
    (∃ P : ℂ → ℂ,
      (∀ s : ℂ, P (1 - s) = P s) ∧
      (∀ t : ℝ, (P (1 / 2 + (t : ℂ) * Complex.I)).im = 0) ∧
      (∀ s : ℂ, P s = 0 → 0 < s.re ∧ s.re < 1) ∧
      (∃ s : ℂ, P s = 0 ∧ s.re ≠ 1 / 2)) := by
  refine ⟨fun a b ha hb hcop => wronskian_arytmetyczny_podzielnosc_ab ha hb hcop,
    fun a b c K ha hb habc hcop hadd hW0 hWbd =>
      wronskian_arytmetyczny_domyka_abc_gdy_addytywna ha hb habc hcop hadd hW0 hWbd,
    reyssat_wronskian_bariera_addytywna.2.2.2.1,
    niezaleznosc_liniowa_log_pierwszych,
    dirichlet_grh_iff_weil_li_dodatniosc,
    lustro_i_pas_krytyczny_nie_wymuszaja_prostej⟩

end LekcjaModulo.LabAbcGRH
