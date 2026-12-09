/-
Pętla Lean, partia 2, runda 1 (sprawdzacz).
Pozycje: II-08.19 (część ogólna), II-08.21 (Dirichlet + udział ¼), III-09.33, III-09.37,
III-10.20 (lemat lustra), II-08.13 (środkowy kwadrat, certyfikat jądra), III-10.27 (lokalna zasada argumentu), III-11.6 (stała log 2π).
Bez sorry/admit/axiom/native_decide/Float.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

set_option autoImplicit false


open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

namespace P2

lemma coprime10 (a : ℕ) (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) : a.Coprime 10 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num

lemma lt10 (a : ℕ) (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) : a < 10 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  omega


/-- Suma dzielników `N` niepodzielnych przez 4 (kopia z `Czesc3.lean`). -/
def sigmaStar (N : ℕ) : ℕ := ∑ d ∈ N.divisors.filter (fun d => ¬ 4 ∣ d), d

/-- Waga dzielnika: `d`, gdy `4 ∤ d`; zero, gdy `4 ∣ d`. -/
def g4 : ArithmeticFunction ℕ := ⟨fun d => if 4 ∣ d then 0 else d, by simp⟩

lemma g4_apply (d : ℕ) : g4 d = if 4 ∣ d then 0 else d := rfl

lemma four_dvd_mul_coprime {m n : ℕ} (h : m.Coprime n) : 4 ∣ m * n ↔ 4 ∣ m ∨ 4 ∣ n := by
  constructor
  · intro h4
    have h2 : 2 ∣ m * n := dvd_trans (by norm_num) h4
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with hm | hn
    · left
      have h2n : Nat.Coprime 2 n := Nat.Coprime.coprime_dvd_left hm h
      have : Nat.Coprime (2 ^ 2) n := Nat.Coprime.pow_left 2 h2n
      exact this.dvd_of_dvd_mul_right h4
    · right
      have h2m : Nat.Coprime 2 m := Nat.Coprime.coprime_dvd_left hn h.symm
      have : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 h2m
      exact this.dvd_of_dvd_mul_left h4
  · rintro (h | h)
    · exact dvd_mul_of_dvd_left h n
    · exact dvd_mul_of_dvd_right h m

lemma g4_mult : IsMultiplicative g4 := by
  refine ⟨by simp [g4_apply], ?_⟩
  intro m n hmn
  simp only [g4_apply, four_dvd_mul_coprime hmn]
  by_cases hm : 4 ∣ m <;> by_cases hn : 4 ∣ n <;> simp [hm, hn]

lemma sigmaStar_eq (N : ℕ) : sigmaStar N = (g4 * ζ) N := by
  rw [mul_zeta_apply, sigmaStar, Finset.sum_filter]
  exact sum_congr rfl fun d _ => by by_cases h : 4 ∣ d <;> simp [g4_apply, h]

lemma gz_two_pow (a : ℕ) (ha : 2 ≤ a) : (g4 * ζ) (2 ^ a) = 3 := by
  rw [mul_zeta_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ range (b + 1), g4 ((⟨(2 ^ ·), Nat.pow_right_injective le_rfl⟩ : ℕ ↪ ℕ) (i + 1 + 1)) = 0 := by
    intro i _
    have h4 : 4 ∣ 2 ^ (i + 1 + 1) := ⟨2 ^ i, by ring⟩
    simp [g4_apply, h4]
  rw [Finset.sum_eq_zero hz]
  simp [g4_apply]

lemma gz_odd (m : ℕ) (hm : Odd m) : (g4 * ζ) m = σ 1 m := by
  rw [mul_zeta_apply, sigma_one_apply]
  refine sum_congr rfl fun d hd => ?_
  have hdo : Odd d := Odd.of_dvd_nat hm (Nat.dvd_of_mem_divisors hd)
  have : ¬ 4 ∣ d := by
    intro h4
    have : 2 ∣ d := dvd_trans (by norm_num) h4
    exact (Nat.not_even_iff_odd.2 hdo) (even_iff_two_dvd.2 this)
  simp [g4_apply, this]

lemma sigmaStar_two_pow_mul (a m : ℕ) (ha : 2 ≤ a) (hm : Odd m) :
    sigmaStar (2 ^ a * m) = 3 * σ 1 m := by
  have hc : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm)
  rw [sigmaStar_eq, (g4_mult.mul isMultiplicative_zeta).map_mul_of_coprime hc, gz_two_pow a ha,
    gz_odd m hm]

/-- Parzystość sumy geometrycznej o nieparzystej podstawie. -/
lemma even_geom_iff (p : ℕ) (hp : Odd p) (n : ℕ) :
    Even (∑ j ∈ range n, p ^ j) ↔ Even n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.even_add, ih, Nat.even_add_one]
    have : ¬ Even (p ^ n) := Nat.not_even_iff_odd.2 (hp.pow)
    tauto

/-- Nieparzysta suma dzielników liczby nieparzystej wymusza parzyste wykładniki. -/
lemma even_fact_of_odd_sigma (m : ℕ) (hm : Odd m) (hs : Odd (σ 1 m)) (p : ℕ) :
    Even (m.factorization p) := by
  by_contra hne
  have hp : p ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    simp only [Finsupp.mem_support_iff]
    intro h0; rw [h0] at hne; exact hne ⟨0, rfl⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpo : Odd p := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors hp)
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.pos
  have hfac := isMultiplicative_sigma.multiplicative_factorization (σ 1) hm0
  have hev : Even (σ 1 (p ^ m.factorization p)) := by
    rw [sigma_one_apply_prime_pow hpp, even_geom_iff p hpo, Nat.even_add_one]
    exact hne
  have hdvd : σ 1 (p ^ m.factorization p) ∣ σ 1 m := by
    rw [hfac, Finsupp.prod]
    exact Finset.dvd_prod_of_mem _ (by rwa [Nat.support_factorization])
  exact (Nat.not_even_iff_odd.2 hs) ((even_iff_two_dvd.2 (dvd_trans (even_iff_two_dvd.1 hev) hdvd)))

/-- `p/(p−1)` w ℚ. -/
noncomputable def hq (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

/-- σ(m) ≤ m · ∏_{p ∣ m} p/(p−1). -/
lemma sigma_le_prod (m : ℕ) (hm0 : m ≠ 0) :
    (σ 1 m : ℚ) ≤ m * ∏ p ∈ m.primeFactors, hq p := by
  have hfac := isMultiplicative_sigma.multiplicative_factorization (σ 1) hm0
  have hm : (m : ℚ) = ∏ p ∈ m.primeFactors, ((p : ℚ) ^ m.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  rw [hfac, Finsupp.prod, Nat.support_factorization, hm, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => ?_)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hpp.two_le
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [sigma_one_apply_prime_pow hpp]
  push_cast
  have hg := geom_sum_mul (p : ℚ) (m.factorization p + 1)
  unfold hq
  rw [← mul_div_assoc, le_div_iff₀ hp1, hg, pow_succ]
  linarith

/-! ### Dziewiętnaście i dwadzieścia pierwszych od 5 -/

def P19 : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
def P20 : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79}

/-- Pierwszość rozstrzygalna dla jądra (kopia z `Czesc3.lean`). -/
def pierwszaB (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m ∈ Icc 2 (Nat.sqrt p), ¬ m ∣ p

instance : DecidablePred pierwszaB := fun p => by unfold pierwszaB; infer_instance

lemma pierwszaB_iff (p : ℕ) : pierwszaB p ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]; simp [pierwszaB, Finset.mem_Icc]

lemma P19_spec : ∀ p ∈ range 79, pierwszaB p → 5 ≤ p → p ∈ P19 := by decide +kernel
lemma P20_spec : ∀ p ∈ range 83, pierwszaB p → 5 ≤ p → p ∈ P20 := by decide +kernel

lemma P20_eq : (range 80).filter (fun p => p.Prime ∧ 5 ≤ p) = P20 := by
  have : (range 80).filter (fun p => p.Prime ∧ 5 ≤ p) =
      (range 80).filter (fun p => pierwszaB p ∧ 5 ≤ p) :=
    Finset.filter_congr fun p _ => by rw [pierwszaB_iff]
  rw [this]; decide +kernel

lemma P19_card : P19.card = 19 := by decide
lemma P20_card : P20.card = 20 := by decide
lemma P19_ge (p : ℕ) (hp : p ∈ P19) : 5 ≤ p ∧ p ≤ 73 := by
  revert p; decide
lemma P20_ge (p : ℕ) (hp : p ∈ P20) : 5 ≤ p ∧ p ≤ 79 := by
  revert p; decide

/-- Iloczyn p/(p−1) po 19 pierwszych od 5 do 73 jest mniejszy niż 8/3. -/
lemma P19_prod_lt : ∏ p ∈ P19, hq p < 8 / 3 := by
  have h : (∏ p ∈ P19, hq p) = (∏ p ∈ P19, (p : ℚ)) / ∏ p ∈ P19, ((p : ℚ) - 1) := by
    unfold hq; rw [Finset.prod_div_distrib]
  have hcast : ∏ p ∈ P19, ((p : ℚ) - 1) = ((∏ p ∈ P19, (p - 1) : ℕ) : ℚ) := by
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have := (P19_ge p hp).1
    rw [Nat.cast_sub (by omega)]; simp
  have hnum : (∏ p ∈ P19, (p : ℚ)) = ((∏ p ∈ P19, p : ℕ) : ℚ) := by push_cast; rfl
  have hN : 3 * ∏ p ∈ P19, p < 8 * ∏ p ∈ P19, (p - 1) := by decide
  have hpos : (0 : ℚ) < ((∏ p ∈ P19, (p - 1) : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ P19, (p - 1) := by decide
    exact_mod_cast this
  rw [h, hcast, hnum, div_lt_div_iff₀ hpos (by norm_num)]
  have : (3 : ℚ) * ((∏ p ∈ P19, p : ℕ) : ℚ) < 8 * ((∏ p ∈ P19, (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast hN
  linarith

lemma hq_nonneg (p : ℕ) (hp : 2 ≤ p) : 0 ≤ hq p := by
  unfold hq
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  apply div_nonneg <;> linarith

lemma hq_le (p : ℕ) (hp : 79 ≤ p) : hq p ≤ 79 / 78 := by
  unfold hq
  have : (79 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma le_hq (p : ℕ) (hp2 : 2 ≤ p) (hp : p ≤ 79) : 79 / 78 ≤ hq p := by
  unfold hq
  have : (p : ℚ) ≤ 79 := by exact_mod_cast hp
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- Każdy zbiór co najwyżej 19 pierwszych ≥ 5 daje iloczyn p/(p−1) nie większy niż P19. -/
lemma prod_hq_le_P19 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hc : S.card ≤ 19) :
    ∏ p ∈ S, hq p ≤ ∏ p ∈ P19, hq p := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ P19),
    ← Finset.prod_filter_mul_prod_filter_not P19 (· ∈ S)]
  have hTT : S.filter (· ∈ P19) = P19.filter (· ∈ S) := by
    ext x; simp [and_comm]
  rw [hTT]
  have hc1 := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ P19)
  have hc2 := Finset.card_filter_add_card_filter_not (s := P19) (fun x => x ∈ S)
  have hcT : (S.filter (· ∈ P19)).card = (P19.filter (· ∈ S)).card := by rw [hTT]
  rw [P19_card] at hc2
  set U := S.filter (fun x => ¬ x ∈ P19)
  set V := P19.filter (fun x => ¬ x ∈ S)
  have hUV : U.card ≤ V.card := by simp only [U, V] at *; omega
  have hU : ∏ p ∈ U, hq p ≤ (79 / 78 : ℚ) ^ U.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · exact hq_nonneg p (by have := (hS p (Finset.mem_filter.1 hp).1).1.two_le; omega)
    · obtain ⟨hpS, hpn⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpr, hp5⟩ := hS p hpS
      apply hq_le
      by_contra hlt
      exact hpn (P19_spec p (Finset.mem_range.2 (by omega)) ((pierwszaB_iff p).2 hpr) hp5)
  have hV : (79 / 78 : ℚ) ^ V.card ≤ ∏ p ∈ V, hq p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun p _ => by norm_num) (fun p hp => ?_)
    have := P19_ge p (Finset.mem_filter.1 hp).1
    exact le_hq p (by omega) (by omega)
  have hpow : (79 / 78 : ℚ) ^ U.card ≤ (79 / 78 : ℚ) ^ V.card :=
    pow_le_pow_right₀ (by norm_num) hUV
  have hT0 : 0 ≤ ∏ p ∈ P19.filter (· ∈ S), hq p :=
    Finset.prod_nonneg fun p hp => hq_nonneg p (by have := P19_ge p (Finset.mem_filter.1 hp).1; omega)
  exact mul_le_mul_of_nonneg_left (hU.trans (hpow.trans hV)) hT0

/-- Każdy zbiór co najmniej 20 pierwszych ≥ 5 ma iloczyn nie mniejszy niż P20. -/
lemma P20_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hc : 20 ≤ S.card) :
    ∏ p ∈ P20, p ≤ ∏ p ∈ S, p := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ P20),
    ← Finset.prod_filter_mul_prod_filter_not P20 (· ∈ S)]
  have hTT : S.filter (· ∈ P20) = P20.filter (· ∈ S) := by
    ext x; simp [and_comm]
  rw [hTT]
  have hc1 := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ P20)
  have hc2 := Finset.card_filter_add_card_filter_not (s := P20) (fun x => x ∈ S)
  have hcT : (S.filter (· ∈ P20)).card = (P20.filter (· ∈ S)).card := by rw [hTT]
  rw [P20_card] at hc2
  set U := S.filter (fun x => ¬ x ∈ P20)
  set V := P20.filter (fun x => ¬ x ∈ S)
  have hUV : V.card ≤ U.card := by simp only [U, V] at *; omega
  have hU : (79 : ℕ) ^ U.card ≤ ∏ p ∈ U, p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_)
    obtain ⟨hpS, hpn⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpr, hp5⟩ := hS p hpS
    by_contra hlt
    exact hpn (P20_spec p (Finset.mem_range.2 (by omega)) ((pierwszaB_iff p).2 hpr) hp5)
  have hV : ∏ p ∈ V, p ≤ (79 : ℕ) ^ V.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (P20_ge p (Finset.mem_filter.1 hp).1).2
  have hpow : (79 : ℕ) ^ V.card ≤ 79 ^ U.card := Nat.pow_le_pow_right (by norm_num) hUV
  exact Nat.mul_le_mul_left _ (hV.trans (hpow.trans hU))

/-- Rdzeń III-09.37: równanie 3σ(m) = 2ᵃm + 1 przy m nieparzystym, a ≥ 2. -/
lemma rdzen (a m : ℕ) (ha : 2 ≤ a) (hm : Odd m) (h : 3 * σ 1 m = 2 ^ a * m + 1) :
    Odd a ∧ ¬ 3 ∣ m ∧ (∀ p, Even (m.factorization p)) ∧ 20 ≤ m.primeFactors.card ∧
      (∀ p ∈ m.primeFactors, 5 ≤ p) ∧ (∏ p ∈ P20, p) ^ 2 ≤ m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.pos
  -- σ(m) nieparzyste
  have hso : Odd (σ 1 m) := by
    have hodd : Odd (2 ^ a * m + 1) := by
      rw [Nat.odd_add_one, Nat.not_even_iff_odd.symm.not, not_not]
      exact (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right m
    rw [← h] at hodd
    exact (Nat.odd_mul.1 hodd).2
  have hev := even_fact_of_odd_sigma m hm hso
  -- 3 ∤ m
  have h3 : ¬ 3 ∣ m := by
    intro h3
    have h1 : 3 ∣ 2 ^ a * m + 1 := ⟨σ 1 m, h.symm⟩
    have h2 : 3 ∣ 2 ^ a * m := dvd_mul_of_dvd_right h3 _
    have := (Nat.dvd_add_right h2).1 h1
    omega
  -- m jest kwadratem
  obtain ⟨r, hr⟩ := Nat.isSquare_iff_even_factorization.2 (fun p _ => hev p)
  -- a nieparzyste
  have hao : Odd a := by
    by_contra hae
    rw [Nat.not_odd_iff_even] at hae
    obtain ⟨b, hb⟩ := hae
    have hz : ((3 * σ 1 m : ℕ) : ZMod 3) = ((2 ^ a * m + 1 : ℕ) : ZMod 3) := by rw [h]
    have hr3 : (r : ZMod 3) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact h3 (hr ▸ dvd_mul_of_dvd_left h0 r)
    push_cast at hz
    rw [hr, hb, ← two_mul, pow_mul] at hz
    push_cast at hz
    have key : ∀ x : ZMod 3, x ≠ 0 → (2 : ZMod 3) ^ 2 * (x * x) + 1 ≠ 3 * 0 := by decide
    have key2 : ∀ x y : ZMod 3, x ≠ 0 → 3 * y ≠ ((2 : ZMod 3) ^ 2) ^ b * (x * x) + 1 := by
      intro x y hx
      have : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [this, one_pow, one_mul]
      have : (3 : ZMod 3) = 0 := by decide
      rw [this, zero_mul]
      revert x; decide
    exact key2 _ _ hr3 hz
  -- wszystkie dzielniki pierwsze ≥ 5
  have h5 : ∀ p ∈ m.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hpd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
    have hp4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
    have := hpp.two_le
    omega
  -- co najmniej 20 różnych dzielników pierwszych
  have h20 : 20 ≤ m.primeFactors.card := by
    by_contra hlt
    have hle := prod_hq_le_P19 m.primeFactors
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h5 p hp⟩) (by omega)
    have hsig := sigma_le_prod m hm0
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm.pos
    have h8 : (8 : ℚ) ≤ 2 ^ a := by
      have : (2 : ℚ) ^ 3 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by
        obtain ⟨c, hc⟩ := hao; omega)
      linarith
    have hq3 : (3 : ℚ) * σ 1 m = 2 ^ a * m + 1 := by exact_mod_cast h
    have : (8 : ℚ) * m < 3 * (m * ∏ p ∈ P19, hq p) := by
      calc (8 : ℚ) * m ≤ 2 ^ a * m := by nlinarith
        _ < 3 * σ 1 m := by linarith
        _ ≤ 3 * (m * ∏ p ∈ m.primeFactors, hq p) := by linarith
        _ ≤ 3 * (m * ∏ p ∈ P19, hq p) := by nlinarith
    have hlt2 := P19_prod_lt
    nlinarith
  refine ⟨hao, h3, hev, h20, h5, ?_⟩
  -- m ≥ (∏ P20)²
  have hP := P20_le_prod m.primeFactors
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h5 p hp⟩) h20
  calc (∏ p ∈ P20, p) ^ 2 ≤ (∏ p ∈ m.primeFactors, p) ^ 2 := Nat.pow_le_pow_left hP 2
    _ = ∏ p ∈ m.primeFactors, p ^ 2 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have h1 : m.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
        obtain ⟨c, hc⟩ := hev p
        exact Nat.pow_le_pow_right hpp.pos (by omega)
    _ = m := by
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
        rw [Finsupp.prod, Nat.support_factorization]


/-- Liczba punktów kratki ℤ⁴ na „sferze” `a² + b² + c² + d² = N` (kopia z `Czesc3.lean`). -/
def r4 (N : ℕ) : ℕ :=
  let B := Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)
  ((B ×ˢ B ×ˢ B ×ˢ B).filter
    (fun p : ℤ × ℤ × ℤ × ℤ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = N)).card

lemma sigmaStar_prime (p : ℕ) (hp : p.Prime) : sigmaStar p = p + 1 := by
  unfold sigmaStar
  rw [hp.divisors]
  have h4 : ¬ 4 ∣ p := by
    intro h
    have h2 : 2 ∣ p := dvd_trans (by norm_num) h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    subst this
    norm_num at h
  have h1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  rw [Finset.filter_insert, if_pos (by norm_num), Finset.filter_singleton, if_pos h4,
    Finset.sum_insert (by simpa using h1), Finset.sum_singleton]
  ring

lemma prime_of_sigmaStar (N : ℕ) (h4 : ¬ 4 ∣ N) (h : sigmaStar N = N + 1) : N.Prime := by
  have hfilter : N.divisors.filter (fun d => ¬ 4 ∣ d) = N.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd h4d
    exact h4 (dvd_trans h4d (Nat.dvd_of_mem_divisors hd))
  unfold sigmaStar at h
  rw [hfilter, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.sum_properDivisors_eq_one_iff_prime.1 (by omega)

end P2

open P2

/-- III-09.37 (l. 825): kontrprzykład reguły σ*(N) = N + 1 ⇔ N pierwsza musiałby być
wielokrotnością ósemki, niepodzielną przez 3, z parzystymi wykładnikami przy pierwszych
nieparzystych, z co najmniej 20 różnymi dzielnikami pierwszymi ≥ 5, a więc większą niż 10⁶⁰. -/
theorem III_09_37_petla (N : ℕ) (hN : 1 ≤ N) (h4 : 4 ∣ N) (h : sigmaStar N = N + 1) :
    8 ∣ N ∧ ¬ 3 ∣ N ∧
    (∀ p ∈ N.primeFactors, p ≠ 2 → Even (N.factorization p)) ∧
    20 ≤ (N.primeFactors.filter (5 ≤ ·)).card ∧
    8 * (∏ p ∈ (Finset.range 80).filter (fun p => p.Prime ∧ 5 ≤ p), p) ^ 2 ≤ N ∧
    10 ^ 60 < N := by
  have hN0 : N ≠ 0 := by omega
  set a := N.factorization 2 with ha_def
  set m := N / 2 ^ a with hm_def
  have hNam : 2 ^ a * m = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hcop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hN0
  have hm : Odd m := Nat.coprime_two_left.1 hcop
  have ha : 2 ≤ a := by
    have : 2 ^ 2 ∣ N := by simpa using h4
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN0).1 this
  have hs : 3 * σ 1 m = 2 ^ a * m + 1 := by
    rw [← sigmaStar_two_pow_mul a m ha hm, hNam, h]
  obtain ⟨hao, h3, hev, h20, h5, hbig⟩ := rdzen a m ha hm hs
  have ha3 : 3 ≤ a := by obtain ⟨c, hc⟩ := hao; omega
  have hfm : ∀ p, p ≠ 2 → m.factorization p = N.factorization p := by
    intro p hp
    rw [hm_def, Nat.factorization_ordCompl, Finsupp.erase_ne hp]
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.pos
  have h8le : 8 * m ≤ N := by
    rw [← hNam]
    exact Nat.mul_le_mul_right m (by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hNam]
    exact dvd_mul_of_dvd_left (by
      calc 8 = 2 ^ 3 := by norm_num
        _ ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha3) m
  · rw [← hNam]
    intro h3N
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3N with h32 | h3m
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h32
      omega
    · exact h3 h3m
  · intro p _ hp2
    rw [← hfm p hp2]; exact hev p
  · refine le_trans h20 (Finset.card_le_card fun p hp => ?_)
    rw [Finset.mem_filter]
    refine ⟨?_, h5 p hp⟩
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 ⟨2 ^ a, by rw [← hNam, mul_comm]⟩, hN0⟩
  · rw [P20_eq]
    exact le_trans (Nat.mul_le_mul_left 8 hbig) h8le
  · have hdec : 10 ^ 60 < 8 * (∏ p ∈ P20, p) ^ 2 := by decide
    exact lt_of_lt_of_le hdec (le_trans (Nat.mul_le_mul_left 8 hbig) h8le)

/-- III-09.33, część arytmetyczna (bez Jacobiego): dla 1 ≤ N < 10⁶⁰
σ*(N) = N + 1 dokładnie wtedy, gdy N jest pierwsza. -/
theorem III_09_33_naprawa_petla (N : ℕ) (hN : 1 ≤ N) (hb : N < 10 ^ 60) :
    sigmaStar N = N + 1 ↔ N.Prime := by
  constructor
  · intro h
    by_cases h4 : 4 ∣ N
    · have := (III_09_37_petla N hN h4 h).2.2.2.2.2
      omega
    · exact prime_of_sigmaStar N h4 h
  · exact sigmaStar_prime N

/-- III-09.33 przeniesione na punkty kratki, z twierdzeniem Jacobiego (1834) jako założeniem. -/
theorem III_09_33_warunkowo_petla (hJ : ∀ N, 1 ≤ N → r4 N = 8 * sigmaStar N)
    (N : ℕ) (hN : 1 ≤ N) (hb : N < 10 ^ 60) : r4 N = 8 * (N + 1) ↔ N.Prime := by
  rw [hJ N hN, ← III_09_33_naprawa_petla N hN hb]
  omega

/-- II-08.19, część ogólna: każda liczba pierwsza większa od 5 kończy się na 1, 3, 7 albo 9. -/
theorem II_08_19_ogolnie_petla (p : ℕ) (hp : p.Prime) (h : 5 < p) :
    p % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) := by
  have h2 : ¬ 2 ∣ p := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    omega
  have h5 : ¬ 5 ∣ p := by
    intro h5
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 h5
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- II-08.21, część Dirichleta (1837): każda z końcówek 1, 3, 7, 9 ma nieskończenie wiele
liczb pierwszych. -/
theorem II_08_21_dirichlet_petla (a : ℕ) (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    {p : ℕ | p.Prime ∧ p % 10 = a}.Infinite := by
  have h := Nat.infinite_setOfPred_prime_and_modEq (q := 10) (a := a) (by norm_num)
    (P2.coprime10 a ha)
  convert h using 3 with p
  simp [Nat.ModEq, Nat.mod_eq_of_lt (P2.lt10 a ha)]

/-- II-08.21, wersja de la Vallée Poussina (1896): udział każdej końcówki wśród liczb
pierwszych ≤ x dąży do ¼. -/
theorem II_08_21_petla (a : ℕ) (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    Tendsto (fun x : ℝ =>
        (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p % 10 = a} : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      atTop (𝓝 (1 / 4)) := by
  have hA := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 10) (P2.coprime10 a ha)
  have htot : Nat.totient 10 = 4 := by decide
  rw [htot] at hA
  have hB : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have h := Nat.isEquivalent_primeCounting
    rw [Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne')] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl := (Real.log_pos hx).ne'
    have hx0 : x ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp
  have hdiv := hA.div hB one_ne_zero
  have hset : ∀ x : ℝ, (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD 10]} : ℝ) =
      (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p % 10 = a} : ℝ) := by
    intro x
    congr 2
    refine Finset.filter_congr fun p _ => ?_
    simp [Nat.ModEq, Nat.mod_eq_of_lt (P2.lt10 a ha)]
  have h14 : ((4 : ℕ) : ℝ)⁻¹ / 1 = 1 / 4 := by norm_num
  rw [h14] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl := (Real.log_pos hx).ne'
  have hx0 : x ≠ 0 := by linarith
  simp only [Pi.div_apply]
  rw [hset x]
  by_cases hπ : (Nat.primeCounting ⌊x⌋₊ : ℝ) = 0
  · rw [hπ]; simp
  · field_simp

/-- III-11.6 (b): stała wyrazu −log 2π we wzorze von Mangoldta to ζ′(0)/ζ(0). -/
theorem III_11_6c_petla :
    deriv riemannZeta 0 / riemannZeta 0 = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
  rw [deriv_riemannZeta_zero, riemannZeta_zero]
  have h : (Real.log (2 * Real.pi) : ℂ) = Complex.log (2 * Real.pi) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  rw [h]
  field_simp

/-- III-10.20 (c), lemat lustra: dla funkcji parzystej g wkłady skal t i −t znoszą się
w pionie, więc całka ∫ g(t)·e^{iωt} dt leży na osi rzeczywistej. -/
theorem III_10_20c_petla (g : ℝ → ℝ) (hg : ∀ t, g (-t) = g t) (ω : ℝ) :
    (∫ t : ℝ, (g t : ℂ) * Complex.exp (ω * t * Complex.I)).im = 0 := by
  by_cases hf : MeasureTheory.Integrable (fun t : ℝ => (g t : ℂ) * Complex.exp (ω * t * Complex.I))
  · have h1 := integral_im hf
    simp only [RCLike.im_to_complex] at h1
    rw [← h1]
    have him : ∀ t : ℝ, ((g t : ℂ) * Complex.exp (ω * t * Complex.I)).im = g t * Real.sin (ω * t) := by
      intro t
      have : (ω : ℂ) * t * Complex.I = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      simp
    simp_rw [him]
    have hodd := MeasureTheory.integral_neg_eq_self (fun t : ℝ => g t * Real.sin (ω * t))
      MeasureTheory.volume
    simp only [hg, mul_neg, Real.sin_neg, MeasureTheory.integral_neg] at hodd
    linarith
  · rw [MeasureTheory.integral_undef hf]; simp

/-- III-10.27, lokalna zasada argumentu: zero rzędu k w środku kółka daje nawinięcie k. -/
theorem III_10_27_petla {g : ℂ → ℂ} {z₀ : ℂ} {k : ℕ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ R))
    (hg0 : ∀ z ∈ Metric.closedBall z₀ R, g z ≠ 0) :
    (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(z₀, r),
        deriv (fun w => (w - z₀) ^ k * g w) z / ((z - z₀) ^ k * g z) = k := by
  have hopen : DifferentiableOn ℂ g (Metric.ball z₀ R) :=
    hg.mono Metric.ball_subset_closedBall
  have han := hopen.analyticOnNhd Metric.isOpen_ball
  have hdg : DifferentiableOn ℂ (deriv g) (Metric.ball z₀ R) := han.deriv.differentiableOn
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball z₀ R) :=
    hdg.div hopen fun z hz => hg0 z (Metric.ball_subset_closedBall hz)
  have hsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
  -- na okręgu: f′/f = k/(z − z₀) + g′/g
  have heq : Set.EqOn (fun z => deriv (fun w => (w - z₀) ^ k * g w) z / ((z - z₀) ^ k * g z))
      (fun z => (k : ℂ) * (z - z₀)⁻¹ + deriv g z / g z) (Metric.sphere z₀ r) := by
    intro z hz
    have hzc : z ∈ Metric.ball z₀ R := hsub (Metric.sphere_subset_closedBall hz)
    have hgz : g z ≠ 0 := hg0 z (Metric.ball_subset_closedBall hzc)
    have hz0 : z - z₀ ≠ 0 := by
      intro h0
      have : dist z z₀ = r := Metric.mem_sphere.1 hz
      rw [dist_eq_norm, h0, norm_zero] at this
      linarith
    have hdiff : DifferentiableAt ℂ g z := hopen.differentiableAt (Metric.isOpen_ball.mem_nhds hzc)
    have hd : deriv (fun w => (w - z₀) ^ k * g w) z =
        (k : ℂ) * (z - z₀) ^ (k - 1) * g z + (z - z₀) ^ k * deriv g z := by
      have h1 : HasDerivAt (fun w => (w - z₀) ^ k) ((k : ℂ) * (z - z₀) ^ (k - 1)) z := by
        have h0 := ((hasDerivAt_id z).sub_const z₀).pow k
        convert h0 using 1
        · funext w; simp
        · simp
      exact (h1.mul hdiff.hasDerivAt).deriv
    simp only
    rw [hd]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have hc1 : CircleIntegrable (fun z => (k : ℂ) * (z - z₀)⁻¹) z₀ r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz h0
    have : dist z z₀ = r := Metric.mem_sphere.1 hz
    rw [dist_eq_norm, h0, norm_zero] at this
    linarith
  have hc2 : CircleIntegrable (fun z => deriv g z / g z) z₀ r :=
    ContinuousOn.circleIntegrable hr.le
      (hq.continuousOn.mono (Metric.sphere_subset_closedBall.trans hsub))
  rw [circleIntegral.integral_congr hr.le heq, circleIntegral.integral_add hc1 hc2,
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  have hzero : (∮ z in C(z₀, r), deriv g z / g z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty (hq.continuousOn.mono hsub) ?_
    intro z hz
    have hzR : z ∈ Metric.ball z₀ R := hsub (Metric.ball_subset_closedBall hz.1)
    exact hq.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)
  rw [hzero, add_zero]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

/-! ## II-08.13: środkowy kwadrat i obserwator jednego bitu -/

namespace P2.MS

/-- Krok generatora środkowego kwadratu z rozdz. 5 na czterech cyfrach. -/
def ms (x : ℕ) : ℕ := x ^ 2 / 100 % 10000
/-- Jedyny bit, który widzi obserwator: czy liczba jest nieparzysta. -/
def bit (x : ℕ) : Bool := x % 2 == 1
/-- Trzydzieści odczytów, w chwilach t = 0, …, 29. -/
def odczyty (s : ℕ) : List Bool := (List.range 30).map fun t => bit (ms^[t] s)
/-- Bit w chwili 30. -/
def nastepny (s : ℕ) : Bool := bit (ms^[30] s)

/-- Szybkie liczenie kodu odczytów (bit z chwili t na pozycji t). -/
def cf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => 2 * cf n (ms x) + x % 2

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * enc l + (if b then 1 else 0)

lemma odcz_succ (n x : ℕ) :
    (List.range (n + 1)).map (fun t => bit (ms^[t] x)) =
      bit x :: (List.range n).map (fun t => bit (ms^[t] (ms x))) := by
  rw [List.range_succ_eq_map]
  simp [Function.iterate_succ_apply]

lemma cf_eq (n : ℕ) : ∀ x, cf n x = enc ((List.range n).map fun t => bit (ms^[t] x)) := by
  induction n with
  | zero => intro x; simp [cf, enc]
  | succ n ih =>
    intro x
    rw [odcz_succ, cf, enc, ih]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [bit, h]

lemma enc_inj : ∀ l1 l2 : List Bool, l1.length = l2.length → enc l1 = enc l2 → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b1 :: l1, b2 :: l2, hl, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [enc] at he
    have hb : b1 = b2 ∧ enc l1 = enc l2 := by
      cases b1 <;> cases b2 <;> simp at he ⊢ <;> omega
    rw [hb.1, enc_inj l1 l2 hl hb.2]

/-- Kod odczytów jako liczba < 2³⁰. -/
def C (x : ℕ) : ℕ := cf 30 x
def K (x : ℕ) : ℕ := C x * 10000 + x

lemma odczyty_iff (s s' : ℕ) : odczyty s = odczyty s' ↔ C s = C s' := by
  unfold C odczyty
  rw [cf_eq, cf_eq]
  constructor
  · intro h; rw [h]
  · intro h; exact enc_inj _ _ (by simp) h

def chainB {α : Type} (f : α → ℕ) : List α → Bool
  | a :: b :: l => decide (f a < f b) && chainB f (b :: l)
  | _ => true

lemma chainB_head {α : Type} (f : α → ℕ) :
    ∀ (a : α) (l : List α), chainB f (a :: l) = true → ∀ b ∈ l, f a < f b
  | _, [], _, b, hb => absurd hb List.not_mem_nil
  | a, c :: l, h, b, hb => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact lt_trans h.1 (chainB_head f c l h.2 b hb)

lemma chainB_pairwise {α : Type} (f : α → ℕ) :
    ∀ l : List α, chainB f l = true → l.Pairwise (fun a b => f a < f b)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    refine List.Pairwise.cons (chainB_head f a l h) (chainB_pairwise f l ?_)
    cases l with
    | nil => rfl
    | cons c l => simp only [chainB, Bool.and_eq_true] at h; exact h.2

/-- Cyfry liczby w systemie o podstawie 16384 (od najmłodszej). -/
def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 16384 :: digs f (n / 16384)

/-- Rozbiór ciągu cyfr na grupy: długość, potem elementy. -/
def parse : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, len :: rest => rest.take len :: parse f (rest.drop len)

/-- Certyfikat: stany startowe pogrupowane według 30 odczytów (grupy rosnąco według kodu,
w grupie rosnąco), zapisane jako jedna liczba. Wygenerowany skryptem; jądro sprawdza go samo. -/
def BIG : ℕ := 149022356772155877162980892174580149186199188539325102751252663578772410086494779626425257661531530620635955438798986925597110952686920834589890574708574149017908163783784760523665565205792723604662394141615661780738300968093082777642241314400105592530532952572738436958975696371041827324590360008778639427798953609103933787685837557390736767646895735193608097557506993065607898572442408380229567782570803897261268414490954426502899676110904754228450561431576959298184165929969240855532669029711200824687315587836474761184112743926715832261698736632934286357145379909223725602064039939148545028170596463500479764675927540829395996091936562823020634722502515584950642044616502537600178750317722893962548139225331702166968820232858233084531767015480911834613378509087951266136081770299799289426019995234389420671444975216597467931809495410214576063749604039332922350470022353923572151245065708099913299713862119922406327108143171214833169586319087522346811308412847215853450700381118372156932710793598591607334624791206460225434322227844004444411474630717063200151417801293219463888016568286815049395156439982934731169691866472681973749160417583943227515883804406409645856615111385227469567012947566683185159894696066138803293431621858740469184152162022298589372805412287682902251009559683897127377082425933658388478162318817606788487044706297317067172663905735900190389622772616869323459545551224184971185052782242826656262858377275439206746608564740332826764609115374501054004703373782113697964509112851335199190250383194701818399219718425230517298055536894222270347780609796403513531913175377936472161309566982675082443724241675718991214547062975063461821620202227662641952855167029476586834329055411188344436372356669961860152526046772018125087917807954919547384893015948227423505848441414947129768697162673582958569918514317734642165784671476406848875503044547099515653906263936644856769381408085507334290934423731186913357483522248486518861674692391080817406731939964385331928385646547068144038117998882073291145690643584488575922252480103986000519692967665812876414533931268005935898059075177666272060770832705408485123346854968471715054971579410485878904915700012641625440042161529756159213968528614450071013651489906725511239028382014123484353288679993812873036140337063029973401017693731507397785014766415013906840462919165355069370464323014685882618170160191096310748367199809487648759491292096898177124756940498934161918539699975990720543344711387834350591851854236124282251923370302092862875286745100612877963939958377090405174363648786781158553714180037917117556743235393996937805184581592542970630768318048772311287408967962744510729426978613720483671147633030875925216241205527069029717641276179871646009635157836737618583584424604652009923151320280329216049463251256639804045288552425751069856758166785750379452027134165604766982564470047082234991294628905119486377740314724805627198449792668670986902043727214484673953150288708849071033851773393170184477153688524538923499944423903779315599224262127683992120724494425275511476675628704326756553193702397105428026158876389044383010884241444852357464336507224746557618444694652024566327576247763152843318181281448737608224840338372136514374735485444919375222879283891635819545506990447302320707850851699401602941858261018788375887706627513170967689587981548322042872427930519670103788053330456015374721116785038208793478462395833349246758662881252064239362978296340959269753746455374465166858499042801716273859073447711994833970499035924738731357015718924300917917240510281456949503783938745925452483712955843018632477616722200734869702301814507415778686291729632352116052020420831077654692603515598084581804672136548581484719012372765501946532379565723157848734053897263006610437654759136094894244738003001581836980771191779619194586302628540756955702023165335895776460725453062714913344969284811335276755862079499760551873152423880281324045180905266877489254980957194161044512974680002838253638380631148971892345860617593465482429221152684884355910861187980769134817164031080255648832352686242213961714360865943577326087819774080430108551057631827140593548833841402681662456881401725781900803988081431412068921951020435359970776315745280780318736233364668040547114462491062423588099450283856174870491887623688178956424429554659057300312198704324410042631859516613258166084683292771172968088492583155378189775039803377846055359075188672449556835316825657053754334289114982522674493220150851148139839677754725427373254102176410744194276325516765708140096674618287064028985325897411393338879398968350083943104731006132674823987515180657227187324031314249786343603252600342251166418587819496113759897722324331874308968577139645375020523060028931968029638769360645830615299417633437427624950131285156917378863713460584101972125996350438090901412601044689414833433090892327651813164294790931465507520644355443268233501941012265285467571958315860971020124343470295624197355347916051549174942579911067440347965280727103659132650137626669095354099377308220198468221096821740467222576420142277383352822319442907166347180443128658242288415389104397472880196367196172274116284703120138112441736000952102007355020471145015262849053828882225781179631991950775405422268396396070438163827604335614085718654820825435267969991128425609624730909490394215684679997744148808003993163294077400963415372649888869699921154919173577825806279426547111560306195052121518937388880794489017853099077836075500059210089825513524694373191892478765555389432839695030909167637888034431442118312408056635573387021348755852165493126492895103238872437400946682851367564020513207671106598140857960632989935152491578496838655093168752428199016401872202320423145230822348513424017566453178599209808611197043690696297499927970766353444370125913588036904540442244029959163414309916506828306773506440675795143173109917512869668496873088796194134177437830888642766769069768592298895745635388482146105865701317388364026895180552745843694137815510917649550004895772688153877293212388616569819438401436359948964172422531216189528034750355071919873667540079464187526692295377492306695163821214990451972826093638747577829300083801488831853741635733642475360944975171274888515923491668956239967394836931443781528484595423753735848898750629884296706227430174242399742435880916495465448727012836719756444330773713013843489018932709790637111829284207745885820200827504373813117289822843788472398550885652776534220689081506842849514708765622013196069157755343994297147938511302049661433681602267237928069051483407886884907315787051571400158709289920051934753063717488753818471544446820104021752266078697663488575501513668888472808023828533249123327022844972656063983225629517166214569503946000170618884942534815910382990155816949419689386130248891281495491838453938780225100809329088296400401202665351042645756486356703879980356440964296036199646640124622370660257352145329953543558411699514949054273725910688659132269036699461100071644393222940272886232309799523072023174012490817127894385909622154729009148193838367582958624796909754815450405153827590353836768097044432482414438560607828333916548253735402175614540384514401170988238860519846673372409272647281497713736703752058493717879553187400709456829649394222574934772857500344107459166706094284811536417514494224022382038641393246151372648591230701415247560437774461966268227256520849439336517478102864777762185666797063421506789620481696002916945070374916100404917529872489534629199310354404896433940378374299996585072879720406286670852279480126794602138086545204016238085478500210699147799395496586408480662581885301190304459041558133377657411587180785506179961171696329259589042574056577783841873459837599519756313999915848534447564802449763460648156242274763613953861500846241756679794719330028187882718206556031758419800564099287058011851793926164338657418497692682500963617124087707206395908886126797326188240950437723211867720218364886281383030816319515489928525883547791258072391068339302274587393314507929870340852644708903810005482056906764641516726620462675025908207505753661971183474573612935030236647223117324342668115011871617133177267133542069374619916892855855483885730751151322336750746457734580085693973892330643175420943749703457426861563302090983614861426267984178420050357155113685486420819002474996790515593968652274127344717156948008499131740042893802119191593186995233151747141041428352127311936763499780540411891889381079056785746236955899133516823803109469094487948756819749305670850790558051437472010416214511787972497089059744972232665800342421371081625626761210770908721084301430127365661913515325244589194453211233663948100220532717386597995603165300901793027080521096171405617473221740481745955972643974181557283905329818261892890336436291282399320901681962124145229597296080907877301592582069689119019872895195274573344562486261497271929521869272638212346806328542516529868705030833620845732407911697663180246678467733519543717387514967301797932124348815170071799601207941416221757522437498886675246000600302804198195305647717730832889605648608778963468448542315349787528269626689832093916218100775991424096292448723267648915540303121056599263190922890763424821793367008783195093106687851753900062362243180378456131650987341480877235262959679088811960594787311414000975823389242616464699151601160600538470815052784033449010511100038596317543410030038161820787782936392351030793602379410326156966801985106111310349416018803839567078385060537698547527987184941666627916544283208375846991319078799993802224225529699741837532075535010620169422798357730153351616004036270631528418914103056118844360848562653864063703878410923573868540588931025552343643684485096505659785379178965531050907342134495933830939922877945537806018785319386456665170766057946602881840865884208495512445047482030412526916806684605495060436328102288042382196816010154322334872055985758713269280096226973556743776038572147793724070537764418134193040966494207151622389707879889019975904129068543703496504830256132208468871433321499057369488558949558798375799497718460709374778496054360670161827497764735826627636198251362547098508248697075419377242494460946697876033948159231056015606687241086365763064651001530667472745545988523090391661177370960621453494504733563205838618329943924397041898877822310469840143555287273116864800975390312846515342240825099809684475394577103255728948007475503137986105584109700608140987434787461112500602779200564227435895967810568659546332072769164093649125438828792472054961848764257318284016437989250879563318915602143532094295683864882506852160228462860306347985988833354954650962109018385729195112856351295365530640554344186911796944926817112215382087854043053875546859417710944416333945274348570693802309820211637540090063784731616533430739350623009436054065981831178617908414968840693124787487632761987069027104546526881257869224747240887223140979863186481040298912213878478384272592821720708504550561310777512827075742715273318496085293937453675752940767347926245771769550870798202382828360362505065373464328749094796951573499002805103071758764708160504453364573132565712425969292525656845939756824735214951529629148146235971733736832079120815231069233213515868324457609563841796533954843262106577059943303228900031086246719626743940129866779773926974787618393144069012745616392036767113734645201980093340504636754233009617092759952604191792888930530076799763663840930079102628109742967974761061109221965492820300949946373267021513513652680331252797543928235123974474177428929939698238225935264524071201870384143260509129462639993436767523260521948910520147703404321751411079650354490036259174061819699791952968127347168561612281753076833270912154824127229030978714561681796408043787365672686114839503907370648937036574095350913250851638831121530979388457563590337302863698440911495839424940077084030093389015290589421495503387913854384793912677193577013732671272086902393817888695076448215450500602683766951257306069616100109254219368169836868481000503515716629735569347213342740518436883801017262525987372744579691518805616262246617554077838614329575261036705595249088989625991809524225672821413085781751916873362244491912522552306294693842782437716376911603885304792633635727922953865997900430193655358348499948405552286106237702693385013990386956826149719998224655334156959036911218767430346865640166873013372352916994203813647410290919154548918563568142704488560234806855001447215468517722036712202020907848588114281097347536081341573377197488714086539688388556083213856993607259739777676279122807525032032752866649828870769406000161318746461127976464267268058700481843285089534351559648012311684137439485432483926009075520591184887599138033754857580357456256252720391188511285941737187548083203711264321612563448439859400336307409491739670436367661933154298146244977086470870161344203628869429651199149714006341155218079694399970659870233747428755530479667361632888932146604342252610398365852806844325971648818818388668408464821383399789525393079705121424091231635066953264632883377665107197556450083241743152348851235200999004015942053905640912888135935283020140994146180063286502848347935315363343698902360083997750817634417867761849587100692062938483805242626170383389465476776038951157443389566433454805436685829104664105523146952639320843861895009912618651681212241202437767933313633302635256235004945453460206481109043103153871544128438584581957447267712919317865345029909845307576462815078358321542589476204593616017431114009126197203607147394287398192443616614599400348153110763365430701997559696842151526033519981712694320005968744120753555123897719375857515934833746184304680739372024093501456699506789880076548668330944142756918197988097166157519080872803688232119512245422376184846346679724935959932146187770054441763473085155418202524528757061010036054445422270055387220840268936780964384016510201193773946182572111031617683281397353830085195452772880891571616209455272522957527094817744412055268474557883200303591811419653943664811268738812416976735560457394616566565501290790345040071538991149278008071148448837173721596396313390344857898075721495566506291764250334717538216560188969755439687088219739885357512707111617037723931417797093650194782880259374053213692954804629846690436458784268647474613053800356587948390133492017589152627479186971169674988243758163850156056904884958064741034637455317594400269842036500360363512086761708114603283048356501708443454238202415211260284258475089943917512669304036632664943579913334510704296630982329410457789876984923426727643736725888916622466360654112483070405105743377576360355700586954808094716046832380311104065260268961439211992241173204428242639835922788053091075205232225749051755735663450502821128511753096419249854207980874591556461800161496953577910058673869578031419350739128401923902294472384436578660837847158073275264313804129187759227799300517656326390605341011198228301430650394294115747442034988026457483679467571787913326248759079501086536255147947391341343328034784543309628891535354771377889546233338554252216041366350134325914862539876104444323364506000383862011090875289238628551292698534430631977424401516035067508758794135224601454137900342846852313519474974596171338821810673341008179302548764531093712366068482639997947813815271616366210563901485731258627155975349848888939734541622920433008733733587557595206445834345102508021023280761877591705059859684673970927200191441856902640109464501985563262747962827514544048074438059729397555828810696467145039021736543397131820882817776010751449621552193274702934650612040411209200704059944790796993596881687121158857660746872193262851923409084451517717609830663939026692964654690044047308309844968176985852465118100609603218331899217431563457015035894981672962108920489976482002788071445176500757283571855236553085070361258831910106726080107451455655687307414292473460980446576581493000473355635649063870337392751072111054714489713411256441077532003619904130578789470231071990452522498105252131936743607937965133422515382115184180730183055118450819248433727259521371432994168728167679896948099909573437616117658212033117494795328430243559008983220860486522655090361336874302928816773840340858126209828931260907172540783383681268646859686748999043681813316033435328065728443193093138269093588847569339412385976484067823008070718355316014408433992149875594830576165822056170106530460521325350303066614702881197681443778345462759506742272338296438589292904878873327681189294465498267219750873868482400065467825581549784202679025209326416662769572867156052763074112613148534235503201064097295190733663150636826998974864583145409997856689624004415085456298729998152893064387821953429731448408433383438439697262656192870256327473635718281795161321945253271532920560103620831584370632476419451660504329858263785700084402973046790767999099692270085071555509396318756953239216091794757799453122145110523179965169498989750875270886562227919059311591679599470857537484649693866807639547268738398910951478452239517200123280859017751447823603715473772279057811948761029259805596381118977684566760263272419147636508841339833816495930704563733082881052320142597417568977607232766048438891520677109647720806738824817212392264700181690998916705825839070361072263575676552517141200855223583316851119668415875106233274485010289625792963043544196169862887313127928216642575180260733016948015502917737005288210511367662318004005680417621631705579181149439230969703099579871954539512074716581237804825246682942771806108855834865951872571173387253763639208145106317202899428628529356213200171239618823770591056608733688311412815098344608399652630388546636756664912980748825587233353603333985215666546546982311216115480252130860354234869838306963298658510698808326568439748239686297838406130620337181486442115703335063584814026626865254025953878864836396103077823294511093758971065078603793164763382853001577656169689722881072962681784246116665137206467140551069608018410606040345845597933344149454636027683418750430657587245243999607393802255868672661327039416783783589720938092382147339167916810281867478803928125602784778870924816781492196317648563563741737977090409023520097851347885948146619735267716308872953942062514259888214741599777381836373646344968908830474212801898330902515043415967717700566198650772874470728655316183311672792295602397100578275207313059014355479418602518335346919004627606039640860757485534887062705540213500097836247322246159697184663297575204593406427386285781744748257340680252546304330913041058472170753499698468605712722889925247181822790716593628316629480438656228190034243353137522179653661815345113357688335250889591135677506728104665811419252118434679793775318987412824785215493917383069372794332856053643574873899172401368210038029602190599888317732726345701527646765710854967994533893163858316771220072208712096260501985076575735497401965673537456691396988498675597441511176665802333348218790743935511578124625301185312406258983459766660208837390893548462716615688380869668101416095939263050144769631100055900458292202997725143247274291370965005489597876299525857625590984893495424354503004421938360523945857976034418542848522454005147674812448920845605348066893539365446377202741247740616138550619286219047099270196334150367230516435930550689869324738017153097530712495302577708229928660791425938034474149331838563421995193417032973010800142699415228998299657750923245915247766160634165760341126967875840728414490776803068189442673535968980775136572031371971250930876446987546220728490298551545363077061578899701359531602392061882549792795902929398646781458924415881370471448062853731956300171180690833317515026910302949896748428975206259634324386385169603718707034714465479673778439367525094713710962516517641703099179484345692713659675675946040976600276554030958798747403514378467145492464130963788762066345424155461717534608450549719191038673112539570571413596868565799310222192526225244455607496709840383346007138061766723274323634721896549403780808403649231330418653230521391185129817151593371385001908905088152660524179106198554335197628003909826940087550293798310161800267057470422720751245383529713406340464315659588950063961966109399954453035933091155596629604340506215685537835597021502176330182013945311579566288161228058713028022304047739754658016113554214061179742362751040000686712248194495657009412594909370148555468731150711608023915441204209724238812482449473831532567610709083647319537038681117687549078116904154356603814136269337387031190045359985491947769878306201439781188335759276623472358547863151790807148223802399464489006665548641650268558305313119238840312589635472067788469550720438697574630367305103854501067623170234035834669481621387514155228592025131890736136147305184718593430037366889789940658569847213072612514039917696739615135617036094007050867565088867540115585813814826378476626100048983176879998601944430598389847632004606305465961676040969803356219823378596791660284945469885472562730024756446727396627092348343167613634228220847459340598299432269769245199831264111598192361688962762734297306319772925911432134254637102701003322126630529204872386100489290272220826267072692924083303755632059864340589096543982961362368462535259279549652218519395131411915489671185309387293250535246584391505193514292732392432453222824453699675194305225093158343728349829889143501205396058605117597052838566803194753558188086234177520178208737804618017532311229980658864286969088738906578843278896442725353910708925735788616128717939332356605204142559851828134818508648195482624756820124058226371417581418404977961225727624296603519870257360035010037484832276839983783236874836004155934922294093721863211734812573752098153238953909768183702542798592504064811374118106508018845171376040380714666599718936140783568719909832537683920503564668289464925353884314101366214322051032952729222837208065497357443608177795871386959442339812322935908865384950970156032314411203086099250317077247888773014193072064907406118211167232698686155085651065626868542747168188076063331139255102911270639728083190501889088841065274644172895217388000722780592743918694160138196525693212954809998732577287377305373327920765311489895743855495611900641433174062880103495803876580993307215921507230560472028205209157151864298561911389105076759272474999291707121478659389323319934790278855377686746418721020422228221297147479371587340547864301973209939431797684674308602250131845142298832827424960936846652864766754563570477268548507002597325523669773185836859875884844762131244682397889948366517113147006150653258115473804730227295943023166872742150527741881969956649553419453585313773739427384817075075829765524338159682332237936297802144835210943450970904739595181510288405460067470818763111538117107802990457243386380537915400559338339321993754937401217699553290139823730553696173852904127160209236660167646365603809347075128372938101019875053077267707920092148742662025968350616928139174349398249851596605090381996901464157534645569569871110780078786278469728696171570147777183358547686479365284037594785529750115000890948564339853960556935463659936667886508568723784358408083715144435009987302372136126750464948387903966775461168009096025065545572625291804989863885090065967332159021531634804191629638784388786097382109280374124438844297466996667689041361626964606640705505161406348418896642024147117087578092591825427209994112296635933072235541538807545936873439377473992995565880157112525891725045030460713052375197713218316321036707405227724088158246903011762458665183623156382667745728983284026942401588281104389255835675972662780308417853084748319881963308144624986303761453170739054655283365091628025011391281252319399514316660762644503512402076192988652440932086032007162870494618505784400472117294531655853231465100609616193161318967562429057149578030592830416904760092979679140897305141280855017801072699030247047999166912391262713985049723250202099072284701064875671979982972335423728234273965947273435499350742615430778466092327086570426920072383795679471464391435219096431950420449933958331586327144047434609830630128071868835345603716915106959715065529231694467777201808003322396818381498503425602794913164761801102215879904375696325704942091417132190533748507631749328941215581692833605916136359602393596545515246312425877201156045544210371545284200165815537930649691551494640083582786237970152299816549884284048067669164744588038063579025613072207034690348039039282372701071194124465944439912465409503600448784854843724427116566803732930914553626235677790477083686943237361788941481801927828288729063371178458091789434181768335479936330725714276949427291200531333348754119771844082839207826303953981486677469714850617817818421831420233656718298696451999257570426614961197626377007518837967563963745570831392154506903033306398308609419563362114731085874407377065313843858291830849009971114239153852558237097443364282010585197597512652762955488388893486805490070567655780897666404328418747857840610286548074901579994217272800251929287271958792108676488262004459013531664546130796802119183801259101183813909977904479560622157731225762834492017918946519751739449026341368615788490024803198464411944473520207664243544472941724149137560078666863905501682723980715430019332846946731991642647123204623916090606446229243815709271727381083618953805073271710217839523423800144796330198136775582401194142440191540053056842675636285430485365767801959138033320630198450143906078346459347678852175080608629958233780688424550227099249930802330156626083047519933553563622570334140713202467359003240404684834801925767441085052861113898827947191304607409038469320531276638176292862272107649280548307014827819682130308682311532582850053071713985068166828351731120117148125196906014672321986006254862717775586928416259623513417896812156790768604849235235996436448722227747488564948283278514239201832472655528890615338394441489371822655291912528035070257273954289450079677867126310452964718777999618842695134245756558891581418702900730891480733217704053230717259877128555477776247969119938273766213695095315065697905682388478965652546416284350784182656831742322980625865501995144597614292313109824957519970874122371547102054798538895162585134253505817390902474958191503400324957325246405476372704111997182076723075214478847962543287368408900858924903299243919749774078477762479463880715693504238472355436408322147631953309713464913205869289250964674096001215018053123263632195476103678295289333924508488457257906018013364358263717164004916520570890399344870272437888707547068340382710750883421143293112503558438386165088202720463960841278643930225615144435233446760164161796078553451713173241656949163900490803955045358467844553438348788670454352568164922267314756480889552441898783014405193134906339106812408965240414592727692358102918258416498422618374705132386735627568647089683881289051732919881444312853551670816497790894142537195214724727050136338351998606684437714810385167110155734698375830884701135302071594289965913242242964865082073939475549147319057828586103826234251119040935937935015566866281041595053236719619633879111345183895632766563679917642416032655337142835915538025176530156874798221979723852340933205851153124757683788738184807275576401416330108703023618669040817420363669350432041810777320561620448490661739880672807706079428922014887314624213340696358274464350079332922172741006382654936904586018424174917347837738419073723453982352353740446155984048407147477940227702202161988599085866924900603592578864106000727209291127213745644743786544942066168361222830800477348095466646926878171162973092489209503010787908028362480966645499279377380378281472230794302636807757371097875566150053467673314163609320055521907419666437734443702796146673496034814807047851394926215585310694459859437927118221108892692094445261691749532914163188073252689540392811201609511018475197468912944676246431494096386563616081704730947085366150750521725511735031143663077229251803048085840334975789597521118072324972007217699407010782858851194153797501961823681140449860747714086767506938612079048190190201336281670897244685105027824044854418939848662367759312438832198842048200816549370119466635251184625935798329077583521162277498069609291071965885697680317796899573777389271566127819861949934746814422949322943467993448383173652815110763141755473658024389583179069263129013394480100444875513420020949126918520415791484205631557655262222451160161552200086393286337885625982950902006494440298293441930874839913964303831254929064690795715280022312176494672640575924964723487090782253676987659164385443734870333796819376302096236466063909646227582373603031731931955827655973935375364917789318322425887593639225465793114063300327470148261801920762797814994794007084511053370521393728158869067849410816849670071968900895306266360001283841312353926561511336445704042841686433671514831487582738314960877723976608007872240106013266095590592081597655380124897856833407903301365404647677805739804521956319236997733167185352303640683466409304122902983734412851327968893788105676692546750017543824076163114762453335504345782766747019068734002706872484920011387772586067809613728393794592117962344270428688990090746320130528334733414102633833386126595949334580341225244259781935995527273978741224292105525215467509715750429283215580721106879492920935678497303987708383515340652968367711652608203452568604096208350111309276754298438127676413751193208735927590760415978585739487939390345444211473684394689594452109559412146644389623978362143623434477208421102435320529835580613340701304651093072275471771254309193825095334546920996308041088423477822655269969322759860776542702548269324591622812392824704521011385514801442318056962359066293474537302072304461834274840535846910019926043286403188926030842690309835366060198930197279063935253488865921754791234256953550196454699713184101975551825649284219101871557328354333692732723571217167384686200414355591958661700276514901328118715970012499085115378709480417728002238429823718835849001308686537067401419934485028648922052809074251275530566645808875159609131240708038493829481135358812922954851212098411454809844776233655326580796087704164443020178005627687875880298148548602102869174132737962170775150121879602080059013511252176489644473571345638769126416703372563086795289265447854427297616728240307490172179051360695297154867548895656610264938246810151238435651954538509842277655641569190782622794299397046007679719001361747336995423903110010872280602723251624735260865144004991834044559518649914315133911509201932002802510389475567870344285397796720687700648867017565945191686188372662601400912599070738633618916431367056037249692637334248647578170446895543674702323195074367323659167637455228225273673599803012712553314299448644863750967631796368370455437387624375234225119937210043258846162563077559808120095334028518505589085354664900396059734025588640489892979827456047532852322965055589667374453249457893756808720314055149741788423923359430139336959725709316496855202681326660852872544221459202933356798975293158099124437942374470201835145285925749404093411974028808953779483453520494787832714624282150816820907618844260658285282791398155001097937165213613817151196516062097133261288479511008815901161282531901112981005371385444410665231411252634948239624923459523096092077200391353732856469480683674560041418312085207975713767168373376591217862813125120193724170454510502646931457491027564485631266466758884493038112908336554371934984965372230881114939514087576343106821161711354813086991043290744102297126881339184402006949359898679547300014590121702482793286128145008902946522179408241506654557882678442867552147141405494276074433504639756376078321249121575975323430214481484892653509610213544454669444670875750733912404973751752993691579778413072511601601376988023512740087451516597692344650657903543319087052754544272349667491601215728268440816251875402697129752489188631441525056450671957560130094362439112301135251915986497742498739153680267330445970663675924716574688167477215781107349484009723814953450306780356945612373186072788126813892286009146858797545015574866333151135156345175692523431071053275703886326965168231367189431297072455627114998052640083791243016758602316047731681231669966258826648313273829723068447672078899462740339138461447185172654523335761846643704734207044121447048068926893060464785394354487655099413896559700912621748866832073755733192859250817540876122100842652497086923946815437156428260655820187033083885908617735782734295845090277677678043261315881073611317698183420316697869760013245672383288633808533528561696461328511450009657792058695526374798397412557631208779912266113379213146648775932528522715424730390679477842497453191448967899275810072872735421676948662433026708847254399466213370130662441435433390964615519261743503867088001879136509713030444127681920123440027191671030534657242570770026327080266177135745183021173509091241403111456178068300905106336933171015773029430446896193628527423871206422832277264466296175845032928897998761757876347451410221469219214360909776542621375344181625098206880500772511584030484805775440430527717682799349251929541132513564000369630420797345937411377789853351518413994105804697153535083683974345610745427908487311694478905600836114340048984039133099044199130128669364109422550838244884637376399136423975311959954152666840792320580652764105327514654953652553548454360903558486137925750313198914620623597883014125647627396451244490852786044029893633961241196817374715577306874048999527734861711063440676789652921830225754613763549485916732917091365160234513022514543040938465663972164333318854328004647574102732423412817772181773803842952868257281243026163392517409600069702637157076602428099079663661721305605017086550761323114458622739305701098293425788498838567934803726703903749843167502696537336189139316523780173742821968680525718505038724102259095174544893982973170256633239285109992631590033846679370740967915376902795033863157700488738913181149453423962590286463052034279292310469673504991554804615879604883034181077485404300744622767113642570139541693515379103728841878001762622818407996046453373608132889255364826643347402483924585404242778679788554405435243462371010643598792055225623830842854867868800298739890156784306961658391078103079901632163197392180229989465445974741005823881609420600165467148890771056002795158722256853059049941866362883463430375410361399320269570966842198004765313851856055585132459994053606613738329378471332989887684524933676060872117056585553972514069720721988619994203813819514205194196490631024488926758542275296523465681849787977415392764518620931544432186401673348899335786561707816387897795277132011500453727738968687461485837064025063121911830169420226672107521580263942428814756339654958471392744770037290239129704475359868440298459724275164252164240172232565307882702460840068896039928072687223119686243711402340626682632139611138213462284758637165338820379918456200389033059892103578407607997475929080008825638303228945911936744394395288064547651040417071341385504598882203766912633015979402755345486099734211772424086655229186440735087174214852044969347111018527224026960521709268769335413135232697625627943989910072138531840862611609283901519376716821996351523017152856733781107674133550785757163003922347606821208573142884431799348536549823010251738175000157498871298061419021719711387944783269586511848081732127551251854519354303735942312780310239733518319329795162243976795751660238862897268422404523066755139132858439068755161161987097947178352120278077056644684173209245862556216564155901025637086604520132174603027034139607422257234111247574964333377233518968940580035600290039967826425441013904499254977755589332381875355282677743232680176121046469148231275172258282224491327942704150844138796288972135657732453425784867896541996446409434447937216297011071962140885446100972224625136213531836612128272343884655823081902995994377412034970151691265298586564315453328747278227399474888900471027016932733351074653971751869979644221845807156432863685868894754641531155243706805543102273584083140453252305649633801811643952262867843083934803908182165458211862509802023942114102293946534887852611036786342585482339132588742162017034696106273109474722626435811202095535947129344138984098228522692005371067880855980576324447097821881278031340975128190546330612784510286031689072656564807284975032272044960372611715924392893764688304233970517941658411116588545536700262682174556279659548162938030479244765836794350165215603284043549536668622710302025721769661942353015793879545079563553957089161352268439225357441957246098891679114065180123192074294449431753509378286691217611682755571164479106518103087316216599740837954904324966392954625122651308747433406563218675467358936763314369974299435103936618471517854198342246876732320690638333852177447508832711901868968472951537467984224965718949477200250694751794842570058261614896128988858001961420905493283306277965427026801134209418788556909910841029495298950667235160876995532127208661751528988384535672422393594285280340762473755625246677103521915445271827490078399324362801374318907965422452720123157416316699739129760646784445296011007547161709655752706565765050694261310168761791626481554588467486913972050319007252282112836884436460162497317474165035393158063265303445571784160548524186150348061484336351203779486842354613924702080485581775970432492635797466989556459917343090282002882110255006150742458795120423230640695521541539822817665683463499310431597532696868269930412874861241993282514084017663403188292306182204651932071324364506126161312643892814445149133557312586834137388431680392673055023642728018374646764821941499372646292118393111172188094563999387599774320340717784541351749939801316742726492148002750086878803939492465157840091250701667827113167207036091814899561874743336550747863900291093451916468654851731772996429979463498341659991608176696562098134911908294747362896274962789822858616480824883368784792414195304601067498037844272321474726086908726551438723936742888617319914126801778096568560639935965061044042009015954044708569160574228070726021935917922734780408746300582833255832729690115478922490778618683015197403178599744149811935776746178451143997829849554786000189561717955603189994665664859455474834522496932084199546276606539074414336835025420646031878198892746096493404113191099319166507644914890618327168864763952359826146657144923565882087044782029627098154584482671336406625455109387039565747985689150263844450946889147204261158289888528423966243123813948765256823565502944769984622595334373500594679863199345427491968792187561144054130055837569503895610108723449059170079588169357171610738507905018359810578603451755967791813301341994451444478208453443609831869616058040607647761043919090498583696171541178750870110896723418086427935179036860722047947386460052552371142686204927601890499183925109183353501898531129278211205347183817304594575251981166621075992192605251907493827550073113612787910500107390780009267754355912551016203715025744061254188517128154233634572054979276782742126404581913470685764764931150812996376304402138570429695791830047379399934576908847296253290934137789998610415524719391558015610313010593879997364192586363554395913252220696839065137128056729114701220838914264934128107651352819632038938809047106139279395308880240624517534037128234944795015761387782646353689058757898596661036109827467505288046815239297237230235227592712827837145493495929054266338203840498223789581852899756088208870309562074606914579297677141794151216015413706791572454575671324241015912302642657624265090739135058862947843515122507710968318564923097292702592154813019233289701724114951465390751367780768894081144301274989587756272454065893318165856089717666535355965082919571530069179533414389281151237080706716096093135490492352415123714694560747757299896257895407066163115652080793951267537702797835589848020663973068694510530107208149037104994422134997241740576393836566404476131233384140010468297276721351129086477890440562759278976097982934158022472139789260531697942308036221622237314785895509902547873074967323646376573502103471689489513166091287972817053268472516353084670157994467278775820395484077186641556385701075156145883781510522137102137848412080752017575812434850293663079602971445301857535136470100851948392046708284696698341138105321542583741063841774264090476432520948200384435800287986894717492203784229400511450297228813761583932543172655509964735526413490278409080728336102673102109845368916418759953993821765200480218476004238968190677735215139426610346604230132501797845456740128344735563265622822936551606384055572843924404948852032315641209693450933577125028296036270058426457997704120687552682462913225300976881593371969432255179452135430989816743874005648913312439804965414545032733372980160111780392643009192484844391848608722731772864976379993310447323482670993557085247836238143565203694006001218749317584727798766634162017289925651389383532385691975276990396939185035908150149842943738435144543524950015607737764613744009517918024550859981216481523064971137917213609316617405084432208668002109324367516939371766537401743977033341133791079222995669323577164137687358338169286639031149016582606746549612578405482402558573786044447341194105121948605255200100445174819970186724088592093549382654388507659373459468397179148870886131342800588259555660664532678966474151538028202027268988224140067483247440478505117446796333197118258190154051031624595478480106195196400332083559866390455870191045352605756507860582319901603646610386620470724434752158527616248720641519264717434322756662316721783404176632643140394725682648039208262412757145283386045305389037410020333430175477556629145219927201029009864039332845044235771232595623078235152221779354059257142203789544976846558870245995531907284222444965426021471547511158387528961216703483792397966229631703496665007940608461983375380206180907066674649829540756764634637292388267640199471889691594413539569905069043556263810245089794323204218169479158647029278290845770614053260786685635836998562812078611237041675753707765506628170756464533502421194603358042329732719956860104085521560689403646354255580222479498342266293947591421960754375628128381440928374376098072752749480648651127065885484290974339073927955015115864243591620823444015518222354276590263159262409751171574726766026971317088540758088144988702005941954489927602373656846616423765990668424856917025817103866560767204966589758001022583774298247140333464331802660311064568934164998496082846533974599962429079839302269286511215186643999620978676946120349630636394963683011491112840708316607067601980096115710519099868017794828366324560475488564776154716637996352931936784780382335715829500434008978396553966547059187987197997616972623192528307008088057817015858152203768505549383949231320692009832508803308565375175089168656259986403230393373508506339926789701143237136813820790262084634557667352553442473381972112375894203207535744307299767599719412791899583023237595817149377672091324465978421409725019463068197720252249618913329307841748773834849200401908306314536912640784330300688154712845579299000402137354684611565101211285171064763145729531125556641517815718644702630444208648323451106774575600128489104663301431988892888739671194606751628046311111494741791442328429394701276367743688942557279604949246576660715639524423678986380597815792473659687310050981527471309781116442628029095179827832361511739000106577703418312267988135526014847955620566542027561590562666161756327358779122832468844964971741865606337438789995245559123278500853774584215378443153133091107528480434064584526916220120771647458742616639383606273988077828577218158875890033422487382406515899545846317772736857194384879942001152876711652476285790712027692207318509525162264620893599610591200073608636995498489949134929077040756355310115568185279887203596243534211169444697467223146856486457424372695187936094042976251970444666081169154942565192891311879178078515705075610013183562202372723996191413190363554754817976452235554653864740103317638274346280247100473476169177206161676028477838321742100424483272369321917339305795538191234927413119819176960592204904914449248749355785006735327029947451117300662475261854615368819998696200239537653233778450181074838957828733347351299558961653980626189738940943021787942359239126166239917361832533194854877944677506877279987476315876510399656042249490698835655024842648257836490936817805927335125130766954542204434501963132792369341412936945735537434717149118993007682995490054679696041506714899838271624734875631188612985200684035751729918262293320088711828089033255225557782386388276482374958416346360620888912073331096434663654725290290623488359062446224824163362956218880444269768375537834211273914048337166850786349468477267051371101392595499347874937657996719268002027368523123010511892102726192204665866497690647454839079059322816629310759638249509742104395090051678245977919639806898067054346908941481628058393467643923348052617218111195546415974858009350171639101886896309069227462474569062492921692183158121216350489280674594590026996906380910140654923365493036285588438079484383858540176894059597446565016227274288075153016817934359987350299522195444175703986317780347111589875141188161170813320119237267258728385365077123120507903247655909558463205768424992941791228843741154097027582580170698212819228487176948368555645502503307418368821257517642195575538985235879156986321163170117888389155349279754505154822623993240561856949693941937637676949211518731228117432892308812265199259970353176724606128326993750589567513788825111505474127983670239244696947284506162940251942964697868489197676585990984145487360464680910735924806643873190278924459491067647008529009647142017087854392995653348694092181758546557768330327534880254688745893108823022306287326070048834567339761311952874361612755065865672248587016490594743204699111413158200057040283690152202728802316467597439363383998321892779593724602096615457145099546757833180451036973273477373544160615704587653390582146066473192454880470618537336582526776097341492359174409984289387209931256688477579861082346583050306982759763273325272677934933122648007089218518136510874244018080106947764856983970815802667258216027325275058831192329854833249772450982947729870452658514560601141302406820078795159749231341644705185112503697140516709972596960788151669868246233895791188150177209233984877110907284018804781065408316592081213677135702718355592396688266113964836115847152090562335400247809315355419172694806624058190928579501427871920813405913566021585071601015514354933737329855374102481517310053387408280020855643648683670896183786002733903538096755147274209930141509854899902159904869154687352526556446896617223973450758785723699183166408549196164295131699549493777276328250549143686148124281268796108555185504710699442606185973672387710693735551753090297000882410191087169060216565728728413766913227516202419964043947388249122600365418591433566060618052749605915754634856154198968985003408249582066043340093077442916556710549489340856380606633748788810947462109624119691552904659974694435478236230199517981579440366763713844441309667290287172472109595431038021215368295063297528306004448533361519805905192706331479032488784018484681452701959725057904082957197130453146348081549299968631687666984745771066123961023828646303513276101797562112182554059293021290127429384045714887142367761654056680607961892905325074733341180540150629938408009114182107305688955637756207132507318604610254073738441384488489742347231036497227213526617555315273350002169769750141088624475424423362544331410246940294277039730957205812510440948370469054526866683769280444707085842978174500007643345407061570063730119910400744715411149096905322552451226875119592213158018402599877346071376543361876009564011414703306977918439594607536645581200782367251373405813434916742147395589310418163364816064916983767451501696499730791810917970921243865228857510014403943292769608953445146104168745167609128604285907439382202814945615883168400469746390609422798749638184463906716437826567022834341094004736109287722426781689759007489551818161796260795666978876531248560995228311002175523484354343150093867759279096414002178775223789831886988199702078315837540496908034143475825780553200095259847199181462181772981601986171998254740195160170271230918142715374038932588276326781372753853157590342756372684443055036486135509787002531540556097084033098384722906476156757569445248340225482433713732094565570904167618257196119687067501262854677587205357596774262417736734314827778596927133455541316714758862578191008982479367740660283324664300773502911512570974554500948954750886474084811038593701837429809015529705841779315047952839709273355080854259498647603792507094744000041355965714009134589004922868868426127336455368944317721530801852687664267555220628340784269220212196045281930054242515086419289796726470786614068634709194678188223991443428311006448963291051102766226501417930888392444487771192392277530846707374842235497664744106901499277311466069511705713307972297664601482683234809257369199731368431112587886182612578103769164623911953493670321054791648590274361612080864212150448129774395246205719398536804140522665756726475143274786568155868016632882941908563605548585548801859098121562170297177591318315163714929996313814643254881425473329537597397566148569033723402303256005498881134672729139013114509938727888220356972768841737026588093926899493167925964400410109676482987429027302208022561130886450185309913432059219504534852607287017731159533473743923593177666182888769195000402703392086195701230345845285655048780726370480371604680095942253138327066313236444779682949239468195342612622926089503686622383392485783329793443506082527319059113262511091091710875213563943781996713680656380869187880258475015161626115749640279365199930524942464367718550150791667181780373341040768400277429783142735320323303857391429427417521500065283465776731215654858545307481475486686735804972390527201828954069071533339884226060088084573277084940599159762523340482713054170615179264724287953383404358989177798328186715139767497430877338968810853873459831556450189559268448842420080362104482362501830667189514551395505685228248209562104357389611213097275078789826838845925477463795216362648386206675099701453985378610976965301349237900445341779453879258600280058802805569052066143036734984556095571852129127985464463948346249446647813718018745988684852077626973436002008656169062296360621436368261629796417868768003874620991143731805170123207085741030797941155522976816602758459853733143512769140085071718408761447861915720747444739458375268800805498524347139998640658046674538870566943615018537543203790460217211052634567227270715612062016243437929483060676555441390889225739439487770077249573244881391598004273078753784828554946788761931019535135962601599814221186041405589054845673254962741261869213987091816881485132207836701378816529684068266032647310526731021337431964908281028381509815084805082235351469621205233677123565759127323344172131410688967786053914913733631730372657916786765596654391427969793671177956655618595162148535117865747716841215800730209488527295256474670437965934483677985054084655787122845016546862504767770998631261943649743919273570143970936599030952295108143769085883666195097569680424099499931052391994537894801413309744645302135304412520603500252192617213034665472042253030710102253350045267546547800571249215303052429111866027176753582106921873409930670074367518458367895672509593648893535632393566052058734836244920687947321680347798174406693854801524973167998920080708273872708480740628640280122726402064126814271406386180962302938517735603961049314021828034552043160547859754152043048462205054501390677428384688931340868527242216519820746283206821298102180925903293651331268639564225335334072541227911399447016850308877377402677975536284539973369692267526111492424902767553309177739339824003549885532585385608964176695539625735277590583002614995029442718783648991417566200163727760618573640779695647927017332194966813157148508244464997929063985012566173124682215326823311925495083853489204253391091959456298173721620631754157263208942036029924759172908607217667587896168133514842475882576587736055881607378606359624520821623760317260317655491963269938212678134589832398965350810445357867744020997035149931392610122465467444725993931952302483171598970819453207601850018113508135667742562495727996488272252179284229321168837017800288481633252501980940443125619752900668400577610777150202134632657007859283348035370818076800698499060226669263061039932660219202094844010647342121066906996378235765597887073708211919052177404952739708710382726396114480694488305077607066607276358467239667295506509813391952900590025877111598195177858975565435602366013091176764377747215655676661123668183219853077130437397366900877217158419671751423666298896292413492555033652109609704722620664886496620699956322126067273765724547333633741950505670795325735819155221123832661535774131723984810041383011197643742830044214889980601517631892097060999846424496496560630521283855791862736386991224501005221606641639474244889293210957751073121402655324191371909956462507137478997327688269761223303100751246731464989671194628980641317202662876314049493001685436765813848200722771883000333173398959120702725755057572505215587572092510061410135314442320209628953104373458291971587716753848023077245079546631348401834824416142305144268427465394003572888563801948958634111762394317475318349506108800415096505159873393928407278643048877730083435119911180012975484022436153933661250488357662681727384390541065977073834345569991422492397571742588303227111564352662147637869429501242786337054790985975102835517354092866311362783504046304160412586274523244111335189774467103234168000614432480043596837248270762153613228311645426066064670807124518114397708564134757039638200895781701341746661661359762211146072919718732787673501398157575654271103146258740186856336473905748612274784192772336247955963664332107228928104714280788132309142953060132179408067456815966484704770078701261775429194233438331557752293792971849019679174348403109997342372529283227229708947417493161013756733361479260554471192987487598325157941159182976237675485964248955047769779793339622795201638077663614693421626661960952313233928752224534718495197201834750686657874057597009840461235879645320978340833254389491069692001795041822143824446791103301388272696967352771317394773814704966160625202191524911345196384813166051518015727248506152644335459081920102904367098750968602534362579170717375587393661402341547210482963376332426965230807976654761805211427123845430195913767878393509916006757348156388374918685195740381223906597353885194768622360598068070294865428998473256697112649932446600220650949691506455768060406192315051679074556110501918783830066348126638261359896314576050449636209082218067334747326374659976651979745365047081759435161302213920909640777270216059038745317955450425387852420147559811755564864680640719275033438063228571541575627543246924841311805290303461554525753480169958006157352258101561631738387474316961174923317499901238667206392349228711988936777442934077751211431230264915450080245280588339822922317279756158429332535071903735983194453478482076501833763317341297621426133001536453039882355972215562088084250736124629105945662034434714365838037492649461821433206243386321848281860344050386433993287697573895273843774539149919673780829317519455839174684056830666314858175799026940732682535875445625265385677567840518778486831210642677280551478395276691894027762394222567844374437146396990252292482121544072144815240051268855371664989117146753547335782329540445300852789030434714700165857633623151554489457821359727955952078197841338318633503054422146556347514314466494287775307527712347677361544013514033865947361050992424340222546721218179038107667207095942230036935821965768955057031083210741519888963640862016893165538644216046118308514907734663834319285647567443443894250981433026669335341322569241223146356102187838319478611501250926126352309352742851562539066625034053641030469062012869725064073968722537330142084186471962932712513693180595212576181036882322911017700055529535990462979248564134987629539034290426302170269653502400940720496525180812717443992016120619832289277451253728085157384060808477677958321518333670785473835211504841399808196911383185927935228137461826884645901461206266464273633936392512498589382084281043060345553101852717818890808742417808199385898205832316533227225313958941921078431941785354937755826066109757248187511785617690583014250715152141674386480279046065266589115603889823045804737278558987670728580121542373150943538292917126815520422687987931403455586003967603906791860962436219415854774096294677316094912038983145411843728175087879073815734661621819569799891512425399381260875360251678312054962009806777254753891884307049624455067899382138676133934956576863668075353725410724251443325107148387807957206521915968713387312176803685587029370443686412000151661892211337769273584383479419474771057922175013840284442083451739189319743779080781361299630598105241593357651636503328858071695688952125221034663674393418318197438744935224790733389301720639889066473192936459079700135023768207817283949668658237623543068843375682018296700904444191695965678299886654929137679703029602237343803719080172359701538761061339518616946121997778931923676118412996433290540114563157620557368835411093317622463266168001739608187428029448880079395981090891124589982893752497751948448221331163649135020291047145176009484991541260725004527689530299675180501906470829368346441131797159528879075491498005513777773748665944228004491897449755821974495414144179753602155537855149199921619772804033992543178472557928772954398429726541882481288222781513258325797530546832517406174198800620673608042666845733077562270212050073295317692598474139818299119316155754539580548353543730226649252406419199538444116967897787177270326667066029293749213490417348091456715331968352430622050640406365741185938656556700539283202113728891636915173615424845931918985450046454395519326917982461451973682252208215339320670297808922440762477227509408045605509707026216274991099274743126920642561013167160445320575564720773476873623087010827160000705613625548990766511536741076521188447195951985198865005526560962438927603826443027568488049840837960781941521797193157652576548337212720977877770686011582873428622092045127856776119587987084564214758612844456169848703239050230428451630169629250080571166553361118531890083650033352437388598210759162346772724227059609569883656090604498571060092743463569046522946990614771389430984137104845924687558005721609529570463810560892346620517782770543961756527853582425238550071758763560817447331916442784715703826444467102053239504111539200788324970918184179466981965384914070747405259579974210204000143411971366171285393501763084455285453454967182890246981448803307823490096790276571168693696042911951460278866857569825026392482603936732750773137422609572566277779068611372461061157627773547473155648347432371406627929920934892873091440779412370956104053354767163750178855044889280753020571495808520519115006820409653982509121357527812047514556966773373905094577470601784206404341475482273319265051393360930780242340777024404103105713499590638219136748246120637299672894217562610560375713765951696615001696776189597457897600716317855601625805603263177120183365172070269734885734671548529272876790044275254292294257335147566769256418456709245806639867733867166011714866145952302513594312495151943050358740417687089398705765501642506321756935989453317621849681428258227378492147638687658742497251850879777892339529992607838079259517848827247319645566186269141778559066941738343795614593103521992608814292808691676809103632204891556558049906569094727435955734084890395204342868148618896707020511211756925659211485902554434763150479571404356057098093988577664889556498026630555540475151435438653831710382795752466673553641520221327644228942194991143072116325321056368339590935752760538577095825480924653268334896556314680940009260501605007243058933551466289898186543163738135169750305964187165287788551558123930915799107543838364768110937068766468529832132584063400460232367365117736132479265707304694998586772380966600759392103165459567362553043180387034749626346257233305150240087426775610441277087440709852534183760431638268841347550486351327654067057142357634217514230112371780812264905010891396841399028937014080804051251071289098006548279350814336307545978872490669349278666582908039535967914666873672335174592220759626272524345686941145995905658692516698931026383871879238780865027398461778477895356586270053763019692511033238201821227164964797488903874876626760172198516260126154745389092114628008128646354580017354961020532017685898969388727774233200163983888179890534098052038361966983459711822637262197944222928173470656608942567566735894372207448613922661359381638515800965336493146982175351770079726692593553218802380106784550546458523741180493802466391029240603755035997478002766642375944116383985298996654007220482008460776334238693702019993163979200160656183252204667514361542329456462007976104221472511146179462967099417977182471545344338223943092797950765138446746570197400591353446996198474205369376813122487205563322512414489070158425291302172158247183885599325085156263809576878800367810822975656453158765156115939513694334659409829657641731887026054496277086898902911642881054861393092183900286596287235542366710658056004548155413463944976433482610451572666964363890772574183039999984963186380815002179345009049396979495121084015109847716120643632611967697635582752553459121346864396912016036649117519538484504323084345909462795269619651312943500207389060017800174779914767014878684084554132813969056111759777669750096045223092530677693826352656582568439627860897633270554254233374308160137619051240517255769950005665866995238610438945446830709014820680265225368930163828984990713084657513389892566131265217436444830001285951109204833745254912860817232155275021369949254074403034977725020096316318964929690962179558834686388961734458260783182431754227933450882350679806792625052165864108416500562605470757108503152571505327643623408551221099331653156373555092086394102964706704281269832636620138635622795670541840826599072213934586630326671639086130420498736826383592200794505411991703100862854268833609078532325540149425807853556360585586770842895593610888587417543553744668470932442873971737546290738403938048583849855445858631452773563811114311602212833085760949568855007980734587434195173158541855534199456379205660339348092579671954425615593526355170709858476638303290991607309373656765489681336780921084948669287322756585499447614130249545071090788657492768272063290660024778023664082953183204790491581039657686129994884829080833490274217716230748758156427258629249909466295949338484271048449384156818988107963616358695957200488753955308847789230255298624296349470785034308597135158585823128638422891599049864636240140147208766997709786221849013363538095269385007154489047877075247793320558485854853097847859920401275010476263815501510024352458859545263716053347879026908534234497094049023326678067481603194940221174551273314269559186302156701943882689833593021353736266563786589851484584176460458272835903374841386297735518161415467798176040228235790563068397161482217042113117682215310748134115218075774329308458547549929432296995167274533573660043642016020151225322790452900340908112276620070820359458668835047675538261523798883243572184672746311405628127825812067247103307142411363156024530314428646050707687541562632245998432370138362200242148331777917411131445892039646574988705029748715386338640303310840731453719657996879084754379018526577507008359956086046397541727193147747526379025929975104983998911832751773369591284245098231274105666979234013531924507087303380364647574941459967305963710682635659587401555128943864938879355458341276470287336580386700146386365748886100199375242694654330558911038282206388566439475627947311368944413182424406550783713817504306842776782174248569026709834652757392816832143851593821373458319373933811699018209157488504813773389062340452499199193733668785458559587783450130554110502981396928247123622646026445962238940973218842384581916534736777675789092509930556066536975847039556415193824777221508953896684911766671732362921659005650799191236828938778293645291189533212291628062217046078680465055165670097430117967643947340584586618780254679863515781877730083414540382268092882258128309443506931498584520879807085712671800442990559885445811513852776919425493963968791812704457594344382925171432488683925422492421092415951392331924921823149878235362991460490142336789320808225394314296923633310168263410795273050389488089287315866014535507229725338591448010645169910114143916016248647760735045891772058816237460370028630204814857687883119340173719071833585588709785867172919553253393983742608654214505235842269296833105239770561348555590644895013145009271913917378219777937539669518451189586683186583644163558560528826396487525916318237481322205443780724710521665763480834182021953345177712594835056932242715729310304177835554376449707121793935712016359327421586297355044585979997324347766133713097958415217588517359916080833681534907719627924061638643943335059947604733447892103886554228827738021314721237951886326235361

def G : List (List ℕ) := parse 5456 (digs 20000 BIG)

def checkAll : Bool :=
  (G.flatten.length == 10000) && G.flatten.all (fun x => decide (x < 10000)) &&
  chainB K G.flatten &&
  G.all (fun g => !g.isEmpty &&
    g.all (fun x => C x == C (g.headD 0) && nastepny x == nastepny (g.headD 0))) &&
  chainB (fun g => C (g.headD 0)) G &&
  ((G.filter (fun g => g.length == 1)).flatten.length == 3407)

set_option maxRecDepth 100000 in
theorem cert : checkAll = true := by decide +kernel


lemma cert_parts :
    G.flatten.length = 10000 ∧ (∀ x ∈ G.flatten, x < 10000) ∧
    G.flatten.Pairwise (fun a b => K a < K b) ∧
    (∀ g ∈ G, g ≠ [] ∧ ∀ x ∈ g, C x = C (g.headD 0) ∧ nastepny x = nastepny (g.headD 0)) ∧
    G.Pairwise (fun g g' => C (g.headD 0) < C (g'.headD 0)) ∧
    ((G.filter (fun g => g.length = 1)).flatten).length = 3407 := by
  have h := cert
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, chainB_pairwise K _ h3, fun g hg => ⟨(h4 g hg).1, fun x hx => ?_⟩,
    chainB_pairwise _ _ h5, ?_⟩
  · have := (h4 g hg).2 x hx
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  · have hf : (fun g : List ℕ => g.length == 1) = (fun g => decide (g.length = 1)) := by
      funext g; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [hf] at h6; exact h6

lemma flat_nodup : G.flatten.Nodup :=
  cert_parts.2.2.1.imp fun h => fun he => (ne_of_lt h) (by rw [he])

lemma mem_flat (s : ℕ) (hs : s < 10000) : s ∈ G.flatten := by
  have hsub : G.flatten.toFinset ⊆ Finset.range 10000 := by
    intro x hx
    exact Finset.mem_range.2 (cert_parts.2.1 x (List.mem_toFinset.1 hx))
  have hcard : (Finset.range 10000).card ≤ G.flatten.toFinset.card := by
    rw [List.toFinset_card_of_nodup flat_nodup, cert_parts.1, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hs)

lemma same_group {g g' : List ℕ} (hg : g ∈ G) (hg' : g' ∈ G) {x y : ℕ} (hx : x ∈ g) (hy : y ∈ g')
    (hxy : C x = C y) : g = g' := by
  by_contra hne
  have hpw : G.Pairwise (fun g g' => C (g.headD 0) ≠ C (g'.headD 0)) :=
    cert_parts.2.2.2.2.1.imp fun h => ne_of_lt h
  have : Std.Symm (fun g g' : List ℕ => C (g.headD 0) ≠ C (g'.headD 0)) :=
    ⟨fun _ _ h => Ne.symm h⟩
  have hR := hpw.forall hg hg' hne
  apply hR
  rw [← (cert_parts.2.2.2.1 g hg).2 x hx |>.1, ← (cert_parts.2.2.2.1 g' hg' |>.2 y hy).1, hxy]

lemma bound (x : ℕ) (g : List ℕ) (hg : g ∈ G) (hx : x ∈ g) : x < 10000 :=
  cert_parts.2.1 x (List.mem_flatten.2 ⟨g, hg, hx⟩)

end P2.MS

open P2.MS in
/-- II-08.13 (model wierny rozdz. 5): generator środkowego kwadratu na czterech cyfrach,
obserwator widzi tylko parzystość. Po 30 odczytach jednoznacznie rozpoznaje dokładnie 3407
z 10 000 stanów startowych, a mimo to bit w chwili 30 przewiduje dla wszystkich 10 000. -/
theorem II_08_13_petla :
    ((Finset.range 10000).filter fun s =>
        ∀ s' ∈ Finset.range 10000, odczyty s' = odczyty s → s' = s).card = 3407 ∧
    ∀ s ∈ Finset.range 10000, ∀ s' ∈ Finset.range 10000,
        odczyty s = odczyty s' → nastepny s = nastepny s' := by
  obtain ⟨_, _, _, hgrp, _, hcnt⟩ := cert_parts
  constructor
  · set S1 := (G.filter (fun g => g.length = 1)).flatten
    have hS1nd : S1.Nodup :=
      flat_nodup.sublist (List.Sublist.flatten (List.filter_sublist))
    have hmemS1 : ∀ s, s ∈ S1 ↔ ∃ g ∈ G, g.length = 1 ∧ s ∈ g := by
      intro s
      simp only [S1, List.mem_flatten, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨g, ⟨hg, hl⟩, hs⟩; exact ⟨g, hg, hl, hs⟩
      · rintro ⟨g, hg, hl, hs⟩; exact ⟨g, ⟨hg, hl⟩, hs⟩
    have hset : ((Finset.range 10000).filter fun s =>
        ∀ s' ∈ Finset.range 10000, odczyty s' = odczyty s → s' = s) = S1.toFinset := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, hmemS1]
      constructor
      · rintro ⟨hs, huniq⟩
        obtain ⟨g, hg, hsg⟩ := List.mem_flatten.1 (mem_flat s hs)
        refine ⟨g, hg, ?_, hsg⟩
        have hgnd : g.Nodup := (List.nodup_flatten.1 flat_nodup).1 g hg
        have hall : ∀ y ∈ g, y = s := by
          intro y hy
          apply huniq y (bound y g hg hy)
          rw [odczyty_iff, (hgrp g hg).2 y hy |>.1, (hgrp g hg).2 s hsg |>.1]
        have hle : g.length ≤ 1 := by
          rw [← List.toFinset_card_of_nodup hgnd]
          calc g.toFinset.card ≤ ({s} : Finset ℕ).card :=
                Finset.card_le_card fun y hy => by
                  rw [Finset.mem_singleton]; exact hall y (List.mem_toFinset.1 hy)
            _ = 1 := Finset.card_singleton s
        have hpos : 0 < g.length := List.length_pos_of_mem hsg
        omega
      · rintro ⟨g, hg, hl, hsg⟩
        refine ⟨bound s g hg hsg, fun s' hs' he => ?_⟩
        obtain ⟨g', hg', hs'g'⟩ := List.mem_flatten.1 (mem_flat s' hs')
        have := same_group hg' hg hs'g' hsg ((odczyty_iff s' s).1 he)
        subst this
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
        simp only [List.mem_singleton] at hsg hs'g'
        rw [hsg, hs'g']
    rw [hset, List.toFinset_card_of_nodup hS1nd]
    exact hcnt
  · intro s hs s' hs' he
    obtain ⟨g, hg, hsg⟩ := List.mem_flatten.1 (mem_flat s (Finset.mem_range.1 hs))
    obtain ⟨g', hg', hs'g'⟩ := List.mem_flatten.1 (mem_flat s' (Finset.mem_range.1 hs'))
    have := same_group hg hg' hsg hs'g' ((odczyty_iff s s').1 he)
    subst this
    rw [((hgrp g hg).2 s hsg).2, ((hgrp g hg).2 s' hs'g').2]

#print axioms III_09_37_petla
#print axioms III_09_33_naprawa_petla
#print axioms III_09_33_warunkowo_petla
#print axioms II_08_19_ogolnie_petla
#print axioms II_08_21_dirichlet_petla
#print axioms II_08_21_petla
#print axioms III_11_6c_petla
#print axioms III_10_20c_petla
#print axioms III_10_27_petla
#print axioms II_08_13_petla
