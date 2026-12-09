/-
Pętla Lean, partia 3, runda 1 (sprawdzacz).
Pozycje: III-11.17 (definicja modelu Craméra), III-11.18 (π(100 000) = 9 592, w jądrze),
III-11.21 (średnie modelu w oknie 10 000–10 200), RC-3 (reguła 8(N + 1): postać kontrprzykładu
i ponad 60 cyfr), III-12.16, III-12.17 (profil i obrót), IV-13.4 (granica szybkości: stała √2
w ogólności, dwa poziomy z równością π/2), IV-13.11 (rachunek Eulera–Lagrange'a),
IV-13.12b (breather spełnia sine-Gordona; okres; szczyt ⅔ obrotu), IV-13.15 (skalowanie
sztywności), IV-13.20 (znak efektu tła: punktowo i zasadą maksimum; zegary), IV-14.18 (sygnał w modelu minimalnym; CHSH 2√2 przy źródle z całego okręgu i z połowy).
Bez sorry/admit/axiom/native_decide/Float. Liczby niewymierne tylko jako dokładne wyrażenia.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

namespace P3

/-! ## III-11.18: π(100 000) = 9 592 (próbne dzielenie w jądrze) -/
section S1118
open Finset

/-- Próbne dzielenie przez nieparzyste `m, m+2, …`, aż `m·m > p` (paliwo `f`). -/
def tdiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, m => p < m * m
  | f + 1, m => p < m * m || (p % m != 0 && tdiv p f (m + 2))

/-- Szybki test pierwszości (dwójka osobno, potem tylko nieparzyste dzielniki). -/
def pB (p : ℕ) : Bool := p == 2 || (2 ≤ p && p % 2 == 1 && tdiv p p 3)

lemma tdiv_sound (p : ℕ) (hp : p % 2 = 1) : ∀ f m, m % 2 = 1 → tdiv p f m = true →
    ∀ d, m ≤ d → d ∣ p → p < d * d := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd _
    simp only [tdiv, decide_eq_true_eq] at h
    exact lt_of_lt_of_le h (Nat.mul_le_mul hd hd)
  | succ f ih =>
    intro m hm h d hd hdp
    simp only [tdiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact lt_of_lt_of_le h (Nat.mul_le_mul hd hd)
    · rcases Nat.lt_or_ge d (m + 2) with hlt | hge
      · rcases (show d = m ∨ d = m + 1 by omega) with h | h
        · subst h; exact absurd (Nat.mod_eq_zero_of_dvd hdp) h1
        · exfalso
          have h2d : 2 ∣ d := by omega
          have := dvd_trans h2d hdp
          omega
      · exact ih (m + 2) (by omega) h2 d hge hdp

lemma tdiv_complete (p : ℕ) : ∀ f m, 1 ≤ m → (p < m * m ∨ p < m + f) →
    (∀ d, m ≤ d → d ∣ p → p < d * d) → tdiv p f m = true := by
  intro f
  induction f with
  | zero =>
    intro m hm hI _
    simp only [tdiv, decide_eq_true_eq]
    rcases hI with h | h
    · exact h
    · have : m ≤ m * m := Nat.le_mul_self m
      omega
  | succ f ih =>
    intro m hm hI H
    simp only [tdiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : p < m * m
    · exact Or.inl hlt
    · right
      refine ⟨fun h0 => hlt (H m le_rfl (Nat.dvd_of_mod_eq_zero h0)), ?_⟩
      apply ih (m + 2) (by omega) (Or.inr (by omega))
      intro d hd hdp
      exact H d (by omega) hdp

lemma pB_iff (p : ℕ) : pB p = true ↔ p.Prime := by
  simp only [pB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨⟨h2, hodd⟩, ht⟩)
    · exact Nat.prime_two
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
      have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
      rcases Nat.lt_or_ge m 3 with h | h
      · have : m = 2 := by omega
        subst this
        omega
      · have := tdiv_sound p hodd p 3 rfl ht m h hdvd
        omega
  · intro hp
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
      refine ⟨⟨hp.two_le, hodd⟩, ?_⟩
      apply tdiv_complete p p 3 (by norm_num) (Or.inr (by omega))
      intro d hd hdp
      rcases (Nat.dvd_prime hp).1 hdp with rfl | rfl
      · omega
      · have := hp.two_le
        nlinarith

/-- Liczba `n ∈ [a, a + k)`, dla których test `pB` daje „pierwsza”. -/
def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt a k + if pB (a + k) then 1 else 0

lemma cnt_eq (a k : ℕ) : cnt a k = Nat.count (fun n => (a + n).Prime) k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => simp only [cnt, Nat.count_succ, ih, pB_iff]

lemma cnt_add (a k l : ℕ) : cnt a (k + l) = cnt a k + cnt (a + k) l := by
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    rw [← add_assoc, cnt, ih, cnt, add_assoc, add_assoc]

lemma cnt_split (a k l n b : ℕ) (hn : n = k + l) (hb : b = a + k) :
    cnt a n = cnt a k + cnt b l := by
  subst hn hb; exact cnt_add a k l

lemma b0 : cnt 0 10000 = 1229 := by decide +kernel
lemma b1 : cnt 10000 10000 = 1033 := by decide +kernel
lemma b2 : cnt 20000 10000 = 983 := by decide +kernel
lemma b3 : cnt 30000 10000 = 958 := by decide +kernel
lemma b4 : cnt 40000 10000 = 930 := by decide +kernel
lemma b5 : cnt 50000 10000 = 924 := by decide +kernel
lemma b6 : cnt 60000 10000 = 878 := by decide +kernel
lemma b7 : cnt 70000 10000 = 902 := by decide +kernel
lemma b8 : cnt 80000 10000 = 876 := by decide +kernel
lemma b9 : cnt 90000 10000 = 879 := by decide +kernel
lemma b10 : cnt 100000 1 = 0 := by decide +kernel

/-- **III-11.18** „Do 100 000 jest 9 592 liczb pierwszych.” Pełny dowód w jądrze
(próbne dzielenie blokami po 10 000 liczb). -/
theorem III_11_18_petla : Nat.primeCounting 100000 = 9592 := by
  have h : Nat.primeCounting 100000 = cnt 0 100001 := by
    rw [cnt_eq, Nat.primeCounting, Nat.primeCounting']
    simp
  rw [h, cnt_split 0 10000 90001 _ 10000 (by norm_num) (by norm_num),
    cnt_split 10000 10000 80001 _ 20000 (by norm_num) (by norm_num),
    cnt_split 20000 10000 70001 _ 30000 (by norm_num) (by norm_num),
    cnt_split 30000 10000 60001 _ 40000 (by norm_num) (by norm_num),
    cnt_split 40000 10000 50001 _ 50000 (by norm_num) (by norm_num),
    cnt_split 50000 10000 40001 _ 60000 (by norm_num) (by norm_num),
    cnt_split 60000 10000 30001 _ 70000 (by norm_num) (by norm_num),
    cnt_split 70000 10000 20001 _ 80000 (by norm_num) (by norm_num),
    cnt_split 80000 10000 10001 _ 90000 (by norm_num) (by norm_num),
    cnt_split 90000 10000 1 _ 100000 (by norm_num) (by norm_num),
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
end S1118

/-! ## III-11.17 i III-11.21: model Craméra -/
section S1121
open Real Finset

theorem III_11_17_petla : 1 < 1 / Real.log 2 ∧ ∀ n : ℕ, 3 ≤ n → 0 < 1 / Real.log n ∧ 1 / Real.log n < 1 := by
  have h2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by rw [lt_div_iff₀ h2p]; linarith, fun n hn => ?_⟩
  have h3 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  exact ⟨by positivity, by rw [div_lt_one (by linarith)]; exact h3⟩


/-- Średnia liczba kresek modelu Craméra w zbiorze `s` (liniowość wartości oczekiwanej). -/
noncomputable def oczek (s : Finset ℕ) : ℝ := ∑ n ∈ s, 1 / Real.log n

lemma logL : (46 / 5 : ℝ) < Real.log 10000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp (46 / 5) ^ 5 = Real.exp 1 ^ 46 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 46 < (2.7182818286 : ℝ) ^ 46 := by
    gcongr
  have h3 : (2.7182818286 : ℝ) ^ 46 < 10000 ^ 5 := by norm_num
  by_contra hc; push_neg at hc
  have : (10000 : ℝ) ^ 5 ≤ Real.exp (46 / 5) ^ 5 := by gcongr
  linarith

lemma logU : Real.log 10200 < (37 / 4 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h1 : Real.exp (37 / 4) ^ 4 = Real.exp 1 ^ 37 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 37 < Real.exp 1 ^ 37 := by gcongr
  have h3 : (10200 : ℝ) ^ 4 < (2.7182818283 : ℝ) ^ 37 := by norm_num
  by_contra hc; push_neg at hc
  have : Real.exp (37 / 4) ^ 4 ≤ (10200 : ℝ) ^ 4 := by gcongr
  linarith

lemma okno (s : Finset ℕ) (hs : s ⊆ Icc 10000 10200) (hne : s.Nonempty) :
    (s.card : ℝ) / (37 / 4) < oczek s ∧ oczek s < (s.card : ℝ) / (46 / 5) := by
  have hn : ∀ n ∈ s, (46 / 5 : ℝ) < Real.log n ∧ Real.log n < 37 / 4 := by
    intro n hn
    have h := mem_Icc.mp (hs hn)
    have h1 : (10000 : ℝ) ≤ n := by exact_mod_cast h.1
    have h2 : (n : ℝ) ≤ 10200 := by exact_mod_cast h.2
    exact ⟨lt_of_lt_of_le logL (Real.log_le_log (by norm_num) h1),
      lt_of_le_of_lt (Real.log_le_log (by linarith) h2) logU⟩
  unfold oczek
  constructor
  · have : (s.card : ℝ) / (37 / 4) = ∑ n ∈ s, 1 / (37 / 4 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [this]
    apply Finset.sum_lt_sum_of_nonempty hne
    intro n hn'
    obtain ⟨h1, h2⟩ := hn n hn'
    exact one_div_lt_one_div_of_lt (by linarith) h2
  · have : (s.card : ℝ) / (46 / 5) = ∑ n ∈ s, 1 / (46 / 5 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [this]
    apply Finset.sum_lt_sum_of_nonempty hne
    intro n hn'
    obtain ⟨h1, h2⟩ := hn n hn'
    exact one_div_lt_one_div_of_lt (by norm_num) h1

set_option linter.constructorNameAsVariable false in
theorem III_11_21_petla :
    ((Icc 10000 10200).filter Nat.Prime).card = 23 ∧
    (∀ p ∈ (Icc 10000 10200).filter Nat.Prime, Odd p) ∧
    21 < oczek (Icc 10000 10200) ∧ oczek (Icc 10000 10200) < 22 ∧
    (248 / 100 : ℝ) < oczek ((Icc 10000 10200).filter Nat.Prime) ∧
      oczek ((Icc 10000 10200).filter Nat.Prime) < 5 / 2 ∧
    (109 / 10 : ℝ) < oczek ((Icc 10000 10200).filter Even) ∧
      oczek ((Icc 10000 10200).filter Even) < 11 := by
  have c1 : (Icc 10000 10200).card = 201 := by simp
  have c2 : ((Icc 10000 10200).filter Nat.Prime).card = 23 := by
    rw [Finset.filter_congr (fun x _ => (pB_iff x).symm)]
    decide +kernel
  have c3 : ((Icc 10000 10200).filter Even).card = 101 := by decide +kernel
  have n1 : (Icc 10000 10200).Nonempty := ⟨10000, by simp⟩
  have n2 : ((Icc 10000 10200).filter Nat.Prime).Nonempty := by
    rw [← Finset.card_pos, c2]; norm_num
  have n3 : ((Icc 10000 10200).filter Even).Nonempty := by
    rw [← Finset.card_pos, c3]; norm_num
  obtain ⟨a1, b1⟩ := okno _ subset_rfl n1
  obtain ⟨a2, b2⟩ := okno _ (filter_subset _ _) n2
  obtain ⟨a3, b3⟩ := okno _ (filter_subset _ _) n3
  rw [c1] at a1 b1; rw [c2] at a2 b2; rw [c3] at a3 b3
  push_cast at a1 b1 a2 b2 a3 b3
  generalize oczek (Icc 10000 10200) = A at *
  generalize oczek ((Icc 10000 10200).filter Nat.Prime) = B at *
  generalize oczek ((Icc 10000 10200).filter Even) = C at *
  refine ⟨c2, ?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  intro p hp
  have h := mem_filter.mp hp
  have hp2 : p ≠ 2 := by
    rintro rfl; have := (mem_Icc.mp h.1).1; omega
  exact h.2.odd_of_ne_two hp2

end S1121

/-! ## RC-3: reguła 8(N + 1) -/
section SRC3
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def sigmaStar (N : ℕ) : ℕ := ∑ d ∈ N.divisors.filter (fun d => ¬ 4 ∣ d), d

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

lemma sum4 (k : ℕ) :
    ∑ d ∈ (4 * k).divisors.filter (fun d => 4 ∣ d), d = 4 * σ 1 k := by
  rw [sigma_one_apply, Finset.mul_sum]
  by_cases hk : k = 0
  · subst hk; simp
  have e : (4 * k).divisors.filter (fun d => 4 ∣ d)
      = k.divisors.map ⟨(4 * ·), fun a b h => by simpa using h⟩ := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hd, _⟩, ⟨e, rfl⟩⟩
      exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left (by norm_num)).1 hd, hk⟩, rfl⟩
    · rintro ⟨e, ⟨he, _⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 4 he, by omega⟩, dvd_mul_right 4 e⟩
  rw [e, sum_map]
  rfl

lemma sstar_add (k : ℕ) : sigmaStar (4 * k) + 4 * σ 1 k = σ 1 (4 * k) := by
  rw [← sum4 k, sigmaStar, sigma_one_apply, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

lemma sstar_not4 (N : ℕ) (h4 : ¬ 4 ∣ N) : sigmaStar N = σ 1 N := by
  have hfilter : N.divisors.filter (fun d => ¬ 4 ∣ d) = N.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd h4d
    exact h4 (dvd_trans h4d (Nat.dvd_of_mem_divisors hd))
  rw [sigmaStar, hfilter, sigma_one_apply]

lemma g2 (n : ℕ) : ∑ k ∈ range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

lemma sigma_two_pow (n : ℕ) : σ 1 (2 ^ n) + 1 = 2 ^ (n + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]; exact g2 (n + 1)

/-- `σ*(2ᵃ·m) = σ(m)` dla `a = 0` i `3·σ(m)` dla `a ≥ 1` (m nieparzyste). -/
lemma sstar_formula (a m : ℕ) (hm : Odd m) :
    sigmaStar (2 ^ a * m) = if a = 0 then σ 1 m else 3 * σ 1 m := by
  have hm2 : ¬ 2 ∣ m := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hm
  have hcop : ∀ b, Nat.Coprime (2 ^ b) m := fun b =>
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm2)
  rcases a with _ | _ | a
  · simp only [pow_zero, one_mul, ite_true]
    exact sstar_not4 m (fun h => hm2 (dvd_trans (by norm_num) h))
  · simp only [zero_add, pow_one, one_ne_zero, ite_false]
    rw [sstar_not4 _ (by omega)]
    have := isMultiplicative_sigma.map_mul_of_coprime (f := σ 1) (hcop 1)
    rw [pow_one] at this
    rw [this]
    have h2 : σ 1 2 = 3 := by have := sigma_two_pow 1; norm_num at this; omega
    rw [h2]
  · simp only [show a + 1 + 1 ≠ 0 by omega, ite_false]
    have e : 2 ^ (a + 1 + 1) * m = 4 * (2 ^ a * m) := by ring
    have hA := sstar_add (2 ^ a * m)
    rw [← e, isMultiplicative_sigma.map_mul_of_coprime (hcop _),
      isMultiplicative_sigma.map_mul_of_coprime (hcop _)] at hA
    have g1 := sigma_two_pow a
    have g3 := sigma_two_pow (a + 1 + 1)
    have hG : σ 1 (2 ^ (a + 1 + 1)) = 4 * σ 1 (2 ^ a) + 3 := by
      have : 2 ^ (a + 1 + 1 + 1) = 4 * 2 ^ (a + 1) := by ring
      omega
    rw [hG] at hA
    have : sigmaStar (2 ^ (a + 1 + 1) * m) + 4 * (σ 1 (2 ^ a) * σ 1 m)
        = 3 * σ 1 m + 4 * (σ 1 (2 ^ a) * σ 1 m) := by rw [hA]; ring
    exact Nat.add_right_cancel this

lemma geom_odd_mod (p : ℕ) (hp : p % 2 = 1) (n : ℕ) : (∑ k ∈ range n, p ^ k) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]; omega

lemma sigma_prod (m : ℕ) (hm0 : m ≠ 0) :
    σ 1 m = ∏ q ∈ m.primeFactors, σ 1 (q ^ m.factorization q) := by
  rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hm0,
    Finsupp.prod, Nat.support_factorization]

/-- Gdy `m` nieparzyste i `σ(m)` nieparzyste, każdy wykładnik w rozkładzie `m` jest parzysty. -/
lemma exps_even (m : ℕ) (hm : Odd m) (hs : Odd (σ 1 m)) :
    ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
  intro p hp
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · subst h; exact absurd (Nat.odd_iff.1 hm) (by omega)
    · exact h
  have hd : 2 ∣ σ 1 (p ^ m.factorization p) := by
    rw [sigma_one_apply_prime_pow hpp]
    apply Nat.dvd_of_mod_eq_zero
    rw [geom_odd_mod p hp2]
    obtain ⟨k, hk⟩ := hodd
    omega
  have h2 : 2 ∣ σ 1 m := by
    rw [sigma_prod m hm0]
    exact dvd_trans hd (dvd_prod_of_mem _ hp)
  exact (Nat.not_even_iff_odd.2 hs) (even_iff_two_dvd.2 h2)

lemma square_of_exps (m : ℕ) (hm0 : m ≠ 0) (he : ∀ p ∈ m.primeFactors, Even (m.factorization p)) :
    IsSquare m ∧ (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m := by
  have hm : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
  constructor
  · refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    rw [← prod_mul_distrib]
    conv_lhs => rw [hm]
    apply prod_congr rfl
    intro p hp
    rw [← pow_add]
    congr 1
    obtain ⟨k, hk⟩ := he p hp
    omega
  · rw [← prod_pow]
    conv_rhs => rw [hm]
    apply prod_le_prod
    intro p hp
    apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
    obtain ⟨k, hk⟩ := he p hp
    have : m.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    omega

/-- `σ(m)/m ≤ ∏_{p ∣ m} p/(p − 1)`. -/
lemma sigma_div_le (m : ℕ) (hm0 : m ≠ 0) :
    (σ 1 m : ℚ) / m ≤ ∏ p ∈ m.primeFactors, (p : ℚ) / (p - 1) := by
  have hm : (m : ℚ) = ∏ p ∈ m.primeFactors, ((p : ℚ) ^ m.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]; push_cast; rfl
  rw [sigma_prod m hm0, hm]
  push_cast
  rw [← prod_div_distrib]
  apply prod_le_prod₀
  · intro p hp
    apply div_nonneg <;> positivity
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : (1 : ℚ) < p := by exact_mod_cast hpp.one_lt
    rw [sigma_one_apply_prime_pow hpp]
    push_cast
    set e := m.factorization p
    have hg := geom_sum_mul (p : ℚ) (e + 1)
    have hpe : (0 : ℚ) < (p : ℚ) ^ e := by positivity
    rw [div_le_div_iff₀ hpe (by linarith)]
    have : (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ (e + 1) := by
      rw [hg]; linarith
    calc (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ (e + 1) := this
      _ = p * p ^ e := by ring

/-- Pierwsze od 5 do 79 (jest ich 20). -/
lemma Q_explicit : (Icc 5 79).filter Nat.Prime
    = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79} := by
  rw [Finset.filter_congr (fun x _ => (pB_iff x).symm)]
  decide +kernel

/-- `p/(p − 1)`: o ile pierwsza `p` może najwyżej pomnożyć `σ(m)/m`. -/
noncomputable def fq (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

lemma fq_pos (p : ℕ) (hp : 2 ≤ p) : 0 < fq p := by
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold fq; apply div_pos <;> linarith

lemma Q_fq : (∏ p ∈ (Icc 5 79).filter Nat.Prime, fq p) * (78 / 79) < 8 / 3 := by
  rw [Q_explicit]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton, fq]
  norm_num

lemma Q_big : 10 ^ 60 < 8 * (∏ p ∈ (Icc 5 79).filter Nat.Prime, p) ^ 2 := by
  rw [Q_explicit]
  decide +kernel

/-- Zbiór `P` pierwszych `≥ 5` z `∏ p/(p − 1) > 8/3` ma iloczyn co najmniej `∏_{5 ≤ p ≤ 79} p`. -/
lemma key_Q (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hf : 8 / 3 < ∏ p ∈ P, fq p) :
    ∏ p ∈ (Icc 5 79).filter Nat.Prime, p ≤ ∏ p ∈ P, p := by
  set Q := (Icc 5 79).filter Nat.Prime with hQ
  have bigP : ∀ p ∈ P \ Q, 83 ≤ p := by
    intro p hp
    rw [mem_sdiff] at hp
    obtain ⟨hpr, h5⟩ := hP p hp.1
    by_contra hlt
    have : p ∈ Q := by
      rw [hQ, mem_filter, mem_Icc]
      refine ⟨⟨h5, ?_⟩, hpr⟩
      by_contra h79
      have h1 : 80 ≤ p := by omega
      have h2 : p ≤ 82 := by omega
      interval_cases p <;> norm_num at hpr
    exact hp.2 this
  have smallQ : ∀ q ∈ Q \ P, 5 ≤ q ∧ q ≤ 79 := by
    intro q hq
    rw [mem_sdiff, hQ, mem_filter, mem_Icc] at hq
    exact hq.1.1
  by_cases hij : (Q \ P).card ≤ (P \ Q).card
  · rw [← prod_inter_mul_prod_sdiff Q P, ← prod_inter_mul_prod_sdiff P Q, inter_comm Q P]
    apply Nat.mul_le_mul_left
    calc ∏ q ∈ Q \ P, q ≤ 79 ^ (Q \ P).card :=
          prod_le_pow_card _ _ _ (fun q hq => (smallQ q hq).2)
      _ ≤ 83 ^ (Q \ P).card := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 83 ^ (P \ Q).card := Nat.pow_le_pow_right (by norm_num) hij
      _ ≤ ∏ p ∈ P \ Q, p := pow_card_le_prod _ _ _ bigP
  · exfalso
    push_neg at hij
    have h1 : ∏ p ∈ P, fq p = (∏ p ∈ P ∩ Q, fq p) * ∏ p ∈ P \ Q, fq p :=
      (prod_inter_mul_prod_sdiff P Q fq).symm
    have h2 : ∏ p ∈ Q, fq p = (∏ p ∈ P ∩ Q, fq p) * ∏ p ∈ Q \ P, fq p := by
      rw [inter_comm]; exact (prod_inter_mul_prod_sdiff Q P fq).symm
    have hB : ∏ p ∈ P \ Q, fq p ≤ (83 / 82 : ℚ) ^ (P \ Q).card := by
      rw [← prod_const]
      apply prod_le_prod₀
      · intro p hp; exact (fq_pos p (by have := bigP p hp; omega)).le
      · intro p hp
        have h83 : (83 : ℚ) ≤ p := by exact_mod_cast bigP p hp
        unfold fq
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
    have hS : (79 / 78 : ℚ) ^ (Q \ P).card ≤ ∏ p ∈ Q \ P, fq p := by
      rw [← prod_const]
      apply prod_le_prod₀
      · intro p _; norm_num
      · intro p hp
        have h5 : (5 : ℚ) ≤ p := by exact_mod_cast (smallQ p hp).1
        have h79 : (p : ℚ) ≤ 79 := by exact_mod_cast (smallQ p hp).2
        unfold fq
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
    have hC : 0 ≤ ∏ p ∈ P ∩ Q, fq p := by
      apply prod_nonneg
      intro p hp
      exact (fq_pos p (by have := (hP p (mem_inter.1 hp).1).2; omega)).le
    have hpow : (83 / 82 : ℚ) ^ (P \ Q).card * (79 / 78) ≤ (79 / 78 : ℚ) ^ (Q \ P).card := by
      calc (83 / 82 : ℚ) ^ (P \ Q).card * (79 / 78)
          ≤ (79 / 78 : ℚ) ^ (P \ Q).card * (79 / 78) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
        _ = (79 / 78 : ℚ) ^ ((P \ Q).card + 1) := by ring
        _ ≤ (79 / 78 : ℚ) ^ (Q \ P).card := pow_le_pow_right₀ (by norm_num) hij
    have hfin : ∏ p ∈ P, fq p ≤ (∏ p ∈ Q, fq p) * (78 / 79) := by
      rw [h1, h2]
      calc (∏ p ∈ P ∩ Q, fq p) * ∏ p ∈ P \ Q, fq p
          ≤ (∏ p ∈ P ∩ Q, fq p) * (83 / 82 : ℚ) ^ (P \ Q).card := by gcongr
        _ ≤ (∏ p ∈ P ∩ Q, fq p) * ((79 / 78 : ℚ) ^ (Q \ P).card * (78 / 79)) := by
            gcongr
            calc (83 / 82 : ℚ) ^ (P \ Q).card
                = (83 / 82 : ℚ) ^ (P \ Q).card * (79 / 78) * (78 / 79) := by ring
              _ ≤ (79 / 78 : ℚ) ^ (Q \ P).card * (78 / 79) := by gcongr
        _ ≤ (∏ p ∈ P ∩ Q, fq p) * (∏ p ∈ Q \ P, fq p) * (78 / 79) := by
            rw [mul_assoc]; gcongr
    have := Q_fq
    rw [← hQ] at this
    linarith

lemma sigma_ge (m : ℕ) (hm0 : m ≠ 0) (hm1 : m ≠ 1) : m + 1 ≤ σ 1 m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 (by omega)
  have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1
  omega

lemma sigma_odd_of (a m : ℕ) (ha : 1 ≤ a) (h : 3 * σ 1 m = 2 ^ a * m + 1) : Odd (σ 1 m) := by
  have he : Even (2 ^ a * m) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right m
  have h3 : Odd (3 * σ 1 m) := by rw [h]; exact he.add_one
  exact (Nat.odd_mul.1 h3).2

/-- **RC-3 (B)** Kontrprzykład wśród wielokrotności 4 miałby `m ≥ (∏_{5 ≤ p ≤ 79} p)²`
i ponad 60 cyfr. -/
theorem RC_3b_petla (a m : ℕ) (ha : 3 ≤ a) (hm : Odd m) (h3 : ¬ 3 ∣ m)
    (h : 3 * σ 1 m = 2 ^ a * m + 1) :
    (∏ p ∈ (Icc 5 79).filter Nat.Prime, p) ^ 2 ≤ m ∧ 10 ^ 60 < 2 ^ a * m := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hs := sigma_odd_of a m (by omega) h
  obtain ⟨_, hrad⟩ := square_of_exps m hm0 (exps_even m hm hs)
  have hP : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hm2 : ¬ 2 ∣ m := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hm
    refine ⟨hpp, ?_⟩
    have h2 := hpp.two_le
    have n2 : p ≠ 2 := by rintro rfl; exact hm2 hpm
    have n3 : p ≠ 3 := by rintro rfl; exact h3 hpm
    have n4 : p ≠ 4 := by rintro rfl; exact hm2 (dvd_trans (by norm_num) hpm)
    omega
  have hf : 8 / 3 < ∏ p ∈ m.primeFactors, fq p := by
    have hq : (3 : ℚ) * σ 1 m = 2 ^ a * m + 1 := by exact_mod_cast h
    have h8 : (8 : ℚ) ≤ 2 ^ a := by
      have : (8 : ℕ) ≤ 2 ^ a := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      exact_mod_cast this
    have hmq : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hlt : (8 / 3 : ℚ) < σ 1 m / m := by
      rw [lt_div_iff₀ hmq]; nlinarith
    exact lt_of_lt_of_le hlt (sigma_div_le m hm0)
  have hk := key_Q _ hP hf
  have hQm : (∏ p ∈ (Icc 5 79).filter Nat.Prime, p) ^ 2 ≤ m :=
    le_trans (Nat.pow_le_pow_left hk 2) hrad
  refine ⟨hQm, ?_⟩
  have h8 : 8 ≤ 2 ^ a := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  calc 10 ^ 60 < 8 * (∏ p ∈ (Icc 5 79).filter Nat.Prime, p) ^ 2 := Q_big
    _ ≤ 2 ^ a * m := Nat.mul_le_mul h8 hQm

/-- **RC-3 (A)** `σ*(N) = N + 1` dokładnie dla pierwszych `N` oraz ewentualnych
kontrprzykładów postaci `2ᵃ·m` (a nieparzyste ≥ 3, m nieparzysty kwadrat bez trójki,
`3σ(m) = 2ᵃm + 1`). -/
theorem RC_3a_petla (N : ℕ) (hN : 1 ≤ N) :
    sigmaStar N = N + 1 ↔ N.Prime ∨ ∃ a m : ℕ, N = 2 ^ a * m ∧ Odd a ∧ 3 ≤ a ∧ Odd m ∧
      IsSquare m ∧ ¬ 3 ∣ m ∧ 3 * σ 1 m = 2 ^ a * m + 1 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N ≠ 0)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  constructor
  · intro h
    rw [sstar_formula a m hm] at h
    split_ifs at h with ha0
    · subst ha0
      left
      simp only [pow_zero, one_mul] at h ⊢
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
      exact Nat.sum_properDivisors_eq_one_iff_prime.1 (by omega)
    · rcases Nat.lt_or_ge a 2 with ha | ha
      · have ha1 : a = 1 := by omega
        subst ha1
        left
        by_cases hm1 : m = 1
        · subst hm1; norm_num
        · exfalso
          have := sigma_ge m hm0 hm1
          rw [pow_one] at h
          omega
      · right
        have hs := sigma_odd_of a m (by omega) h
        have hsq := (square_of_exps m hm0 (exps_even m hm hs)).1
        have h3 : ¬ 3 ∣ m := by
          intro h3
          have h3' : 3 ∣ 2 ^ a * m := Dvd.dvd.mul_left h3 _
          generalize 2 ^ a * m = X at h h3'
          omega
        have hm3 : m % 3 = 1 := by
          obtain ⟨r, hr⟩ := hsq
          have hr3 : ¬ 3 ∣ r := fun hd => h3 (hr ▸ Dvd.dvd.mul_right hd r)
          have : r % 3 = 1 ∨ r % 3 = 2 := by omega
          rw [hr, Nat.mul_mod]
          rcases this with h1 | h1 <;> rw [h1]
        have hao : Odd a := by
          rcases Nat.even_or_odd a with ⟨b, hb⟩ | hodd
          · exfalso
            have h4 : 2 ^ a = 4 ^ b := by rw [hb, ← two_mul, pow_mul]; norm_num
            have hx : (4 ^ b * m) % 3 = 1 := by
              rw [Nat.mul_mod, Nat.pow_mod, hm3]; norm_num
            rw [h4] at h
            generalize 4 ^ b * m = X at h hx
            omega
          · exact hodd
        refine ⟨a, m, rfl, hao, ?_, hm, hsq, h3, h⟩
        obtain ⟨k, hk⟩ := hao
        omega
  · rintro (hp | ⟨a', m', he, hao, ha3, hmo, hsq, h3, heq⟩)
    · exact sigmaStar_prime _ hp
    · rw [he, sstar_formula a' m' hmo, if_neg (by omega), heq]
end SRC3

/-! ## III-12.16 i III-12.17: profil i obrót -/
section S12
open Real MeasureTheory

/-! III-12.16 -/
theorem III_12_16_petla (ω : ℝ) (hω : ω ≠ 0) (f : ℝ → ℂ)
    (h : ∀ᵐ u ∂volume, Complex.exp ((ω * u : ℝ) * Complex.I) * f u = f u) :
    ∀ᵐ u ∂volume, f u = 0 := by
  have hZ : (volume {u : ℝ | Complex.exp ((ω * u : ℝ) * Complex.I) = 1}) = 0 := by
    apply Set.Countable.measure_zero
    apply (Set.countable_range (fun n : ℤ => 2 * π * n / ω)).mono
    intro u hu
    simp only [Set.mem_setOf_eq] at hu
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hu
    refine ⟨n, ?_⟩
    have h2 : ((ω * u : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring : (n : ℂ) * (2 * π * Complex.I) = (2 * π * n : ℂ) * Complex.I))
      simpa using this
    have h3 : ω * u = 2 * π * n := by exact_mod_cast h2
    field_simp
    linarith
  have hZ' : ∀ᵐ u ∂volume, Complex.exp ((ω * u : ℝ) * Complex.I) ≠ 1 := by
    rw [ae_iff]; simpa using hZ
  filter_upwards [h, hZ'] with u hu hne
  have : (Complex.exp ((ω * u : ℝ) * Complex.I) - 1) * f u = 0 := by rw [sub_mul, hu, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-! III-12.17 -/
noncomputable def F (z : ℂ) : ℂ := 3 + Complex.exp (4 * z) + Complex.exp (-(4 * z))
def uF : Fin 3 → ℝ := ![-4, 0, 4]
def wF : Fin 3 → ℝ := ![1, 3, 1]
noncomputable def NF (δ : ℝ) : ℝ := ∑ j, wF j * Real.exp (δ * uF j)
noncomputable def profil (δ : ℝ) (j : Fin 3) : ℂ := (Real.sqrt (wF j * Real.exp (δ * uF j) / NF δ) : ℂ)
noncomputable def obrot (ω : ℝ) (ψ : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  Complex.exp (ω * uF j * Complex.I) * ψ j

theorem III_12_17_petla (δ ω : ℝ) :
    ∑ j, Complex.normSq (profil δ j) = 1 ∧ ∑ j, Complex.normSq (obrot ω (profil δ) j) = 1 ∧
    ∑ j, star (profil δ j) * obrot ω (profil δ) j = F (δ + ω * Complex.I) / NF δ ∧
    (F (δ + ω * Complex.I) = 0 ↔ ∑ j, star (profil δ j) * obrot ω (profil δ) j = 0) := by
  have hN : 0 < NF δ := by
    unfold NF; simp only [Fin.sum_univ_three, uF, wF]; simp; positivity
  have hr : ∀ j, 0 ≤ wF j * Real.exp (δ * uF j) / NF δ := by
    intro j; fin_cases j <;> simp [wF] <;> positivity
  have hsum : ∑ j, wF j * Real.exp (δ * uF j) / NF δ = 1 := by
    rw [← Finset.sum_div]; exact div_self hN.ne'
  have hnp : ∀ j, Complex.normSq (profil δ j) = wF j * Real.exp (δ * uF j) / NF δ := by
    intro j; unfold profil
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hr j)]
  have hno : ∀ j, Complex.normSq (obrot ω (profil δ) j) = Complex.normSq (profil δ j) := by
    intro j; unfold obrot
    rw [Complex.normSq_mul, show (ω : ℂ) * (uF j : ℂ) * Complex.I = ((ω * uF j : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; ring
  have key : ∀ j, star (profil δ j) * obrot ω (profil δ) j
      = ((wF j * Real.exp (δ * uF j) / NF δ : ℝ) : ℂ) * Complex.exp ((ω : ℂ) * (uF j : ℂ) * Complex.I) := by
    intro j; unfold profil obrot
    rw [Complex.star_def, Complex.conj_ofReal]
    set c := √(wF j * Real.exp (δ * uF j) / NF δ) with hc
    calc (c : ℂ) * (Complex.exp ((ω : ℂ) * (uF j : ℂ) * Complex.I) * (c : ℂ))
        = ((c * c : ℝ) : ℂ) * Complex.exp ((ω : ℂ) * (uF j : ℂ) * Complex.I) := by push_cast; ring
      _ = _ := by rw [hc, Real.mul_self_sqrt (hr j)]
  have hinner : ∑ j, star (profil δ j) * obrot ω (profil δ) j = F (δ + ω * Complex.I) / NF δ := by
    rw [Finset.sum_congr rfl (fun j _ => key j), Fin.sum_univ_three]
    have hN' : ((NF δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [uF, wF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    unfold F
    push_cast
    field_simp
    simp only [← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero]; ring
  refine ⟨?_, ?_, hinner, ?_⟩
  · simp only [hnp]; exact hsum
  · simp only [hno, hnp]; exact hsum
  · rw [hinner]
    constructor
    · intro h; rw [h, zero_div]
    · intro h
      have hN' : ((NF δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      exact (div_eq_zero_iff.mp h).resolve_right hN'

end S12

/-! ## IV-13.4: granica szybkości zmian -/
section S134
open Real

theorem IV_13_4a_petla {ι : Type*} [Fintype ι] (p E : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (t : ℝ) (h0 : ∑ i, (p i : ℂ) * Complex.exp (-(E i * t : ℝ) * Complex.I) = 0) :
    2 ≤ t ^ 2 * ∑ i, p i * (E i - ∑ j, p j * E j) ^ 2 := by
  set Eb := ∑ j, p j * E j with hEb
  have h2 : ∑ i, (p i : ℂ) * Complex.exp (((Eb - E i) * t : ℝ) * Complex.I) = 0 := by
    have : ∑ i, (p i : ℂ) * Complex.exp (((Eb - E i) * t : ℝ) * Complex.I)
        = Complex.exp ((Eb * t : ℝ) * Complex.I) * ∑ i, (p i : ℂ) * Complex.exp (-(E i * t : ℝ) * Complex.I) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [this, h0, mul_zero]
  have h3 : ∑ i, p i * Real.cos ((Eb - E i) * t) = 0 := by
    have := congrArg Complex.re h2
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    exact this
  have hb : ∀ i ∈ Finset.univ, p i * (1 - ((Eb - E i) * t) ^ 2 / 2) ≤ p i * Real.cos ((Eb - E i) * t) :=
    fun i _ => mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (hp i)
  have hs := Finset.sum_le_sum hb
  have hexp : ∑ i, p i * (1 - ((Eb - E i) * t) ^ 2 / 2)
      = ∑ i, p i - t ^ 2 / 2 * ∑ i, p i * (E i - Eb) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hexp, h3, h1] at hs
  linarith

theorem IV_13_4b_petla (E1 E2 t : ℝ) :
    ‖(Complex.exp (-(E1 * t : ℝ) * Complex.I) + Complex.exp (-(E2 * t : ℝ) * Complex.I)) / 2‖
      = |Real.cos ((E2 - E1) * t / 2)| := by
  set d := (E2 - E1) * t / 2
  set a := -((E1 + E2) * t / 2)
  have key : Complex.exp (-(E1 * t : ℝ) * Complex.I) + Complex.exp (-(E2 * t : ℝ) * Complex.I)
      = Complex.exp ((a : ℝ) * Complex.I) * (2 * Complex.cos (d : ℝ)) := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> simp only [a, d] <;> push_cast <;> ring
  rw [key, mul_div_assoc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    show (2 * Complex.cos (d : ℝ)) / 2 = ((Real.cos d : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]

/-- **IV-13.4 (dwa poziomy)** Dla wag ½, ½ i poziomów `E1 < E2`: rozrzut `ΔE = (E2 − E1)/2`;
stan po raz pierwszy staje się prostopadły do wyjściowego dokładnie w chwili
`t* = π/(2ΔE)` (wcześniej iloczyn jest niezerowy), więc granica Mandelstama–Tamma
`t·ΔE ≥ π/2` jest tu osiągana z równością. -/
theorem IV_13_4c_petla (E1 E2 : ℝ) (h : E1 < E2) :
    (1 / 2 * (E1 - (1 / 2 * E1 + 1 / 2 * E2)) ^ 2 + 1 / 2 * (E2 - (1 / 2 * E1 + 1 / 2 * E2)) ^ 2
      = ((E2 - E1) / 2) ^ 2) ∧
    ‖(Complex.exp (-(E1 * (π / (2 * ((E2 - E1) / 2))) : ℝ) * Complex.I)
      + Complex.exp (-(E2 * (π / (2 * ((E2 - E1) / 2))) : ℝ) * Complex.I)) / 2‖ = 0 ∧
    (∀ t : ℝ, 0 ≤ t → t < π / (2 * ((E2 - E1) / 2)) →
      0 < ‖(Complex.exp (-(E1 * t : ℝ) * Complex.I) + Complex.exp (-(E2 * t : ℝ) * Complex.I)) / 2‖) ∧
    π / (2 * ((E2 - E1) / 2)) * ((E2 - E1) / 2) = π / 2 := by
  have hd : 0 < E2 - E1 := by linarith
  refine ⟨by ring, ?_, fun t ht0 ht1 => ?_, by field_simp⟩
  · rw [IV_13_4b_petla, show (E2 - E1) * (π / (2 * ((E2 - E1) / 2))) / 2 = π / 2 by field_simp,
      Real.cos_pi_div_two, abs_zero]
  · rw [IV_13_4b_petla, abs_pos]
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have hπ := Real.pi_pos
    rw [show π / (2 * ((E2 - E1) / 2)) = π / (E2 - E1) by ring, lt_div_iff₀ hd] at ht1
    constructor <;> nlinarith

end S134

/-! ## IV-13.11, IV-13.12b, IV-13.15: sine-Gordon, breather, skalowanie -/
section SSG
open Real

noncomputable def sgOp (K : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t => deriv (fun t => φ x t) t) t - deriv (fun x => deriv (fun x => φ x t) x) x
    + K * Real.sin (φ x t)

noncomputable def oddech (ω x t : ℝ) : ℝ :=
  4 * arctan ((√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x))

noncomputable def Lsg (φ p q : ℝ) : ℝ := p ^ 2 / 2 - q ^ 2 / 2 - (1 - Real.cos φ)

theorem IV_13_11_petla (φ p q η ηt ηx : ℝ) :
    HasDerivAt (fun p => Lsg φ p q) p p ∧ HasDerivAt (fun q => Lsg φ p q) (-q) q ∧
    HasDerivAt (fun φ => Lsg φ p q) (-Real.sin φ) φ ∧
    HasDerivAt (fun ε => Lsg (φ + ε * η) (p + ε * ηt) (q + ε * ηx))
      (p * ηt - q * ηx - Real.sin φ * η) 0 := by
  unfold Lsg
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (((hasDerivAt_pow 2 p).div_const 2).sub_const (q ^ 2 / 2)).sub_const (1 - Real.cos φ)
      using 1; norm_num
  · convert ((hasDerivAt_const q (p ^ 2 / 2)).sub ((hasDerivAt_pow 2 q).div_const 2)).sub_const
      (1 - Real.cos φ) using 1; norm_num
  · convert (hasDerivAt_const φ (p ^ 2 / 2 - q ^ 2 / 2)).sub
      ((hasDerivAt_const φ (1 : ℝ)).sub (Real.hasDerivAt_cos φ)) using 1; ring
  · have lin : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
      intro a b
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have h1 := ((lin p ηt).pow 2).div_const 2
    have h2 := ((lin q ηx).pow 2).div_const 2
    have h3 := (lin φ η).cos
    convert (h1.sub h2).sub ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h3) using 1
    simp; ring

/-- Wyrażenie Eulera–Lagrange'a policzone z pochodnych cząstkowych gęstości `Lsg`
(`∂_t(∂L/∂φ_t) + ∂_x(∂L/∂φ_x) − ∂L/∂φ`) to dokładnie operator sine-Gordona. -/
theorem IV_13_11b_petla (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun t => deriv (fun p => Lsg (φ x t) p (deriv (fun x => φ x t) x))
        (deriv (fun t => φ x t) t)) t
      + deriv (fun x => deriv (fun q => Lsg (φ x t) (deriv (fun t => φ x t) t) q)
        (deriv (fun x => φ x t) x)) x
      - deriv (fun f => Lsg f (deriv (fun t => φ x t) t) (deriv (fun x => φ x t) x)) (φ x t)
      = sgOp 1 φ x t := by
  have h1 : ∀ a b c : ℝ, deriv (fun p => Lsg a p b) c = c :=
    fun a b c => (IV_13_11_petla a c b 0 0 0).1.deriv
  have h2 : ∀ a b c : ℝ, deriv (fun q => Lsg a b q) c = -c :=
    fun a b c => (IV_13_11_petla a b c 0 0 0).2.1.deriv
  have h3 : ∀ a b c : ℝ, deriv (fun f => Lsg f b c) a = -Real.sin a :=
    fun a b c => (IV_13_11_petla a b c 0 0 0).2.2.1.deriv
  simp only [h1, h2, h3]
  unfold sgOp
  rw [show (fun x => -deriv (fun x => φ x t) x) = (fun x => (-1) * deriv (fun x => φ x t) x) by
    funext y; ring, deriv_const_mul_field]
  ring

/-- Skalowanie: ściśnięcie rozwiązania `c` razy w czasie i w drodze. -/
lemma sg_scale (c K : ℝ) (hc : c ≠ 0) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    sgOp K (fun x t => φ (c * x) (c * t)) x t = c ^ 2 * sgOp (K / c ^ 2) φ (c * x) (c * t) := by
  have ht : ∀ X : ℝ, (fun t => deriv (fun t => φ X (c * t)) t)
      = fun t => c * deriv (φ X) (c * t) := by
    intro X; funext s
    have := deriv_comp_mul_left c (φ X) s
    simpa [smul_eq_mul] using this
  have hx : ∀ T : ℝ, (fun x => deriv (fun x => φ (c * x) T) x)
      = fun x => c * deriv (fun y => φ y T) (c * x) := by
    intro T; funext s
    have := deriv_comp_mul_left c (fun y => φ y T) s
    simpa [smul_eq_mul] using this
  have h2t : deriv (fun t => c * deriv (φ (c * x)) (c * t)) t
      = c * (c * deriv (deriv (φ (c * x))) (c * t)) := by
    rw [deriv_const_mul_field]
    have := deriv_comp_mul_left c (deriv (φ (c * x))) t
    simp only [smul_eq_mul] at this
    rw [this]
  have h2x : deriv (fun x => c * deriv (fun y => φ y (c * t)) (c * x)) x
      = c * (c * deriv (deriv (fun y => φ y (c * t))) (c * x)) := by
    rw [deriv_const_mul_field]
    have := deriv_comp_mul_left c (deriv (fun y => φ y (c * t))) x
    simp only [smul_eq_mul] at this
    rw [this]
  unfold sgOp
  rw [ht, hx, h2t, h2x]
  show _ = c ^ 2 * (deriv (deriv (φ (c * x))) (c * t)
    - deriv (deriv (fun y => φ y (c * t))) (c * x) + K / c ^ 2 * Real.sin (φ (c * x) (c * t)))
  field_simp
  try ring

/-- **IV-13.15** Każde rozwiązanie przy sztywności `K` to rozwiązanie przy sztywności 1
ściśnięte `√K` razy w czasie i w drodze (i odwrotnie), więc każdy okres dzieli się przez `√K`,
czyli każde tempo mnoży się przez `√K`. -/
theorem IV_13_15_petla (K : ℝ) (hK : 0 < K) :
    (∀ φ : ℝ → ℝ → ℝ, (∀ x t, sgOp 1 φ x t = 0) →
        ∀ x t, sgOp K (fun x t => φ (√K * x) (√K * t)) x t = 0) ∧
    (∀ ψ : ℝ → ℝ → ℝ, (∀ x t, sgOp K ψ x t = 0) →
        ∃ φ : ℝ → ℝ → ℝ, (∀ x t, sgOp 1 φ x t = 0) ∧ ψ = fun x t => φ (√K * x) (√K * t)) ∧
    (∀ (φ : ℝ → ℝ → ℝ) (T : ℝ), (∀ x t, φ x (t + T) = φ x t) →
        ∀ x t, φ (√K * x) (√K * (t + T / √K)) = φ (√K * x) (√K * t)) := by
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have hs2 : √K ^ 2 = K := Real.sq_sqrt hK.le
  refine ⟨fun φ h x t => ?_, fun ψ h => ?_, fun φ T h x t => ?_⟩
  · rw [sg_scale (√K) K hs.ne' φ x t, hs2, div_self hK.ne', h, mul_zero]
  · refine ⟨fun x t => ψ (x / √K) (t / √K), fun x t => ?_, ?_⟩
    · have e := sg_scale (1 / √K) 1 (by positivity) ψ x t
      have e2 : (fun x t => ψ (1 / √K * x) (1 / √K * t)) = fun x t => ψ (x / √K) (t / √K) := by
        funext a b; congr 1 <;> ring
      rw [e2] at e
      rw [e, show (1 : ℝ) / (1 / √K) ^ 2 = K by field_simp [hs2]; rw [hs2],
        h, mul_zero]
    · funext x t
      simp only
      congr 1 <;> field_simp
  · rw [show √K * (t + T / √K) = √K * t + T by field_simp]
    exact h _ _

lemma sin_four_arctan (u : ℝ) :
    Real.sin (4 * arctan u) = 4 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
  have hr2 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsc : Real.sin (arctan u) * Real.cos (arctan u) = u / (1 + u ^ 2) := by
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, ← sq, hr2]
  have hcc : Real.cos (arctan u) ^ 2 = 1 / (1 + u ^ 2) := by
    rw [Real.cos_arctan, div_pow, one_pow, hr2]
  rw [show 4 * arctan u = 2 * (2 * arctan u) by ring, Real.sin_two_mul, Real.sin_two_mul,
    Real.cos_two_mul]
  rw [show 2 * (2 * Real.sin (arctan u) * Real.cos (arctan u)) * (2 * Real.cos (arctan u) ^ 2 - 1)
      = 4 * (Real.sin (arctan u) * Real.cos (arctan u)) * (2 * Real.cos (arctan u) ^ 2 - 1) by ring,
    hsc, hcc]
  field_simp
  ring

theorem IV_13_12b_petla (ω : ℝ) (hω : 0 < ω) (hω1 : ω < 1) (x t : ℝ) :
    sgOp 1 (oddech ω) x t = 0 := by
  have hk2 : √(1 - ω ^ 2) ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (by nlinarith)
  have hkpos : 0 < √(1 - ω ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set k := √(1 - ω ^ 2) with hk
  set A := k / ω with hA
  have hAω : A * ω = k := by rw [hA]; field_simp
  have hC : ∀ y, 0 < Real.cosh (k * y) := fun y => Real.cosh_pos _
  -- pochodne po czasie
  have ef : (fun τ => oddech ω x τ) = fun τ => 4 * arctan (A * Real.sin (ω * τ) / Real.cosh (k * x)) := rfl
  have dt1 : ∀ τ, HasDerivAt (fun τ => oddech ω x τ)
      (4 * A * ω * Real.cosh (k * x) * Real.cos (ω * τ) /
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * τ) ^ 2)) τ := by
    intro τ
    have hD : 0 < Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * τ) ^ 2 := by
      have := hC x; positivity
    have h := ((((hasDerivAt_id' τ).const_mul ω).sin.const_mul A).div_const
      (Real.cosh (k * x))).arctan.const_mul 4
    rw [ef]
    convert h using 1
    have := (hC x).ne'
    field_simp
    try ring
  have ed1 : deriv (fun τ => oddech ω x τ) = fun τ => 4 * A * ω * Real.cosh (k * x) *
      Real.cos (ω * τ) / (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * τ) ^ 2) :=
    funext fun τ => (dt1 τ).deriv
  have hD : 0 < Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2 := by
    have := hC x; positivity
  have dt2 : HasDerivAt (fun τ => 4 * A * ω * Real.cosh (k * x) *
      Real.cos (ω * τ) / (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * τ) ^ 2))
      (-4 * A * ω ^ 2 * Real.sin (ω * t) * Real.cosh (k * x) *
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2 + 2 * A ^ 2 * Real.cos (ω * t) ^ 2) /
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2) ^ 2) t := by
    have hN := (((hasDerivAt_id' t).const_mul ω).cos).const_mul (4 * A * ω * Real.cosh (k * x))
    have hM := ((((hasDerivAt_id' t).const_mul ω).sin.pow 2).const_mul (A ^ 2)).const_add
      (Real.cosh (k * x) ^ 2)
    have h := hN.div hM hD.ne'
    simp only [Pi.pow_apply] at h
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one] at h
    push_cast at h
    convert h using 1
    field_simp
    ring
  -- pochodne po drodze
  have ef2 : (fun y => oddech ω y t) = fun y => 4 * arctan (A * Real.sin (ω * t) / Real.cosh (k * y)) := rfl
  have dx1 : ∀ y, HasDerivAt (fun y => oddech ω y t)
      (-4 * (A * Real.sin (ω * t)) * k * Real.sinh (k * y) /
        (Real.cosh (k * y) ^ 2 + (A * Real.sin (ω * t)) ^ 2)) y := by
    intro y
    have hy := hC y
    have hD' : 0 < Real.cosh (k * y) ^ 2 + (A * Real.sin (ω * t)) ^ 2 := by positivity
    have h := (((hasDerivAt_const y (A * Real.sin (ω * t))).div
      (((hasDerivAt_id' y).const_mul k).cosh) hy.ne').arctan).const_mul 4
    simp only [Pi.div_apply] at h
    rw [ef2]
    convert h using 1
    field_simp
    ring
  have ex1 : deriv (fun y => oddech ω y t) = fun y => -4 * (A * Real.sin (ω * t)) * k *
      Real.sinh (k * y) / (Real.cosh (k * y) ^ 2 + (A * Real.sin (ω * t)) ^ 2) :=
    funext fun y => (dx1 y).deriv
  have hD2 : 0 < Real.cosh (k * x) ^ 2 + (A * Real.sin (ω * t)) ^ 2 := by
    have := hC x; positivity
  have dx2 : HasDerivAt (fun y => -4 * (A * Real.sin (ω * t)) * k *
      Real.sinh (k * y) / (Real.cosh (k * y) ^ 2 + (A * Real.sin (ω * t)) ^ 2))
      (-4 * (A * Real.sin (ω * t)) * k ^ 2 * Real.cosh (k * x) *
        (Real.cosh (k * x) ^ 2 + (A * Real.sin (ω * t)) ^ 2 - 2 * Real.sinh (k * x) ^ 2) /
        (Real.cosh (k * x) ^ 2 + (A * Real.sin (ω * t)) ^ 2) ^ 2) x := by
    have hN := ((hasDerivAt_id' x).const_mul k).sinh.const_mul (-4 * (A * Real.sin (ω * t)) * k)
    have hM := ((((hasDerivAt_id' x).const_mul k).cosh).pow 2).add_const ((A * Real.sin (ω * t)) ^ 2)
    have h := hN.div hM hD2.ne'
    simp only [Pi.pow_apply] at h
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one] at h
    push_cast at h
    convert h using 1
    field_simp
    ring
  have hsin : Real.sin (oddech ω x t) = 4 * A * Real.sin (ω * t) * Real.cosh (k * x) *
      (Real.cosh (k * x) ^ 2 - A ^ 2 * Real.sin (ω * t) ^ 2) /
      (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2) ^ 2 := by
    show Real.sin (4 * arctan (A * Real.sin (ω * t) / Real.cosh (k * x))) = _
    rw [sin_four_arctan]
    have := (hC x).ne'
    field_simp
    try ring
  have hbr : -ω ^ 2 * (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2
        + 2 * A ^ 2 * Real.cos (ω * t) ^ 2)
      + k ^ 2 * (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2 - 2 * Real.sinh (k * x) ^ 2)
      + (Real.cosh (k * x) ^ 2 - A ^ 2 * Real.sin (ω * t) ^ 2) = 0 := by
    have hsc := Real.sin_sq_add_cos_sq (ω * t)
    have hCS := Real.cosh_sq_sub_sinh_sq (k * x)
    linear_combination (-(Real.cosh (k * x) ^ 2) + A ^ 2 * Real.sin (ω * t) ^ 2) * hk2
      + (-2 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) * (A * ω + k)) * hAω
      + (-2 * k ^ 2) * hsc + (2 * k ^ 2) * hCS
  unfold sgOp
  rw [ed1, ex1, dt2.deriv, dx2.deriv, hsin]
  rw [show (-4 * A * ω ^ 2 * Real.sin (ω * t) * Real.cosh (k * x) *
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2 + 2 * A ^ 2 * Real.cos (ω * t) ^ 2) /
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2) ^ 2) -
      (-4 * (A * Real.sin (ω * t)) * k ^ 2 * Real.cosh (k * x) *
        (Real.cosh (k * x) ^ 2 + (A * Real.sin (ω * t)) ^ 2 - 2 * Real.sinh (k * x) ^ 2) /
        (Real.cosh (k * x) ^ 2 + (A * Real.sin (ω * t)) ^ 2) ^ 2) +
      1 * (4 * A * Real.sin (ω * t) * Real.cosh (k * x) *
        (Real.cosh (k * x) ^ 2 - A ^ 2 * Real.sin (ω * t) ^ 2) /
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2) ^ 2)
      = 4 * A * Real.sin (ω * t) * Real.cosh (k * x) /
        (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2) ^ 2 *
        (-ω ^ 2 * (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2
          + 2 * A ^ 2 * Real.cos (ω * t) ^ 2)
        + k ^ 2 * (Real.cosh (k * x) ^ 2 + A ^ 2 * Real.sin (ω * t) ^ 2 - 2 * Real.sinh (k * x) ^ 2)
        + (Real.cosh (k * x) ^ 2 - A ^ 2 * Real.sin (ω * t) ^ 2)) by
      field_simp; ring, hbr, mul_zero]

/-- **IV-13.12b** dodatki: okres `2π/ω`; garb nigdy nie sięga pełnego obrotu (`|φ| < 2π`);
dla `ω = ½` szczyt wynosi dokładnie `4π/3` (⅔ obrotu): jest osiągany i nigdzie przekroczony. -/
theorem IV_13_12c_petla :
    (∀ ω x t : ℝ, 0 < ω → oddech ω x (t + 2 * π / ω) = oddech ω x t) ∧
    (∀ ω x t : ℝ, |oddech ω x t| < 2 * π) ∧
    oddech (1 / 2) 0 π = 4 * π / 3 ∧ (∀ x t : ℝ, oddech (1 / 2) x t ≤ 4 * π / 3) := by
  have hs : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    have h34 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (1 : ℝ) - (1 / 2) ^ 2 = (√3 / 2) ^ 2 by rw [h34]; norm_num, Real.sqrt_sq (by positivity)]
  refine ⟨fun ω x t hω => ?_, fun ω x t => ?_, ?_, fun x t => ?_⟩
  · unfold oddech
    have : ω * (t + 2 * π / ω) = ω * t + 2 * π := by field_simp
    rw [this, sin_add_two_pi]
  · unfold oddech
    have h1 := Real.arctan_lt_pi_div_two ((√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x))
    have h2 := Real.neg_pi_div_two_lt_arctan ((√(1 - ω ^ 2) / ω) * sin (ω * t) / cosh (√(1 - ω ^ 2) * x))
    rw [abs_lt]; constructor <;> linarith
  · unfold oddech
    rw [hs, show (1 / 2 : ℝ) * π = π / 2 by ring, Real.sin_pi_div_two, mul_zero, Real.cosh_zero,
      show √3 / 2 / (1 / 2) * 1 / 1 = √3 by ring, Real.arctan_sqrt_three]
    ring
  · unfold oddech
    rw [hs]
    have hc := Real.cosh_pos (√3 / 2 * x)
    have h1 : sin (1 / 2 * t) / cosh (√3 / 2 * x) ≤ 1 := by
      rw [div_le_one hc]
      exact (Real.sin_le_one _).trans (Real.one_le_cosh _)
    have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
    have harg : √3 / 2 / (1 / 2) * sin (1 / 2 * t) / cosh (√3 / 2 * x) ≤ √3 := by
      rw [show √3 / 2 / (1 / 2) * sin (1 / 2 * t) / cosh (√3 / 2 * x)
        = √3 * (sin (1 / 2 * t) / cosh (√3 / 2 * x)) by ring]
      exact mul_le_of_le_one_right h3 h1
    have := Real.arctan_strictMono.monotone harg
    rw [Real.arctan_sqrt_three] at this
    linarith

end SSG

/-! ## IV-13.20: tło i zegary -/
section S1320
open Real

/-! IV-13.20 -/
theorem IV_13_20a_petla (lam c0 m η qx : ℝ) (hm : 0 < m) (hc : 0 < c0)
    (h : m ^ 2 * η = -(lam * c0 ^ 2 * Real.exp (2 * lam * η) * qx ^ 2)) :
    c0 * Real.exp (lam * η) ≤ c0 ∧ (lam ≠ 0 → qx ≠ 0 → c0 * Real.exp (lam * η) < c0) := by
  have key : m ^ 2 * (lam * η) = -(lam ^ 2 * c0 ^ 2 * Real.exp (2 * lam * η) * qx ^ 2) := by
    linear_combination lam * h
  have hm2 : 0 < m ^ 2 := by positivity
  have hE := Real.exp_pos (2 * lam * η)
  have hle : lam * η ≤ 0 := by
    by_contra hc; push_neg at hc
    have : 0 < m ^ 2 * (lam * η) := mul_pos hm2 hc
    nlinarith [sq_nonneg lam, sq_nonneg c0, sq_nonneg qx, mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg lam) (sq_nonneg c0)) hE.le) (sq_nonneg qx)]
  refine ⟨?_, ?_⟩
  · have : Real.exp (lam * η) ≤ 1 := Real.exp_le_one_iff.mpr hle
    nlinarith
  · intro hl hq
    have hpos : 0 < lam ^ 2 * c0 ^ 2 * Real.exp (2 * lam * η) * qx ^ 2 := by
      have := pow_pos hc 2
      positivity
    have hlt : lam * η < 0 := by
      by_contra hc'; push_neg at hc'
      have : 0 ≤ m ^ 2 * (lam * η) := mul_nonneg hm2.le hc'
      linarith
    have : Real.exp (lam * η) < 1 := Real.exp_lt_one_iff.mpr hlt
    nlinarith

theorem IV_13_20b_petla (Ω1 Ω2 k1 k2 : ℝ) (h1 : Ω1 ≠ 0) (h2 : Ω2 ≠ 0) :
    (k1 = k2 → ∀ η, Ω1 * Real.exp (k1 * η) / (Ω2 * Real.exp (k2 * η)) = Ω1 / Ω2) ∧
    (k1 ≠ k2 → ∀ η η', Ω1 * Real.exp (k1 * η) / (Ω2 * Real.exp (k2 * η))
        = Ω1 * Real.exp (k1 * η') / (Ω2 * Real.exp (k2 * η')) ↔ η = η') := by
  have hr : ∀ η, Ω1 * Real.exp (k1 * η) / (Ω2 * Real.exp (k2 * η))
      = Ω1 / Ω2 * Real.exp ((k1 - k2) * η) := by
    intro η
    rw [sub_mul, Real.exp_sub]
    field_simp
  refine ⟨fun hk η => ?_, fun hk η η' => ?_⟩
  · rw [hr, hk, sub_self, zero_mul, Real.exp_zero, mul_one]
  · rw [hr, hr]
    have hq : Ω1 / Ω2 ≠ 0 := div_ne_zero h1 h2
    constructor
    · intro he
      have := Real.exp_injective (mul_left_cancel₀ hq he)
      exact mul_left_cancel₀ (sub_ne_zero.mpr hk) this
    · rintro rfl; rfl

/-- **IV-13.20 (zasada maksimum)** Model T4, tło nadążające (`μη_tt = 0`), ale bez
założenia gładkości: `κη″ − m²η = λc₀²e^{2λη}q_x²`. Jeśli odkształcenie tła znika daleko
od fali (`η → 0` w obu kierunkach), to lokalne tempo fali `c₀e^{λη}` nigdzie nie
przekracza `c₀`: fala może ośrodek tylko zmiękczyć. -/
theorem IV_13_20c_petla (lam c0 m κ : ℝ) (η qx : ℝ → ℝ) (hm : 0 < m) (hκ : 0 < κ)
    (hc : 0 < c0) (hη : Continuous η)
    (hinf : Filter.Tendsto η (Filter.cocompact ℝ) (nhds 0))
    (heq : ∀ x, κ * deriv (deriv η) x - m ^ 2 * η x
      = lam * c0 ^ 2 * Real.exp (2 * lam * η x) * qx x ^ 2) :
    ∀ x, c0 * Real.exp (lam * η x) ≤ c0 := by
  set g : ℝ → ℝ := fun x => lam * η x with hg
  have hgc : Continuous g := continuous_const.mul hη
  have key : ∀ x0, (∀ y, g y ≤ g x0) → g x0 ≤ 0 := by
    intro x0 hmax
    by_contra hpos
    rw [not_le] at hpos
    have hE := Real.exp_pos (2 * lam * η x0)
    have h1 : 0 ≤ lam ^ 2 * c0 ^ 2 * Real.exp (2 * lam * η x0) * qx x0 ^ 2 := by positivity
    have h2 : κ * (lam * deriv (deriv η) x0) - m ^ 2 * (lam * η x0)
        = lam ^ 2 * c0 ^ 2 * Real.exp (2 * lam * η x0) * qx x0 ^ 2 := by
      have := heq x0; linear_combination lam * this
    have hg2 : deriv (deriv g) x0 = lam * deriv (deriv η) x0 := by
      have : deriv g = fun x => lam * deriv η x := by
        funext x; exact deriv_const_mul_field lam
      rw [this, deriv_const_mul_field]
    have hpos2 : 0 < deriv (deriv g) x0 := by
      rw [hg2]
      have h3 : 0 < m ^ 2 * (lam * η x0) := mul_pos (by positivity) hpos
      have h4 : 0 < κ * (lam * deriv (deriv η) x0) := by linarith
      exact pos_of_mul_pos_right h4 hκ.le
    have hmaxL : IsLocalMax g x0 := Filter.Eventually.of_forall hmax
    have hd : deriv g x0 = 0 := hmaxL.deriv_eq_zero
    have hminL : IsLocalMin g x0 := isLocalMin_of_deriv_deriv_pos hpos2 hd hgc.continuousAt
    have hconst : g =ᶠ[nhds x0] fun _ => g x0 := by
      filter_upwards [hmaxL, hminL] with y h1 h2 using le_antisymm h1 h2
    have hd1 : deriv g =ᶠ[nhds x0] fun _ => (0 : ℝ) := by
      filter_upwards [hconst.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq]; simp
    have : deriv (deriv g) x0 = 0 := by rw [hd1.deriv_eq]; simp
    linarith
  intro x
  have hgx : g x ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hlim : Filter.Tendsto g (Filter.cocompact ℝ) (nhds 0) := by
      have := hinf.const_mul lam; simpa [hg] using this
    have hev : ∀ᶠ y in Filter.cocompact ℝ, g y ≤ g x :=
      (hlim.eventually (gt_mem_nhds hpos)).mono fun y hy => hy.le
    obtain ⟨x0, hx0⟩ := hgc.exists_forall_ge' x hev
    have := key x0 hx0
    linarith [hx0 x]
  have : Real.exp (lam * η x) ≤ 1 := Real.exp_le_one_iff.mpr hgx
  nlinarith

end S1320

/-! ## IV-14.18: sygnał w modelu minimalnym -/
section S1418
open Real MeasureTheory Set

/-- Lampka „+” przy ukrytym kącie `l` i ustawieniu odczytu `c` (oba w obrotach). -/
def plus (c l : ℝ) : Prop := 0 < Real.cos (2 * π * (l - c))

lemma cos_pos_iff' (y : ℝ) (h1 : -1/2 ≤ y) (h2 : y < 3/2) :
    0 < Real.cos (2 * π * y) ↔ (-1/4 < y ∧ y < 1/4) ∨ (3/4 < y ∧ y < 5/4) := by
  have hπ := Real.pi_pos
  constructor
  · intro hc
    by_contra hn
    simp only [not_or, not_and, not_lt] at hn
    apply (not_lt.2 _) hc
    rcases le_or_gt y (-1/4) with h | h
    · rw [show 2 * π * y = 2 * π * (y + 1) - 2 * π by ring, Real.cos_sub_two_pi]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith
    · have h' := hn.1 h
      rcases le_or_gt y (3/4) with h3 | h3
      · apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith
      · have h5 := hn.2 h3
        rw [show 2 * π * y = 2 * π * (y - 1) + 2 * π by ring, Real.cos_add_two_pi]
        apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith
  · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith
    · rw [show 2 * π * y = 2 * π * (y - 1) + 2 * π by ring, Real.cos_add_two_pi]
      apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith

lemma plus_iff (c l : ℝ) (hc1 : -1/2 ≤ c) (hc2 : c ≤ 1/2) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    plus c l ↔ (c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4) := by
  unfold plus
  rw [cos_pos_iff' (l - c) (by linarith) (by linarith)]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

lemma plus_meas (c : ℝ) : MeasurableSet {l : ℝ | plus c l} := by
  unfold plus
  exact (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- Miara zbioru ściśniętego między trzema przedziałami otwartymi a domkniętymi. -/
lemma sandwich3 {s : Set ℝ} {a b c d e f : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)
    (h4 : d ≤ e) (h5 : e ≤ f)
    (hlo : Ioo a b ∪ Ioo c d ∪ Ioo e f ⊆ s) (hhi : s ⊆ Icc a b ∪ Icc c d ∪ Icc e f) :
    volume s = ENNReal.ofReal ((b - a) + (d - c) + (f - e)) := by
  apply le_antisymm
  · calc volume s ≤ volume (Icc a b ∪ Icc c d ∪ Icc e f) := measure_mono hhi
      _ ≤ volume (Icc a b ∪ Icc c d) + volume (Icc e f) := measure_union_le _ _
      _ ≤ volume (Icc a b) + volume (Icc c d) + volume (Icc e f) := by
          gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal ((b - a) + (d - c) + (f - e)) := by
          rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
            ← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · calc ENNReal.ofReal ((b - a) + (d - c) + (f - e))
        = volume (Ioo a b) + volume (Ioo c d) + volume (Ioo e f) := by
          rw [Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
      _ = volume (Ioo a b ∪ Ioo c d ∪ Ioo e f) := by
          rw [measure_union _ measurableSet_Ioo, measure_union _ measurableSet_Ioo]
          · rw [Set.disjoint_left]; intro x hx hy; simp only [mem_Ioo] at hx hy; linarith
          · rw [Set.disjoint_left]; intro x hx hy
            simp only [mem_union, mem_Ioo] at hx hy
            rcases hx with hx | hx <;> linarith
      _ ≤ volume s := measure_mono hlo

/-- Źródło z całego okręgu: lampka Bartka świeci „+” z szansą ½ przy każdym `c ∈ [−¼, ¼]`. -/
lemma pelne (c : ℝ) (hc1 : -1/4 ≤ c) (hc2 : c ≤ 1/4) :
    volume (Ico (0 : ℝ) 1 ∩ {l | plus c l}) = ENNReal.ofReal (1 / 2) := by
  rw [sandwich3 (a := 0) (b := c + 1/4) (c := c + 3/4) (d := 1) (e := 1) (f := 1)
    (by linarith) (by linarith) (by linarith) le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    simp only [mem_inter_iff, mem_Ico, mem_setOf_eq]
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨⟨by linarith, by linarith⟩, (plus_iff c l (by linarith) (by linarith)
        (by linarith) (by linarith)).2 (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact ⟨⟨by linarith, by linarith⟩, (plus_iff c l (by linarith) (by linarith)
        (by linarith) (by linarith)).2 (Or.inr ⟨by linarith, by linarith⟩)⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
  · intro l hl
    simp only [mem_inter_iff, mem_Ico, mem_setOf_eq] at hl
    obtain ⟨⟨h0, h1⟩, hp⟩ := hl
    rw [plus_iff c l (by linarith) (by linarith) h0 h1] at hp
    simp only [mem_union, mem_Icc]
    rcases hp with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl (Or.inl ⟨h0, by linarith⟩)
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)

/-- Źródło z połowy okręgu `[0, ½)`: zbiór „+” Bartka ma miarę `c + ¼` dla `c ∈ (−¼, ¼)`. -/
lemma polowa (c : ℝ) (hc1 : -1/4 < c) (hc2 : c ≤ 1/4) :
    volume (Ico (0 : ℝ) (1/2) ∩ {l | plus c l}) = ENNReal.ofReal (c + 1 / 4) := by
  rw [sandwich3 (a := 0) (b := c + 1/4) (c := 1) (d := 1) (e := 1) (f := 1)
    (by linarith) (by linarith) le_rfl le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    simp only [mem_inter_iff, mem_Ico, mem_setOf_eq]
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨⟨by linarith, by linarith⟩, (plus_iff c l (by linarith) (by linarith)
        (by linarith) (by linarith)).2 (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (h1.trans h2) (lt_irrefl _)
  · intro l hl
    simp only [mem_inter_iff, mem_Ico, mem_setOf_eq] at hl
    obtain ⟨⟨h0, h1⟩, hp⟩ := hl
    rw [plus_iff c l (by linarith) (by linarith) h0 (by linarith)] at hp
    simp only [mem_union, mem_Icc]
    rcases hp with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl (Or.inl ⟨h0, by linarith⟩)
    · exfalso; linarith


/-- Przedział ukrytych kątów `[0, 1)` (cały okrąg) i zbiór „+” przy ustawieniu `c`. -/
def Ik : Set ℝ := Ico 0 1
def Ap (c : ℝ) : Set ℝ := {l | plus c l}

lemma fin_sub {s : Set ℝ} (h : s ⊆ Ik) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Ik, Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono h)

/-- Łączne szanse wyników (++, +−, −+, −−) przy źródle z całego okręgu. -/
noncomputable def Ppp (a c : ℝ) : ℝ := (volume (Ik ∩ Ap a ∩ Ap c)).toReal
noncomputable def Ppm (a c : ℝ) : ℝ := (volume (Ik ∩ Ap a ∩ (Ap c)ᶜ)).toReal
noncomputable def Pmp (a c : ℝ) : ℝ := (volume (Ik ∩ (Ap a)ᶜ ∩ Ap c)).toReal
noncomputable def Pmm (a c : ℝ) : ℝ := (volume (Ik ∩ (Ap a)ᶜ ∩ (Ap c)ᶜ)).toReal
/-- Korelacja `E = P(++) + P(−−) − P(+−) − P(−+)`. -/
noncomputable def Ekor (a c : ℝ) : ℝ := Ppp a c + Pmm a c - Ppm a c - Pmp a c

lemma Ekor_eq (a c : ℝ) (ha : volume (Ik ∩ Ap a) = ENNReal.ofReal (1/2))
    (hc : volume (Ik ∩ Ap c) = ENNReal.ofReal (1/2)) : Ekor a c = 4 * Ppp a c - 1 := by
  have h1 := measure_inter_add_sdiff (μ := volume) (Ik ∩ Ap a) (plus_meas c)
  have h2 := measure_inter_add_sdiff (μ := volume) (Ik ∩ Ap c) (plus_meas a)
  have h3 := measure_inter_add_sdiff (μ := volume) (Ik \ Ap a) (plus_meas c)
  have h4 := measure_inter_add_sdiff (μ := volume) Ik (plus_meas a)
  have e2a : Ik ∩ Ap c ∩ {l | plus a l} = Ik ∩ Ap a ∩ Ap c := by
    ext l; simp only [Ap, mem_inter_iff, mem_setOf_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h3⟩, h2⟩
  have e2b : (Ik ∩ Ap c) \ {l | plus a l} = Ik ∩ (Ap a)ᶜ ∩ Ap c := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h3⟩, h2⟩
  have e1 : (Ik ∩ Ap a) \ {l | plus c l} = Ik ∩ Ap a ∩ (Ap c)ᶜ := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
  have e3a : Ik \ Ap a ∩ {l | plus c l} = Ik ∩ (Ap a)ᶜ ∩ Ap c := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
  have e3b : (Ik \ Ap a) \ {l | plus c l} = Ik ∩ (Ap a)ᶜ ∩ (Ap c)ᶜ := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
  have e1' : Ik ∩ Ap a ∩ {l | plus c l} = Ik ∩ Ap a ∩ Ap c := rfl
  have e4 : Ik ∩ {l | plus a l} = Ik ∩ Ap a := rfl
  have e4' : Ik \ {l | plus a l} = Ik \ Ap a := rfl
  rw [e2a, e2b, hc] at h2
  rw [e1', e1, ha] at h1
  rw [e3a, e3b] at h3
  rw [e4, e4', ha] at h4
  have s1 : Ik ∩ Ap a ∩ Ap c ⊆ Ik := fun l hl => hl.1.1
  have s2 : Ik ∩ Ap a ∩ (Ap c)ᶜ ⊆ Ik := fun l hl => hl.1.1
  have s3 : Ik ∩ (Ap a)ᶜ ∩ Ap c ⊆ Ik := fun l hl => hl.1.1
  have s4 : Ik ∩ (Ap a)ᶜ ∩ (Ap c)ᶜ ⊆ Ik := fun l hl => hl.1.1
  have s5 : Ik \ Ap a ⊆ Ik := sdiff_subset
  have r1 := congrArg ENNReal.toReal h1
  have r2 := congrArg ENNReal.toReal h2
  have r3 := congrArg ENNReal.toReal h3
  have r4 := congrArg ENNReal.toReal h4
  rw [ENNReal.toReal_add (fin_sub s1) (fin_sub s2)] at r1
  rw [ENNReal.toReal_add (fin_sub s1) (fin_sub s3)] at r2
  rw [ENNReal.toReal_add (fin_sub s3) (fin_sub s4)] at r3
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (fin_sub s5)] at r4
  have hI : (volume Ik).toReal = 1 := by
    rw [Ik, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [hI] at r4
  simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2)] at r1 r2 r4
  unfold Ekor Ppp Ppm Pmp Pmm
  linarith

lemma pp_lo (a c l : ℝ) (ha1 : -1/2 ≤ a) (ha2 : a ≤ 1/2) (hc1 : -1/2 ≤ c) (hc2 : c ≤ 1/2)
    (h0 : 0 ≤ l) (h1 : l < 1)
    (pa : (a - 1/4 < l ∧ l < a + 1/4) ∨ (a + 3/4 < l ∧ l < a + 5/4))
    (pc : (c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4)) :
    l ∈ Ik ∩ Ap a ∩ Ap c :=
  ⟨⟨⟨h0, h1⟩, (plus_iff a l ha1 ha2 h0 h1).2 pa⟩, (plus_iff c l hc1 hc2 h0 h1).2 pc⟩

lemma pp_hi (a c l : ℝ) (ha1 : -1/2 ≤ a) (ha2 : a ≤ 1/2) (hc1 : -1/2 ≤ c) (hc2 : c ≤ 1/2)
    (hl : l ∈ Ik ∩ Ap a ∩ Ap c) : 0 ≤ l ∧ l < 1 ∧
    ((a - 1/4 < l ∧ l < a + 1/4) ∨ (a + 3/4 < l ∧ l < a + 5/4)) ∧
    ((c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4)) := by
  obtain ⟨⟨⟨h0, h1⟩, pa⟩, pc⟩ := hl
  exact ⟨h0, h1, (plus_iff a l ha1 ha2 h0 h1).1 pa, (plus_iff c l hc1 hc2 h0 h1).1 pc⟩

/-- Cztery łączne szanse „++” (D w roli Δ = (2 − √2)/8, wystarcza 0 < D < ⅛). -/
lemma pp1 (D : ℝ) (hD : 0 < D) (hD' : D < 1/8) :
    volume (Ik ∩ Ap 0 ∩ Ap D) = ENNReal.ofReal (1/2 - D) := by
  rw [sandwich3 (a := 0) (b := 1/4) (c := D + 3/4) (d := 1) (e := 1) (f := 1)
    (by linarith) (by linarith) (by linarith) le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact pp_lo _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith⟩) (Or.inl ⟨by linarith, by linarith⟩)
    · exact pp_lo _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inr ⟨by linarith, by linarith⟩) (Or.inr ⟨by linarith, by linarith⟩)
    · exfalso; linarith
  · intro l hl
    obtain ⟨h0, h1, pa, pc⟩ := pp_hi _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith) hl
    simp only [mem_union, mem_Icc]
    rcases pa with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases pc with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
    first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr ⟨by linarith, by linarith⟩
    | (exfalso; linarith)

lemma pp2 (D : ℝ) (hD : 0 < D) (hD' : D < 1/8) :
    volume (Ik ∩ Ap (1/4) ∩ Ap (1/4 - D)) = ENNReal.ofReal (1/2 - D) := by
  rw [sandwich3 (a := 0) (b := 1/2 - D) (c := 1) (d := 1) (e := 1) (f := 1)
    (by linarith) (by linarith) le_rfl le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact pp_lo _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith⟩) (Or.inl ⟨by linarith, by linarith⟩)
    · exfalso; linarith
    · exfalso; linarith
  · intro l hl
    obtain ⟨h0, h1, pa, pc⟩ := pp_hi _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith) hl
    simp only [mem_union, mem_Icc]
    rcases pa with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases pc with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
    first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr ⟨by linarith, by linarith⟩
    | (exfalso; linarith)

lemma pp3 (D : ℝ) (hD : 0 < D) (hD' : D < 1/8) :
    volume (Ik ∩ Ap 0 ∩ Ap (-D)) = ENNReal.ofReal (1/2 - D) := by
  rw [sandwich3 (a := 0) (b := 1/4 - D) (c := 3/4) (d := 1) (e := 1) (f := 1)
    (by linarith) (by linarith) (by linarith) le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact pp_lo _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith⟩) (Or.inl ⟨by linarith, by linarith⟩)
    · exact pp_lo _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inr ⟨by linarith, by linarith⟩) (Or.inr ⟨by linarith, by linarith⟩)
    · exfalso; linarith
  · intro l hl
    obtain ⟨h0, h1, pa, pc⟩ := pp_hi _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith) hl
    simp only [mem_union, mem_Icc]
    rcases pa with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases pc with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
    first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr ⟨by linarith, by linarith⟩
    | (exfalso; linarith)

lemma pp4 (D : ℝ) (hD : 0 < D) (hD' : D < 1/8) :
    volume (Ik ∩ Ap (1/4) ∩ Ap (-1/4 + D)) = ENNReal.ofReal D := by
  rw [sandwich3 (a := 0) (b := D) (c := 1) (d := 1) (e := 1) (f := 1)
    (by linarith) (by linarith) le_rfl le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact pp_lo _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith⟩) (Or.inl ⟨by linarith, by linarith⟩)
    · exfalso; linarith
    · exfalso; linarith
  · intro l hl
    obtain ⟨h0, h1, pa, pc⟩ := pp_hi _ _ l (by norm_num) (by norm_num) (by linarith) (by linarith) hl
    simp only [mem_union, mem_Icc]
    rcases pa with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases pc with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
    first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr ⟨by linarith, by linarith⟩
    | (exfalso; linarith)


/-- Δ = (2 − √2)/8 obrotu (dokładnie; ≈ 0,0732). -/
noncomputable def Dl : ℝ := (2 - √2) / 8

lemma Dl_bounds : 0 < Dl ∧ Dl < 1/8 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h1 : 1 < √2 := by nlinarith
  have h2 : √2 < 2 := by nlinarith
  unfold Dl; constructor <;> linarith

/-- Przyciski: Ania `a ∈ {0, ¼}`, Bartek `b ∈ {⅛, −⅛}` (w obrotach). -/
noncomputable def aA (i : Bool) : ℝ := if i then 1/4 else 0
noncomputable def bB (j : Bool) : ℝ := if j then -1/8 else 1/8
/-- Odczyt Bartka `c(a, b) = b + s(a, b)`; przesunięcie `s` zależy od OBU przycisków (⚙). -/
noncomputable def cB : Bool → Bool → ℝ
  | false, false => Dl
  | true, false => 1/4 - Dl
  | false, true => -Dl
  | true, true => -1/4 + Dl
/-- Przesunięcie odczytu zależne od obu przycisków. -/
noncomputable def sAB (i j : Bool) : ℝ := cB i j - bB j

/-- **IV-14.18 (sygnał)** Model minimalny: wspólny ukryty kąt `l`, lampki znakiem kosinusa,
odczyt Bartka przesunięty o `s(a, b)` zależne od obu przycisków.
(i) źródło z całego okręgu: Bartek widzi „+” z szansą ½ przy każdym ustawieniu, więc różnica
w jego statystykach wynosi dokładnie 0;
(ii) źródło z połowy okręgu `[0, ½)`: `P(+ | a = 0, b = ⅛) − P(+ | a = ¼, b = ⅛) = −(√2 − 1)/2`;
(iii) przy źródle z całego okręgu suma CHSH wynosi `2√2`. -/
theorem IV_14_18_sygnal_petla :
    (∀ i j, (volume (Ik ∩ Ap (cB i j))).toReal = 1 / 2) ∧
    (volume (Ico (0 : ℝ) (1/2) ∩ Ap (cB false false))).toReal / (1/2)
      - (volume (Ico (0 : ℝ) (1/2) ∩ Ap (cB true false))).toReal / (1/2) = -((√2 - 1) / 2) ∧
    Ekor (aA false) (cB false false) + Ekor (aA false) (cB false true)
      + Ekor (aA true) (cB true false) - Ekor (aA true) (cB true true) = 2 * √2 := by
  obtain ⟨h0, h1⟩ := Dl_bounds
  have P : ∀ c, -1/4 ≤ c → c ≤ 1/4 → volume (Ik ∩ Ap c) = ENNReal.ofReal (1/2) :=
    fun c hc1 hc2 => pelne c hc1 hc2
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp only [cB] <;>
      rw [P _ (by linarith) (by linarith), ENNReal.toReal_ofReal (by norm_num)]
  · simp only [cB]
    rw [show Ico (0 : ℝ) (1/2) ∩ Ap Dl = Ico (0 : ℝ) (1/2) ∩ {l | plus Dl l} from rfl,
      show Ico (0 : ℝ) (1/2) ∩ Ap (1/4 - Dl) = Ico (0 : ℝ) (1/2) ∩ {l | plus (1/4 - Dl) l} from rfl,
      polowa Dl (by linarith) (by linarith), polowa (1/4 - Dl) (by linarith) (by linarith),
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    unfold Dl; ring
  · have E1 : Ekor 0 Dl = 1 - 4 * Dl := by
      rw [Ekor_eq _ _ (P 0 (by norm_num) (by norm_num)) (P Dl (by linarith) (by linarith))]
      unfold Ppp; rw [pp1 Dl h0 h1, ENNReal.toReal_ofReal (by linarith)]; ring
    have E2 : Ekor 0 (-Dl) = 1 - 4 * Dl := by
      rw [Ekor_eq _ _ (P 0 (by norm_num) (by norm_num)) (P (-Dl) (by linarith) (by linarith))]
      unfold Ppp; rw [pp3 Dl h0 h1, ENNReal.toReal_ofReal (by linarith)]; ring
    have E3 : Ekor (1/4) (1/4 - Dl) = 1 - 4 * Dl := by
      rw [Ekor_eq _ _ (P (1/4) (by norm_num) (by norm_num)) (P (1/4 - Dl) (by linarith) (by linarith))]
      unfold Ppp; rw [pp2 Dl h0 h1, ENNReal.toReal_ofReal (by linarith)]; ring
    have E4 : Ekor (1/4) (-1/4 + Dl) = 4 * Dl - 1 := by
      rw [Ekor_eq _ _ (P (1/4) (by norm_num) (by norm_num)) (P (-1/4 + Dl) (by linarith) (by linarith))]
      unfold Ppp; rw [pp4 Dl h0 h1, ENNReal.toReal_ofReal (by linarith)]
    simp only [aA, cB, Bool.false_eq_true, ite_false, ite_true]
    rw [E1, E2, E3, E4]
    unfold Dl; ring

/-! ### Źródło z połowy okręgu: suma CHSH -/

/-- Połowa okręgu `[0, ½)`. -/
noncomputable def Jh : Set ℝ := Ico 0 (1/2)

lemma fin_subh {s : Set ℝ} (h : s ⊆ Jh) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Jh, Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono h)

noncomputable def Qpp (a c : ℝ) : ℝ := (volume (Jh ∩ Ap a ∩ Ap c)).toReal
noncomputable def Qpm (a c : ℝ) : ℝ := (volume (Jh ∩ Ap a ∩ (Ap c)ᶜ)).toReal
noncomputable def Qmp (a c : ℝ) : ℝ := (volume (Jh ∩ (Ap a)ᶜ ∩ Ap c)).toReal
noncomputable def Qmm (a c : ℝ) : ℝ := (volume (Jh ∩ (Ap a)ᶜ ∩ (Ap c)ᶜ)).toReal
/-- Korelacja przy źródle z połowy okręgu (szanse liczone względem miary ½). -/
noncomputable def Ekor2 (a c : ℝ) : ℝ := (Qpp a c + Qmm a c - Qpm a c - Qmp a c) / (1 / 2)

lemma Ekor2_eq (a c : ℝ) :
    Ekor2 a c = (4 * Qpp a c - 2 * (volume (Jh ∩ Ap a)).toReal
      - 2 * (volume (Jh ∩ Ap c)).toReal + 1 / 2) / (1 / 2) := by
  have h1 := measure_inter_add_sdiff (μ := volume) (Jh ∩ Ap a) (plus_meas c)
  have h2 := measure_inter_add_sdiff (μ := volume) (Jh ∩ Ap c) (plus_meas a)
  have h3 := measure_inter_add_sdiff (μ := volume) (Jh \ Ap a) (plus_meas c)
  have h4 := measure_inter_add_sdiff (μ := volume) Jh (plus_meas a)
  have e2a : Jh ∩ Ap c ∩ {l | plus a l} = Jh ∩ Ap a ∩ Ap c := by
    ext l; simp only [Ap, mem_inter_iff, mem_setOf_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h3⟩, h2⟩
  have e2b : (Jh ∩ Ap c) \ {l | plus a l} = Jh ∩ (Ap a)ᶜ ∩ Ap c := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h3⟩, h2⟩
  have e1 : (Jh ∩ Ap a) \ {l | plus c l} = Jh ∩ Ap a ∩ (Ap c)ᶜ := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
  have e3a : Jh \ Ap a ∩ {l | plus c l} = Jh ∩ (Ap a)ᶜ ∩ Ap c := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
  have e3b : (Jh \ Ap a) \ {l | plus c l} = Jh ∩ (Ap a)ᶜ ∩ (Ap c)ᶜ := by
    ext l; simp only [Ap, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_setOf_eq]
  have e1' : Jh ∩ Ap a ∩ {l | plus c l} = Jh ∩ Ap a ∩ Ap c := rfl
  have e4 : Jh ∩ {l | plus a l} = Jh ∩ Ap a := rfl
  have e4' : Jh \ {l | plus a l} = Jh \ Ap a := rfl
  rw [e2a, e2b] at h2
  rw [e1', e1] at h1
  rw [e3a, e3b] at h3
  rw [e4, e4'] at h4
  have s0 : Jh ∩ Ap a ⊆ Jh := fun l hl => hl.1
  have s0' : Jh ∩ Ap c ⊆ Jh := fun l hl => hl.1
  have s1 : Jh ∩ Ap a ∩ Ap c ⊆ Jh := fun l hl => hl.1.1
  have s2 : Jh ∩ Ap a ∩ (Ap c)ᶜ ⊆ Jh := fun l hl => hl.1.1
  have s3 : Jh ∩ (Ap a)ᶜ ∩ Ap c ⊆ Jh := fun l hl => hl.1.1
  have s4 : Jh ∩ (Ap a)ᶜ ∩ (Ap c)ᶜ ⊆ Jh := fun l hl => hl.1.1
  have s5 : Jh \ Ap a ⊆ Jh := sdiff_subset
  have r1 := congrArg ENNReal.toReal h1
  have r2 := congrArg ENNReal.toReal h2
  have r3 := congrArg ENNReal.toReal h3
  have r4 := congrArg ENNReal.toReal h4
  rw [ENNReal.toReal_add (fin_subh s1) (fin_subh s2)] at r1
  rw [ENNReal.toReal_add (fin_subh s1) (fin_subh s3)] at r2
  rw [ENNReal.toReal_add (fin_subh s3) (fin_subh s4)] at r3
  rw [ENNReal.toReal_add (fin_subh s0) (fin_subh s5)] at r4
  have hJ : (volume Jh).toReal = 1 / 2 := by
    rw [Jh, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [hJ] at r4
  unfold Ekor2 Qpp Qpm Qmp Qmm
  congr 1
  linarith

lemma qq_lo (a c l : ℝ) (ha1 : -1/2 ≤ a) (ha2 : a ≤ 1/2) (hc1 : -1/2 ≤ c) (hc2 : c ≤ 1/2)
    (h0 : 0 ≤ l) (h1 : l < 1/2)
    (pa : (a - 1/4 < l ∧ l < a + 1/4) ∨ (a + 3/4 < l ∧ l < a + 5/4))
    (pc : (c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4)) :
    l ∈ Jh ∩ Ap a ∩ Ap c :=
  ⟨⟨⟨h0, h1⟩, (plus_iff a l ha1 ha2 h0 (by linarith)).2 pa⟩,
    (plus_iff c l hc1 hc2 h0 (by linarith)).2 pc⟩

lemma qq_hi (a c l : ℝ) (ha1 : -1/2 ≤ a) (ha2 : a ≤ 1/2) (hc1 : -1/2 ≤ c) (hc2 : c ≤ 1/2)
    (hl : l ∈ Jh ∩ Ap a ∩ Ap c) : 0 ≤ l ∧ l < 1/2 ∧
    ((a - 1/4 < l ∧ l < a + 1/4) ∨ (a + 3/4 < l ∧ l < a + 5/4)) ∧
    ((c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4)) := by
  obtain ⟨⟨⟨h0, h1⟩, pa⟩, pc⟩ := hl
  exact ⟨h0, h1, (plus_iff a l ha1 ha2 h0 (by linarith)).1 pa,
    (plus_iff c l hc1 hc2 h0 (by linarith)).1 pc⟩

/-- Łączne „++” przy źródle z połowy: jeden przedział `(0, b)` dla czterech ustawień. -/
lemma qq_one (a c b : ℝ) (ha1 : -1/2 ≤ a) (ha2 : a ≤ 1/2) (hc1 : -1/2 ≤ c) (hc2 : c ≤ 1/2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1/2)
    (hlo : ∀ l, 0 < l → l < b → ((a - 1/4 < l ∧ l < a + 1/4) ∨ (a + 3/4 < l ∧ l < a + 5/4)) ∧
      ((c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4)))
    (hhi : ∀ l, 0 ≤ l → l < 1/2 → ((a - 1/4 < l ∧ l < a + 1/4) ∨ (a + 3/4 < l ∧ l < a + 5/4)) →
      ((c - 1/4 < l ∧ l < c + 1/4) ∨ (c + 3/4 < l ∧ l < c + 5/4)) → l ≤ b) :
    volume (Jh ∩ Ap a ∩ Ap c) = ENNReal.ofReal b := by
  rw [sandwich3 (a := 0) (b := b) (c := 1) (d := 1) (e := 1) (f := 1)
    hb0 (by linarith) le_rfl le_rfl le_rfl]
  · congr 1; ring
  · intro l hl
    simp only [mem_union, mem_Ioo] at hl
    rcases hl with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · obtain ⟨pa, pc⟩ := hlo l h1 h2
      exact qq_lo a c l ha1 ha2 hc1 hc2 h1.le (by linarith) pa pc
    · exfalso; linarith
    · exfalso; linarith
  · intro l hl
    obtain ⟨h0, h1, pa, pc⟩ := qq_hi a c l ha1 ha2 hc1 hc2 hl
    exact Or.inl (Or.inl ⟨h0, hhi l h0 h1 pa pc⟩)

/-- **IV-14.18 (połowa okręgu)** Przy źródle z połowy okręgu ten sam model nadal daje
sumę CHSH równą dokładnie `2√2`. -/
theorem IV_14_18_polowa_petla :
    Ekor2 (aA false) (cB false false) + Ekor2 (aA false) (cB false true)
      + Ekor2 (aA true) (cB true false) - Ekor2 (aA true) (cB true true) = 2 * √2 := by
  obtain ⟨h0, h1⟩ := Dl_bounds
  have V : ∀ c, -1/4 < c → c ≤ 1/4 → (volume (Jh ∩ Ap c)).toReal = c + 1/4 := by
    intro c hc1 hc2
    rw [show Jh ∩ Ap c = Ico (0 : ℝ) (1/2) ∩ {l | plus c l} from rfl, polowa c hc1 hc2,
      ENNReal.toReal_ofReal (by linarith)]
  have q1 : Qpp 0 Dl = 1/4 := by
    unfold Qpp
    rw [qq_one 0 Dl (1/4) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    · intro l hl0 hl1
      exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · intro l hl0 hl1 pa pc
      rcases pa with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
  have q2 : Qpp 0 (-Dl) = 1/4 - Dl := by
    unfold Qpp
    rw [qq_one 0 (-Dl) (1/4 - Dl) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
    · intro l hl0 hl1
      exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · intro l hl0 hl1 pa pc
      rcases pc with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
  have q3 : Qpp (1/4) (1/4 - Dl) = 1/2 - Dl := by
    unfold Qpp
    rw [qq_one (1/4) (1/4 - Dl) (1/2 - Dl) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
    · intro l hl0 hl1
      exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · intro l hl0 hl1 pa pc
      rcases pc with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
  have q4 : Qpp (1/4) (-1/4 + Dl) = Dl := by
    unfold Qpp
    rw [qq_one (1/4) (-1/4 + Dl) Dl (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
    · intro l hl0 hl1
      exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · intro l hl0 hl1 pa pc
      rcases pc with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
  simp only [aA, cB, Bool.false_eq_true, ite_false, ite_true]
  rw [Ekor2_eq, Ekor2_eq, Ekor2_eq, Ekor2_eq, q1, q2, q3, q4,
    V 0 (by norm_num) (by norm_num), V Dl (by linarith) (by linarith),
    V (-Dl) (by linarith) (by linarith), V (1/4) (by norm_num) (by norm_num),
    V (1/4 - Dl) (by linarith) (by linarith), V (-1/4 + Dl) (by linarith) (by linarith)]
  unfold Dl; ring

end S1418

end P3

#print axioms P3.III_11_17_petla
#print axioms P3.III_11_18_petla
#print axioms P3.III_11_21_petla
#print axioms P3.RC_3a_petla
#print axioms P3.RC_3b_petla
#print axioms P3.III_12_16_petla
#print axioms P3.III_12_17_petla
#print axioms P3.IV_13_4a_petla
#print axioms P3.IV_13_4b_petla
#print axioms P3.IV_13_4c_petla
#print axioms P3.IV_13_11_petla
#print axioms P3.IV_13_11b_petla
#print axioms P3.IV_13_12b_petla
#print axioms P3.IV_13_12c_petla
#print axioms P3.IV_13_15_petla
#print axioms P3.IV_13_20a_petla
#print axioms P3.IV_13_20b_petla
#print axioms P3.IV_13_20c_petla
#print axioms P3.IV_14_18_sygnal_petla
#print axioms P3.IV_14_18_polowa_petla
